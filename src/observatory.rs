//! Zero-dependency JSONL Observatory (`obs-v1`) for stepwise action accounting,
//! formula fingerprinting, decision-trace replay, and counterfactual analysis.
//!
//! Each emitted record is a self-contained JSON line carrying:
//! - `step`: monotonically increasing sequence number within the run.
//! - `node_path`: deterministic structural RFS tree path (`"0"`, `"0.b1"`, `"0.b1.c0"`, ...)
//!   so single-threaded and multi-threaded traces align node-for-node.
//! - `formula_hash`: canonical SHA-256 prefix of the node's `Formula` state.
//! - `work` / `work_delta`: deterministic `Work` fuel counter (`fuel-v1`).
//!
//! Non-deterministic hardware/wall-clock metrics (`wall_ms`, `peak_live_bytes`,
//! `peak_os_threads`) are isolated inside `host_telemetry` on `run_footer` only.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::Mutex;

use crate::lit::{lit_from_dimacs, lit_to_dimacs, Formula, Lit};
use crate::work::{Work, ACCOUNTING_VERSION};

pub const SCHEMA_VERSION: &str = "obs-v1";
pub const SOLVER_VERSION: &str = "v43";

/// Granularity of JSONL observatory output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObsLevel {
    /// Emit `run_header`, `node_enter`, `factor_split`, `branch_split`, `leaf_solve`,
    /// `node_exit`, and `run_footer`.
    Nodes,
    /// Additionally emit every `pass_end` inside `reduce_with_config_scratch` with
    /// exclusive `work_delta` and before/after formula state snapshots.
    Passes,
}

impl ObsLevel {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "nodes" | "node" => Ok(Self::Nodes),
            "passes" | "pass" | "full" => Ok(Self::Passes),
            other => Err(format!(
                "Unknown --obs-level '{other}' (expected 'nodes' or 'passes')"
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Nodes => "nodes",
            Self::Passes => "passes",
        }
    }
}

/// Compact mathematical state snapshot of a `Formula` for the mathematical clock.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FormulaSnap {
    pub vars: usize,
    pub clauses: usize,
    pub lits: usize,
    pub bins: usize,
}

impl FormulaSnap {
    pub fn of(f: &Formula) -> Self {
        let mut bins = 0usize;
        for cid in 0..f.num_clauses() {
            if f.clause(cid).len() == 2 {
                bins += 1;
            }
        }
        Self {
            vars: f.active_vars(),
            clauses: f.num_clauses() + f.unit_lits.len(),
            lits: f.input_lits(),
            bins,
        }
    }

    pub fn to_json_object(&self) -> String {
        format!(
            "{{\"vars\":{},\"clauses\":{},\"lits\":{},\"bins\":{}}}",
            self.vars, self.clauses, self.lits, self.bins
        )
    }
}

/// Pure-Rust zero-dependency SHA-256 implementation (FIPS 180-4) for canonical formula fingerprints.
struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256 {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    fn new() -> Self {
        Self {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = self.h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(Self::K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        self.h[0] = self.h[0].wrapping_add(a);
        self.h[1] = self.h[1].wrapping_add(b);
        self.h[2] = self.h[2].wrapping_add(c);
        self.h[3] = self.h[3].wrapping_add(d);
        self.h[4] = self.h[4].wrapping_add(e);
        self.h[5] = self.h[5].wrapping_add(f);
        self.h[6] = self.h[6].wrapping_add(g);
        self.h[7] = self.h[7].wrapping_add(hh);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_bytes += data.len() as u64;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.update(&[0x80]);
        if self.buf_len > 56 {
            let pad = [0u8; 64];
            self.update(&pad[..64 - self.buf_len]);
        }
        let pad = [0u8; 64];
        self.update(&pad[..56 - self.buf_len]);
        self.update(&bit_len.to_be_bytes());
        let mut out = [0u8; 32];
        for (i, word) in self.h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

pub(crate) fn checkpoint_digest(data: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(data);
    hash.finalize()
}

/// Computes a deterministic 128-bit (32 hex char) SHA-256 fingerprint of a `Formula`.
pub fn formula_fingerprint(f: &Formula) -> String {
    let mut h = Sha256::new();
    h.update(&(f.num_vars as u64).to_le_bytes());
    h.update(&[u8::from(f.unsat_on_load)]);
    h.update(&(f.unit_lits.len() as u64).to_le_bytes());
    for &u in &f.unit_lits {
        h.update(&u.to_le_bytes());
    }
    h.update(&(f.num_clauses() as u64).to_le_bytes());
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        h.update(&(cl.len() as u32).to_le_bytes());
        for &l in cl {
            h.update(&l.to_le_bytes());
        }
    }
    let digest = h.finalize();
    let mut hex = String::with_capacity(32);
    for b in &digest[..16] {
        hex.push_str(&format!("{b:02x}"));
    }
    hex
}

pub(crate) fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

/// Thread-safe JSONL event journal emitter.
pub struct Observatory {
    level: ObsLevel,
    journal: Mutex<Journal>,
}

// The sequence number, run clock and append share a single linearization point.
struct Journal {
    step: u64,
    work: Work,
    writer: Box<dyn Write + Send>,
}

impl Journal {
    fn advance(&mut self, delta: Work) -> u64 {
        self.work += delta;
        let step = self.step;
        self.step += 1;
        step
    }

    fn write_line(&mut self, line: &str) {
        let _ = writeln!(self.writer, "{line}");
    }
}

impl Observatory {
    pub fn from_file(path: &str, level: ObsLevel) -> Result<Self, String> {
        let file = File::create(path)
            .map_err(|e| format!("Failed to create observatory file {path}: {e}"))?;
        Ok(Self::from_writer(Box::new(BufWriter::new(file)), level))
    }

    pub fn from_writer(writer: Box<dyn Write + Send>, level: ObsLevel) -> Self {
        Self {
            level,
            journal: Mutex::new(Journal {
                step: 0,
                work: Work::default(),
                writer,
            }),
        }
    }

    #[inline]
    pub fn level(&self) -> ObsLevel {
        self.level
    }

    pub fn flush(&self) {
        let _ = self.journal.lock().unwrap().writer.flush();
    }

    pub(crate) fn emit_work(&self, path: &str, op: &str, delta: &Work) {
        if delta.is_zero() {
            return;
        }
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(*delta);
        let line = format!(
            "{{\"type\":\"work\",\"step\":{step},\"node_path\":\"{}\",\"op\":\"{}\",\"work_delta\":{},\"cum_work\":{}}}",
            json_escape(path), json_escape(op), delta.to_json_object(), journal.work.to_json_object(),
        );
        journal.write_line(&line);
    }

    pub(crate) fn emit_rod(
        &self,
        mode: &str,
        parallel: bool,
        hit: bool,
        visits: usize,
        fl: usize,
        delta: Work,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(delta);
        let line = format!(
            "{{\"type\":\"sat_rod\",\"step\":{step},\"mode\":\"{}\",\"parallel\":{parallel},\"hit\":{hit},\"dfs_visits\":{visits},\"fl_attempts\":{fl},\"work_delta\":{},\"cum_work\":{}}}",
            json_escape(mode), delta.to_json_object(), journal.work.to_json_object(),
        );
        journal.write_line(&line);
    }

    #[allow(clippy::too_many_arguments)]
    #[allow(dead_code)] // Library compatibility for default root behavior.
    pub fn emit_run_header(
        &self,
        formula_hash: &str,
        snap: FormulaSnap,
        seed: Option<u64>,
        split_rule: &str,
        ladder_spec: Option<&str>,
        leaf_limit: usize,
        threads: usize,
        fl_reach: Option<f64>,
    ) {
        self.emit_run_header_with_root(
            formula_hash,
            snap,
            seed,
            split_rule,
            ladder_spec,
            leaf_limit,
            false,
            threads,
            fl_reach,
        );
    }

    pub fn emit_run_header_with_root(
        &self,
        formula_hash: &str,
        snap: FormulaSnap,
        seed: Option<u64>,
        split_rule: &str,
        ladder_spec: Option<&str>,
        leaf_limit: usize,
        root_leaf: bool,
        threads: usize,
        fl_reach: Option<f64>,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(Work::default());
        let seed_json = match seed {
            Some(s) => s.to_string(),
            None => "null".to_string(),
        };
        let ladder_json = match ladder_spec {
            Some(l) => format!("\"{}\"", json_escape(l)),
            None => "null".to_string(),
        };
        let fl_reach_json = match fl_reach {
            Some(r) => format!("{r}"),
            None => "null".to_string(),
        };
        let line = format!(
            "{{\"type\":\"run_header\",\"step\":{},\"schema_version\":\"{}\",\"accounting_version\":\"{}\",\"solver_version\":\"{}\",\"obs_level\":\"{}\",\"formula_hash\":\"{}\",\"seed\":{},\"init\":{},\"config\":{{\"split\":\"{}\",\"ladder\":{},\"leaf_limit\":{},\"root_leaf\":{root_leaf},\"threads\":{},\"fl_reach\":{}}}}}",
            step,
            SCHEMA_VERSION,
            ACCOUNTING_VERSION,
            SOLVER_VERSION,
            self.level.as_str(),
            formula_hash,
            seed_json,
            snap.to_json_object(),
            json_escape(split_rule),
            ladder_json,
            leaf_limit,
            threads,
            fl_reach_json,
        );
        journal.write_line(&line);
    }

    pub fn emit_node_enter(
        &self,
        node_path: &str,
        depth: usize,
        weight: f64,
        formula_hash: &str,
        snap: FormulaSnap,
        profile: &str,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(Work::default());
        let line = format!(
            "{{\"type\":\"node_enter\",\"step\":{},\"node_path\":\"{}\",\"depth\":{},\"weight\":{:.12},\"formula_hash\":\"{}\",\"profile\":\"{}\",\"state\":{}}}",
            step,
            json_escape(node_path),
            depth,
            weight,
            formula_hash,
            json_escape(profile),
            snap.to_json_object(),
        );
        journal.write_line(&line);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn emit_pass_end(
        &self,
        node_path: &str,
        depth: usize,
        profile: &str,
        round: usize,
        pass: &str,
        delta_mask: u8,
        outcome: &str,
        work_delta: &Work,
        _worker_work: &Work,
        before: FormulaSnap,
        after: FormulaSnap,
        perm_deductions: u64,
    ) {
        if self.level != ObsLevel::Passes {
            return;
        }
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(*work_delta);
        let line = format!(
            "{{\"type\":\"pass_end\",\"step\":{},\"node_path\":\"{}\",\"depth\":{},\"profile\":\"{}\",\"round\":{},\"pass\":\"{}\",\"delta_mask\":{},\"outcome\":\"{}\",\"perm_deductions\":{},\"work_delta\":{},\"cum_work\":{},\"before\":{},\"after\":{}}}",
            step,
            json_escape(node_path),
            depth,
            json_escape(profile),
            round,
            json_escape(pass),
            delta_mask,
            json_escape(outcome),
            perm_deductions,
            work_delta.to_json_object(),
            journal.work.to_json_object(),
            before.to_json_object(),
            after.to_json_object(),
        );
        journal.write_line(&line);
    }

    pub fn emit_factor_split(&self, node_path: &str, depth: usize, comp_sizes: &[(usize, usize)]) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(Work::default());
        let mut arr = String::from("[");
        for (i, &(v, c)) in comp_sizes.iter().enumerate() {
            if i > 0 {
                arr.push(',');
            }
            arr.push_str(&format!("{{\"vars\":{v},\"clauses\":{c}}}"));
        }
        arr.push(']');
        let line = format!(
            "{{\"type\":\"factor_split\",\"step\":{},\"node_path\":\"{}\",\"depth\":{},\"components\":{}}}",
            step,
            json_escape(node_path),
            depth,
            arr,
        );
        journal.write_line(&line);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn emit_branch_split(
        &self,
        node_path: &str,
        depth: usize,
        rule: &str,
        is_cut: bool,
        clause_len: usize,
        num_branches: usize,
        cubes_dimacs: &[Vec<i32>],
        pruned_mass: f64,
        split_work: &Work,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(*split_work);
        let mut cubes_json = String::from("[");
        for (i, cube) in cubes_dimacs.iter().enumerate() {
            if i > 0 {
                cubes_json.push(',');
            }
            cubes_json.push('[');
            for (j, &lit) in cube.iter().enumerate() {
                if j > 0 {
                    cubes_json.push(',');
                }
                cubes_json.push_str(&lit.to_string());
            }
            cubes_json.push(']');
        }
        cubes_json.push(']');
        let line = format!(
            "{{\"type\":\"branch_split\",\"step\":{},\"node_path\":\"{}\",\"depth\":{},\"rule\":\"{}\",\"is_cut\":{},\"clause_len\":{},\"num_branches\":{},\"pruned_mass\":{:.12},\"cubes\":{},\"split_work\":{},\"work_delta\":{},\"cum_work\":{}}}",
            step,
            json_escape(node_path),
            depth,
            json_escape(rule),
            is_cut,
            clause_len,
            num_branches,
            pruned_mass,
            cubes_json,
            split_work.to_json_object(),
            split_work.to_json_object(),
            journal.work.to_json_object(),
        );
        journal.write_line(&line);
    }

    pub fn emit_leaf_solve(
        &self,
        node_path: &str,
        depth: usize,
        vars: usize,
        outcome: &str,
        work_delta: &Work,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(*work_delta);
        let line = format!(
            "{{\"type\":\"leaf_solve\",\"step\":{},\"node_path\":\"{}\",\"depth\":{},\"vars\":{},\"outcome\":\"{}\",\"work_delta\":{},\"cum_work\":{}}}",
            step,
            json_escape(node_path),
            depth,
            vars,
            json_escape(outcome),
            work_delta.to_json_object(),
            journal.work.to_json_object(),
        );
        journal.write_line(&line);
    }

    pub fn emit_node_exit(
        &self,
        node_path: &str,
        depth: usize,
        outcome: &str,
        stop_reason: &str,
        _worker_work: &Work,
        final_snap: FormulaSnap,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(Work::default());
        let line = format!(
            "{{\"type\":\"node_exit\",\"step\":{},\"node_path\":\"{}\",\"depth\":{},\"outcome\":\"{}\",\"stop_reason\":\"{}\",\"cum_work\":{},\"state\":{}}}",
            step,
            json_escape(node_path),
            depth,
            json_escape(outcome),
            json_escape(stop_reason),
            journal.work.to_json_object(),
            final_snap.to_json_object(),
        );
        journal.write_line(&line);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn emit_run_footer(
        &self,
        verdict: &str,
        total_work: &Work,
        nodes: u64,
        splits: u64,
        space_closed: f64,
        wall_ms: f64,
        peak_live_bytes: usize,
        peak_os_threads: usize,
    ) {
        let mut journal = self.journal.lock().unwrap();
        let step = journal.advance(Work::default());
        let line = format!(
            "{{\"type\":\"run_footer\",\"step\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"space_closed\":{:.6},\"total_work\":{},\"host_telemetry\":{{\"wall_ms\":{:.3},\"peak_live_bytes\":{},\"peak_os_threads\":{}}}}}",
            step,
            json_escape(verdict),
            nodes,
            splits,
            space_closed,
            total_work.to_json_object(),
            wall_ms,
            peak_live_bytes,
            peak_os_threads.max(1),
        );
        journal.write_line(&line);
        drop(journal);
        self.flush();
    }
}

/// Converts a slice of internal `Lit`s to DIMACS signed integers for JSONL recording.
pub fn cube_to_dimacs(cube: &[Lit]) -> Vec<i32> {
    cube.iter().map(|&l| lit_to_dimacs(l)).collect()
}

/// A single deterministic hop along a structural `node_path` (`"0.b1.c0"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathHop {
    /// OR-branch index `i` from a `branch_split`.
    Branch(usize),
    /// AND-component index `i` from a `factor_split`.
    Comp(usize),
}

/// Parses a structural `node_path` string (e.g. `"0"`, `"0.b1"`, `"0.b0.c2.b1"`) into hops.
pub fn parse_node_path(path: &str) -> Result<Vec<PathHop>, String> {
    let trimmed = path.trim();
    if trimmed == "0" {
        return Ok(Vec::new());
    }
    let Some(rest) = trimmed.strip_prefix("0.") else {
        return Err(format!(
            "Invalid node_path '{path}': must be '0' or start with '0.'"
        ));
    };
    let mut hops = Vec::new();
    for seg in rest.split('.') {
        if let Some(num) = seg.strip_prefix('b') {
            let idx = num
                .parse::<usize>()
                .map_err(|_| format!("Invalid branch hop '{seg}' in node_path '{path}'"))?;
            hops.push(PathHop::Branch(idx));
        } else if let Some(num) = seg.strip_prefix('c') {
            let idx = num
                .parse::<usize>()
                .map_err(|_| format!("Invalid component hop '{seg}' in node_path '{path}'"))?;
            hops.push(PathHop::Comp(idx));
        } else {
            return Err(format!(
                "Invalid segment '{seg}' in node_path '{path}' (expected b<N> or c<N>)"
            ));
        }
    }
    Ok(hops)
}

/// Minimal parsed representation of an `obs-v1` JSONL trace for replay & counterfactuals.
#[derive(Clone, Debug, Default)]
pub struct ParsedTrace {
    pub formula_hash: String,
    pub split_rule: String,
    pub ladder_spec: Option<String>,
    pub leaf_limit: usize,
    pub fl_reach: Option<f64>,
    pub node_hashes: HashMap<String, String>,
    pub split_cubes: HashMap<String, Vec<Vec<Lit>>>,
    pub verdict: Option<String>,
}

fn extract_json_f64(line: &str, key: &str) -> Option<f64> {
    let needle = format!("\"{key}\":");
    let start = line.find(&needle)? + needle.len();
    let rest = line[start..].trim_start();
    if rest.starts_with("null") {
        return None;
    }
    let end = rest
        .find(|c: char| {
            !(c.is_ascii_digit() || c == '.' || c == '-' || c == '+' || c == 'e' || c == 'E')
        })
        .unwrap_or(rest.len());
    rest[..end].parse::<f64>().ok()
}

fn extract_json_string(line: &str, key: &str) -> Option<String> {
    let needle = format!("\"{key}\":\"");
    let start = line.find(&needle)? + needle.len();
    let rest = &line[start..];
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(esc) = chars.next() {
                out.push(esc);
            }
        } else if c == '"' {
            return Some(out);
        } else {
            out.push(c);
        }
    }
    None
}

fn extract_json_usize(line: &str, key: &str) -> Option<usize> {
    let needle = format!("\"{key}\":");
    let start = line.find(&needle)? + needle.len();
    let rest = line[start..].trim_start();
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..end].parse::<usize>().ok()
}

fn extract_json_cubes(line: &str) -> Option<Vec<Vec<Lit>>> {
    let needle = "\"cubes\":[";
    let start = line.find(needle)? + needle.len();
    let rest = &line[start..];
    // Find matching closing ']' for the outer array.
    let mut depth = 1usize;
    let mut end_idx = None;
    for (i, b) in rest.bytes().enumerate() {
        match b {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    end_idx = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let body = &rest[..end_idx?];
    let mut cubes = Vec::new();
    let mut i = 0usize;
    let bytes = body.as_bytes();
    while i < bytes.len() {
        if bytes[i] == b'[' {
            i += 1;
            let s = i;
            while i < bytes.len() && bytes[i] != b']' {
                i += 1;
            }
            let inner = &body[s..i];
            let mut cube = Vec::new();
            for tok in inner.split(',') {
                let t = tok.trim();
                if !t.is_empty() {
                    if let Ok(d) = t.parse::<i32>() {
                        if d != 0 {
                            cube.push(lit_from_dimacs(d));
                        }
                    }
                }
            }
            cubes.push(cube);
        }
        i += 1;
    }
    Some(cubes)
}

impl ParsedTrace {
    pub fn parse_jsonl(text: &str) -> Result<Self, String> {
        let mut trace = Self::default();
        let mut saw_header = false;
        for raw in text.lines() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let Some(ty) = extract_json_string(line, "type") else {
                continue;
            };
            match ty.as_str() {
                "run_header" => {
                    saw_header = true;
                    trace.formula_hash = extract_json_string(line, "formula_hash")
                        .ok_or_else(|| "run_header missing formula_hash".to_string())?;
                    trace.split_rule = extract_json_string(line, "split")
                        .unwrap_or_else(|| "sp-cube4".to_string());
                    trace.ladder_spec = extract_json_string(line, "ladder");
                    trace.leaf_limit = extract_json_usize(line, "leaf_limit").unwrap_or(12);
                    trace.fl_reach = extract_json_f64(line, "fl_reach");
                }
                "node_enter" => {
                    if let (Some(np), Some(fh)) = (
                        extract_json_string(line, "node_path"),
                        extract_json_string(line, "formula_hash"),
                    ) {
                        trace.node_hashes.insert(np, fh);
                    }
                }
                "branch_split" => {
                    if let (Some(np), Some(cubes)) = (
                        extract_json_string(line, "node_path"),
                        extract_json_cubes(line),
                    ) {
                        trace.split_cubes.insert(np, cubes);
                    }
                }
                "run_footer" => {
                    trace.verdict = extract_json_string(line, "verdict");
                }
                _ => {}
            }
        }
        if !saw_header {
            return Err("Observatory trace missing run_header record".to_string());
        }
        Ok(trace)
    }
}
