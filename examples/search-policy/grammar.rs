//! A bounded, typed subset of reversible Pilot. Only the renderer emits
//! source, so a mutation cannot put a split inside a probe or omit a leaf.
#[derive(Clone)]
pub struct Rng(u64);
impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }
    pub fn index(&mut self, n: usize) -> usize {
        // SplitMix64, including a usable seed of zero.
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
    fn pick<T: Copy>(&mut self, list: &[T]) -> T {
        list[self.index(list.len())]
    }
}

const METRICS: &[&str] = &[
    "probe.outcome",
    "probe.dvars",
    "probe.dlits",
    "probe.dclauses",
    "m",
    "n",
    "depth",
    "3",
    "11",
    "29",
];
const PROBES: &[&str] = &[
    "assume @top-jw",
    "assume -@top-jw",
    "assume @top-var",
    "resolve @top-var",
    "ext-def @top-pair",
    "ext-xor @top-pair",
    "subst @top-pair",
    "fl-local cands hops=1 limit=3 @top-var",
    "compact",
];
const FOLLOW: &[&str] = &[
    "compact",
    "pass t0",
    "scc",
    "ext-def @top-pair",
    "fl-local cands hops=0 @top-jw",
];
const PREP: &[&str] = &[
    "",
    "compact",
    "pass t0",
    "scc solve",
    "resolve @top-var",
    "ext-def @top-pair",
    "ext-xor @top-pair",
    "fl-local cands hops=1 limit=4 @top-var",
    "sym-break mode=compact auto",
];
const BRANCH: &[&str] = &[
    "solve-leaf",
    "split @top-jw",
    "split -@top-jw",
    "split @top-var",
    "split @top-bal-var",
    "split @top-big-var",
    "choicesplit @tightest-eo",
    "eqsplit @top-pair",
];

#[derive(Clone)]
enum Expr {
    Atom(&'static str),
    Hash(Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
}
impl Expr {
    fn grow(r: &mut Rng, depth: usize) -> Self {
        if depth == 0 || r.index(5) == 0 {
            return Self::Atom(r.pick(METRICS));
        }
        let left = Box::new(Self::grow(r, depth - 1));
        if r.index(4) == 0 {
            return Self::Hash(left);
        }
        Self::Binary(
            r.pick(&["^", "&", "+", "-"]),
            left,
            Box::new(Self::grow(r, depth - 1)),
        )
    }

    fn mutate(&mut self, r: &mut Rng, depth: usize) {
        if depth == 0 || r.index(3) == 0 {
            *self = Self::grow(r, depth);
            return;
        }
        match self {
            Self::Atom(_) => *self = Self::grow(r, depth),
            Self::Hash(a) => a.mutate(r, depth - 1),
            Self::Binary(_, a, b) => if r.index(2) == 0 { a } else { b }.mutate(r, depth - 1),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Atom(s) => s.to_string(),
            // Mask hash outputs before arithmetic to bound intermediates.
            Self::Hash(a) => format!("(hash({}) & 65535)", a.render()),
            Self::Binary(op, a, b) => format!("({} {op} {})", a.render(), b.render()),
        }
    }
    fn nodes(&self) -> usize {
        match self {
            Self::Atom(_) => 1,
            Self::Hash(x) => 1 + x.nodes(),
            Self::Binary(_, a, b) => 1 + a.nodes() + b.nodes(),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
struct Arm {
    prep: &'static str,
    branch: &'static str,
}
impl Arm {
    fn new(r: &mut Rng) -> Self {
        Self {
            prep: r.pick(PREP),
            branch: r.pick(BRANCH),
        }
    }
    fn render(self) -> String {
        let mut s = String::new();
        if !self.prep.is_empty() {
            s.push_str(&format!("try {} else noop ; ", self.prep));
        }
        if self.branch == "solve-leaf" {
            s.push_str(self.branch)
        } else {
            s.push_str(&format!("try {} else solve-leaf", self.branch));
        }
        s
    }
}

#[derive(Clone)]
pub struct Policy {
    depth: usize,
    budget: usize,
    probe: Vec<&'static str>,
    mix: Expr,
    hashed: bool,
    cut: usize,
    arms: [Arm; 2],
}
#[derive(Clone, Copy)]
pub enum Mode {
    Live,
    Zero,
    Full,
    Flat,
    Left,
    Right,
    BareLeft,
    BareRight,
}
impl Policy {
    pub fn random(r: &mut Rng) -> Self {
        let mut probe = vec![r.pick(PROBES)];
        for _ in 0..r.index(3) {
            probe.push(r.pick(FOLLOW));
        }
        let mut arms = [Arm::new(r), Arm::new(r)];
        while arms[0] == arms[1] {
            arms[1] = Arm::new(r);
        }
        let height = r.index(4) + 1;
        Self {
            depth: 1 + r.index(3),
            budget: r.pick(&[8, 32, 128, 256, 512, 2048]),
            probe,
            mix: Expr::grow(r, height),
            hashed: r.index(2) == 0,
            cut: 1 + r.index(15),
            arms,
        }
    }
    pub fn child(&self, r: &mut Rng, donor: &Self) -> Self {
        let mut p = self.clone();
        match r.index(10) {
            0 => p.depth = 1 + r.index(3),
            1 => p.budget = r.pick(&[4, 16, 64, 128, 256, 512, 1024, 4096]),
            2 => p.probe = donor.probe.clone(),
            3 => p.arms[r.index(2)] = donor.arms[r.index(2)],
            4 => p.arms[r.index(2)] = Arm::new(r),
            5 => p.cut = 1 + r.index(15),
            6 => p.hashed = !p.hashed,
            7 => p.probe[0] = r.pick(PROBES),
            _ => p.mix.mutate(r, 4),
        }
        if p.arms[0] == p.arms[1] {
            return Self::random(r);
        }
        p
    }
    pub fn complexity(&self) -> usize {
        self.mix.nodes() + usize::from(self.hashed)
    }
    pub fn source(&self, mode: Mode) -> String {
        // Compare against the tactic alone, without paying to probe.
        if matches!(mode, Mode::BareLeft | Mode::BareRight) {
            let arm = self.arms[usize::from(matches!(mode, Mode::BareRight))];
            return format!(
                "if depth >= {} then solve-leaf ;\n{}\n",
                self.depth,
                arm.render()
            );
        }
        let fuel = match mode {
            Mode::Zero => "0".into(),
            Mode::Full => self.budget.to_string(),
            Mode::Flat => self.probe.len().to_string(),
            _ => "probe.fuel".into(),
        };
        let raw = format!("({fuel} ^ {})", self.mix.render());
        let signal = if self.hashed {
            format!("hash({raw})")
        } else {
            raw
        };
        let cut = match mode {
            Mode::Left => 16,
            Mode::Right => 0,
            _ => self.cut,
        };
        let (depth, budget) = (self.depth, self.budget);
        let probe = self.probe.join(" ; ");
        let [left, right] = self.arms.map(Arm::render);
        format!(
            "if depth >= {depth} then solve-leaf ;\n\
                 probe budget={budget} {{ {probe} }} ;\n\
                 int signal = {signal} & 15 ;\n\
                 if signal < {cut} then {{ {left} }} else {{ {right} }}\n"
        )
    }
}
