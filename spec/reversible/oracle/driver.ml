(* Line protocol used only by the Rust correspondence test. All transitions,
   solving, formula evaluation and lifting come from the extracted modules. *)
module S = ReversibleSearch
module E = ReversibleBVE
module P = ReversiblePilot
module U = UnifiedReversibleBoard
module L = Stdlib.List

let int = int_of_string
let lit i = (abs i - 1, i > 0)
let signed (v, pos) = if pos then v + 1 else -(v + 1)
let cnf words =
  let rec read acc clause = function
    | [] when clause = [] -> L.rev acc
    | "0" :: rest -> read (L.rev clause :: acc) [] rest
    | l :: rest -> read acc (lit (int l) :: clause) rest
    | [] -> failwith "unterminated clause"
  in read [] [] words

let mask n rho =
  let bits = ref 0 in
  for v = 0 to n - 1 do
    if rho v then bits := !bits lor (1 lsl v)
  done;
  !bits

let solve n f =
  let verdict, restored = S.dfs_solve f n in
  if restored <> S.init_search f n then failwith "Coq DFS did not unwind";
  match verdict with
  | S.ResSat rho when S.eval_cnf_bool rho f -> string_of_int (mask n rho)
  | S.ResUnsat -> "UNSAT"
  | _ -> failwith "Coq DFS aborted or returned an invalid model"

let show_search (d : P.coq_DerArena) hidden (b : U.coq_UBoard) =
  let open U in
  let print = Printf.printf in
  let clause (c : U.B.coq_ClauseSlice) =
    print "/%d" c.cs_active;
    L.iter (fun l -> print ",%d" (signed l)) c.cs_lits in
  let ids xs = print_char '|'; L.iter (print ",%d") xs in
  print "%d %d %d %d " b.ub_sparse.sp_active b.ub_free_marks b.ub_free_cl b.ub_free_lits;
  L.iter (function None -> print_char '-' | Some true -> print_char '1'
                  | Some false -> print_char '0') b.ub_assign;
  ids b.ub_sparse.sp_id_of_pos;
  ids b.ub_sparse.sp_pos_of_id;
  L.iter clause b.ub_orig;
  if P.da_clause_mass d <> 2 || P.da_active_lit_mass d <> 4 || P.da_occ_mass d <> 4
     || d.da_free_cl <> b.ub_free_cl || d.da_free_lits <> b.ub_free_lits
  then failwith "derived mass";
  ids d.da_sparse.sp_id_of_pos; ids d.da_sparse.sp_pos_of_id;
  print "|%d" d.da_sparse.sp_active;
  L.iter clause d.da_clauses;
  print_char '|';
  L.iter (fun (l,id) -> print "%d:%d," l id)
    (L.sort compare (L.map (fun (l,id) -> signed l,id) d.da_occ));
  let hidden = ref hidden in
  print_char '|';
  L.iter (function
    | UU_OrigShorten (i,j) -> print "s%d,%d" i j
    | UU_OrigHide (i,j) -> print "h%d,%d" i j
    | UU_DerShorten (_,j) -> let (i,_) = L.hd !hidden in hidden := L.tl !hidden; print "d%d,%d" i j
    | UU_DerHide -> let (i,p) = L.hd !hidden in hidden := L.tl !hidden; print "H%d,%d" i p
    | UU_DerAdd -> print_char '+'
    | UU_Assign v -> print "a%d" v
    | UU_Mark -> print_char 'm') b.ub_utrail;
  print_newline ()

let show_bve n state lifts =
  let f = E.bve_active_cnf state in
  Printf.printf "%d %d %d" state.bb_free_cl state.bb_free_lits state.bb_free_frames;
  (* BVE uses a different physical clause order in Rust. Keep duplicates. *)
  let sorted = L.map (fun c -> L.sort compare (L.map signed c)) f in
  L.iter (fun c ->
    print_char '/'; L.iter (Printf.printf ",%d") c) (L.sort compare sorted);
  print_char '|';
  for bits = 0 to (1 lsl n) - 1 do
    let rho v = bits land (1 lsl v) <> 0 in
    if S.eval_cnf_bool rho f then
      Printf.printf "%d:%d," bits (mask n (L.fold_left (fun r lift -> lift r) rho lifts))
  done;
  print_newline ()

let run n c l k f =
  let search = ref (U.init_uboard f n (n+1) 2 4) in
  let arena = ref (P.init_der_arena 2 4) in
  let positions = ref [] in
  (* The old logical list is newest-first. The arena has permanent IDs. *)
  let index i =
    let d = !arena in
    let ids = L.init (P.da_used d) Fun.id |> L.rev
      |> L.filter (fun id -> L.nth d.da_sparse.sp_pos_of_id id < d.da_sparse.sp_active) in
    if L.map (L.nth d.da_clauses) ids <> !search.ub_der then failwith "active projection";
    L.length (L.filter (fun id -> id > i) ids) in
  let undo_arena = function
    | U.UU_DerAdd -> arena := Option.get (P.da_undo_add !arena)
    | U.UU_DerHide ->
        let (_,p) = L.hd !positions in positions := L.tl !positions;
        arena := Option.get (P.da_undo_hide !arena p)
    | U.UU_DerShorten (_,j) ->
        let (i,_) = L.hd !positions in positions := L.tl !positions;
        arena := Option.get (P.da_undo_shorten !arena i j)
    | _ -> () in
  let world = ref {P.rp_mode=P.RPNode; rp_board= !search; rp_mem=ReversibleMemory.init_mem [0] 8} in
  let update fn = world := Option.get (fn !world) in
  let bve = ref (E.init_bve f (n+1) c l k) in
  let lifts = ref [] in
  let step op = search := Option.get (U.ustep_fwd !search op) in
  print_endline (solve n f);
  let rec loop () =
    match String.split_on_char ' ' (read_line ()) with
    | ["end"] ->
        if !arena <> P.init_der_arena 2 4 || !positions <> [] || !search <> U.init_uboard f n (n+1) 2 4 || !bve <> E.init_bve f (n+1) c l k
        then failwith "incomplete rollback";
        print_endline "restored"
    | cmd ->
        (match cmd with
        | ["mark"] -> step U.UO_Mark
        | ["assign"; v] -> let x, b = lit (int v) in step (U.UO_Assign (x,b))
        | ["hide"; i] -> step (U.UO_OrigHide (int i))
        | ["shorten"; i; j] -> step (U.UO_OrigShorten (int i,int j))
        | "add" :: xs ->
            let cl = L.map (fun x -> lit (int x)) xs in
            arena := Option.get (P.da_add !arena cl); step (U.UO_DerAdd cl)
        | ["dh"; i] ->
            let id = int i in step (U.UO_DerHide (index id));
            let p,d = Option.get (P.da_hide !arena id) in
            positions := (id,p) :: !positions; arena := d
        | ["ds"; i; j] ->
            let id = int i in step (U.UO_DerShorten (index id,int j));
            positions := (id,0) :: !positions;
            arena := Option.get (P.da_shorten !arena id (int j))
        | ["unwind"] ->
            let rec pop = function
              | U.UU_Mark :: _ -> ()
              | op :: xs -> undo_arena op; pop xs
              | [] -> failwith "missing mark" in
            pop !search.ub_utrail;
            search := Option.get (U.unwind_uboard_to_mark !search)
        | ["back"] ->
            undo_arena (L.hd !search.ub_utrail);
            search := Option.get (U.ustep_bwd !search)
        | ["show"] -> ignore (index 0); show_search !arena !positions !search
        | ["failed"; v] -> print_endline (solve n ([lit (int v)] :: f))
        | ["probe"] -> update P.rp_enter_probe
        | ["hook"] -> update P.rp_enter_hook
        | ["abort"] -> update P.rp_abort_hook
        | ["commit"] -> update P.rp_commit_hook
        | ["write"; v] -> update (fun w -> P.rp_step w (P.RPA_Write (0,int v)))
        | ["trial"; v] ->
            let x,b = lit (int v) in
            update (fun w -> P.rp_step w (P.RPA_Board (U.UO_Assign (x,b))))
        | ["exit"] -> update P.rp_exit_probe
        | ["world"] ->
            Printf.printf "%d %b %b\n" (L.hd !world.rp_mem.ms_slots).sl_val
              (!world.rp_board = !search)
              (P.rp_step !world (P.RPA_Board U.UO_Mark) = None)
        | ["rewrite"; op; a; b] ->
            let module X = ReversibleSubstExt in
            let x,y = lit (int a),lit (int b) in
            let width,rows,lift = match op with
              | "subst" -> n,X.subst_formula (fst x) y f,X.lift_subst (fst x) y
              | "and" -> n+1,X.and_def_clauses n x y @ f,Fun.id
              | "xor" -> n+1,X.xor_def_clauses n x y @ f,Fun.id
              | _ -> failwith "unknown rewrite" in
            for bits = 0 to (1 lsl width) - 1 do
              let rho v = bits land (1 lsl v) <> 0 in
              if X.eval_formula rho rows then
                Printf.printf "%d:%d," bits (mask width (lift rho))
            done;
            print_newline ()
        | ["elim"; v] ->
            let x = int v - 1 in
            (match E.bve_step_fwd !bve x with
             | None -> print_endline "rejected"
             | Some next ->
                 let pos = L.filter (L.mem (x,true)) (E.bve_active_cnf !bve) in
                 lifts := E.lift_bve x pos :: !lifts;
                 bve := next;
                 show_bve n next !lifts)
        | ["undo"] ->
            bve := Option.get (E.bve_step_bwd !bve);
            lifts := L.tl !lifts;
            show_bve n !bve !lifts
        | _ -> failwith "bad oracle command");
        loop ()
  in loop ()

let rec main () =
  match read_line () with
  | exception End_of_file -> ()
  | line ->
      match String.split_on_char ' ' line with
      | n :: c :: l :: k :: clauses ->
          run (int n) (int c) (int l) (int k) (cnf clauses);
          main ()
      | _ -> failwith "bad oracle header"
let () = main ()
