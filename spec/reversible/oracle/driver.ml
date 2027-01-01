(* Line protocol used only by the Rust correspondence test. All transitions,
   solving, formula evaluation and lifting come from the extracted modules. *)
module S = ReversibleSearch
module E = ReversibleBVE
module B = TwoSidedBlackboard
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

let show_search (s : S.coq_SearchState) =
  let b = s.ss_board in
  Printf.printf "%d %d %d " b.b_active b.b_free (L.length s.ss_utrail);
  L.iter (function None -> print_char '-' | Some true -> print_char '1'
                  | Some false -> print_char '0') s.ss_assign;
  L.iter (fun (c : B.coq_ClauseSlice) ->
    Printf.printf "/%d" c.cs_active;
    L.iter (fun l -> Printf.printf ",%d" (signed l)) c.cs_lits) b.b_clauses;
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
  let search = ref (S.init_search f n) in
  let bve = ref (E.init_bve f (n+1) c l k) in
  let lifts = ref [] in
  let step op = search := Option.get (S.search_step_fwd !search op) in
  print_endline (solve n f);
  let rec loop () =
    match String.split_on_char ' ' (read_line ()) with
    | ["end"] ->
        if !search <> S.init_search f n || !bve <> E.init_bve f (n+1) c l k
        then failwith "incomplete rollback";
        print_endline "restored"
    | cmd ->
        (match cmd with
        | ["mark"] -> step S.SO_Mark
        | ["assign"; v] -> let x, b = lit (int v) in step (S.SO_Assign (x,b))
        | ["hide"; i] -> step (S.SO_Hide (int i))
        | ["shorten"; i; j] -> step (S.SO_Shorten (int i,int j))
        | ["back"] -> search := Option.get (S.search_step_bwd !search)
        | ["show"] -> show_search !search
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
