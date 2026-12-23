(* Native OCaml driver wrapping the Rocq-extracted Blackboard_oracle *)
open Blackboard_oracle

let eval_lit (mask : int) ((v, s) : int * bool) : bool =
  let b = ((mask lsr v) land 1) = 1 in
  if s then b else not b

let rec eval_xor (mask : int) (ls : (int * bool) list) : bool =
  match ls with
  | [] -> false
  | l :: rest -> eval_lit mask l <> eval_xor mask rest

let satisfies_bb (mask : int) (st : bBState) : bool =
  if st.bb_unsat then false
  else
    List.for_all (fun u -> eval_lit mask u) st.bb_units
    && List.for_all (fun (a, b) -> eval_lit mask a = eval_lit mask b) st.bb_equivs
    && List.for_all (fun (a, b) -> eval_lit mask a || eval_lit mask b) st.bb_bins
    && List.for_all (fun (ls, r) -> eval_xor mask ls = r) st.bb_xors

let parse_lit (s : string) : int * bool =
  let n = int_of_string s in
  if n > 0 then (n - 1, true) else ((-n) - 1, false)

let () =
  let st = ref bb_empty in
  let nvars = ref 6 in
  try
    while true do
      let line = String.trim (input_line stdin) in
      if line <> "" then begin
        let toks = String.split_on_char ' ' line |> List.filter (fun s -> s <> "") in
        match toks with
        | ["RESET"; nv] ->
            nvars := int_of_string nv;
            st := bb_empty
        | ["UNIT"; a] ->
            st := bb_publish_unit !st (parse_lit a)
        | ["EQUIV"; a; b] ->
            st := bb_publish_equiv_full !st (parse_lit a) (parse_lit b)
        | ["BIN"; a; b] ->
            st := bb_publish_bin !st (parse_lit a) (parse_lit b)
        | "XOR" :: rhs :: lits ->
            let r = int_of_string rhs <> 0 in
            st := bb_publish_xor !st (List.map parse_lit lits) r
        | ["DUMP"] ->
            let total = 1 lsl !nvars in
            let mask_out = ref 0L in
            for m = 0 to total - 1 do
              if satisfies_bb m !st then
                mask_out := Int64.logor !mask_out (Int64.shift_left 1L m)
            done;
            Printf.printf "%d %Lx %d %d %d %d\n%!"
              (if !st.bb_unsat then 1 else 0)
              !mask_out
              (List.length !st.bb_units)
              (List.length !st.bb_equivs)
              (List.length !st.bb_bins)
              (List.length !st.bb_xors)
        | _ -> ()
      end
    done
  with End_of_file -> ()
