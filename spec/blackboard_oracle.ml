
(** val xorb : bool -> bool -> bool **)

let xorb b1 b2 =
  if b1 then if b2 then false else true else b2

(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module Nat =
 struct
  (** val ltb : int -> int -> bool **)

  let ltb n m =
    (<=) (Stdlib.Int.succ n) m
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: t -> (f a) :: (map f t)

type var = int

type lit = var * bool

(** val neg_lit : lit -> lit **)

let neg_lit l =
  ((fst l), (negb (snd l)))

(** val lit_eqb : lit -> lit -> bool **)

let lit_eqb a b =
  (&&) ((=) (fst a) (fst b)) (eqb (snd a) (snd b))

type bBState = { bb_unsat : bool; bb_units : lit list;
                 bb_equivs : (lit * lit) list; bb_bins : (lit * lit) list;
                 bb_xors : (lit list * bool) list }

(** val bb_empty : bBState **)

let bb_empty =
  { bb_unsat = false; bb_units = []; bb_equivs = []; bb_bins = []; bb_xors =
    [] }

(** val bb_set_unsat : bBState -> bBState **)

let bb_set_unsat st =
  { bb_unsat = true; bb_units = st.bb_units; bb_equivs = st.bb_equivs;
    bb_bins = st.bb_bins; bb_xors = st.bb_xors }

(** val eval_units : lit list -> lit -> bool option **)

let rec eval_units units l =
  match units with
  | [] -> None
  | u :: rest ->
    if lit_eqb u l
    then Some true
    else if lit_eqb u (neg_lit l) then Some false else eval_units rest l

(** val equiv_step : (lit * lit) list -> lit -> lit **)

let rec equiv_step equivs l =
  match equivs with
  | [] -> l
  | p :: rest ->
    let (a, b) = p in
    if lit_eqb a l
    then b
    else if lit_eqb a (neg_lit l) then neg_lit b else equiv_step rest l

(** val canon_lit_fuel : int -> (lit * lit) list -> lit -> lit **)

let rec canon_lit_fuel fuel equivs l =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> l)
    (fun k -> canon_lit_fuel k equivs (equiv_step equivs l))
    fuel

(** val bb_canon_lit : bBState -> lit -> lit **)

let bb_canon_lit st l =
  canon_lit_fuel (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0)))) st.bb_equivs l

(** val bin_eqb : (lit * lit) -> (lit * lit) -> bool **)

let bin_eqb p q =
  (||) ((&&) (lit_eqb (fst p) (fst q)) (lit_eqb (snd p) (snd q)))
    ((&&) (lit_eqb (fst p) (snd q)) (lit_eqb (snd p) (fst q)))

(** val contains_bin : (lit * lit) list -> lit -> lit -> bool **)

let rec contains_bin bins a b =
  match bins with
  | [] -> false
  | p :: rest -> if bin_eqb p (a, b) then true else contains_bin rest a b

(** val bb_publish_unit : bBState -> lit -> bBState **)

let bb_publish_unit st l =
  if st.bb_unsat
  then st
  else (match eval_units st.bb_units l with
        | Some b -> if b then st else bb_set_unsat st
        | None ->
          { bb_unsat = false; bb_units = (l :: st.bb_units); bb_equivs =
            st.bb_equivs; bb_bins = st.bb_bins; bb_xors = st.bb_xors })

(** val bb_publish_equiv : bBState -> lit -> lit -> bBState **)

let bb_publish_equiv st a0 b0 =
  if st.bb_unsat
  then st
  else let a = bb_canon_lit st a0 in
       let b = bb_canon_lit st b0 in
       if lit_eqb a b
       then st
       else if lit_eqb a (neg_lit b)
            then bb_set_unsat st
            else (match eval_units st.bb_units a with
                  | Some va ->
                    if va
                    then (match eval_units st.bb_units b with
                          | Some vb ->
                            if eqb va vb then st else bb_set_unsat st
                          | None -> bb_publish_unit st b)
                    else (match eval_units st.bb_units b with
                          | Some vb ->
                            if eqb va vb then st else bb_set_unsat st
                          | None -> bb_publish_unit st (neg_lit b))
                  | None ->
                    (match eval_units st.bb_units b with
                     | Some b1 ->
                       if b1
                       then bb_publish_unit st a
                       else bb_publish_unit st (neg_lit a)
                     | None ->
                       if Nat.ltb (fst b) (fst a)
                       then if snd a
                            then { bb_unsat = false; bb_units = st.bb_units;
                                   bb_equivs = ((a, b) :: st.bb_equivs);
                                   bb_bins = st.bb_bins; bb_xors =
                                   st.bb_xors }
                            else let hi' = neg_lit a in
                                 let lo' = neg_lit b in
                                 { bb_unsat = false; bb_units = st.bb_units;
                                 bb_equivs = ((hi', lo') :: st.bb_equivs);
                                 bb_bins = st.bb_bins; bb_xors = st.bb_xors }
                       else if snd b
                            then { bb_unsat = false; bb_units = st.bb_units;
                                   bb_equivs = ((b, a) :: st.bb_equivs);
                                   bb_bins = st.bb_bins; bb_xors =
                                   st.bb_xors }
                            else let hi' = neg_lit b in
                                 let lo' = neg_lit a in
                                 { bb_unsat = false; bb_units = st.bb_units;
                                 bb_equivs = ((hi', lo') :: st.bb_equivs);
                                 bb_bins = st.bb_bins; bb_xors = st.bb_xors }))

(** val bb_publish_units : bBState -> lit list -> bBState **)

let rec bb_publish_units st = function
| [] -> st
| u :: rest -> bb_publish_units (bb_publish_unit st u) rest

(** val triangle_hbr_scan :
    (lit * lit) list -> (lit * lit) list -> lit -> lit -> lit list **)

let rec triangle_hbr_scan all_bins cur x y =
  match cur with
  | [] -> []
  | p :: rest ->
    let (u, v) = p in
    let r1 =
      if lit_eqb u x
      then if contains_bin all_bins (neg_lit y) (neg_lit v)
           then x :: []
           else []
      else if lit_eqb v x
           then if contains_bin all_bins (neg_lit y) (neg_lit u)
                then x :: []
                else []
           else []
    in
    let r2 =
      if lit_eqb u y
      then if contains_bin all_bins (neg_lit x) (neg_lit v)
           then y :: []
           else []
      else if lit_eqb v y
           then if contains_bin all_bins (neg_lit x) (neg_lit u)
                then y :: []
                else []
           else []
    in
    let r3 =
      if lit_eqb u (neg_lit x)
      then if contains_bin all_bins v (neg_lit y) then v :: [] else []
      else if lit_eqb v (neg_lit x)
           then if contains_bin all_bins u (neg_lit y) then u :: [] else []
           else []
    in
    app r1 (app r2 (app r3 (triangle_hbr_scan all_bins rest x y)))

(** val triangle_hbr_units : (lit * lit) list -> lit -> lit -> lit list **)

let triangle_hbr_units bins x y =
  triangle_hbr_scan bins bins x y

(** val bb_publish_bin : bBState -> lit -> lit -> bBState **)

let bb_publish_bin st a0 b0 =
  if st.bb_unsat
  then st
  else let a = bb_canon_lit st a0 in
       let b = bb_canon_lit st b0 in
       if lit_eqb a b
       then bb_publish_unit st a
       else if lit_eqb a (neg_lit b)
            then st
            else (match eval_units st.bb_units a with
                  | Some b1 ->
                    if b1
                    then st
                    else (match eval_units st.bb_units b with
                          | Some b2 -> if b2 then st else bb_set_unsat st
                          | None -> bb_publish_unit st b)
                  | None ->
                    (match eval_units st.bb_units b with
                     | Some b1 -> if b1 then st else bb_publish_unit st a
                     | None ->
                       if contains_bin st.bb_bins a (neg_lit b)
                       then bb_publish_unit st a
                       else if contains_bin st.bb_bins (neg_lit a) b
                            then bb_publish_unit st b
                            else if contains_bin st.bb_bins (neg_lit a)
                                      (neg_lit b)
                                 then bb_publish_equiv st a (neg_lit b)
                                 else if contains_bin st.bb_bins a b
                                      then st
                                      else let st1 = { bb_unsat = false;
                                             bb_units = st.bb_units;
                                             bb_equivs = st.bb_equivs;
                                             bb_bins = ((a,
                                             b) :: st.bb_bins); bb_xors =
                                             st.bb_xors }
                                           in
                                           bb_publish_units st1
                                             (triangle_hbr_units st.bb_bins a
                                               b)))

(** val bb_recanon_bins : bBState -> (lit * lit) list -> bBState **)

let rec bb_recanon_bins st = function
| [] -> st
| p :: rest -> let (a, b) = p in bb_recanon_bins (bb_publish_bin st a b) rest

(** val bb_publish_equiv_full : bBState -> lit -> lit -> bBState **)

let bb_publish_equiv_full st a b =
  let st1 = bb_publish_equiv st a b in bb_recanon_bins st1 st1.bb_bins

(** val xor_toggle_var : var -> var list -> var list **)

let rec xor_toggle_var v = function
| [] -> v :: []
| w :: rest ->
  if (=) v w
  then rest
  else if Nat.ltb v w then v :: (w :: rest) else w :: (xor_toggle_var v rest)

(** val var_lits : var list -> lit list **)

let var_lits vs =
  map (fun v -> (v, true)) vs

(** val reduce_xor_lits :
    bBState -> lit list -> var list -> bool -> var list * bool **)

let rec reduce_xor_lits st ls acc rhs =
  match ls with
  | [] -> (acc, rhs)
  | l0 :: rest ->
    let rep = bb_canon_lit st l0 in
    let rhs1 = if snd rep then rhs else negb rhs in
    let pos = ((fst rep), true) in
    (match eval_units st.bb_units pos with
     | Some b ->
       if b
       then reduce_xor_lits st rest acc (negb rhs1)
       else reduce_xor_lits st rest acc rhs1
     | None -> reduce_xor_lits st rest (xor_toggle_var (fst rep) acc) rhs1)

(** val lit_list_eqb : lit list -> lit list -> bool **)

let rec lit_list_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | x :: xs ->
    (match b with
     | [] -> false
     | y :: ys -> (&&) (lit_eqb x y) (lit_list_eqb xs ys))

(** val lookup_xor : (lit list * bool) list -> lit list -> bool option **)

let rec lookup_xor xors ls =
  match xors with
  | [] -> None
  | p :: rest ->
    let (xs, r) = p in
    if lit_list_eqb xs ls then Some r else lookup_xor rest ls

(** val bb_publish_xor : bBState -> lit list -> bool -> bBState **)

let bb_publish_xor st ls rhs =
  if st.bb_unsat
  then st
  else let (vs, r) = reduce_xor_lits st ls [] rhs in
       (match vs with
        | [] -> if r then bb_set_unsat st else st
        | v1 :: l ->
          (match l with
           | [] -> bb_publish_unit st (v1, r)
           | v2 :: l0 ->
             (match l0 with
              | [] -> bb_publish_equiv st (v1, true) (v2, (negb r))
              | _ :: _ ->
                let pls = var_lits vs in
                (match lookup_xor st.bb_xors pls with
                 | Some r0 -> if eqb r0 r then st else bb_set_unsat st
                 | None ->
                   { bb_unsat = false; bb_units = st.bb_units; bb_equivs =
                     st.bb_equivs; bb_bins = st.bb_bins; bb_xors = ((pls,
                     r) :: st.bb_xors) }))))

(** val xor3_bin_guard : lit -> bool -> lit **)

let xor3_bin_guard c = function
| true -> neg_lit c
| false -> c

(** val match_xor3_bin :
    var -> var -> var -> bool -> lit -> lit -> ((lit * lit) * lit) option **)

let match_xor3_bin v1 v2 v3 r la lb =
  let va = fst la in
  let vb = fst lb in
  if (=) va vb
  then None
  else let r' = xorb r (xorb (negb (snd la)) (negb (snd lb))) in
       if (||) ((&&) ((=) va v1) ((=) vb v2)) ((&&) ((=) va v2) ((=) vb v1))
       then Some (((xor3_bin_guard (v3, true) r'), la), lb)
       else if (||) ((&&) ((=) va v1) ((=) vb v3))
                 ((&&) ((=) va v3) ((=) vb v1))
            then Some (((xor3_bin_guard (v2, true) r'), la), lb)
            else if (||) ((&&) ((=) va v2) ((=) vb v3))
                      ((&&) ((=) va v3) ((=) vb v2))
                 then Some (((xor3_bin_guard (v1, true) r'), la), lb)
                 else None
