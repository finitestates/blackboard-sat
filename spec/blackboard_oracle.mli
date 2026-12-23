
val xorb : bool -> bool -> bool

val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val app : 'a1 list -> 'a1 list -> 'a1 list

val eqb : bool -> bool -> bool

module Nat :
 sig
  val ltb : int -> int -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

type var = int

type lit = var * bool

val neg_lit : lit -> lit

val lit_eqb : lit -> lit -> bool

type bBState = { bb_unsat : bool; bb_units : lit list;
                 bb_equivs : (lit * lit) list; bb_bins : (lit * lit) list;
                 bb_xors : (lit list * bool) list }

val bb_empty : bBState

val bb_set_unsat : bBState -> bBState

val eval_units : lit list -> lit -> bool option

val equiv_step : (lit * lit) list -> lit -> lit

val canon_lit_fuel : int -> (lit * lit) list -> lit -> lit

val bb_canon_lit : bBState -> lit -> lit

val bin_eqb : (lit * lit) -> (lit * lit) -> bool

val contains_bin : (lit * lit) list -> lit -> lit -> bool

val bb_publish_unit : bBState -> lit -> bBState

val bb_publish_equiv : bBState -> lit -> lit -> bBState

val bb_publish_units : bBState -> lit list -> bBState

val triangle_hbr_scan :
  (lit * lit) list -> (lit * lit) list -> lit -> lit -> lit list

val triangle_hbr_units : (lit * lit) list -> lit -> lit -> lit list

val bb_publish_bin : bBState -> lit -> lit -> bBState

val bb_recanon_bins : bBState -> (lit * lit) list -> bBState

val bb_publish_equiv_full : bBState -> lit -> lit -> bBState

val xor_toggle_var : var -> var list -> var list

val var_lits : var list -> lit list

val reduce_xor_lits :
  bBState -> lit list -> var list -> bool -> var list * bool

val lit_list_eqb : lit list -> lit list -> bool

val lookup_xor : (lit list * bool) list -> lit list -> bool option

val bb_publish_xor : bBState -> lit list -> bool -> bBState

val xor3_bin_guard : lit -> bool -> lit

val match_xor3_bin :
  var -> var -> var -> bool -> lit -> lit -> ((lit * lit) * lit) option
