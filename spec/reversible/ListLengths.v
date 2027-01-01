(* Coq 8.20 renamed these list lemmas. Use stable local names across
   8.16 and 8.20 without disabling deprecation warnings. *)
Require Import Coq.Lists.List.

Lemma len_append {A} (xs ys : list A) :
  length (xs ++ ys) = length xs + length ys.
Proof. induction xs; simpl; auto. Qed.

Lemma len_map {A B} (f : A -> B) (xs : list A) :
  length (map f xs) = length xs.
Proof. induction xs; simpl; auto. Qed.

Lemma len_skip {A} (n : nat) (xs : list A) :
  length (skipn n xs) = length xs - n.
Proof.
  revert xs. induction n; intros [|x xs]; simpl; auto.
Qed.

Lemma len_seq (n start : nat) : length (seq start n) = n.
Proof. revert start. induction n; intro start; simpl; auto. Qed.
