From Stdlib Require Import PeanoNat List Lia.

Generalizable Variables IPatternVariable.

Section pattern_variable_def.

  Class IPatternVariable PatternVariable : Type :=
    {
      eq_dec_pattern : forall m n, {@eq PatternVariable m n} + {~ @eq PatternVariable m n};
      fresh_var : list PatternVariable -> PatternVariable;
      fresh_not_in : forall l, ~ In (fresh_var l) l
    }.

End pattern_variable_def.

Section pattern_variable_nat.

  Definition fresh_nat (l : list nat) : nat := S (list_max l).

  Lemma In_le_list_max : forall (l : list nat) x, In x l -> x <= list_max l.
  Proof.
    intros *.
    induction l as [| y ys].
      - contradiction.
      - intro Hx.
        simpl.
        destruct Hx as [| Hin].
        + rewrite H.
          apply Nat.le_max_l.
        + specialize (IHys Hin).
          apply Nat.le_trans with (m := list_max ys).
          * exact IHys.
          * apply Nat.le_max_r.
  Qed.

  Lemma fresh_nat_not_in : forall l, ~ In (fresh_nat l) l.
  Proof.
    intros l Hin.
    pose proof (In_le_list_max l _ Hin) as H.
    unfold fresh_nat in H.
    lia.
  Qed.


  #[global] Instance IPatternVariable_nat : IPatternVariable nat :=
    {
      eq_dec_pattern := Nat.eq_dec;
      fresh_var := fresh_nat;
      fresh_not_in := fresh_nat_not_in
    }.

End pattern_variable_nat.