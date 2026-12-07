From Stdlib Require Import List.

From PatTypechecker.Core Require Import Message.
From PatTypechecker.Core Require Import ClosedMailboxPatterns.
From PatTypechecker.Algorithmic Require Import Pattern.

Import ListNotations.

Generalizable All Variables.

Section OpenMPattern_defs.

  Context `{MessageInterface : IMessage Message}.
  Context {PatternVariable : Type} `{PatternVariableInterface : IPatternVariable PatternVariable}.

  (** Open mailbox patterns: the closed constructors plus pattern variables. *)
  Inductive OpenMPattern `{IMessage Message} `{IPatternVariable PatternVariable} : Type :=
      OMPZero : OpenMPattern
    | OMPOne : OpenMPattern
    | OMPMessage : Message -> OpenMPattern
    | OMPChoice : OpenMPattern -> OpenMPattern -> OpenMPattern
    | OMPComp : OpenMPattern -> OpenMPattern -> OpenMPattern
    | OMPStar : OpenMPattern -> OpenMPattern
    | OMPVar : PatternVariable -> OpenMPattern.

  Lemma OpenMPattern_eq_dec : forall (γ δ : OpenMPattern), {γ = δ} + {γ <> δ}.
  Proof.
    decide equality; auto using eq_dec_message, eq_dec_pattern.
  Qed.

  (** The pattern variables pv(γ) of an open pattern.
      The returned list can contain duplicates.
  *)
  Fixpoint pattern_vars (γ : OpenMPattern) : list PatternVariable :=
    match γ with
    | OMPZero | OMPOne | OMPMessage _ => []
    | OMPChoice γ δ | OMPComp γ δ => pattern_vars γ ++ pattern_vars δ
    | OMPStar γ => pattern_vars γ
    | OMPVar α => [α]
    end.

End OpenMPattern_defs.

(** Notation on open mailbox patterns. The symbols are the same as for
    closed patterns, but live in their own scope, which is bound to
    [OpenMPattern] and can be selected explicitly with [%open]. *)
Declare Scope open_pattern_scope.
Delimit Scope open_pattern_scope with open.
Bind Scope open_pattern_scope with OpenMPattern.

Notation "𝟘" := OMPZero : open_pattern_scope.
Notation "𝟙" := OMPOne : open_pattern_scope.
Infix "⊕" := OMPChoice (at level 66, left associativity) : open_pattern_scope.
Infix "⊙" := OMPComp (at level 65, left associativity) : open_pattern_scope.
Notation "⋆ E" := (OMPStar E) (at level 64) : open_pattern_scope.
Notation "« M »" := (OMPMessage M) : open_pattern_scope.
