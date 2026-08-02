(** * The bounded Rosser formula.

    [HA_insep.rosser ϕ ψ] is the classical Rosser construction

        (ϕ < ψ)(x)  :=  ∃w. ϕ(w,x) ∧ ¬∃v ≤ w. ψ(v,x).

    The β-function version of Tennenbaum's theorem (see [Outline.md],
    Theorem 3) needs the *bounded* variant

        (ϕ <_b ψ)(x)  :=  ∃w ≤ b. ϕ(w,x) ∧ ¬∃v ≤ w. ψ(v,x),

    in which the outer existential is bounded by a term [b].  Bounding
    the outer quantifier is what makes the formula Δ₀ — hence
    object-level decidable (Delta0_dec.v) — which is the whole point of
    the construction; and since dropping a bound only weakens an
    existential, the bounded formulas inherit the disjointness of the
    unbounded ones.

    Everything here is stated with the library's own order relation
    [PAle] ([⧀=] of [PaOrderNotation]); no new order is introduced.  The
    inner ¬∃ is *literally* [rosser]'s, so the two definitions line up
    on the nose and [rosser_bounded_to_rosser] is a one-liner.

    Which order?  The library has three syntactic order relations:

      [PAle x y] = [x ⧀= y]  :=  ∃ y`[↑] == x`[↑] ⊕ $0        (≤)
      [PAlt x y] = [x ⧀  y]  :=  ∃ y`[↑] == σ x`[↑] ⊕ $0      (<)
      [Peano.sless x y]      :=  ∃ y`[↑] == σ (x`[↑] ⊕ $0)    (<)

    and the model-side [Coding.num_lt_nonStd] produces the *strict*
    one, in the [sless] shape: [~ std d -> exists k, d = iσ (inu n i⊕ k)].
    We nevertheless use [⧀=] throughout, for two reasons: it is the
    relation [rosser] already uses for its inner bound, and it is the
    only one the syntactic Δ₀ class of Delta0.v recognises as a bounded
    quantifier ([Δ0_ball] / [Δ0_bex] are phrased with [⧀=], mirroring
    [Qdec_bounded_forall] / [Qdec_bounded_exists]).  This costs nothing
    on the model side: a strict [n ⧀ e] gives [n ⧀= e] a fortiori, so a
    non-standard [e] still bounds every standard witness. *)

From FOL Require Import FullSyntax Arithmetics.
From FOL.Incompleteness Require Import qdec sigma1.
From FOL.Tennenbaum Require Import HA_insep.
From FOL.ConstructiveTennenbaum Require Import Delta0.
From FOL.Proofmode Require Import Theories ProofMode.

From Stdlib Require Import Lia.
From Stdlib Require Import String List.
Import ListNotations.
Import PaOrderNotation.
Open Scope PA_Notation.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Section BoundedRosser.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.

  Context {p : peirce}.

  (** ** Definition

      [rosser_matrix ϕ ψ] is verbatim the body of [HA_insep.rosser]:
      under the outer ∃ (which binds the Rosser witness [w]) the de
      Bruijn layout is

        $0 = w   (bound by the outer ∃)
        $1 = x   (the free variable of the whole formula)

      and inside the inner ∃ (which binds the counter-witness [v]):

        $0 = v ,  $1 = w ,  $2 = x ,

      so [ψ[$0 .: $2..]] is [ψ(v,x)].  [ϕ], [ψ] are binary, taking the
      witness in slot 0 and the argument in slot 1. *)
  Definition rosser_matrix (ϕ ψ : form) : form :=
    ϕ ∧ ¬ ∃ $0 ⧀= $1 ∧ ψ[$0 .: $2 ..].

  Fact rosser_unfold ϕ ψ : rosser ϕ ψ = ∃ rosser_matrix ϕ ψ.
  Proof. reflexivity. Qed.

  (** The bounded Rosser formula.  The bound [b] lives in the *outer*
      context (the one in which the whole formula is read), hence occurs
      shifted as [b`[↑]] under the ∃ — exactly the shape demanded by
      [Delta0.Δ0_bex].  Slot layout of [rosser_bounded b ϕ ψ]:

        outer context : $0 = x, and [b] may mention $0, $1, … freely;
        under the ∃   : $0 = w, $1 = x, bound = b`[↑]. *)
  Definition rosser_bounded (b : term) (ϕ ψ : form) : form :=
    ∃ ($0 ⧀= b`[↑]) ∧ rosser_matrix ϕ ψ.

  (** ** Boundedness *)

  Fact bounded_rosser_matrix ϕ ψ :
    bounded 2 ϕ -> bounded 2 ψ -> bounded 2 (rosser_matrix ϕ ψ).
  Proof.
    intros Hϕ Hψ. unfold rosser_matrix.
    solve_bounds; auto.
    eapply subst_bounded_max; eauto.
    intros [|[]]; try lia; intros _; solve_bounds.
  Qed.

  Fact bounded_t_up n t : bounded_t n t -> bounded_t (S n) t`[↑].
  Proof.
    intros H. eapply subst_bounded_max_t; [|exact H].
    intros i Hi. cbn. constructor. lia.
  Qed.

  Fact bounded_PAle n s t :
    bounded_t n s -> bounded_t n t -> bounded n (s ⧀= t).
  Proof.
    intros Hs Ht. unfold PAle. solve_bounds.
    all: try (now apply bounded_t_up).
    all: constructor; lia.
  Qed.

  Fact bounded_PAlt n s t :
    bounded_t n s -> bounded_t n t -> bounded n (s ⧀ t).
  Proof.
    intros Hs Ht. unfold PAlt. solve_bounds.
    all: try (now apply bounded_t_up).
    all: constructor; lia.
  Qed.

  (** [b] may mention the free variables $0 … $k of the ambient context;
      the result is then bounded by [S k].  (For [k = 0], i.e. a closed
      bound, this is the exact analogue of [unary_rosser].) *)
  Fact unary_rosser_bounded k b ϕ ψ :
    bounded 2 ϕ -> bounded 2 ψ -> bounded_t (S k) b ->
    bounded (S k) (rosser_bounded b ϕ ψ).
  Proof.
    intros Hϕ Hψ Hb. unfold rosser_bounded.
    constructor. constructor.
    - apply bounded_PAle.
      + constructor. lia.
      + now apply bounded_t_up.
    - eapply bounded_up; [now apply bounded_rosser_matrix | lia].
  Qed.

  (** ** Membership in the syntactic Δ₀ class

      This is what the bound buys us.  [rosser_bounded] was written so
      that it matches [Delta0.Δ0_bex] *on the nose*: the outer
      quantifier is literally [∃ ($0 ⧀= b`[↑]) ∧ _], and the inner one
      is [∃ ($0 ⧀= $1) ∧ _] = [∃ ($0 ⧀= ($0)`[↑]) ∧ _], i.e. [Δ0_bex]
      with bound [$0] (the Rosser witness [w]).  So no massaging is
      needed — the constructors apply directly. *)
  Lemma Δ0_rosser_matrix ϕ ψ :
    Δ0 ϕ -> Δ0 ψ -> Δ0 (rosser_matrix ϕ ψ).
  Proof.
    intros Hϕ Hψ. unfold rosser_matrix.
    apply Δ0_and; [exact Hϕ|].
    apply Δ0_neg.
    apply (Δ0_bex $0).
    now apply Δ0_subst.
  Qed.

  Lemma Δ0_rosser_bounded b ϕ ψ :
    Δ0 ϕ -> Δ0 ψ -> Δ0 (rosser_bounded b ϕ ψ).
  Proof.
    intros Hϕ Hψ. unfold rosser_bounded.
    apply (Δ0_bex b). now apply Δ0_rosser_matrix.
  Qed.

  (** ** Dropping the bound

      Weakening a bounded existential to an unbounded one: destruct,
      throw the bound away, re-supply the same witness.  This works
      literally because [rosser_bounded]'s body under the ∃ is
      [($0 ⧀= b`[↑]) ∧ rosser_matrix ϕ ψ] with [rosser_matrix ϕ ψ]
      *the very body* of [rosser ϕ ψ], so after [fexists w] the goal is
      syntactically the second conjunct of the hypothesis. *)
  Lemma rosser_bounded_to_rosser b ϕ ψ Γ :
    Γ ⊢ rosser_bounded b ϕ ψ → rosser ϕ ψ.
  Proof.
    unfold rosser_bounded, rosser, rosser_matrix. fstart.
    fintros "[w [Hb Hw]]". fexists w. ctx.
  Qed.

  (** ** Disjointness of the bounded Rosser formulas

      The payoff.  Since [rosser_bounded b α β] implies [rosser α β],
      the bounded formulas inherit [HA_insep.rosser_disj]'s
      disjointness — for *any* bound [b], uniformly.  Following
      [rosser_disj]'s own route: first over the list context
      [Γ ++ Qeq], then lifted with [PA_extends_Q]. *)
  Lemma rosser_bounded_disj' b α β :
    bounded 2 α -> bounded 2 β ->
    ([ax_induction (∀ ((¬($0 ⧀= $1)) ∧ ¬($1 ⧀= $0)) → ⊥)] ++ Qeq)
      ⊢ rosser_bounded b α β → rosser_bounded b β α → ⊥.
  Proof.
    intros HA2 HB2.
    fstart. fintros "H1" "H2".
    pose proof (@rosser_disj' p α β HA2 HB2) as HD.
    fapply rosser_bounded_to_rosser in "H1".
    fapply rosser_bounded_to_rosser in "H2".
    fapply HD; ctx.
  Qed.

  Theorem rosser_bounded_disj b α β :
    bounded 2 α -> bounded 2 β ->
    PAeq ⊢T rosser_bounded b α β → rosser_bounded b β α → ⊥.
  Proof.
    intros HA2 HB2.
    eapply PA_extends_Q; [now apply rosser_bounded_disj'|].
    intros ax [<-|[]]. apply PAeq_induction.
  Qed.

End BoundedRosser.
