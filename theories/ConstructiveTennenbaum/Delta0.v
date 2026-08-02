(** * Syntactic Δ₀ / Σ₁ for PA, and a Δ₀-refined Church's thesis.

    Motivation.  The library's [Qdec] (Incompleteness/qdec.v) and [Σ1]
    (Incompleteness/sigma1.v) are *semantic*: [Qdec φ] asserts that Q
    decides every closed instance [φ[ρ]].  That is enough for
    Σ₁-completeness and the Σ₁-compression, but it is not a structural
    notion — one cannot do structural induction on it — so it does not
    yield the object-level decidability

        PAeq ⊢I ∀…, φ ∨ ¬φ

    that a constructive (double-negation-free) Rosser/β coding needs.

    Here we give a genuinely *syntactic* Δ₀ (closed under the bounded
    quantifiers) and Σ₁, and show they refine the library's [Qdec]/[Σ1],
    so every existing result keeps applying unchanged.  In particular the
    Δ₀-refined Church's thesis [CT_Q_syn] implies the library's [CT_Q].

    The payoff — object-level Δ₀-LEM, proved by structural induction on
    [Δ0] — is developed in a companion file; this file only fixes the
    definitions and the refinement bridges. *)

From FOL Require Import FullSyntax Arithmetics.
From FOL.Incompleteness Require Import qdec sigma1.
From FOL.Tennenbaum Require Import Church.
From Stdlib Require Import Lia.

Import PaOrderNotation.

Section Syntactic.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.

  (** ** Syntactic Δ₀

      Atoms are ⊥, equalities [s == t] and order atoms [s ⧀= t]; the
      class is closed under ∧, ∨, → (hence ¬) and the two *bounded*
      quantifiers.  The bounded-quantifier constructors reproduce
      verbatim the shapes of [Qdec_bounded_forall] /
      [Qdec_bounded_exists], so that the refinement [Δ0 φ → Qdec φ]
      below is a one-for-one structural translation.  A bare [∀ φ] / [∃ φ]
      is *not* Δ₀ unless it matches a bounded shape. *)
  Inductive Δ0 : form -> Prop :=
  | Δ0_fal  :                                Δ0 ⊥
  | Δ0_eq   : forall s t,                    Δ0 (s == t)
  | Δ0_le   : forall s t,                    Δ0 (s ⧀= t)
  | Δ0_and  : forall α β, Δ0 α -> Δ0 β ->    Δ0 (α ∧ β)
  | Δ0_or   : forall α β, Δ0 α -> Δ0 β ->    Δ0 (α ∨ β)
  | Δ0_impl : forall α β, Δ0 α -> Δ0 β ->    Δ0 (α → β)
  | Δ0_ball : forall t α, Δ0 α ->            Δ0 (∀ $0 ⧀= t`[↑] → α)
  | Δ0_bex  : forall t α, Δ0 α ->            Δ0 (∃ ($0 ⧀= t`[↑]) ∧ α).

  (** Negation is derived. *)
  Remark Δ0_neg α : Δ0 α -> Δ0 (¬ α).
  Proof. intros H. now apply Δ0_impl, Δ0_fal. Qed.

  (** [Δ0] is closed under substitution: the bounded-quantifier shapes are
      stable, the bound [t] just gets substituted.  Needed to instantiate
      the decidability of a Δ₀ matrix at arbitrary witness terms. *)
  Lemma Δ0_subst φ : Δ0 φ -> forall xi, Δ0 (subst_form xi φ).
  Proof.
    intros H. induction H; intros xi;
      try (progress cbn; now constructor); try (cbn; constructor; auto).
    - replace ((s ⧀= t)[xi]) with ((s`[xi]) ⧀= (t`[xi]))
        by (unfold PAle; cbn; asimpl; reflexivity).
      apply Δ0_le.
    - replace ((∀ $0 ⧀= t`[↑] → α)[xi]) with (∀ $0 ⧀= (t`[xi])`[↑] → (α[up xi]))
        by (unfold PAle; cbn; asimpl; reflexivity).
      apply Δ0_ball; auto.
    - replace ((∃ $0 ⧀= t`[↑] ∧ α)[xi]) with (∃ $0 ⧀= (t`[xi])`[↑] ∧ (α[up xi]))
        by (unfold PAle; cbn; asimpl; reflexivity).
      apply Δ0_bex; auto.
  Qed.

  (** ** Syntactic Σ₁ : a block of unbounded ∃ over a Δ₀ matrix. *)
  Inductive Σ1s : form -> Prop :=
  | Σ1s_ex : forall α, Σ1s α -> Σ1s (∃ α)
  | Σ1s_Δ0 : forall α, Δ0 α -> Σ1s α.

  (** ** Refinement into the library's semantic notions

      [Δ0] is a structural subclass of [Qdec], and [Σ1s] of [Σ1].  Hence
      the existing Σ₁-completeness / Σ₁-compression machinery applies
      to the syntactic formulas without change. *)
  Lemma Δ0_Qdec φ : Δ0 φ -> Qdec φ.
  Proof.
    induction 1.
    - apply Qdec_bot.
    - apply Qdec_eq.
    - apply Qdec_le.
    - now apply Qdec_and.
    - now apply Qdec_or.
    - now apply Qdec_impl.
    - now apply Qdec_bounded_forall.
    - now apply Qdec_bounded_exists.
  Qed.

  Lemma Σ1s_Σ1 φ : Σ1s φ -> Σ1 φ.
  Proof.
    induction 1.
    - now apply Sigma_exists.
    - apply Sigma_Delta. now apply Δ0_Qdec.
  Qed.
End Syntactic.

(** ** A Δ₀-refined Church's thesis

    [CT_Q_syn] is [CT_Q] with the representing formula required to be
    *syntactically* Σ₁.  Via [Σ1s_Σ1] it implies the library's [CT_Q],
    so all downstream inseparability results remain available; and its
    kernels, being syntactically Δ₀, will admit object-level Δ₀-LEM. *)
Section CTQ.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  Definition CT_Q_syn :=
    forall f : nat -> nat, exists φ, bounded 2 φ /\ Σ1s φ /\ represents φ f.

  Lemma CT_Q_syn_CT_Q : CT_Q_syn -> CT_Q.
  Proof.
    intros ct f. destruct (ct f) as (φ & Hb & HΣ & Hr).
    exists φ. repeat split; trivial. now apply Σ1s_Σ1.
  Qed.
End CTQ.
