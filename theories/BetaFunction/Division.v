(** * Euclidean division, object-level.

    The core existence statement [division_theorem] is proved by
    induction on the dividend and repackaged into the quotient/remainder
    formulation [Euclid], together with its uniqueness and the basic
    divisibility facts. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics.
From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Open Scope PA_Notation.

Section Division.

Variable p : peirce.

(* Aliases for the imported lemmas, so the Proofmode tactics can
   instantiate their object-level quantifiers directly. *)
Let add_O_r := Basics.add_O_r p.
Let add_S_r := Basics.add_S_r p.
Let add_comm := Basics.add_comm p.
Let add_assoc := Basics.add_assoc p.
Let add_cancel_l := Basics.add_cancel_l p.
Let mul_O_r := Basics.mul_O_r p.
Let mul_S_r := Basics.mul_S_r p.
Let mul_1_r := Basics.mul_1_r p.
Let mul_assoc := Basics.mul_assoc p.
Let mul_add_distr_r := Basics.mul_add_distr_r p.
Let zero_or_succ := Basics.zero_or_succ p.
Let S_O := Basics.S_O p.
Let eq_dec := Basics.eq_dec p.
Let trichotomy := Basics.trichotomy p.
Let le_lt_absurd := Basics.le_lt_absurd p.
Let lt_irrefl := Basics.lt_irrefl p.

(* Helper for the successor case of [division_theorem]: from [r ≠ y] and
   [r + k = y] we can step the witness up to [σ r]. *)
Lemma neq_le : BF ⊢ << ∀' k r y, ¬ (r == y) → (r ⊕ k == y) → ∃' k', σ r ⊕ k' == y.
Proof.
  fstart. fapply ((ax_induction (<< Free k, ∀' r y, ¬ (r == y) → (r ⊕ k == y) → (∃' k', σ r ⊕ k' == y)))).
  - fintros "r" "y" "H1" "H2". fexfalso. fapply "H1". frewrite <- (ax_add_zero r).
    frewrite (add_comm zero r). ctx.
  - fintros "k" "IH" "r" "y". fintros "H1" "H2". fexists k.
    frewrite <- "H2". frewrite (ax_add_rec k r). frewrite (add_comm r (σ k)).
    frewrite (ax_add_rec r k). frewrite (add_comm k r). fapply ax_refl.
Qed.

(* Euclidean division in the ≤-formulation, by induction on the
   dividend.  ([Euclid] below repackages this to the quotient/remainder
   form with the [0 < d ↔ r < d] side condition.) *)
Lemma division_theorem : BF ⊢ << ∀' x y, ∃' q r, (x == r ⊕ q ⊗ σ y) ∧ (r ≤ y).
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, ∃' q r, (x == r ⊕ q ⊗ σ y) ∧ (r ≤ y)))).
  - fintros "y". fexists zero. fexists zero. fsplit.
    + frewrite (ax_mult_zero (σ y)). frewrite (ax_add_zero zero). fapply ax_refl.
    + fexists y. fapply ax_add_zero.
  - fintros "x" "IH" "y". fdestruct ("IH" y) as "[q [r [IH1 [k IH2]]]]".
    fassert (<< r == y ∨ (r == y → ⊥)) as "[H|H]" by fapply eq_dec.
    + fexists (σ q). fexists zero. fsplit.
      * frewrite (ax_add_zero (σ q ⊗ σ y)). frewrite (ax_mult_rec q (σ y)).
        frewrite (ax_add_rec (q ⊗ σ y) y). fapply ax_succ_congr.
        frewrite "IH1". frewrite "H". fapply ax_refl.
      * fexists y. fapply ax_add_zero.
    + fexists q. fexists (σ r). fsplit.
      * frewrite (ax_add_rec (q ⊗ σ y) r). fapply ax_succ_congr. ctx.
      * fapply (neq_le k r y); ctx.
Qed.

Fact lt_S_split : BF ⊢ << ∀' x y, (x ≺ σ y) → ((x == y) ∨ (x ≺ y)).
Proof.
  fstart. fintros "x" "y" "H". fdestruct "H" as "[k H]".
  fassert (<< x ⊕ k == y) as "H2".
  { fapply ax_succ_inj. frewrite <- (add_S_r x k). ctx. }
  fdestruct (zero_or_succ k) as "[E|[k' E]]".
  - fleft. frewrite <- "H2". frewrite "E". feapply ax_sym. fapply add_O_r.
  - fright. fexists k'. frewrite <- "E". ctx.
Qed.

Lemma Euclid : BF ⊢ << ∀' d x, ∃' q r, (x == q ⊗ d ⊕ r) ∧ ((zero ≺ d) ↔ (r ≺ d)).
Proof.
  fstart. fintros "d" "x". fdestruct (zero_or_succ d) as "[E|[d' E]]".
  - fexists zero. fexists x. fsplit.
    + frewrite (ax_mult_zero d). frewrite (ax_add_zero x). fapply ax_refl.
    + fsplit.
      * fintros "H". fexfalso. fdestruct "H" as "[k H]". fapply (S_O k).
        feapply ax_trans. feapply ax_sym. fapply (ax_add_zero (σ k)).
        feapply ax_trans. fapply "H". fapply "E".
      * fintros "H". fexfalso. fdestruct "H" as "[k H]". fapply (S_O (x ⊕ k)).
        frewrite <- (add_S_r x k).
        feapply ax_trans. fapply "H". fapply "E".
  - fdestruct (division_theorem x d') as "[q [r [H1 [k H2]]]]".
    fexists q. fexists r. fsplit.
    + frewrite "E". frewrite (add_comm (q ⊗ σ d') r). ctx.
    + fsplit.
      * fintros "?". fexists k. frewrite "E". frewrite (add_S_r r k).
        fapply ax_succ_congr. ctx.
      * fintros "?". fexists d'. frewrite "E". fapply ax_add_zero.
Qed.

Lemma Archemedian : BF ⊢ << ∀' x d, ∃' q, x ≺ σ q ⊗ σ d.
Proof.
  fstart. fintros "x" "d".
  fdestruct (division_theorem x d) as "[q [r [H1 [k H2]]]]".
  fexists q. fexists k.
  frewrite "H1". frewrite (ax_mult_rec q (σ d)).
  frewrite (add_comm r (q ⊗ σ d)).
  frewrite (add_assoc (q ⊗ σ d) r (σ k)).
  frewrite (add_S_r r k). frewrite "H2".
  frewrite (add_comm (q ⊗ σ d) (σ d)).
  fapply ax_refl.
Qed.

Lemma Euclid_unique : BF ⊢ << ∀' d q1 r1 q2 r2,
  (r1 ≺ d) → (r2 ≺ d) → (q1 ⊗ d ⊕ r1 == q2 ⊗ d ⊕ r2) → ((q1 == q2) ∧ (r1 == r2)).
Proof.
  fstart. fintros "d" "q1" "r1" "q2" "r2". fintros "H1" "H2" "HE".
  fdestruct (trichotomy q1 q2) as "[HT|[HT|HT]]".
  - fexfalso. fdestruct "HT" as "[k HK]".
    fapply (le_lt_absurd r1 d).
    + fexists (k ⊗ d ⊕ r2). feapply ax_sym.
      fapply (add_cancel_l (q1 ⊗ d) r1 (d ⊕ (k ⊗ d ⊕ r2))).
      frewrite "HE". frewrite <- "HK".
      frewrite (mul_add_distr_r q1 (σ k) d).
      frewrite (ax_mult_rec k d).
      frewrite (add_assoc (q1 ⊗ d) (d ⊕ k ⊗ d) r2).
      frewrite (add_assoc d (k ⊗ d) r2).
      fapply ax_refl.
    + ctx.
  - fsplit. ctx.
    fapply (add_cancel_l (q1 ⊗ d) r1 r2).
    frewrite "HE". frewrite "HT". fapply ax_refl.
  - fexfalso. fdestruct "HT" as "[k HK]".
    fapply (le_lt_absurd r2 d).
    + fexists (k ⊗ d ⊕ r1). feapply ax_sym.
      fapply (add_cancel_l (q2 ⊗ d) r2 (d ⊕ (k ⊗ d ⊕ r1))).
      frewrite <- "HE". frewrite <- "HK".
      frewrite (mul_add_distr_r q2 (σ k) d).
      frewrite (ax_mult_rec k d).
      frewrite (add_assoc (q2 ⊗ d) (d ⊕ k ⊗ d) r1).
      frewrite (add_assoc d (k ⊗ d) r1).
      fapply ax_refl.
    + ctx.
Qed.

Fact divides_leq : BF ⊢ << ∀' x y, (zero ≺ y) → (x <d y) → (x ≤ y).
Proof.
  fstart. fintros "x" "y" "H1" "H2". fdestruct "H2" as "[k H2]".
  fdestruct (zero_or_succ k) as "[E|[k' E]]".
  - fexfalso. fdestruct "H1" as "[m H1]". fapply (S_O m).
    feapply ax_trans. feapply ax_sym. fapply (ax_add_zero (σ m)).
    feapply ax_trans. fapply "H1".
    feapply ax_trans. fapply "H2".
    frewrite "E". fapply mul_O_r.
  - fexists (x ⊗ k'). feapply ax_sym.
    feapply ax_trans. fapply "H2".
    frewrite "E". fapply mul_S_r.
Qed.

Fact divides_transitivity : BF ⊢ << ∀' b a c, (a <d b) → (b <d c) → (a <d c).
Proof.
  fstart. fintros "b" "a" "c" "H1" "H2".
  fdestruct "H1" as "[k H1]". fdestruct "H2" as "[l H2]".
  fexists (k ⊗ l). frewrite <- (mul_assoc a k l). frewrite <- "H1". ctx.
Qed.

Fact divides_refl : BF ⊢ << ∀' x, x <d x.
Proof.
  fstart. fintros "x". fexists (one). feapply ax_sym. fapply mul_1_r.
Qed.

End Division.
