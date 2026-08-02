(** * Coprime numbers, object-level.

    Coprimality is expressed via Bézout witnesses:
    [coprime n1 n2 := n2 > 0 ∧ ∃ x1 x2, n1·x1 = n2·x2 + 1],
    which avoids subtraction and gcd. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics Division.
From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Open Scope PA_Notation.

Section Coprime.

Variable p : peirce.

Let add_O_r := Basics.add_O_r p.
Let add_S_r := Basics.add_S_r p.
Let add_comm := Basics.add_comm p.
Let add_assoc := Basics.add_assoc p.
Let add_cancel_r := Basics.add_cancel_r p.
Let mul_O_r := Basics.mul_O_r p.
Let mul_1_l := Basics.mul_1_l p.
Let mul_1_r := Basics.mul_1_r p.
Let mul_comm := Basics.mul_comm p.
Let mul_assoc := Basics.mul_assoc p.
Let mul_add_distr_l := Basics.mul_add_distr_l p.
Let mul_add_distr_r := Basics.mul_add_distr_r p.
Let mul4 := Basics.mul4 p.
Let zero_or_succ := Basics.zero_or_succ p.
Let S_O := Basics.S_O p.
Let le_add_l := Basics.le_add_l p.
Let le_add_r := Basics.le_add_r p.
Let lt_S_diag := Basics.lt_S_diag p.
Let le_mul_r := Basics.le_mul_r p.
Let lt_le_trans := Basics.lt_le_trans p.
Let le_lt_trans := Basics.le_lt_trans p.

Fact coprime_symmetry : BF ⊢ << ∀' n1 n2, coprime n1 n2 → coprime n2 n1.
Proof.
  fstart. fintros "n1" "n2" "H". fdestruct "H" as "[[n2' HN2] [x1 [x2 H]]]".
  fdestruct (zero_or_succ n1) as "[E1|[n1' E1]]".
  { (* n1 == zero is impossible: 0 = n2·x2 + 1 *)
    fexfalso. fapply (S_O (n2 ⊗ x2)).
    frewrite <- (add_O_r (n2 ⊗ x2)). frewrite <- (add_S_r (n2 ⊗ x2) zero).
    feapply ax_trans. feapply ax_sym. fapply "H".
    frewrite "E1". fapply ax_mult_zero. }
  (* Bounds: x2 < S(x1+x2)·n1 and x1 < S(x1+x2)·n2 *)
  fdestruct (le_lt_trans x2 (x1 ⊕ x2) (σ (x1 ⊕ x2) ⊗ n1)) as "[k1 Hk1]".
  { fapply le_add_l. }
  { fapply (lt_le_trans (x1 ⊕ x2) (σ (x1 ⊕ x2)) (σ (x1 ⊕ x2) ⊗ n1)).
    fapply (lt_S_diag (x1 ⊕ x2)).
    fapply (le_mul_r (σ (x1 ⊕ x2)) n1). fexists n1'. frewrite "E1".
    frewrite (add_one_l n1'). fapply ax_refl. }
  fdestruct (le_lt_trans x1 (x1 ⊕ x2) (σ (x1 ⊕ x2) ⊗ n2)) as "[k2 Hk2]".
  { fapply le_add_r. }
  { fapply (lt_le_trans (x1 ⊕ x2) (σ (x1 ⊕ x2)) (σ (x1 ⊕ x2) ⊗ n2)).
    fapply (lt_S_diag (x1 ⊕ x2)).
    fapply (le_mul_r (σ (x1 ⊕ x2)) n2). fexists n2'. ctx. }
  fsplit.
  - fexists n1'. frewrite "E1". frewrite (add_one_l n1'). fapply ax_refl.
  - fexists (σ k1). fexists (σ k2).
    fassert (<< n2 ⊗ σ k1 ⊕ n2 ⊗ x2 == n1 ⊗ σ k2 ⊕ n1 ⊗ x1) as "Key".
    { frewrite <- (mul_add_distr_l n2 (σ k1) x2).
      frewrite <- (mul_add_distr_l n1 (σ k2) x1).
      frewrite (add_comm (σ k1) x2). frewrite (add_comm (σ k2) x1).
      (* [Hk1 : σ(x1⊕x2)⊗n1 == σ x2 ⊕ k1] now, so line the sum up as
         [σ x2 ⊕ k1] before using it. *)
      frewrite (add_S_r x2 k1). frewrite <- (ax_add_rec k1 x2).
      frewrite (add_S_r x1 k2). frewrite <- (ax_add_rec k2 x1).
      frewrite <- "Hk1". frewrite <- "Hk2".
      frewrite (mul_comm n2 (σ (x1 ⊕ x2) ⊗ n1)).
      frewrite (mul_comm n1 (σ (x1 ⊕ x2) ⊗ n2)).
      frewrite (mul_assoc (σ (x1 ⊕ x2)) n1 n2).
      frewrite (mul_assoc (σ (x1 ⊕ x2)) n2 n1).
      frewrite (mul_comm n2 n1). fapply ax_refl. }
    fapply (add_cancel_r (n2 ⊗ x2) (n2 ⊗ σ k1) (n1 ⊗ σ k2 ⊕ one)).
    frewrite "Key". frewrite "H".
    frewrite (add_assoc (n1 ⊗ σ k2) (one) (n2 ⊗ x2)).
    fapply ax_add_congr. fapply ax_refl. fapply add_comm.
Qed.

Fact coprime_1 : BF ⊢ << ∀' n, (zero ≺ n) → coprime (one) n.
Proof.
  fstart. fintros "n" "H". fsplit.
  - ctx.
  - fexists (one). fexists zero.
    frewrite (mul_O_r n). frewrite (ax_add_zero (one)).
    fapply mul_1_r.
Qed.

Lemma coprime_product : BF ⊢ << ∀' a b c, coprime a b → coprime a c → coprime a (b ⊗ c).
Proof.
  fstart. fintros "a" "b" "c" "Hb" "Hc".
  fdestruct (coprime_symmetry a b) as "[[a1 Pb] [x1 [y1 H1]]]". ctx.
  fdestruct (coprime_symmetry a c) as "[[a2 Pc] [x2 [y2 H2]]]". ctx.
  fapply (coprime_symmetry (b ⊗ c) a).
  fsplit.
  - fexists a1. ctx.
  - fexists (x1 ⊗ x2). fexists ((a ⊗ y1) ⊗ y2 ⊕ y1 ⊕ y2).
    fassert (<< (b ⊗ c) ⊗ (x1 ⊗ x2) == (b ⊗ x1) ⊗ (c ⊗ x2)) as "M4" by fapply mul4.
    frewrite "M4". frewrite "H1". frewrite "H2".
    frewrite (mul_add_distr_r (a ⊗ y1) (one) (a ⊗ y2 ⊕ one)).
    frewrite (mul_1_l (a ⊗ y2 ⊕ one)).
    frewrite (mul_add_distr_l (a ⊗ y1) (a ⊗ y2) (one)).
    frewrite (mul_1_r (a ⊗ y1)).
    frewrite (mul_add_distr_l a ((a ⊗ y1) ⊗ y2 ⊕ y1) y2).
    frewrite (mul_add_distr_l a ((a ⊗ y1) ⊗ y2) y1).
    frewrite (mul_assoc a y1 y2).
    frewrite <- (mul_assoc a a (y1 ⊗ y2)).
    fassert (<< (a ⊗ a) ⊗ (y1 ⊗ y2) == (a ⊗ y1) ⊗ (a ⊗ y2)) as "M4b" by fapply mul4.
    frewrite "M4b".
    frewrite (add_assoc ((a ⊗ y1) ⊗ (a ⊗ y2) ⊕ a ⊗ y1) (a ⊗ y2) (one)).
    fapply ax_refl.
Qed.

End Coprime.
