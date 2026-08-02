(** * Coding finite sets, object-level.

    The definitions [In], [notIn] and [all_divisors] live in [Basics.v]
    (the base theory mentions them). *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics Division Coprime.
From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Open Scope PA_Notation.

Section Sets.

Variable p : peirce.

Let add_O_r := Basics.add_O_r p.
Let add_S_l := Basics.add_S_l p.
Let add_S_r := Basics.add_S_r p.
Let add_comm := Basics.add_comm p.
Let add_assoc := Basics.add_assoc p.
Let add_shuffle := Basics.add_shuffle p.
Let mul_O_r := Basics.mul_O_r p.
Let mul_1_l := Basics.mul_1_l p.
Let mul_1_r := Basics.mul_1_r p.
Let mul_comm := Basics.mul_comm p.
Let mul_assoc := Basics.mul_assoc p.
Let mul_S_r := Basics.mul_S_r p.
Let mul_add_distr_l := Basics.mul_add_distr_l p.
Let mul_add_distr_r := Basics.mul_add_distr_r p.
Let mul_pos := Basics.mul_pos p.
Let add_cancel_r := Basics.add_cancel_r p.
Let pos_add_1 := Basics.pos_add_1 p.
Let zero_or_succ := Basics.zero_or_succ p.
Let eq_dec := Basics.eq_dec p.
Let S_O := Basics.S_O p.
Let lt_le := Basics.lt_le p.
Let lt_S_diag := Basics.lt_S_diag p.
Let lt_of_S_le := Basics.lt_of_S_le p.
Let le_trans := Basics.le_trans p.
Let le_mul_r := Basics.le_mul_r p.
Let le_mul_l := Basics.le_mul_l p.
Let divides_leq := Division.divides_leq p.
Let coprime_1 := Coprime.coprime_1 p.
Let coprime_symmetry := Coprime.coprime_symmetry p.

Lemma exists_all_divisors : BF ⊢ << ∀' n, ∃' N, all_divisors n N.
Proof.
  fstart. fapply ((ax_induction (<< Free n, ∃' N, all_divisors n N))).
  - fexists (one). fsplit.
    + fexists zero. fapply ax_sym. fapply add_O_r.
    + fintros "i" "[H1 H2]". fexfalso.
      fdestruct "H1" as "[a H1]". fdestruct "H2" as "[b H2]".
      fapply (S_O (a ⊕ b)). frewrite <- (ax_add_rec b a).
      frewrite <- (add_one_l a). frewrite <- "H1". fapply ax_sym. ctx.
  - fintros "n" "IH". fdestruct "IH" as "[N [[N' H1] H2]]".
    fexists (N ⊗ σ n). fsplit.
    + fapply (mul_pos N (σ n)).
      * fexists N'. ctx.
      * fexists n. frewrite (add_one_l n). fapply ax_refl.
    + fintros "i" "[Hi Hle]". fdestruct "Hle" as "[k Hk]".
      fdestruct (zero_or_succ k) as "[E|[k' E]]".
      * fassert (<< i == σ n) as "Ei".
        { frewrite "Hk". frewrite "E". fapply ax_sym. fapply (add_O_r i). }
        fexists N. frewrite "Ei". fapply mul_comm.
      * fdestruct ("H2" i) as "[m Hm]".
        { fsplit. ctx. fexists k'. fapply ax_succ_inj.
          frewrite "Hk". frewrite "E". fapply add_S_r. }
        fexists (m ⊗ σ n). frewrite "Hm". fapply (mul_assoc i m (σ n)).
Qed.

Lemma coprime_neighbour : BF ⊢ << ∀' i k N,
  (k <d N) → coprime (N ⊗ i ⊕ one) (N ⊗ (i ⊕ k) ⊕ one).
Proof.
  fstart. fintros "i" "k" "N" "H". fdestruct "H" as "[N' HN']".
  fdestruct (eq_dec (N ⊗ i) zero) as "[E|E]".
  - (* N·i = 0: the first number is 1 *)
    fsplit.
    + fapply (pos_add_1 (N ⊗ (i ⊕ k))).
    + fexists (one). fexists zero.
      frewrite (mul_1_r (N ⊗ i ⊕ one)).
      frewrite (mul_O_r (N ⊗ (i ⊕ k) ⊕ one)).
      frewrite "E". fapply ax_refl.
  - (* N·i ≠ 0 *)
    fdestruct (zero_or_succ i) as "[Ei|[i' Ei]]".
    { fexfalso. fapply "E". frewrite "Ei". fapply mul_O_r. }
    fdestruct (zero_or_succ N') as "[EN|[N'' EN]]".
    { fexfalso. fapply "E". frewrite "HN'". frewrite "EN".
      frewrite (mul_O_r k). fapply ax_mult_zero. }
    fdestruct (mul_pos (i ⊗ (i ⊕ k)) N') as "[x2 Hx2]".
    { fapply (mul_pos i (i ⊕ k)).
      { fexists i'. frewrite "Ei". frewrite (add_one_l i'). fapply ax_refl. }
      { fexists (i' ⊕ k). frewrite (add_one_l (i' ⊕ k)).
        frewrite "Ei". fapply ax_add_rec. } }
    { fexists N''. frewrite "EN". frewrite (add_one_l N''). fapply ax_refl. }
    fassert (<< (i ⊗ (i ⊕ k)) ⊗ N' == σ x2) as "Ex2".
    { frewrite "Hx2". frewrite (add_one_l x2). fapply ax_refl. }
    fapply (coprime_symmetry (N ⊗ (i ⊕ k) ⊕ one) (N ⊗ i ⊕ one)).
    fsplit.
    { fapply (pos_add_1 (N ⊗ i)). }
    fexists ((i ⊗ i) ⊗ N'). fexists x2.
    fassert (<< N ⊗ i == (i ⊗ k) ⊗ N') as "eqD".
    { frewrite "HN'". frewrite (mul_comm (k ⊗ N') i).
      frewrite <- (mul_assoc i k N'). fapply ax_refl. }
    fassert (<< (N ⊗ k) ⊗ ((i ⊗ i) ⊗ N') == (N ⊗ i) ⊗ ((i ⊗ k) ⊗ N')) as "eqB".
    { frewrite (mul_assoc N k ((i ⊗ i) ⊗ N')).
      frewrite (mul_assoc N i ((i ⊗ k) ⊗ N')).
      fapply ax_mult_congr. fapply ax_refl.
      frewrite <- (mul_assoc k (i ⊗ i) N').
      frewrite <- (mul_assoc i (i ⊗ k) N').
      fapply ax_mult_congr.
      frewrite (mul_comm k (i ⊗ i)). frewrite (mul_assoc i i k). fapply ax_refl.
      fapply ax_refl. }
    fassert (<< (N ⊗ (i ⊕ k) ⊕ one) ⊗ ((i ⊗ i) ⊗ N') ⊕ N ⊗ i
              == (N ⊗ i ⊕ one) ⊗ ((i ⊗ (i ⊕ k)) ⊗ N')) as "KEY".
    { frewrite (mul_add_distr_l i i k).
      frewrite (mul_add_distr_r (i ⊗ i) (i ⊗ k) N').
      frewrite (mul_add_distr_l N i k).
      frewrite (mul_add_distr_r (N ⊗ i ⊕ N ⊗ k) (one) ((i ⊗ i) ⊗ N')).
      frewrite (mul_add_distr_r (N ⊗ i) (N ⊗ k) ((i ⊗ i) ⊗ N')).
      frewrite (mul_add_distr_l (N ⊗ i ⊕ one) ((i ⊗ i) ⊗ N') ((i ⊗ k) ⊗ N')).
      frewrite (mul_add_distr_r (N ⊗ i) (one) ((i ⊗ i) ⊗ N')).
      frewrite (mul_add_distr_r (N ⊗ i) (one) ((i ⊗ k) ⊗ N')).
      frewrite (mul_1_l ((i ⊗ i) ⊗ N')).
      frewrite (mul_1_l ((i ⊗ k) ⊗ N')).
      fassert (<< (((N ⊗ i) ⊗ ((i ⊗ i) ⊗ N') ⊕ (N ⊗ k) ⊗ ((i ⊗ i) ⊗ N')) ⊕ (i ⊗ i) ⊗ N') ⊕ N ⊗ i
                == ((N ⊗ i) ⊗ ((i ⊗ i) ⊗ N') ⊕ (i ⊗ i) ⊗ N') ⊕ ((N ⊗ k) ⊗ ((i ⊗ i) ⊗ N') ⊕ N ⊗ i)) as "SH"
        by fapply add_shuffle.
      frewrite "SH".
      fapply ax_add_congr. fapply ax_refl.
      frewrite "eqB".
      fapply ax_add_congr. fapply ax_refl.
      ctx. }
    fapply (add_cancel_r (N ⊗ i)).
    frewrite "KEY". frewrite "Ex2".
    frewrite (mul_S_r (N ⊗ i ⊕ one) x2).
    frewrite (add_assoc ((N ⊗ i ⊕ one) ⊗ x2) (one) (N ⊗ i)).
    frewrite (add_comm (one) (N ⊗ i)).
    frewrite (add_comm ((N ⊗ i ⊕ one) ⊗ x2) (N ⊗ i ⊕ one)).
    fapply ax_refl.
Qed.

Lemma coprime_sequence : BF ⊢ << ∀' i j n N,
  all_divisors n N → ((i ≺ j) ∧ (j ≤ n)) → coprime (N ⊗ i ⊕ one) (N ⊗ j ⊕ one).
Proof.
  fstart. fintros "i" "j" "n" "N". fintros "H" "[Hij Hjn]".
  fdestruct "H" as "[H1 H2]".
  fdestruct "Hij" as "[m Hm]".
  fassert (<< j == i ⊕ σ m) as "Ej".
  { frewrite "Hm". frewrite (add_S_r i m). fapply ax_add_rec. }
  frewrite "Ej".
  fapply (coprime_neighbour i (σ m) N).
  fapply ("H2" (σ m)).
  fsplit.
  - fexists m. frewrite (add_one_l m). fapply ax_refl.
  - fapply (le_trans (σ m) j n).
    + fexists i. frewrite "Ej". fapply add_comm.
    + ctx.
Qed.

Lemma beta_base : BF ⊢ << ∀' L a b,
  ∃' N, (a ≺ N) ∧ ((b ≺ N) ∧ all_divisors L N).
Proof.
  fstart. fintros "L" "a" "b".
  fdestruct (exists_all_divisors ((σ L ⊗ σ a) ⊗ σ b)) as "[N [[N' H1] H2]]".
  fexists N. fsplit.
  - (* a ≺ N *)
    fapply (lt_of_S_le a N). fapply (divides_leq (σ a) N).
    { fexists N'. ctx. }
    fapply ("H2" (σ a)). fsplit.
    { fexists a. frewrite (add_one_l a). fapply ax_refl. }
    fapply (le_trans (σ a) (σ L ⊗ σ a) ((σ L ⊗ σ a) ⊗ σ b)).
    { fapply (le_mul_l (σ a) (σ L)). fexists L. frewrite (add_one_l L). fapply ax_refl. }
    { fapply (le_mul_r (σ L ⊗ σ a) (σ b)). fexists b. frewrite (add_one_l b). fapply ax_refl. }
  - fsplit.
    + (* b ≺ N *)
      fapply (lt_of_S_le b N). fapply (divides_leq (σ b) N).
      { fexists N'. ctx. }
      fapply ("H2" (σ b)). fsplit.
      { fexists b. frewrite (add_one_l b). fapply ax_refl. }
      fapply (le_mul_l (σ b) (σ L ⊗ σ a)).
      fapply (mul_pos (σ L) (σ a)).
      { fexists L. frewrite (add_one_l L). fapply ax_refl. }
      { fexists a. frewrite (add_one_l a). fapply ax_refl. }
    + (* all_divisors L N *)
      fsplit.
      { fexists N'. ctx. }
      fintros "i" "[Hi HiL]". fapply ("H2" i). fsplit.
      { ctx. }
      fapply (le_trans i L ((σ L ⊗ σ a) ⊗ σ b)).
      { ctx. }
      fapply (le_trans L (σ L) ((σ L ⊗ σ a) ⊗ σ b)).
      { fapply (lt_le L (σ L)). fapply (lt_S_diag L). }
      fapply (le_trans (σ L) (σ L ⊗ σ a) ((σ L ⊗ σ a) ⊗ σ b)).
      { fapply (le_mul_r (σ L) (σ a)). fexists a. frewrite (add_one_l a). fapply ax_refl. }
      { fapply (le_mul_r (σ L ⊗ σ a) (σ b)). fexists b. frewrite (add_one_l b). fapply ax_refl. }
Qed.

End Sets.
