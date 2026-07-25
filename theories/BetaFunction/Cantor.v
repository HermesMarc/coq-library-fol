(** * The Cantor pairing relation, object-level.

    The definitions [Cantor] and [Next] live in [Basics.v]. *)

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

Section Cantor.

Variable p : peirce.

Let add_O_r := Basics.add_O_r p.
Let add_S_r := Basics.add_S_r p.
Let add_assoc := Basics.add_assoc p.
Let add_eq_O := Basics.add_eq_O p.
Let add_cancel_r := Basics.add_cancel_r p.
Let mul_O_r := Basics.mul_O_r p.
Let mul_eq_O := Basics.mul_eq_O p.
Let mul_2_S := Basics.mul_2_S p.
Let mul_S_SS := Basics.mul_S_SS p.
Let mul_2_inj := Basics.mul_2_inj p.
Let mul_add_distr_l := Basics.mul_add_distr_l p.
Let zero_or_succ := Basics.zero_or_succ p.
Let S_O := Basics.S_O p.

Fact C01 : BF ⊢ << ∀' n, Cantor zero zero n ↔ (n == zero).
Proof.
  fstart. fintros "n". fsplit.
  - fintros "H". fdestruct (mul_eq_O (two) n) as "[E2|En]".
    { feapply ax_trans. feapply ax_sym. fapply "H".
      frewrite (ax_add_zero zero). frewrite (ax_mult_zero (one)).
      frewrite (mul_O_r (two)). fapply ax_add_zero. }
    + fexfalso. fapply (S_O (one)). ctx.
    + ctx.
  - fintros "H". frewrite "H".
    frewrite (ax_add_zero zero). frewrite (ax_mult_zero (one)).
    frewrite (ax_add_zero (two ⊗ zero)). fapply ax_refl.
Qed.

Fact C02 : BF ⊢ << ∀' x y, Cantor x y zero ↔ ((x == zero) ∧ (y == zero)).
Proof.
  fstart. fintros "x" "y". fsplit.
  - fintros "H".
    fassert (<< (x ⊕ y) ⊗ σ (x ⊕ y) ⊕ two ⊗ y == zero) as "H0".
    { feapply ax_trans. fapply "H". fapply (mul_O_r (two)). }
    fdestruct (add_eq_O ((x ⊕ y) ⊗ σ (x ⊕ y)) (two ⊗ y)) as "[H1 H2]".
    { ctx. }
    fdestruct (mul_eq_O (x ⊕ y) (σ (x ⊕ y))) as "[E1|E1]".
    { ctx. }
    + fdestruct (add_eq_O x y) as "[Ex Ey]". { ctx. }
      fsplit. ctx. ctx.
    + fexfalso. fapply (S_O (x ⊕ y)). ctx.
  - fintros "[Ex Ey]". frewrite "Ex". frewrite "Ey".
    frewrite (ax_add_zero zero). frewrite (ax_mult_zero (one)).
    frewrite (ax_add_zero (two ⊗ zero)). fapply ax_refl.
Qed.

Fact C1 : BF ⊢ << ∀' y n, Cantor zero y n ↔ Cantor (σ y) zero (σ n).
Proof.
  fstart. fintros "y" "n".
  frewrite (ax_add_zero y).
  frewrite (add_O_r (σ y)).
  frewrite (mul_O_r (two)).
  frewrite (add_O_r (σ y ⊗ σ (σ y))).
  frewrite (mul_S_SS y).
  frewrite (mul_2_S n).
  fsplit.
  - fintros "H". frewrite "H". fapply ax_refl.
  - fintros "H".
    fapply (add_cancel_r (two) (y ⊗ σ y ⊕ two ⊗ y) (two ⊗ n)).
    ctx.
Qed.

Fact C2 : BF ⊢ << ∀' x y n, Cantor (σ x) y n ↔ Cantor x (σ y) (σ n).
Proof.
  fstart. fintros "x" "y" "n".
  frewrite (ax_add_rec y x).
  frewrite (add_S_r x y).
  frewrite (mul_2_S y).
  frewrite (mul_2_S n).
  frewrite <- (add_assoc (σ (x ⊕ y) ⊗ σ (σ (x ⊕ y))) (two ⊗ y) (two)).
  fsplit.
  - fintros "H". frewrite "H". fapply ax_refl.
  - fintros "H".
    fapply (add_cancel_r (two) (σ (x ⊕ y) ⊗ σ (σ (x ⊕ y)) ⊕ two ⊗ y) (two ⊗ n)).
    ctx.
Qed.

Lemma Code_Next : BF ⊢ << ∀' x y u v n,
  Next x y u v → (Cantor x y n ↔ Cantor u v (σ n)).
Proof.
  fstart. fintros "x" "y" "u" "v" "n". fintros "HN".
  fdestruct "HN" as "[H0 Hpos]".
  fdestruct (zero_or_succ x) as "[E|[x' E]]".
  - fdestruct "H0" as "[Hu Hv]". { ctx. }
    frewrite "E". frewrite "Hu". frewrite "Hv".
    fapply (C1 y n).
  - fdestruct "Hpos" as "[Hu Hv]".
    { fintros "HX". fapply (S_O x'). frewrite <- "E". ctx. }
    fassert (<< u == x') as "Eu".
    { fapply ax_succ_inj. frewrite <- "E". ctx. }
    frewrite "E". frewrite "Eu". frewrite "Hv".
    fapply (C2 x' y n).
Qed.

Fact Next_O : BF ⊢ << ∀' y, Next zero y (σ y) zero.
Proof.
  fstart. fintros "y". fsplit.
  - fintros "?". fsplit. fapply ax_refl. fapply ax_refl.
  - fintros "H". fexfalso. fapply "H". fapply ax_refl.
Qed.

Fact Next_S : BF ⊢ << ∀' x y, Next (σ x) y x (σ y).
Proof.
  fstart. fintros "x" "y". fsplit.
  - fintros "H". fexfalso. fapply (S_O x). ctx.
  - fintros "?". fsplit. fapply ax_refl. fapply ax_refl.
Qed.

Lemma Zero_or_Next : BF ⊢ << ∀' u v,
  ((u == zero) ∧ (v == zero)) ∨ (∃' x y, Next x y u v).
Proof.
  fstart. fintros "u" "v". fdestruct (zero_or_succ v) as "[Ev|[v' Ev]]".
  - fdestruct (zero_or_succ u) as "[Eu|[u' Eu]]".
    + fleft. fsplit. ctx. ctx.
    + fright. fexists zero. fexists u'. frewrite "Eu". frewrite "Ev".
      fapply (Next_O u').
  - fright. fexists (σ u). fexists v'. frewrite "Ev".
    fapply (Next_S u v').
Qed.

Lemma Next_inj : BF ⊢ << ∀' x y u v u' v',
  Next x y u v → Next x y u' v' → ((u == u') ∧ (v == v')).
Proof.
  fstart. fintros "x" "y" "u" "v". fintros "u'" "v'" "H1" "H2".
  fdestruct "H1" as "[H10 H1p]". fdestruct "H2" as "[H20 H2p]".
  fdestruct (zero_or_succ x) as "[E|[x' E]]".
  - fdestruct "H10" as "[Hu Hv]". { ctx. }
    fdestruct "H20" as "[Hu' Hv']". { ctx. }
    fsplit.
    + frewrite "Hu". feapply ax_sym. ctx.
    + frewrite "Hv". feapply ax_sym. ctx.
  - fdestruct "H1p" as "[Hu Hv]".
    { fintros "HX". fapply (S_O x'). frewrite <- "E". ctx. }
    fdestruct "H2p" as "[Hu' Hv']".
    { fintros "HX". fapply (S_O x'). frewrite <- "E". ctx. }
    fsplit.
    + fapply ax_succ_inj. feapply ax_trans. fapply "Hu". feapply ax_sym. ctx.
    + frewrite "Hv". feapply ax_sym. ctx.
Qed.

Theorem Cantor_inj1 : BF ⊢ << ∀' x y n n',
  Cantor x y n → Cantor x y n' → (n == n').
Proof.
  fstart. fintros "x" "y" "n" "n'". fintros "H1" "H2".
  fapply (mul_2_inj n n').
  feapply ax_trans. feapply ax_sym. fapply "H1". fapply "H2".
Qed.

Theorem Cantor_inj2 : BF ⊢ << ∀' n x x' y y',
  Cantor x y n → Cantor x' y' n → ((x == x') ∧ (y == y')).
Proof.
  fstart. fapply ((ax_induction (<< Free n, ∀' x x' y y',
    Cantor x y n → Cantor x' y' n → ((x == x') ∧ (y == y'))))).
  - fintros "u" "u'" "v" "v'". fintros "H1" "H2".
    fdestruct (C02 u v) as "[C1a C1b]".
    fdestruct (C02 u' v') as "[C2a C2b]".
    fdestruct "C1a" as "[Eu Ev]". { ctx. }
    fdestruct "C2a" as "[Eu' Ev']". { ctx. }
    fsplit.
    + frewrite "Eu". feapply ax_sym. ctx.
    + frewrite "Ev". feapply ax_sym. ctx.
  - fintros "n" "IH" "u" "u'". fintros "v" "v'".
    fdestruct (Zero_or_Next u v) as "[[Eu Ev]|[x [y HNx]]]".
    + frewrite "Eu". frewrite "Ev". fintros "H1" "H2". fexfalso.
      fdestruct (C01 (σ n)) as "[C1a C1b]".
      fapply (S_O n). fapply "C1a". ctx.
    + fdestruct (Zero_or_Next u' v') as "[[Eu' Ev']|[x' [y' HNx']]]".
      * frewrite "Eu'". frewrite "Ev'". fintros "H1" "H2". fexfalso.
        fdestruct (C01 (σ n)) as "[C1a C1b]".
        fapply (S_O n). fapply "C1a". ctx.
      * fintros "H1" "H2".
        fdestruct (Code_Next x y u v n) as "[CN1 CN2]". { ctx. }
        fdestruct (Code_Next x' y' u' v' n) as "[CN1' CN2']". { ctx. }
        fdestruct ("IH" x x' y y') as "[Ex Ey]".
        { fapply "CN2". ctx. }
        { fapply "CN2'". ctx. }
        fdestruct (Next_inj x y u v u' v') as "[Gu Gv]".
        { ctx. }
        { frewrite "Ex". frewrite "Ey". ctx. }
        fsplit. ctx. ctx.
Qed.

Lemma Next_total : BF ⊢ << ∀' x y, ∃' u v, Next x y u v.
Proof.
  fstart. fintros "x" "y". fdestruct (zero_or_succ x) as "[E|[x' E]]".
  - fexists (σ y). fexists zero. frewrite "E". fapply (Next_O y).
  - fexists x'. fexists (σ y). frewrite "E". fapply (Next_S x' y).
Qed.

Theorem Cantor_surj1 : BF ⊢ << ∀' n, ∃' x y, Cantor x y n.
Proof.
  fstart. fapply ((ax_induction (<< Free n, ∃' x y, Cantor x y n))).
  - fexists zero. fexists zero.
    frewrite (ax_add_zero zero). frewrite (ax_mult_zero (one)).
    frewrite (ax_add_zero (two ⊗ zero)). fapply ax_refl.
  - fintros "n" "IH". fdestruct "IH" as "[x [y IH]]".
    fdestruct (Next_total x y) as "[u [v HN]]".
    fexists u. fexists v.
    fdestruct (Code_Next x y u v n) as "[CN1 CN2]". { ctx. }
    fapply "CN1". ctx.
Qed.

Lemma even_consec : BF ⊢ << ∀' k, ∃' m, k ⊗ σ k == two ⊗ m.
Proof.
  fstart. fapply ((ax_induction (<< Free k, ∃' m, k ⊗ σ k == two ⊗ m))).
  - fexists zero. frewrite (ax_mult_zero (one)).
    frewrite (mul_O_r (two)). fapply ax_refl.
  - fintros "k" "IH". fdestruct "IH" as "[m IH]".
    fexists (m ⊕ σ k).
    frewrite (mul_S_SS k).
    frewrite "IH".
    frewrite (mul_add_distr_l (two) m (σ k)).
    frewrite (mul_2_S k).
    frewrite (add_assoc (two ⊗ m) (two ⊗ k) (two)).
    fapply ax_refl.
Qed.

Theorem Cantor_surj2 : BF ⊢ << ∀' x y, ∃' n, Cantor x y n.
Proof.
  fstart. fintros "x" "y".
  fdestruct (even_consec (x ⊕ y)) as "[m Hm]".
  fexists (m ⊕ y).
  frewrite "Hm".
  frewrite (mul_add_distr_l (two) m y).
  fapply ax_refl.
Qed.

End Cantor.
