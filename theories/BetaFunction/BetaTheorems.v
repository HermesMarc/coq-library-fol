(** * The three-argument beta function and the top-level results.

    The three-argument [beta] (built from the Cantor pairing), its
    totality, injectivity and coding theorems, the numeral-level
    [beta_meta], and the diagonal theorem [beta_diagonal]. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics Division Coprime Sets Beta Cantor.
From Undecidability.Shared.Libs.DLW.Utils Require Import gcd crt.
From Stdlib Require Import String List Arith Lia.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

(* The [gcd]/[crt] imports enable [Set Implicit Arguments], which would
   silently make the [nat] parameters of the numeral-certificate lemmas
   below implicit.  Turn it back off to keep them explicit. *)
Unset Implicit Arguments.

Open Scope PA_Notation.

Section BetaTheorems.

Variable p : peirce.

Let zero_or_succ := Basics.zero_or_succ p.
Let S_O := Basics.S_O p.
Let Rem_inj := Beta.Rem_inj p.
Let beta_init' := Beta.beta_init' p.
Let beta_surj' := Beta.beta_surj' p.
Let beta_coding' := Beta.beta_coding' p.
Let Cantor_surj1 := Cantor.Cantor_surj1 p.
Let Cantor_surj2 := Cantor.Cantor_surj2 p.
Let Cantor_inj2 := Cantor.Cantor_inj2 p.
(* [Basics.FAeq_BF : incl FAeq BF] instantiates the library's numeral
   homomorphisms ([num_add_homomorphism] / [num_mult_homomorphism]) at
   [Gamma := BF].  We deliberately reference the global lemma inline
   rather than binding it with a section-local [Let]: a [Let]'s
   transparent body (a large [firstorder] proof) would be scanned by
   [fapply]/[ctx]/[firstorder] and blow up every proof in the section. *)

Theorem beta_init : BF ⊢ << ∀' a, ∃' c, beta c zero a.
Proof.
  fstart. fintros "a".
  fdestruct (beta_init' a) as "[X [N H]]".
  fdestruct (Cantor_surj2 X N) as "[c Hc]".
  fexists c. fexists X. fexists N. fsplit. ctx. ctx.
Qed.

Theorem beta_surj : BF ⊢ << ∀' c i, ∃' r, beta c i r.
Proof.
  fstart. fintros "c" "i".
  fdestruct (Cantor_surj1 c) as "[x [n H]]".
  fdestruct (beta_surj' x n i) as "[r Hr]".
  fexists r. fexists x. fexists n. fsplit. ctx. ctx.
Qed.

Theorem beta_inj : BF ⊢ << ∀' c i r1 r2, beta c i r1 → beta c i r2 → (r1 == r2).
Proof.
  fstart. fintros "c" "i" "r1" "r2". fintros "H1" "H2".
  fdestruct "H1" as "[x [n [HC1 HR1]]]".
  fdestruct "H2" as "[x2 [n2 [HC2 HR2]]]".
  fdestruct (Cantor_inj2 c x x2 n n2) as "[Ex En]". { ctx. } { ctx. }
  fapply (Rem_inj x (n ⊗ σ i ⊕ one) r1 r2).
  { ctx. }
  { frewrite "Ex". frewrite "En". ctx. }
Qed.

Theorem beta_coding : BF ⊢ << ∀' N c a, ∃' c',
  (∀' i, (i ≺ N) → ∃' r, beta c i r ∧ beta c' i r) ∧ beta c' N a.
Proof.
  fstart. fintros "N" "c" "a".
  fdestruct (Cantor_surj1 c) as "[x [n Hc]]".
  fdestruct (beta_coding' N x n a) as "[n' [x' [H1 H2]]]".
  fdestruct (Cantor_surj2 x' n') as "[c' Hc']".
  fexists c'. fsplit.
  - fintros "i" "Hi". fdestruct ("H1" i) as "[r [Hr1 Hr2]]". { ctx. }
    fexists r. fsplit.
    + fexists x. fexists n. fsplit. ctx. ctx.
    + fexists x'. fexists n'. fsplit. ctx. ctx.
  - fexists x'. fexists n'. fsplit. ctx. ctx.
Qed.

(** ** Numeral certificates

    Meta-level facts about natural numbers transfer to object-level
    deductions about the corresponding numerals via the [num]
    homomorphism lemmas. *)

Lemma Cantor_num (x y n : nat) :
  (x + y) * S (x + y) + 2 * y = 2 * n ->
  BF ⊢ << Cantor (num x) (num y) (num n).
Proof.
  intros H. fstart.
  assert (E1 := num_add_homomorphism p Basics.FAeq_BF x y).
  frewrite E1.
  assert (E2 := num_mult_homomorphism p Basics.FAeq_BF (x + y) (S (x + y))). cbn [num] in E2.
  frewrite E2.
  assert (E3 := num_mult_homomorphism p Basics.FAeq_BF 2 y). cbn [num] in E3.
  frewrite E3.
  assert (E4 := num_mult_homomorphism p Basics.FAeq_BF 2 n). cbn [num] in E4.
  frewrite E4.
  (* frewrite's internal cbn reduces [2*y] to [y+(y+0)] and [2*n] to
     [n+(n+0)], so combine the reduced numeral summands and finish with
     [lia] using [H]. *)
  assert (E5 := num_add_homomorphism p Basics.FAeq_BF ((x + y) * S (x + y)) (y + (y + 0))).
  frewrite E5.
  assert (HE : (x + y) * S (x + y) + (y + (y + 0)) = n + (n + 0)) by lia.
  rewrite HE. fapply ax_refl.
Qed.

Lemma cantor_pair_ex (x y : nat) :
  exists n, (x + y) * S (x + y) + 2 * y = 2 * n.
Proof.
  enough (forall k : nat, exists m, k * S k = 2 * m) as He.
  { destruct (He (x + y)) as [m Hm]. exists (m + y). lia. }
  intros k. induction k as [|k [m Hm]].
  - exists 0. lia.
  - exists (m + S k). nia.
Qed.

Corollary beta_meta (N : nat) (f : nat -> nat) :
  exists c, forall i, i < S N -> BF ⊢ << beta (num c) (num i) (num (f i)).
Proof.
  destruct (godel_beta_fun_inv (S N) f) as (a & b & Hab).
  destruct (cantor_pair_ex a b) as [c Hc].
  exists c. intros i Hi.
  assert (BB : exists q, a = q * (b * S i + 1) + f i /\ f i < b * S i + 1).
  { rewrite (Hab i Hi). unfold godel_beta.
    exists (div a (S (S i * b))).
    replace (b * S i + 1) with (S (S i * b)) by lia.
    split.
    + apply div_rem_spec1.
    + apply div_rem_spec2. lia. }
  destruct BB as (q & Hq & Hr).
  fstart. fexists (num a). fexists (num b). fsplit.
  (* [fexists] leaves each closed numeral wrapped in the witness
     substitution; [num_subst] strips it so the homomorphism lemmas
     match. *)
  - assert (CN := Cantor_num a b c Hc). rewrite !num_subst. fapply CN.
  - fexists (num q). rewrite !num_subst. fsplit.
    + assert (E1 := num_mult_homomorphism p Basics.FAeq_BF b (S i)). cbn [num] in E1.
      frewrite E1.
      assert (E2 := num_add_homomorphism p Basics.FAeq_BF (b * S i) 1). cbn [num] in E2.
      frewrite E2.
      assert (E3 := num_mult_homomorphism p Basics.FAeq_BF q (b * S i + 1)).
      frewrite E3.
      assert (E4 := num_add_homomorphism p Basics.FAeq_BF (q * (b * S i + 1)) (f i)).
      frewrite E4.
      rewrite <- Hq. fapply ax_refl.
    + fexists (num (b * S i + 1 - f i - 1)). rewrite !num_subst.
      assert (E1 := num_mult_homomorphism p Basics.FAeq_BF b (S i)). cbn [num] in E1.
      frewrite E1.
      assert (E2 := num_add_homomorphism p Basics.FAeq_BF (b * S i) 1). cbn [num] in E2.
      frewrite E2.
      (* [≺] is now [PAlt]: the goal is [modulus == σ (num (f i)) ⊕ k], so
         the successor sits on [f i] rather than on the witness. *)
      assert (E3 := num_add_homomorphism p Basics.FAeq_BF (S (f i)) (b * S i + 1 - f i - 1)).
      cbn [num] in E3.
      frewrite E3.
      (* [cbn] has already pushed the successor outwards, so what is left is
         two [nat]-level identities plus [num (S x) = σ (num x)]. *)
      replace (f i + (b * S i + 1 - f i - 1)) with (b * S i) by lia.
      replace (b * S i + 1) with (S (b * S i)) by lia.
      cbn [num]. fapply ax_refl.
Qed.

(*  Is there a code (i.e. sequence) which tells us exactly when
    the i-th sequence is non-zero at the i-th position? NO!  *)
Corollary beta_diagonal : BF ⊢ << ¬ (∃' c, ∀' i, beta c i zero ↔ (∃' x, beta i i (σ x))).
Proof.
  fstart. fintros "H". fdestruct "H" as "[c Hc]".
  fdestruct ("Hc" c) as "[H1 H2]".
  fdestruct (beta_surj c c) as "[r Hr]".
  fdestruct "Hr" as "[X [N [HC HRem]]]".
  fdestruct "HRem" as "[q [Hq Hlt]]".
  fdestruct (zero_or_succ r) as "[E|[n E]]".
  - (* r = 0: the equivalence produces a successor value at (c,c) *)
    fdestruct "H1" as "[x Hx]".
    { fexists X. fexists N. fsplit. ctx. fexists q. fsplit.
      { feapply ax_trans. fapply "Hq". fapply ax_add_congr. fapply ax_refl. ctx. }
      { fdestruct "Hlt" as "[k Hk]". fexists k.
        frewrite "Hk". frewrite "E". fapply ax_refl. } }
    fdestruct "Hx" as "[X2 [N2 [HC2 HRem2]]]".
    fdestruct (Cantor_inj2 c X X2 N N2) as "[EX EN]". { ctx. } { ctx. }
    fapply (S_O x).
    feapply ax_trans. feapply ax_sym.
    fapply (Rem_inj X (N ⊗ σ c ⊕ one) r (σ x)).
    { fexists q. fsplit. ctx. ctx. }
    { frewrite "EX". frewrite "EN". ctx. }
    fapply "E".
  - (* r = S n: the equivalence forces value 0 at (c,c) *)
    fdestruct "H2" as "[X2 [N2 [HC2 HRem2]]]".
    { fexists n. fexists X. fexists N. fsplit. ctx. fexists q. fsplit.
      { feapply ax_trans. fapply "Hq". fapply ax_add_congr. fapply ax_refl. ctx. }
      { fdestruct "Hlt" as "[k Hk]". fexists k.
        frewrite "Hk". frewrite "E". fapply ax_refl. } }
    fdestruct (Cantor_inj2 c X X2 N N2) as "[EX EN]". { ctx. } { ctx. }
    fapply (S_O n).
    feapply ax_trans. feapply ax_sym. fapply "E".
    fapply (Rem_inj X (N ⊗ σ c ⊕ one) r zero).
    { fexists q. fsplit. ctx. ctx. }
    { frewrite "EX". frewrite "EN". ctx. }
Qed.

End BetaTheorems.
