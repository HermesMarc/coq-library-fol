(** * The two-argument beta function and the Chinese Remainder Theorem.

    The definitions [Rem], [modulus], [beta'] and [target] live in
    [Basics.v]. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics Division Coprime Sets.
From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Open Scope PA_Notation.

Section Beta.

Variable p : peirce.

Let add_O_r := Basics.add_O_r p.
Let add_S_r := Basics.add_S_r p.
Let add_S_l := Basics.add_S_l p.
Let add_comm := Basics.add_comm p.
Let add_assoc := Basics.add_assoc p.
Let mul_O_r := Basics.mul_O_r p.
Let mul_1_l := Basics.mul_1_l p.
Let mul_1_r := Basics.mul_1_r p.
Let mul_comm := Basics.mul_comm p.
Let mul_assoc := Basics.mul_assoc p.
Let mul_add_distr_l := Basics.mul_add_distr_l p.
Let mul_add_distr_r := Basics.mul_add_distr_r p.
Let zero_or_succ := Basics.zero_or_succ p.
Let add_eq_O := Basics.add_eq_O p.
Let pos_add_1 := Basics.pos_add_1 p.
Let lt_le := Basics.lt_le p.
Let lt_trans := Basics.lt_trans p.
Let lt_irrefl := Basics.lt_irrefl p.
Let le_lt_absurd := Basics.le_lt_absurd p.
Let le_trans := Basics.le_trans p.
Let lt_le_trans := Basics.lt_le_trans p.
Let le_lt_trans := Basics.le_lt_trans p.
Let le_mul_r := Basics.le_mul_r p.
Let le_add_r := Basics.le_add_r p.
Let lt_S_mono := Basics.lt_S_mono p.
Let lt_le_S := Basics.lt_le_S p.
Let le_lt_S := Basics.le_lt_S p.
Let trichotomy := Basics.trichotomy p.
Let Euclid := Division.Euclid p.
Let Euclid_unique := Division.Euclid_unique p.
Let divides_transitivity := Division.divides_transitivity p.
Let coprime_symmetry := Coprime.coprime_symmetry p.
Let coprime_product := Coprime.coprime_product p.
Let coprime_sequence := Sets.coprime_sequence p.
Let beta_base := Sets.beta_base p.

Lemma beta_surj' : BF ⊢ << ∀' X N i, ∃' r, beta' X N i r.
Proof.
  fstart. fintros "X" "N" "i".
  fdestruct (Euclid (N ⊗ σ i ⊕ one) X) as "[q [r [HE [Hfw Hbw]]]]".
  fexists r. fexists q. fsplit.
  - ctx.
  - fapply "Hfw". fapply (pos_add_1 (N ⊗ σ i)).
Qed.

Lemma beta_init' : BF ⊢ << ∀' a, ∃' X N, beta' X N zero a.
Proof.
  fstart. fintros "a". fexists a. fexists a. fexists zero. fsplit.
  - frewrite (ax_mult_zero (a ⊗ one ⊕ one)). frewrite (ax_add_zero a).
    fapply ax_refl.
  - fexists zero. frewrite (mul_1_r a). frewrite (add_O_r (σ a)).
    frewrite (add_S_r a zero). fapply ax_succ_congr. fapply add_O_r.
Qed.

Lemma Rem_inj : BF ⊢ << ∀' x d r1 r2, Rem x d r1 → Rem x d r2 → (r1 == r2).
Proof.
  fstart. fintros "x" "d" "r1" "r2". fintros "HR1" "HR2".
  fdestruct "HR1" as "[q1 [E1 H1]]". fdestruct "HR2" as "[q2 [E2 H2]]".
  fdestruct (Euclid_unique d q1 r1 q2 r2) as "[Hq Hr]".
  { ctx. }
  { ctx. }
  { feapply ax_trans. feapply ax_sym. fapply "E1". fapply "E2". }
  ctx.
Qed.

Fact beta_bound' : BF ⊢ << ∀' X N i r, beta' X N i r → (r ≤ X).
Proof.
  fstart. fintros "X" "N" "i" "r" "H". fdestruct "H" as "[q [Hq Hr]]".
  fexists (q ⊗ (N ⊗ σ i ⊕ one)). frewrite "Hq". fapply add_comm.
Qed.

(* Adding a multiple of the modulus (indeed of any multiple [m] of [d])
   leaves the remainder unchanged. *)
Lemma rem_add_mult : BF ⊢ << ∀' x d r m, (d <d m) → Rem x d r → Rem (x ⊕ m) d r.
Proof.
  fstart. fintros "x" "d" "r" "m" "H1". fintros "H2".
  fdestruct "H1" as "[m' Hm]". fdestruct "H2" as "[q [Hq Hr]]".
  fexists (q ⊕ m'). fsplit.
  - frewrite "Hq". frewrite "Hm".
    frewrite (mul_add_distr_r q m' d).
    frewrite (mul_comm d m').
    frewrite (add_assoc (q ⊗ d) r (m' ⊗ d)).
    frewrite (add_assoc (q ⊗ d) (m' ⊗ d) r).
    fapply ax_add_congr. fapply ax_refl. fapply add_comm.
  - ctx.
Qed.

(* One CRT gluing step: since [w] is invertible mod [P+1], we can add a
   multiple of [w] to [x] to force any chosen remainder [a] mod [P+1]. *)
Lemma crt_extend : BF ⊢ << ∀' x w P a,
  coprime w (P ⊕ one) → (a ≺ P ⊕ one) →
  ∃' t, Rem (x ⊕ w ⊗ t) (P ⊕ one) a.
Proof.
  fstart. fintros "x" "w" "P" "a". fintros "H1" "Ha".
  fdestruct "H1" as "[Hpos [u [k Hu]]]".
  fexists (u ⊗ (x ⊗ P ⊕ a)). fexists (x ⊕ k ⊗ (x ⊗ P ⊕ a)). fsplit.
  - frewrite <- (mul_assoc w u (x ⊗ P ⊕ a)).
    frewrite "Hu".
    frewrite (mul_add_distr_r ((P ⊕ one) ⊗ k) (one) (x ⊗ P ⊕ a)).
    frewrite (mul_1_l (x ⊗ P ⊕ a)).
    frewrite (mul_assoc (P ⊕ one) k (x ⊗ P ⊕ a)).
    frewrite (mul_comm (P ⊕ one) (k ⊗ (x ⊗ P ⊕ a))).
    frewrite (mul_add_distr_r x (k ⊗ (x ⊗ P ⊕ a)) (P ⊕ one)).
    frewrite (add_comm ((k ⊗ (x ⊗ P ⊕ a)) ⊗ (P ⊕ one)) (x ⊗ P ⊕ a)).
    frewrite <- (add_assoc x (x ⊗ P ⊕ a) ((k ⊗ (x ⊗ P ⊕ a)) ⊗ (P ⊕ one))).
    frewrite (add_assoc (x ⊗ (P ⊕ one)) ((k ⊗ (x ⊗ P ⊕ a)) ⊗ (P ⊕ one)) a).
    frewrite (add_comm ((k ⊗ (x ⊗ P ⊕ a)) ⊗ (P ⊕ one)) a).
    frewrite <- (add_assoc (x ⊗ (P ⊕ one)) a ((k ⊗ (x ⊗ P ⊕ a)) ⊗ (P ⊕ one))).
    fapply ax_add_congr.
    + frewrite (mul_add_distr_l x P (one)). frewrite (mul_1_r x).
      frewrite <- (add_assoc x (x ⊗ P) a).
      fapply ax_add_congr. fapply add_comm. fapply ax_refl.
    + fapply ax_refl.
  - ctx.
Qed.

(* A number [D] divisible by every modulus [N'ᵢ] (i ≤ L) and coprime
   to [e], built as their product. *)
Lemma coprime_prod : BF ⊢ << ∀' N' e L,
  (∀' i, (i ≤ L) → coprime e (modulus N' i)) →
  ∃' D, (∀' i, (i ≤ L) → (modulus N' i <d D)) ∧ coprime e D.
Proof.
  fstart. fintros "u" "e".
  fapply ((<< ∀' N' e, ax_induction (<< Free N' e L,
    (∀' i, (i ≤ L) → coprime e (modulus N' i)) →
    ∃' D, (∀' i, (i ≤ L) → (modulus N' i <d D)) ∧ coprime e D))).
  - fintros "Hcop". fexists (u ⊗ one ⊕ one). fsplit.
    + fintros "i" "Hi". fdestruct "Hi" as "[k Hk]".
      fdestruct (add_eq_O i k) as "[Ei Ek]". { fapply ax_sym. ctx. }
      fexists (one). frewrite "Ei".
      frewrite (mul_1_r (u ⊗ one ⊕ one)). fapply ax_refl.
    + fapply ("Hcop" zero). fexists zero. fapply ax_sym. fapply ax_add_zero.
  - fintros "L" "IH" "Hcop".
    fdestruct "IH" as "[D [Hdvd HcD]]".
    { fintros "i" "Hi". fapply ("Hcop" i). fdestruct "Hi" as "[k Hk]".
      fexists (σ k). frewrite (add_S_r i k). fapply ax_succ_congr. ctx. }
    fexists (D ⊗ (u ⊗ σ (σ L) ⊕ one)). fsplit.
    + fintros "i" "Hi". fdestruct "Hi" as "[k Hk]".
      fdestruct (zero_or_succ k) as "[E|[k' E]]".
      * fassert (<< i == σ L) as "Ei".
        { frewrite "Hk". frewrite "E". fapply ax_sym. fapply (add_O_r i). }
        fexists D. frewrite "Ei". fapply (mul_comm D (u ⊗ σ (σ L) ⊕ one)).
      * fapply (divides_transitivity D (u ⊗ σ i ⊕ one) (D ⊗ (u ⊗ σ (σ L) ⊕ one))).
        { fapply ("Hdvd" i). fexists k'. fapply ax_succ_inj.
          frewrite "Hk". frewrite "E". fapply add_S_r. }
        { fexists (u ⊗ σ (σ L) ⊕ one). fapply ax_refl. }
    + fapply (coprime_product e D (u ⊗ σ (σ L) ⊕ one)).
      { ctx. }
      { fapply ("Hcop" (σ L)). fexists zero. fapply ax_sym. fapply (add_O_r (σ L)). }
Qed.

(* Chinese Remainder Theorem, specialised to the beta-coding situation.
   The induction generalises the top value [a]. *)
Lemma CRT : BF ⊢ << ∀' X N N' L a,
  (∀' i, (i ≤ L) → ∃' r, (r ≺ modulus N' i) ∧ target X N a L i r) →
  (∀' i j, ((i ≺ j) ∧ (j ≤ L)) → coprime (modulus N' i) (modulus N' j)) →
  ∃' X', ∀' i, (i ≤ L) → ∃' r, beta' X' N' i r ∧ target X N a L i r.
Proof.
  fstart. fintros "X" "N" "u".
  fapply ((<< ∀' X N N', ax_induction (<< Free X N N' L, ∀' a,
    (∀' i, (i ≤ L) → ∃' r, (r ≺ modulus N' i) ∧ target X N a L i r) →
    (∀' i j, ((i ≺ j) ∧ (j ≤ L)) → coprime (modulus N' i) (modulus N' j)) →
    ∃' X', ∀' i, (i ≤ L) → ∃' r, beta' X' N' i r ∧ target X N a L i r))).
  - (* base case: L = 0 *)
    fintros "a" "Hres" "Hcop".
    fdestruct ("Hres" zero) as "[r [Hr HQ]]".
    { fexists zero. fapply ax_sym. fapply ax_add_zero. }
    fexists r. fintros "i" "Hi". fdestruct "Hi" as "[k Hk]".
    fdestruct (add_eq_O i k) as "[Ei Ek]". { fapply ax_sym. ctx. }
    frewrite "Ei".
    fexists r. fsplit.
    + fexists zero. fsplit.
      * frewrite (ax_mult_zero (u ⊗ one ⊕ one)). frewrite (ax_add_zero r).
        fapply ax_refl.
      * ctx.
    + ctx.
  - (* step case *)
    fintros "L" "IH" "a" "Hres" "Hcop".
    fcopy "Hres" as "HresL".
    fdestruct ("HresL" L) as "[aL [HaLlt [HaLbeta HaLeq]]]".
    { fexists (one). frewrite (add_S_r L zero). frewrite (add_O_r L).
      fapply ax_refl. }
    fdestruct ("IH" aL) as "[x0 Hx0]".
    { (* the residues below the cut-off, with top value aL *)
      fintros "i" "Hi".
      fdestruct (trichotomy i L) as "[Hlt|[Heq|Hgt]]".
      - fdestruct ("Hres" i) as "[r [Hr [Htar1 Htar2]]]".
        { fapply (le_trans i L (σ L)). fapply (lt_le i L). ctx.
          fexists (one). frewrite (add_S_r L zero). frewrite (add_O_r L).
          fapply ax_refl. }
        fexists r. fsplit. { ctx. } fsplit.
        + fintros "?". fapply "Htar1". fapply (lt_trans i L (σ L)). ctx.
          fexists zero. fapply ax_sym. fapply add_O_r.
        + fintros "HeqL". fexfalso. fapply (le_lt_absurd i L).
          { fexists zero. frewrite "HeqL". fapply ax_sym. fapply (add_O_r L). }
          { ctx. }
      - fexists aL. fsplit.
        { frewrite "Heq". ctx. }
        fsplit.
        + fintros "HiL". fexfalso. fapply (le_lt_absurd i L).
          { fexists zero. frewrite "Heq". fapply ax_sym. fapply (add_O_r L). }
          { ctx. }
        + fintros "?". fapply ax_refl.
      - fexfalso. fapply (le_lt_absurd L i). ctx. ctx. }
    { (* coprimality below the cut-off *)
      fintros "i" "j" "[Hij HjL]". fapply ("Hcop" i j). fsplit. ctx.
      fapply (le_trans j L (σ L)). ctx.
      fexists (one). frewrite (add_S_r L zero). frewrite (add_O_r L).
      fapply ax_refl. }
    fdestruct (coprime_prod u (u ⊗ σ (σ L) ⊕ one) L) as "[D [HDdvd HDcop]]".
    { fintros "i" "Hi".
      fapply (coprime_symmetry (u ⊗ σ i ⊕ one) (u ⊗ σ (σ L) ⊕ one)).
      fapply ("Hcop" i (σ L)). fsplit.
      { fapply (le_lt_S i L). ctx. }
      { fexists zero. fapply ax_sym. fapply (add_O_r (σ L)). } }
    fdestruct ("Hres" (σ L)) as "[aSL [HaSLlt [HaSLtar1 HaSLtar2]]]".
    { fexists zero. fapply ax_sym. fapply (add_O_r (σ L)). }
    fassert (<< aSL == a) as "EaSL". { fapply "HaSLtar2". fapply ax_refl. }
    fdestruct (crt_extend x0 D (u ⊗ σ (σ L)) a) as "[t Ht]".
    { fapply (coprime_symmetry (u ⊗ σ (σ L) ⊕ one) D). ctx. }
    { frewrite <- "EaSL". ctx. }
    fexists (x0 ⊕ D ⊗ t). fintros "i" "Hi". fdestruct "Hi" as "[ki Hki]".
    fdestruct (zero_or_succ ki) as "[E|[ki' E]]".
    + (* i = S L: the top position gets the new value a *)
      fassert (<< i == σ L) as "Ei".
      { frewrite "Hki". frewrite "E". fapply ax_sym. fapply (add_O_r i). }
      frewrite "Ei".
      fexists a. fsplit.
      { ctx. }
      fsplit.
      { fintros "HSL". fexfalso. fapply (lt_irrefl (σ L)). ctx. }
      { fintros "?". fapply ax_refl. }
    + (* i ≤ L: the value is preserved from x0 *)
      fassert (<< L == i ⊕ ki') as "HiL'".
      { fapply ax_succ_inj. frewrite "Hki". frewrite "E". fapply add_S_r. }
      fdestruct ("Hx0" i) as "[r [Hrem [HQ1 HQ2]]]".
      { fexists ki'. ctx. }
      fexists r. fsplit.
      { fapply (rem_add_mult x0 (u ⊗ σ i ⊕ one) r (D ⊗ t)).
        { fapply (divides_transitivity D (u ⊗ σ i ⊕ one) (D ⊗ t)).
          { fapply ("HDdvd" i). fexists ki'. ctx. }
          { fexists t. fapply ax_refl. } }
        { ctx. } }
      fsplit.
      { fintros "?".
        fdestruct (trichotomy i L) as "[Hlt|[Heq|Hgt]]".
        - fapply "HQ1". ctx.
        - frewrite "Heq".
          fassert (<< r == aL) as "Er". { fapply "HQ2". ctx. }
          frewrite "Er".
          fapply "HaLbeta". fexists zero. fapply ax_sym. fapply add_O_r.
        - fexfalso. fapply (le_lt_absurd L i). { fexists ki'. ctx. } { ctx. } }
      { fintros "HiSL". fexfalso. fapply (le_lt_absurd L (σ L)).
        { fexists ki'. frewrite <- "HiSL". ctx. }
        { fexists zero. fapply ax_sym. fapply add_O_r. } }
Qed.

Theorem beta_coding' : BF ⊢ << ∀' L X N a, ∃' N' X',
  (∀' i, (i ≺ L) → ∃' r, beta' X N i r ∧ beta' X' N' i r) ∧ beta' X' N' L a.
Proof.
  fstart. fintros "L" "X" "N" "a".
  fdestruct (beta_base (σ L) X a) as "[u [HX [Ha HAD]]]".
  fdestruct (CRT X N u L a) as "[X' HX']".
  { (* the residue family *)
    fintros "i" "Hi".
    fdestruct (trichotomy i L) as "[Hlt|[Heq|Hgt]]".
    - fdestruct (beta_surj' X N i) as "[r Hr]".
      fexists r. fsplit.
      { fapply (lt_le_trans r u (u ⊗ σ i ⊕ one)).
        { fapply (le_lt_trans r X u). fapply (beta_bound' X N i r). ctx. ctx. }
        { fapply (le_trans u (u ⊗ σ i) (u ⊗ σ i ⊕ one)).
          { fapply (le_mul_r u (σ i)). fexists i. frewrite (add_one_l i). fapply ax_refl. }
          { fapply (le_add_r (u ⊗ σ i) (one)). } } }
      fsplit.
      { fintros "?". ctx. }
      { fintros "HeqL". fexfalso. fapply (le_lt_absurd i L).
        { fexists zero. frewrite "HeqL". fapply ax_sym. fapply (add_O_r L). }
        { ctx. } }
    - fexists a. fsplit.
      { frewrite "Heq".
        fapply (lt_le_trans a u (u ⊗ σ L ⊕ one)).
        { ctx. }
        { fapply (le_trans u (u ⊗ σ L) (u ⊗ σ L ⊕ one)).
          { fapply (le_mul_r u (σ L)). fexists L. frewrite (add_one_l L). fapply ax_refl. }
          { fapply (le_add_r (u ⊗ σ L) (one)). } } }
      fsplit.
      { fintros "HL". fexfalso. fapply (le_lt_absurd i L).
        { fexists zero. frewrite "Heq". fapply ax_sym. fapply (add_O_r L). }
        { ctx. } }
      { fintros "?". fapply ax_refl. }
    - fexfalso. fapply (le_lt_absurd L i). ctx. ctx. }
  { (* the moduli are pairwise coprime *)
    fintros "i" "j" "[Hij HjL]".
    fapply (coprime_sequence (σ i) (σ j) (σ L) u).
    { ctx. }
    fsplit.
    { fapply (lt_S_mono i j). ctx. }
    { fapply (lt_le_S j (σ L)). fapply (le_lt_S j L). ctx. } }
  fexists u. fexists X'. fsplit.
  - fintros "i" "HiL". fdestruct ("HX'" i) as "[r [Hrem [HQ1 HQ2]]]".
    { fapply (lt_le i L). ctx. }
    fexists r. fsplit.
    { fapply "HQ1". ctx. }
    { ctx. }
  - fdestruct ("HX'" L) as "[r [Hrem [HQ1 HQ2]]]".
    { fexists zero. fapply ax_sym. fapply (add_O_r L). }
    fassert (<< r == a) as "Er". { fapply "HQ2". fapply ax_refl. }
    frewrite <- "Er". ctx.
Qed.

End Beta.
