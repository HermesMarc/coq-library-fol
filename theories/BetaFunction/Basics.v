(** * Object-level arithmetic core for the beta-function development.

    Basic arithmetic and order theory as genuine PA deductions [BF ⊢ φ]
    in the natural deduction system, developed with the Proofmode.

    The base theory [BF] is Robinson arithmetic [Qeq] (equality axioms +
    FA + [ax_zero_succ] + [ax_succ_inj] + [ax_cases]) extended with one
    [ax_induction] instance per lemma proved by induction — i.e. exactly
    "Q + the induction we actually use".  The file also fixes the object
    vocabulary (the order relations and all the formula abbreviations
    used downstream) and the Proofmode setup for the PA signature. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

(* HOAS input notations. *)
Notation "'σ' x" := (bFunc Succ (Vector.cons bterm x 0 (Vector.nil bterm))) (at level 32) : hoas_scope.
Notation "x '⊕' y" := (bFunc Plus (Vector.cons bterm x 1 (Vector.cons bterm y 0 (Vector.nil bterm))) ) (at level 39) : hoas_scope.
Notation "x '⊗' y" := (bFunc Mult (Vector.cons bterm x 1 (Vector.cons bterm y 0 (Vector.nil bterm))) ) (at level 38) : hoas_scope.
Notation "x '==' y" := (bAtom Eq (Vector.cons bterm x 1 (Vector.cons bterm y 0 (Vector.nil bterm))) ) (at level 40) : hoas_scope.

Open Scope PA_Notation.

(* Abbreviations for the small numeral constants that pervade the
   development. *)
Notation "'one'" := (σ zero) : PA_Notation.
Notation "'two'" := (σ (σ zero)) : PA_Notation.

(* Setup for the Proofmode: decidable equality on the PA signature (for
   the [dependent elimination] in the Leibniz obligations) and the
   [Leibniz] instance that powers [frewrite].  Its axiom base is [Qeq],
   matching the base theory [BF] below. *)
Instance eqdec_funcs : EqDec PA_funcs_signature.
Proof. intros x y; decide equality. Qed.
Instance eqdec_preds : EqDec PA_preds_signature.
Proof. intros x y. destruct x, y. now left. Qed.

Program Instance PA_Leibniz : Leibniz PA_funcs_signature PA_preds_signature falsity_on.
Next Obligation. exact Eq. Defined.
Next Obligation. exact Qeq. Defined.
Next Obligation. fintros. fapply ax_refl. Qed.
Next Obligation. fintros. fapply ax_sym. ctx. Qed.
Next Obligation.
  unfold PA_Leibniz_obligation_1 in *. rename v1 into t; rename v2 into t0.
  destruct F; repeat dependent elimination t0; repeat dependent elimination t.
  - fapply ax_refl.
  - fapply ax_succ_congr. apply H1.
  - fapply ax_add_congr; apply H1.
  - fapply ax_mult_congr; apply H1.
Qed.
Next Obligation.
  unfold PA_Leibniz_obligation_1 in *. rename v1 into t; rename v2 into t0.
  destruct P; repeat dependent elimination t0; repeat dependent elimination t.
  - cbn in H1. split.
    + intros H2. feapply ax_trans. feapply ax_sym. apply H1. feapply ax_trans.
      apply H2. apply H1.
    + intros H2. feapply ax_trans. apply H1. feapply ax_trans. apply H2.
      fapply ax_sym. apply H1.
Qed.

(* Order relations.  These are the *library's* [PAle] / [PAlt] written in
   HOAS: [x ≤ y] := ∃k. y = x + k and [x ≺ y] := ∃k. y = σx + k.  Keeping the
   orientation and the placement of [σ] identical to [Arithmetics.Signature]
   means the β development and the Rosser / Δ₀ development speak one order,
   so their order theories are interchangeable and no bridge lemma is needed
   between them.  (Do not "simplify" to [x ⊕ k == y]: that flips the equation
   and [x ⊕ σ k] instead of [σ x ⊕ k] needs [add_succ_r], i.e. induction,
   whereas [σ x ⊕ k == σ (x ⊕ k)] is Q's [ax_add_rec].) *)
Definition leq a b := (∃' k, b == a ⊕ k)%hoas.
Infix "≤" := leq (at level 40) : hoas_scope.
Definition lt a b := (∃' k, b == σ a ⊕ k)%hoas.
Infix "≺" := lt (at level 40) : hoas_scope.

(** ** Object-level definitions

    All formula abbreviations of the development are collected here
    (rather than in their thematic files) because the induction
    instances in the base theory [BF] below have to mention them. *)

Definition divides x a := (∃' k, a == x ⊗ k)%hoas.
Notation "x '<d' a" := (divides x a) (at level 40) : hoas_scope.

Definition coprime n1 n2 :=
  ((zero ≺ n2) ∧ (∃' x1 x2, n1 ⊗ x1 == n2 ⊗ x2 ⊕ one))%hoas.

Definition In i s N := ((N ⊗ σ i ⊕ one) <d s)%hoas.
Definition notIn i s N := (coprime (N ⊗ σ i ⊕ one) s)%hoas.

Definition all_divisors n N :=
  ((zero ≺ N) ∧ (∀' i, ((zero ≺ i) ∧ (i ≤ n)) → (i <d N)))%hoas.

Definition Rem x d r := (∃' q, (x == q ⊗ d ⊕ r) ∧ (r ≺ d))%hoas.
(* the i-th coding modulus for base N *)
Definition modulus N i := (N ⊗ σ i ⊕ one)%hoas.
Definition beta' X N i r := Rem X (modulus N i) r.

(* the residue for the coding task: match X below the cut-off L,
   take the value a at L *)
Definition target X N a L i r :=
  (((i ≺ L) → beta' X N i r) ∧ ((i == L) → (r == a)))%hoas.

Definition Cantor x y n :=
  ((x ⊕ y) ⊗ σ (x ⊕ y) ⊕ two ⊗ y == two ⊗ n)%hoas.
Definition Next x y u v :=
  (((x == zero) → ((u == σ y) ∧ (v == zero)))
   ∧ ((¬ (x == zero)) → ((σ u == x) ∧ (v == σ y))))%hoas.

Definition beta c i r := (∃' X N, Cantor X N c ∧ beta' X N i r)%hoas.

(** The base theory: Robinson's [Qeq] extended with the induction
    instances needed for the development — one per lemma proved by
    object-level induction.  [Qeq] already supplies the equality axioms,
    FA, [ax_zero_succ], [ax_succ_inj], and [ax_cases] (the last is the
    case-analysis principle [zero_or_succ], so no induction instance is
    needed for it). *)
Definition BF :=
  (* exists_all_divisors *)
  ax_induction (<< Free n, ∃' N, all_divisors n N) ::
  (* coprime_prod *)
  (<< ∀' N' e, ax_induction (<< Free N' e L,
    (∀' i, (i ≤ L) → coprime e (modulus N' i)) →
    ∃' D, (∀' i, (i ≤ L) → (modulus N' i <d D)) ∧ coprime e D)) ::
  (* CRT *)
  (<< ∀' X N N', ax_induction (<< Free X N N' L, ∀' a,
    (∀' i, (i ≤ L) → ∃' r, (r ≺ modulus N' i) ∧ target X N a L i r) →
    (∀' i j, ((i ≺ j) ∧ (j ≤ L)) → coprime (modulus N' i) (modulus N' j)) →
    ∃' X', ∀' i, (i ≤ L) → ∃' r, beta' X' N' i r ∧ target X N a L i r)) ::
  (* Cantor_inj2 *)
  ax_induction (<< Free n, ∀' x x' y y',
    Cantor x y n → Cantor x' y' n → ((x == x') ∧ (y == y'))) ::
  (* Cantor_surj1 *)
  ax_induction (<< Free n, ∃' x y, Cantor x y n) ::
  (* even_consec *)
  ax_induction (<< Free k, ∃' m, k ⊗ σ k == two ⊗ m) ::
  (* division_theorem (Euclid, in Division.v) *)
  ax_induction (<< Free x, ∀' y, ∃' q r, (x == r ⊕ q ⊗ σ y) ∧ (r ≤ y)) ::
  (* neq_le (in Division.v) *)
  ax_induction (<< Free k, ∀' r y, ¬ (r == y) → (y == r ⊕ k) → (∃' k', y == σ r ⊕ k')) ::
  ax_induction (<< Free x, ∀' y z, (x ⊕ y) ⊕ z == x ⊕ (y ⊕ z)) ::
  ax_induction (<< Free x, x ⊗ zero == zero) ::
  ax_induction (<< Free x, ∀' y, x ⊗ σ y == x ⊕ x ⊗ y) ::
  ax_induction (<< Free x, ∀' y z, x ⊗ (y ⊕ z) == x ⊗ y ⊕ x ⊗ z) ::
  ax_induction (<< Free x, ∀' y z, (x ⊕ y) ⊗ z == x ⊗ z ⊕ y ⊗ z) ::
  ax_induction (<< Free x, ∀' y z, (x ⊗ y) ⊗ z == x ⊗ (y ⊗ z)) ::
  ax_induction (<< Free x, ∀' y, x ⊗ y == y ⊗ x) ::
  ax_induction (<< Free k, ∀' m n, (k ⊕ m == k ⊕ n) → (m == n)) ::
  ax_induction (<< Free x, ∀' y, (x ≺ y) ∨ ((x == y) ∨ (y ≺ x))) ::
  ax_induction (<< Free a, ∀' b, (a ⊕ a == b ⊕ b) → (a == b)) ::
  (* add algebra *)
  ax_induction (<< Free x, x ⊕ zero == x) ::
  ax_induction (<< Free x, ∀' y, x ⊕ σ y == σ (x ⊕ y)) ::
  ax_induction (<< Free x, ∀' y, x ⊕ y == y ⊕ x) ::
  (* eq_dec *)
  ax_induction (<< Free x, ∀' y, (x == y) ∨ ¬ (x == y)) ::
  Qeq.

(* Needed to reuse the library's numeral homomorphism lemmas, which are
   stated over any [Gamma] with [incl FAeq Gamma]. *)
Lemma FAeq_BF : incl FAeq BF.
Proof. unfold BF, Qeq, Q, FAeq, EQ, FA. intros phi H. firstorder. Qed.

Section Arithmetic.

Variable p : peirce.

(* Basic properties *)

Lemma S_O : BF ⊢ << ∀' x, ¬ (σ x == zero).
Proof.
  fstart. fintros "x" "H". feapply ax_zero_succ. feapply ax_sym. ctx.
Qed.

Lemma add_O_r : BF ⊢ << ∀' x, x ⊕ zero == x.
Proof.
  fstart. fapply ((ax_induction (<< Free x, x ⊕ zero == x))).
  - frewrite (ax_add_zero zero). fapply ax_refl.
  - fintros "x" "IH". frewrite (ax_add_rec zero x). frewrite "IH". fapply ax_refl.
Qed.

Lemma add_S_r : BF ⊢ << ∀' x y, x ⊕ σ y == σ (x ⊕ y).
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, x ⊕ σ y == σ (x ⊕ y)))).
  - fintros "y". frewrite (ax_add_zero (σ y)). frewrite (ax_add_zero y). fapply ax_refl.
  - fintros "x" "IH" "y". frewrite (ax_add_rec (σ y) x). frewrite ("IH" y).
    frewrite (ax_add_rec y x). fapply ax_refl.
Qed.

Lemma add_O_l : BF ⊢ << ∀' x, zero ⊕ x == x.
Proof. fstart. fintros "x". fapply ax_add_zero. Qed.

Lemma add_S_l : BF ⊢ << ∀' x y, σ x ⊕ y == σ (x ⊕ y).
Proof. fstart. fintros "x" "y". fapply ax_add_rec. Qed.

Lemma add_assoc : BF ⊢ << ∀' x y z, (x ⊕ y) ⊕ z == x ⊕ (y ⊕ z).
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y z, (x ⊕ y) ⊕ z == x ⊕ (y ⊕ z)))).
  - fintros "y" "z". frewrite (ax_add_zero y). frewrite (ax_add_zero (y ⊕ z)).
    fapply ax_refl.
  - fintros "x" "IH" "y" "z". frewrite (ax_add_rec y x).
    frewrite (ax_add_rec (y ⊕ z) x). frewrite (ax_add_rec z (x ⊕ y)).
    frewrite ("IH" y z). fapply ax_refl.
Qed.

Lemma add_comm : BF ⊢ << ∀' x y, x ⊕ y == y ⊕ x.
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, x ⊕ y == y ⊕ x))).
  - fintros "y". frewrite (ax_add_zero y). frewrite (add_O_r y). fapply ax_refl.
  - fintros "x" "IH" "y". frewrite (add_S_r y x). frewrite <- ("IH" y).
    frewrite (ax_add_rec y x). fapply ax_refl.
Qed.

Lemma mul_O_l : BF ⊢ << ∀' x, zero ⊗ x == zero.
Proof. fstart. fintros "x". fapply ax_mult_zero. Qed.

Lemma mul_S_l : BF ⊢ << ∀' x y, σ x ⊗ y == y ⊕ x ⊗ y.
Proof. fstart. fintros "x" "y". fapply ax_mult_rec. Qed.

Lemma mul_O_r : BF ⊢ << ∀' x, x ⊗ zero == zero.
Proof.
  fstart. fapply ((ax_induction (<< Free x, x ⊗ zero == zero))).
  - fapply ax_mult_zero.
  - fintros "x" "IH". frewrite (ax_mult_rec x zero). frewrite "IH".
    fapply ax_add_zero.
Qed.

Lemma mul_S_r : BF ⊢ << ∀' x y, x ⊗ σ y == x ⊕ x ⊗ y.
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, x ⊗ σ y == x ⊕ x ⊗ y))).
  - fintros "y". frewrite (ax_mult_zero (σ y)). frewrite (ax_mult_zero y).
    frewrite (ax_add_zero zero). fapply ax_refl.
  - fintros "x" "IH" "y".
    frewrite (ax_mult_rec x (σ y)). frewrite ("IH" y).
    frewrite (ax_mult_rec x y).
    frewrite <- (add_assoc (σ y) x (x ⊗ y)).
    frewrite <- (add_assoc (σ x) y (x ⊗ y)).
    frewrite (add_comm (σ y) x). frewrite (add_S_r x y).
    frewrite (ax_add_rec y x). fapply ax_refl.
Qed.

Lemma mul_add_distr_l : BF ⊢ << ∀' x y z, x ⊗ (y ⊕ z) == x ⊗ y ⊕ x ⊗ z.
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y z, x ⊗ (y ⊕ z) == x ⊗ y ⊕ x ⊗ z))).
  - fintros "y" "z". frewrite (ax_mult_zero (y ⊕ z)). frewrite (ax_mult_zero y).
    frewrite (ax_mult_zero z). frewrite (ax_add_zero zero). fapply ax_refl.
  - fintros "x" "IH" "y" "z".
    frewrite (ax_mult_rec x (y ⊕ z)). frewrite ("IH" y z).
    frewrite (ax_mult_rec x y). frewrite (ax_mult_rec x z).
    frewrite (add_assoc y z (x ⊗ y ⊕ x ⊗ z)).
    frewrite <- (add_assoc z (x ⊗ y) (x ⊗ z)).
    frewrite (add_comm z (x ⊗ y)).
    frewrite (add_assoc (x ⊗ y) z (x ⊗ z)).
    frewrite (add_assoc y (x ⊗ y) (z ⊕ x ⊗ z)).
    fapply ax_refl.
Qed.

Lemma mul_add_distr_r : BF ⊢ << ∀' x y z, (x ⊕ y) ⊗ z == x ⊗ z ⊕ y ⊗ z.
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y z, (x ⊕ y) ⊗ z == x ⊗ z ⊕ y ⊗ z))).
  - fintros "y" "z". frewrite (ax_add_zero y). frewrite (ax_mult_zero z).
    frewrite (ax_add_zero (y ⊗ z)). fapply ax_refl.
  - fintros "x" "IH" "y" "z".
    frewrite (ax_add_rec y x).
    frewrite (ax_mult_rec (x ⊕ y) z). frewrite ("IH" y z).
    frewrite (ax_mult_rec x z).
    frewrite (add_assoc z (x ⊗ z) (y ⊗ z)).
    fapply ax_refl.
Qed.

Lemma mul_assoc : BF ⊢ << ∀' x y z, (x ⊗ y) ⊗ z == x ⊗ (y ⊗ z).
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y z, (x ⊗ y) ⊗ z == x ⊗ (y ⊗ z)))).
  - fintros "y" "z". frewrite (ax_mult_zero y). frewrite (ax_mult_zero z).
    frewrite (ax_mult_zero (y ⊗ z)). fapply ax_refl.
  - fintros "x" "IH" "y" "z".
    frewrite (ax_mult_rec x y).
    frewrite (mul_add_distr_r y (x ⊗ y) z).
    frewrite ("IH" y z).
    frewrite (ax_mult_rec x (y ⊗ z)).
    fapply ax_refl.
Qed.

Lemma mul_comm : BF ⊢ << ∀' x y, x ⊗ y == y ⊗ x.
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, x ⊗ y == y ⊗ x))).
  - fintros "y". frewrite (ax_mult_zero y). frewrite (mul_O_r y). fapply ax_refl.
  - fintros "x" "IH" "y".
    frewrite (ax_mult_rec x y). frewrite (mul_S_r y x). frewrite ("IH" y).
    fapply ax_refl.
Qed.

(* Case analysis on zero/successor.  In [Qeq] this is exactly the axiom
   [ax_cases], so no induction is needed. *)
Lemma zero_or_succ : BF ⊢ << ∀' x, (x == zero) ∨ (∃' y, x == σ y).
Proof. fintros. fapply ax_cases. Qed.

Lemma eq_dec : BF ⊢ << ∀' x y, (x == y) ∨ ¬ (x == y).
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, (x == y) ∨ ¬ (x == y)))).
  - fintros "y". fdestruct (zero_or_succ y) as "[E|[y' E]]".
    + fleft. frewrite "E". fapply ax_refl.
    + fright. frewrite "E". fapply ax_zero_succ.
  - fintros "x" "IH" "y". fdestruct (zero_or_succ y) as "[E|[y' E]]".
    + fright. frewrite "E". fintros "H". feapply ax_zero_succ. feapply ax_sym. fapply "H".
    + fspecialize ("IH" y'). fdestruct "IH" as "[IH|IH]".
      * fleft. frewrite "E". frewrite "IH". fapply ax_refl.
      * fright. frewrite "E". fintros "H". fapply "IH". fapply ax_succ_inj. fapply "H".
Qed.

(*--------------------------------------------------------------------
                        Order helper lemmas
--------------------------------------------------------------------*)

Lemma add_cancel_l : BF ⊢ << ∀' k m n, (k ⊕ m == k ⊕ n) → (m == n).
Proof.
  fstart. fapply ((ax_induction (<< Free k, ∀' m n, (k ⊕ m == k ⊕ n) → (m == n)))).
  - fintros "m" "n" "H". frewrite <- (ax_add_zero m). frewrite <- (ax_add_zero n). ctx.
  - fintros "k" "IH" "m" "n" "H". fapply ("IH" m n). fapply ax_succ_inj.
    frewrite <- (ax_add_rec m k). frewrite <- (ax_add_rec n k). ctx.
Qed.

Lemma add_cancel_r : BF ⊢ << ∀' k m n, (m ⊕ k == n ⊕ k) → (m == n).
Proof.
  fstart. fintros "k" "m" "n" "H". fapply (add_cancel_l k m n).
  frewrite (add_comm k m). frewrite (add_comm k n). ctx.
Qed.

Lemma lt_le : BF ⊢ << ∀' x y, (x ≺ y) → (x ≤ y).
Proof.
  fstart. fintros "x" "y" "H". fdestruct "H" as "[k H]". fexists (σ k).
  frewrite (add_S_r x k). frewrite <- (ax_add_rec k x). ctx.
Qed.

Lemma le_refl : BF ⊢ << ∀' x, x ≤ x.
Proof. fstart. fintros "x". fexists zero. fapply ax_sym. fapply add_O_r. Qed.

Lemma pos_S : BF ⊢ << ∀' x, zero ≺ σ x.
Proof.
  fstart. fintros "x". fexists x.
  frewrite (ax_add_rec x zero). frewrite (ax_add_zero x). fapply ax_refl.
Qed.

Lemma lt_S_diag : BF ⊢ << ∀' x, x ≺ σ x.
Proof. fstart. fintros "x". fexists zero. fapply ax_sym. fapply add_O_r. Qed.

Lemma le_trans : BF ⊢ << ∀' x y z, (x ≤ y) → (y ≤ z) → (x ≤ z).
Proof.
  fstart. fintros "x" "y" "z" "H1" "H2".
  fdestruct "H1" as "[k H1]". fdestruct "H2" as "[l H2]".
  fexists (k ⊕ l). frewrite "H2". frewrite "H1". fapply add_assoc.
Qed.

Lemma lt_S_mono : BF ⊢ << ∀' x y, (x ≺ y) → (σ x ≺ σ y).
Proof.
  fstart. fintros "x" "y" "H". fdestruct "H" as "[k H]". fexists k.
  frewrite "H". fapply ax_sym. fapply ax_add_rec.
Qed.

Lemma trichotomy : BF ⊢ << ∀' x y, (x ≺ y) ∨ ((x == y) ∨ (y ≺ x)).
Proof.
  fstart. fapply ((ax_induction (<< Free x, ∀' y, (x ≺ y) ∨ ((x == y) ∨ (y ≺ x))))).
  - fintros "y". fdestruct (zero_or_succ y) as "[E|[y' E]]".
    + fright. fleft. feapply ax_sym. ctx.
    + fleft. fexists y'. frewrite "E".
      frewrite (ax_add_rec y' zero). frewrite (ax_add_zero y'). fapply ax_refl.
  - fintros "x" "IH" "y". fdestruct (zero_or_succ y) as "[E|[y' E]]".
    + fright. fright. fexists x. frewrite "E".
      frewrite (ax_add_rec x zero). frewrite (ax_add_zero x). fapply ax_refl.
    + fdestruct ("IH" y') as "[H|[H|H]]".
      * fleft. fdestruct "H" as "[k H]". fexists k. frewrite "E".
        frewrite "H". fapply ax_sym. fapply ax_add_rec.
      * fright. fleft. frewrite "E". fapply ax_succ_congr. ctx.
      * fright. fright. fdestruct "H" as "[k H]". fexists k. frewrite "E".
        frewrite "H". fapply ax_sym. fapply ax_add_rec.
Qed.

Lemma lt_irrefl : BF ⊢ << ∀' x, ¬ (x ≺ x).
Proof.
  fstart. fintros "x" "H". fdestruct "H" as "[k H]".
  fapply (S_O k). fapply (add_cancel_l x (σ k) zero).
  frewrite (add_O_r x). frewrite (add_S_r x k).
  frewrite <- (ax_add_rec k x). fapply ax_sym. ctx.
Qed.

Lemma le_lt_absurd : BF ⊢ << ∀' x y, (y ≤ x) → (x ≺ y) → ⊥.
Proof.
  fstart. fintros "x" "y" "H1" "H2".
  fdestruct "H1" as "[u H1]". fdestruct "H2" as "[j H2]".
  fapply (S_O (u ⊕ j)). frewrite <- (add_S_r u j).
  fapply (add_cancel_l y (u ⊕ σ j) zero).
  frewrite (add_O_r y). frewrite <- (add_assoc y u (σ j)).
  frewrite <- "H1". frewrite (add_S_r x j).
  frewrite <- (ax_add_rec j x). fapply ax_sym. ctx.
Qed.

Lemma le_add_r : BF ⊢ << ∀' x y, x ≤ x ⊕ y.
Proof. fstart. fintros "x" "y". fexists y. fapply ax_refl. Qed.

Lemma le_add_l : BF ⊢ << ∀' x y, y ≤ x ⊕ y.
Proof. fstart. fintros "x" "y". fexists x. fapply add_comm. Qed.

Lemma lt_le_trans : BF ⊢ << ∀' x y z, (x ≺ y) → (y ≤ z) → (x ≺ z).
Proof.
  fstart. fintros "x" "y" "z" "H1" "H2".
  fdestruct "H1" as "[k H1]". fdestruct "H2" as "[l H2]".
  fexists (k ⊕ l). frewrite "H2". frewrite "H1". fapply add_assoc.
Qed.

Lemma le_lt_trans : BF ⊢ << ∀' x y z, (x ≤ y) → (y ≺ z) → (x ≺ z).
Proof.
  fstart. fintros "x" "y" "z" "H1" "H2".
  fdestruct "H1" as "[k H1]". fdestruct "H2" as "[l H2]".
  fexists (k ⊕ l). frewrite "H2". frewrite "H1".
  frewrite (ax_add_rec l (x ⊕ k)). frewrite (ax_add_rec (k ⊕ l) x).
  fapply ax_succ_congr. fapply add_assoc.
Qed.

(* With the library's orientation, [zero ≺ n] reads [∃m. n == one ⊕ m], so
   this little lemma is what turns a positivity hypothesis into a successor. *)
Lemma add_one_l : BF ⊢ << ∀' m, one ⊕ m == σ m.
Proof.
  fstart. fintros "m". frewrite (ax_add_rec m zero).
  frewrite (ax_add_zero m). fapply ax_refl.
Qed.

Lemma le_mul_r : BF ⊢ << ∀' x n, (zero ≺ n) → (x ≤ x ⊗ n).
Proof.
  fstart. fintros "x" "n" "H". fdestruct "H" as "[m H]".
  fexists (x ⊗ m). frewrite "H". frewrite (add_one_l m). fapply mul_S_r.
Qed.

Lemma mul_1_l : BF ⊢ << ∀' x, one ⊗ x == x.
Proof.
  fstart. fintros "x". frewrite (ax_mult_rec zero x). frewrite (ax_mult_zero x).
  frewrite (add_O_r x). fapply ax_refl.
Qed.

Lemma le_mul_l : BF ⊢ << ∀' x n, (zero ≺ n) → (x ≤ n ⊗ x).
Proof.
  fstart. fintros "x" "n" "H". fdestruct "H" as "[m H]".
  fexists (m ⊗ x). frewrite "H". frewrite (add_one_l m). fapply ax_mult_rec.
Qed.

Lemma mul_1_r : BF ⊢ << ∀' x, x ⊗ one == x.
Proof.
  fstart. fintros "x". frewrite (mul_S_r x zero). frewrite (mul_O_r x).
  frewrite (add_O_r x). fapply ax_refl.
Qed.

Lemma mul4 : BF ⊢ << ∀' b c x y, (b ⊗ c) ⊗ (x ⊗ y) == (b ⊗ x) ⊗ (c ⊗ y).
Proof.
  fstart. fintros "b" "c" "x" "y".
  frewrite (mul_assoc b c (x ⊗ y)). frewrite (mul_assoc b x (c ⊗ y)).
  fapply ax_mult_congr. fapply ax_refl.
  frewrite <- (mul_assoc c x y). frewrite (mul_comm c x).
  frewrite (mul_assoc x c y). fapply ax_refl.
Qed.

Lemma lt_S_le : BF ⊢ << ∀' x y, (x ≺ σ y) → (x ≤ y).
Proof.
  fstart. fintros "x" "y" "H". fdestruct "H" as "[k H]". fexists k.
  fapply ax_succ_inj. frewrite "H". fapply ax_add_rec.
Qed.

Lemma mul_pos : BF ⊢ << ∀' a b, (zero ≺ a) → (zero ≺ b) → (zero ≺ a ⊗ b).
Proof.
  fstart. fintros "a" "b" "H1" "H2".
  fdestruct "H1" as "[a' H1]". fdestruct "H2" as "[b' H2]".
  fexists (b' ⊕ a' ⊗ σ b'). frewrite "H1". frewrite "H2".
  frewrite (add_one_l a'). frewrite (add_one_l b').
  frewrite (add_one_l (b' ⊕ a' ⊗ σ b')).
  frewrite (ax_mult_rec a' (σ b')).
  frewrite (ax_add_rec (a' ⊗ σ b') b').
  fapply ax_refl.
Qed.

Lemma pos_add_1 : BF ⊢ << ∀' x, zero ≺ x ⊕ one.
Proof.
  fstart. fintros "x". fexists x. frewrite (add_one_l x).
  frewrite (add_S_r x zero). frewrite (add_O_r x). fapply ax_refl.
Qed.

Lemma add_eq_O : BF ⊢ << ∀' x y, (x ⊕ y == zero) → ((x == zero) ∧ (y == zero)).
Proof.
  fstart. fintros "x" "y" "H". fdestruct (zero_or_succ x) as "[E|[x' E]]".
  - fsplit. ctx. frewrite <- "H". frewrite "E". frewrite (ax_add_zero y).
    fapply ax_refl.
  - fexfalso. fapply (S_O (x' ⊕ y)).
    frewrite <- (ax_add_rec y x'). frewrite <- "E". ctx.
Qed.

Lemma mul_eq_O : BF ⊢ << ∀' x y, (x ⊗ y == zero) → ((x == zero) ∨ (y == zero)).
Proof.
  fstart. fintros "x" "y" "H". fdestruct (zero_or_succ x) as "[Ex|[x' Ex]]".
  - fleft. ctx.
  - fdestruct (zero_or_succ y) as "[Ey|[y' Ey]]".
    + fright. ctx.
    + fexfalso.
      fapply (S_O (y' ⊕ x' ⊗ σ y')).
      frewrite <- (ax_add_rec (x' ⊗ σ y') y').
      frewrite <- (ax_mult_rec x' (σ y')).
      frewrite <- "Ex". frewrite <- "Ey". ctx.
Qed.

Lemma mul_2_l : BF ⊢ << ∀' x, two ⊗ x == x ⊕ x.
Proof.
  fstart. fintros "x". frewrite (ax_mult_rec (one) x).
  frewrite (mul_1_l x). fapply ax_refl.
Qed.

Lemma mul_2_S : BF ⊢ << ∀' x, two ⊗ σ x == two ⊗ x ⊕ two.
Proof.
  fstart. fintros "x". frewrite (mul_S_r (two) x). fapply add_comm.
Qed.

Lemma mul_S_SS : BF ⊢ << ∀' y, σ y ⊗ σ (σ y) == (y ⊗ σ y ⊕ two ⊗ y) ⊕ two.
Proof.
  fstart. fintros "y".
  frewrite (ax_mult_rec y (σ (σ y))).
  frewrite (mul_S_r y (σ y)).
  frewrite (mul_2_l y).
  frewrite (add_comm (y ⊗ σ y ⊕ (y ⊕ y)) (two)).
  frewrite (ax_add_rec (y ⊗ σ y ⊕ (y ⊕ y)) (one)).
  frewrite (ax_add_rec (y ⊗ σ y ⊕ (y ⊕ y)) zero).
  frewrite (ax_add_zero (y ⊗ σ y ⊕ (y ⊕ y))).
  frewrite (ax_add_rec (y ⊕ y ⊗ σ y) (σ y)).
  frewrite (ax_add_rec (y ⊕ y ⊗ σ y) y).
  fapply ax_succ_congr. fapply ax_succ_congr.
  frewrite (add_comm (y ⊗ σ y) (y ⊕ y)).
  frewrite (add_assoc y y (y ⊗ σ y)).
  fapply ax_refl.
Qed.

Lemma add_self_inj : BF ⊢ << ∀' a b, (a ⊕ a == b ⊕ b) → (a == b).
Proof.
  fstart. fapply ((ax_induction (<< Free a, ∀' b, (a ⊕ a == b ⊕ b) → (a == b)))).
  - fintros "b" "H". fdestruct (zero_or_succ b) as "[E|[b' E]]".
    + feapply ax_sym. ctx.
    + fexfalso. fapply (S_O (b' ⊕ σ b')).
      frewrite <- (ax_add_rec (σ b') b'). frewrite <- "E".
      feapply ax_trans. feapply ax_sym. fapply "H". fapply ax_add_zero.
  - fintros "a" "IH" "b" "H". fdestruct (zero_or_succ b) as "[E|[b' E]]".
    + fexfalso. fapply (S_O (a ⊕ σ a)).
      frewrite <- (ax_add_rec (σ a) a).
      feapply ax_trans. fapply "H". frewrite "E".
      fapply ax_add_zero.
    + frewrite "E". fapply ax_succ_congr.
      fapply ("IH" b'). fapply ax_succ_inj. fapply ax_succ_inj.
      frewrite <- (add_S_r a a). frewrite <- (add_S_r b' b').
      frewrite <- (ax_add_rec (σ a) a). frewrite <- (ax_add_rec (σ b') b').
      frewrite <- "E". ctx.
Qed.

Lemma mul_2_inj : BF ⊢ << ∀' a b, (two ⊗ a == two ⊗ b) → (a == b).
Proof.
  fstart. fintros "a" "b" "H". fapply (add_self_inj a b).
  frewrite <- (mul_2_l a). frewrite <- (mul_2_l b). ctx.
Qed.

Lemma neq_O_pos : BF ⊢ << ∀' x, (¬ (x == zero)) → (zero ≺ x).
Proof.
  fstart. fintros "x" "H". fdestruct (zero_or_succ x) as "[E|[x' E]]".
  - fexfalso. fapply "H". ctx.
  - fexists x'. frewrite "E". frewrite (add_one_l x'). fapply ax_refl.
Qed.

Lemma add_shuffle : BF ⊢ << ∀' a b c d, ((a ⊕ b) ⊕ c) ⊕ d == (a ⊕ c) ⊕ (b ⊕ d).
Proof.
  fstart. fintros "a" "b" "c" "d".
  frewrite (add_assoc a b c). frewrite (add_assoc a (b ⊕ c) d).
  frewrite (add_assoc a c (b ⊕ d)).
  fapply ax_add_congr. fapply ax_refl.
  frewrite (add_assoc b c d). frewrite (add_comm b (c ⊕ d)).
  frewrite (add_assoc c d b).
  fapply ax_add_congr. fapply ax_refl.
  fapply add_comm.
Qed.

Lemma nlt_O : BF ⊢ << ∀' x, ¬ (x ≺ zero).
Proof.
  fstart. fintros "x" "H". fdestruct "H" as "[k H]".
  fapply (S_O (x ⊕ k)). frewrite <- (ax_add_rec k x). fapply ax_sym. ctx.
Qed.

Lemma lt_trans : BF ⊢ << ∀' x y z, (x ≺ y) → (y ≺ z) → (x ≺ z).
Proof.
  fstart. fintros "x" "y" "z" "H1" "H2".
  fapply (lt_le_trans x y z). ctx. fapply lt_le. ctx.
Qed.

Lemma lt_le_S : BF ⊢ << ∀' x y, (x ≺ y) → (σ x ≤ y).
Proof.
  (* [σ x ≤ y] and [x ≺ y] are now the *same* formula. *)
  fstart. fintros "x" "y" "H". fdestruct "H" as "[q H]". fexists q. ctx.
Qed.

Lemma lt_of_S_le : BF ⊢ << ∀' x y, (σ x ≤ y) → (x ≺ y).
Proof.
  fstart. fintros "x" "y" "H". fdestruct "H" as "[q H]". fexists q. ctx.
Qed.

Lemma le_S_l : BF ⊢ << ∀' x y, (σ x ≤ y) → (x ≤ y).
Proof.
  fstart. fintros "x" "y" "H". fapply lt_le. fapply lt_of_S_le. ctx.
Qed.

Lemma le_lt_S : BF ⊢ << ∀' x y, (x ≤ y) → (x ≺ σ y).
Proof.
  fstart. fintros "x" "y" "H". fdestruct "H" as "[k H]". fexists k.
  frewrite "H". fapply ax_sym. fapply ax_add_rec.
Qed.

End Arithmetic.
