(** * Lifting the β-function base theory [BF] into [PAeq].

    The object-level β development (theories/BetaFunction) is carried out
    over the finite list [BF] = a handful of induction instances ++ [Qeq].
    To reuse its results — above all [beta_coding] — inside [PAeq]-proofs we
    need [beta_to_PA : BF ⊢ φ -> PAeq ⊢T φ], i.e. every element of [BF] must
    be [PAeq]-provable.

    Almost all of them are literally [PAeq] axioms.  The interesting ones are
    two entries of the shape

        ∀ ∀ (ax_induction Q)      (coprime_prod)
        ∀ ∀ ∀ (ax_induction Q)    (CRT)

    i.e. *universal closures* of induction instances whose parameters are
    quantified from the outside.  These are **not** [PAeq] axioms, and neither
    naive route reaches them:

    - [AllI_named] would need [ax_induction (Q[up (t..)])] for every term [t]
      — a different axiom each time, so no finite context suffices;
    - [T_AllI] would need [mapT (subst ↑) PAeq ⊩ ax_induction Q] with [Q]
      mentioning the abstracted variable, but [mapT (subst ↑) PAeq] only ever
      contains [ax_induction (R[up ↑])], which never mentions [$1].  PA's
      induction *schema* is not [↑]-closed, so [PAeq ⊑ mapT (subst ↑) PAeq]
      is false (the same obstruction as in Delta0_dec.v).

    The fix is the one that powers the bounded-search lemmas in Delta0_dec.v:
    move the parameters *inside* the induction predicate.  With

        S(n) := ∀p⃗. ( Q(p⃗,0) ∧ (∀m. Q(p⃗,m) → Q(p⃗,σm)) ) → Q(p⃗,n)

    the axiom [ax_induction S] is closed in [p⃗], hence a genuine [PAeq]
    axiom; its base and step are pure logic, and the resulting [∀ S]
    reorders into [∀p⃗. ax_induction Q] because the two hypotheses do not
    mention [n].  That is [forall_induction_L] below, uniform in the number
    of parameters. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics.
From FOL.ConstructiveTennenbaum Require Import Delta0_dec.
From Stdlib Require Import String List Lia PeanoNat.
Import ListNotations.
Open Scope string_scope.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Section BetaToPA.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  (** The two hypotheses of [ax_induction Q], as one conjunction.  Its free
      variables are exactly [Q]'s parameters, at slots [$0 .. $(k-1)]. *)
  Definition IndH (Q : form) : form := Q[zero..] ∧ (∀ (Q → Q[σ $0 .: ↑])).

  (** The induction predicate with the parameters bound *inside*: slot [$k]
      (i.e. [$0] outside the [forall_times k]) is the induction variable. *)
  Definition IndBody (k : nat) (Q : form) : form := IndH Q → Q[($k)..].
  Definition IndS (k : nat) (Q : form) : form := forall_times k (IndBody k Q).

  Lemma bounded_IndH k Q : bounded (S k) Q -> bounded k (IndH Q).
  Proof.
    intros H. unfold IndH. constructor.
    - eapply subst_bounded_max; [ | exact H ].
      intros [|i] Hi; cbn; solve_bounds; lia.
    - apply bounded_S_quant. constructor; [ exact H | ].
      eapply subst_bounded_max; [ | exact H ].
      intros [|i] Hi; cbn; solve_bounds; lia.
  Qed.

  (** The single normalisation lemma: instantiating [IndBody] under
      [forall_times k] at parameters [rho] and induction point [t]. *)
  Lemma indbody_inst k Q t rho : bounded (S k) Q ->
    (IndBody k Q)[iter up k (t..) >> subst_term (psub k rho)]
    = ((IndH Q)[psub k rho] → Q[t .: psub k rho]).
  Proof.
    intros HQ. unfold IndBody. cbn [subst_form]. f_equal.
    - apply (bounded_subst (bounded_IndH HQ)).
      intros j Hj. now apply iter_up_scons_lt.
    - rewrite subst_comp. apply (bounded_subst HQ).
      intros [|j] Hj.
      + apply (iter_up_scons_at k t rho).
      + apply iter_up_scons_lt. lia.
  Qed.

  (** [IndS] introduction / elimination at a given induction point [t]. *)
  Lemma indS_intro k Q (A : list form) (t : term) : bounded (S k) Q ->
    (forall rho, A ⊢ ((IndH Q)[psub k rho] → Q[t .: psub k rho])) ->
    A ⊢ (IndS k Q)[t..].
  Proof.
    intros HQ HA. unfold IndS. rewrite (subst_forall_times k _ (t..)).
    apply forall_times_intro'. intros rho.
    rewrite subst_comp, (indbody_inst t rho HQ). apply HA.
  Qed.

  Lemma indS_elim k Q (A : list form) (t : term) : bounded (S k) Q ->
    A ⊢ (IndS k Q)[t..] ->
    forall rho, A ⊢ ((IndH Q)[psub k rho] → Q[t .: psub k rho]).
  Proof.
    intros HQ HA rho. unfold IndS in HA.
    rewrite (subst_forall_times k _ (t..)) in HA.
    pose proof (forall_times_elim HA rho) as G.
    rewrite subst_comp, (indbody_inst t rho HQ) in G. exact G.
  Qed.

  (** Three pointwise substitution identities. *)
  Lemma indH_inst Q rho :
    (IndH Q)[rho] = (Q[zero .: rho] ∧ (∀ (Q → Q[σ $0 .: ↑]))[rho]).
  Proof.
    unfold IndH. cbn [subst_form]. f_equal.
    rewrite subst_comp. apply subst_ext. intros [|j]; reflexivity.
  Qed.

  Lemma q_zero_inst Q rho : Q[zero..][rho] = Q[zero .: rho].
  Proof. rewrite subst_comp. apply subst_ext. intros [|j]; reflexivity. Qed.

  Lemma q_up_inst Q rho t : Q[up rho][t..] = Q[t .: rho].
  Proof.
    rewrite subst_comp. apply subst_ext.
    intros [|j]; [ reflexivity | apply subst_term_shift ].
  Qed.

  Lemma q_step_inst Q rho t : Q[σ $0 .: ↑][up rho][t..] = Q[σ t .: rho].
  Proof.
    rewrite !subst_comp. apply subst_ext.
    intros [|j]; [ reflexivity | apply subst_term_shift ].
  Qed.

  (** **The** lemma: the universal closure of an induction instance follows
      from the single induction axiom [ax_induction (IndS k Q)], whose
      predicate binds the parameters *inside* and is therefore closed. *)
  Lemma forall_induction_L k Q (L : list form) : bounded (S k) Q ->
    L ⊢ ax_induction (IndS k Q) ->
    L ⊢ forall_times k (ax_induction Q).
  Proof.
    intros HQ Hax.
    assert (Hall : L ⊢ ∀ (IndS k Q)).
    { eapply IE; [ eapply IE; [ exact Hax | ] | ].
      - (* base: at induction point zero the conclusion IS the first hypothesis *)
        apply indS_intro; [ exact HQ | ]. intros rho.
        apply II. rewrite <- (q_zero_inst Q (psub k rho)).
        eapply CE1. apply Ctx. now left.
      - (* step: IH gives Q at t, the step hypothesis carries it to σt *)
        apply AllI_named. intros t. cbn [subst_form]. apply II.
        rewrite step_sub_form.
        apply indS_intro; [ exact HQ | ]. intros rho.
        assert (HC : ((IndS k Q)[t..] :: L) ⊢ (IndS k Q)[t..]) by (apply Ctx; now left).
        pose proof (indS_elim HQ HC rho) as HIH.
        apply II.
        enough (Hst : ((IndH Q)[psub k rho] :: (IndS k Q)[t..] :: L)
                  ⊢ ((Q[up (psub k rho)] → Q[σ $0 .: ↑][up (psub k rho)])[t..])).
        { cbn [subst_form] in Hst.
          rewrite (q_up_inst Q (psub k rho) t), (q_step_inst Q (psub k rho) t) in Hst.
          eapply IE; [ exact Hst | ].
          eapply IE; [ eapply Weak; [ exact HIH | apply incl_tl, incl_refl ] | ].
          apply Ctx. now left. }
        apply AllE. eapply CE2. apply Ctx. now left. }
    apply forall_times_intro'. intros rho.
    unfold ax_induction. cbn [subst_form].
    apply II. apply II. apply AllI_named. intros t.
    rewrite (q_up_inst Q (psub k rho) t).
    eapply IE.
    - eapply indS_elim; [ exact HQ | ].
      apply (AllE t). eapply Weak; [ exact Hall | ].
      apply incl_tl, incl_tl, incl_refl.
    - rewrite indH_inst. apply CI.
      + rewrite <- (q_zero_inst Q (psub k rho)). apply Ctx. right. now left.
      + apply Ctx. now left.
  Qed.

  (** ** The lift *)

  Lemma PAeq_forall_induction k Q :
    bounded (S k) Q -> PAeq ⊢T forall_times k (ax_induction Q).
  Proof.
    intros HQ. exists [ax_induction (IndS k Q)]. split.
    - intros a [<-|[]]. apply PAeq_induction.
    - apply forall_induction_L; [ exact HQ | apply Ctx; now left ].
  Qed.

  (** The two arities [BF] actually uses. *)
  Lemma PAeq_ind2 Q : bounded 3 Q -> PAeq ⊢T (∀ (∀ (ax_induction Q))).
  Proof. intros H. exact (PAeq_forall_induction (k := 2) H). Qed.

  Lemma PAeq_ind3 Q : bounded 4 Q -> PAeq ⊢T (∀ (∀ (∀ (ax_induction Q)))).
  Proof. intros H. exact (PAeq_forall_induction (k := 3) H). Qed.

  Lemma PAeq_prov a : PAeq a -> PAeq ⊢T a.
  Proof.
    intros H. exists [a]. split; [ intros ? [<-|[]]; exact H | apply Ctx; now left ].
  Qed.

  Lemma PAeq_proves_Qeq a : In a Qeq -> PAeq ⊢T a.
  Proof.
    intros H. apply (PA_extends_Q (Γ := nil)); [ | intros ? [] ].
    cbn. apply Ctx. exact H.
  Qed.

  Lemma PAeq_proves_BF a : In a BF -> PAeq ⊢T a.
  Proof.
    unfold BF. intros H.
    destruct H as [<-|H]; [ apply PAeq_prov, PAeq_induction | ].
    destruct H as [<-|H]; [ apply PAeq_ind2; solve_bounds | ].
    destruct H as [<-|H]; [ apply PAeq_ind3; solve_bounds | ].
    repeat (destruct H as [<-|H]; [ apply PAeq_prov, PAeq_induction | ]).
    now apply PAeq_proves_Qeq.
  Qed.

  Theorem beta_to_PA φ : BF ⊢ φ -> PAeq ⊢T φ.
  Proof. intros H. eapply tprv_list_cut; [ exact PAeq_proves_BF | exact H ]. Qed.

End BetaToPA.
