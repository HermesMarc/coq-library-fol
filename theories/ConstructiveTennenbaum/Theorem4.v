(** * Theorem 4: the clean β-version of Tennenbaum's theorem.

    In every non-standard model of PA there is an element [c] such that
    [λn. M ⊨ β(c,n̄) = 0] is not decidable.

    The point of the whole development is the word "clean": the code [c]
    is produced by *soundness of an object-level [∃]* (Theorem 3), not by
    an Overspill argument that decides an undecidable predicate under a
    double negation.  So the conclusion is [∃c, ¬Dec …] rather than
    [¬¬∃c, ¬Dec …], and the assumptions are only [CT_Q_syn] and
    [nonStd D] — no Markov principle, no stability of [std]. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics BetaTheorems.
From FOL.Incompleteness Require Import qdec sigma1.
From FOL.Tennenbaum Require Import Peano Coding SyntheticInType Formulas
                                   NumberUtils MoreDecidabilityFacts HA_insep.
From FOL.ConstructiveTennenbaum Require Import Delta0 Delta0_dec BoundedRosser
                                               BetaToPA Delta0Kernels
                                               BetaCollection Theorem3.
From Stdlib Require Import String List Lia.
Import ListNotations.
Import PaOrderNotation.
Import Vector.VectorNotations.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Section Model.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.

  Variable D : Type.
  Variable I : interp D.
  Definition I'' := Peano.I' I.
  Existing Instance I''.

  Context (axioms : forall ax, PAeq ax -> forall ρ, sat (Peano.I' I) ρ ax).

  Notation "x 'i=' y" :=
    (@i_atom PA_funcs_signature PA_preds_signature D I Eq ([x ; y])) (at level 40).
  Notation "'iσ' x" :=
    (@i_func PA_funcs_signature PA_preds_signature D I Succ ([x])) (at level 37).
  Notation "x 'i⊕' y" :=
    (@i_func PA_funcs_signature PA_preds_signature D I Plus ([x ; y])) (at level 39).
  Notation "'i0'" :=
    (i_func (Σ_funcs:=PA_funcs_signature) (f:=Zero) ([])) (at level 2).

  (** Every [PAeq]-theorem holds in the model. *)
  Lemma PA_sat φ : PAeq ⊢TI φ -> forall ρ, sat (Peano.I' I) ρ φ.
  Proof.
    intros H ρ. eapply tsoundness; [ exact H | ].
    intros ψ Hψ. now apply axioms.
  Qed.

  (** The decoded predicate.  [beta3] is [bounded 3] with [$2 = c],
      [$1 = i], [$0 = r], so the environment beyond slot 2 is irrelevant
      and we may fix it. *)
  Definition betaS (c i r : D) : Prop :=
    sat (Peano.I' I) (r .: i .: c .: (fun _ => i0)) beta3.

  Definition beta_zero (c : D) (n : nat) : Prop := betaS c (inu n) i0.

  Lemma betaO_sat (c i r : term) ρ :
    sat (Peano.I' I) ρ (betaO c i r) <-> betaS (eval ρ c) (eval ρ i) (eval ρ r).
  Proof.
    unfold betaO, betaS. rewrite sat_comp.
    apply (bound_ext _ beta3_bounded).
    intros [|[|[|k]]] Hk; cbn; reflexivity || lia.
  Qed.

  (** The guard of [Coll] is the library's [⧀], read in the model.  Since the
      order consolidation this needs no HOAS bridge — [⧀] is [PAlt], a concrete
      formula, so [cbn] does the work. *)
  Definition ltS (x y : D) : Prop := exists d : D, y = iσ x i⊕ d.

  Lemma PAlt_sat (x y : term) ρ :
    sat (Peano.I' I) ρ (x ⧀ y) <-> ltS (eval ρ x) (eval ρ y).
  Proof.
    unfold PAlt, ltS. cbn. split; intros [d Hd]; exists d;
      revert Hd; rewrite !eval_comp; cbn; tauto.
  Qed.

  (** [num_lt_nonStd] produces the [sless] shape [y = σ(x + d)] instead.
      [sless] is in the read-only [Tennenbaum/Peano.v], so one [add_rec] still
      bridges them — but this is now a bridge between two *library* relations,
      not between the library and a bespoke β order, and it is the only place
      the two orders meet. *)
  Lemma sless_to_ltS x y : (exists d, y = iσ (x i⊕ d)) -> ltS x y.
  Proof.
    intros [d Hd]. exists d. rewrite add_rec; [ | exact axioms ]. exact Hd.
  Qed.

  (** ** Theorem 3, transported into the model.

      This is where the clean [∃c] appears: it is simply the witness of
      an object-level [∃] under soundness — no case analysis in the
      meta-theory, hence no double negation. *)
  Lemma Thm3_model α β :
    bounded 2 α -> bounded 2 β -> Δ0 α -> Δ0 β ->
    forall (b n : D) (ρ : env D), exists c : D,
      forall u : D,
        sat (Peano.I' I) (u .: c .: n .: b .: ρ) ($0 ⧀ $2) ->
        exists r : D,
          sat (Peano.I' I) (r .: u .: c .: n .: b .: ρ) (betaO $2 $1 $0)
          /\ sat (Peano.I' I) (r .: u .: c .: n .: b .: ρ) (Val α β $4 $1 $0).
  Proof.
    intros Hα Hβ Dα Dβ b n ρ.
    pose proof (PA_sat (@Thm3_prv intu α β Hα Hβ Dα Dβ) ρ) as H.
    unfold Thm3, Coll, Coll_pred in H. cbn [sat] in H.
    destruct (H b n) as [c Hc]. exists c. exact Hc.
  Qed.

  (** The value predicate read in the model.  [Val] is transparent, so this
      is just [cbn]; the two [RB] occurrences stay folded because [RB] is
      [Opaque]. *)
  Lemma Val_sat α β (B x y : term) ρ :
    sat (Peano.I' I) ρ (Val α β B x y) <->
      ( (sat (Peano.I' I) ρ (RB B x α β) -> eval ρ y = i0)
        /\ (sat (Peano.I' I) ρ (RB B x β α) -> eval ρ y = iσ i0) ).
  Proof. unfold Val. cbn. tauto. Qed.

  (** Introduction rule for the bounded Rosser formula in the model.
      [RB] is [Opaque] in [Theorem3.v] — [unfold] still works, [cbn] does
      not.  Only this direction is needed: Theorem 3 *consumes* [RB], so
      we always have to build one. *)
  Lemma RB_sat_intro B x ϕ ψ ρ (w : D) :
    bounded 2 ϕ -> bounded 2 ψ ->
    (exists k, eval ρ B = w i⊕ k) ->
    sat (Peano.I' I) (w .: eval ρ x .: (fun _ => i0)) ϕ ->
    (~ exists v : D, (exists k, w = v i⊕ k)
                  /\ sat (Peano.I' I) (v .: eval ρ x .: (fun _ => i0)) ψ) ->
    sat (Peano.I' I) ρ (RB B x ϕ ψ).
  Proof.
    intros Hϕ Hψ Hle Hϕw Hno. unfold RB. cbn. exists w. repeat split.
    - destruct Hle as [k Hk]. exists k. rewrite !eval_comp. cbn. exact Hk.
    - rewrite sat_comp. eapply (bound_ext _ Hϕ); [ | exact Hϕw ].
      intros [|[|k]] Hk; cbn; rewrite ?eval_comp; cbn; reflexivity || lia.
    - intros [v [Hv Hψv]]. apply Hno. exists v. split.
      + destruct Hv as [k Hk]. now exists k.
      + rewrite sat_comp in Hψv. eapply (bound_ext _ Hψ); [ | exact Hψv ].
        intros [|[|k]] Hk; cbn; rewrite ?eval_comp; cbn; reflexivity || lia.
  Qed.

  Lemma Qeq_to_PA φ : Qeq ⊢I φ -> PAeq ⊢TI φ.
  Proof.
    intros H. eapply tprv_list_cut; [ | exact H ].
    intros a Ha. now apply PAeq_proves_Qeq.
  Qed.

  (** [rosser_matrix] read in the model, with the environment truncated. *)
  Lemma rosser_matrix_sat ϕ ψ (w u : D) ρ0 :
    bounded 2 ϕ -> bounded 2 ψ ->
    sat (Peano.I' I) (w .: u .: ρ0) (rosser_matrix ϕ ψ) ->
    sat (Peano.I' I) (w .: u .: (fun _ => i0)) ϕ
    /\ ~ exists v : D, (exists k, w = v i⊕ k)
                    /\ sat (Peano.I' I) (v .: u .: (fun _ => i0)) ψ.
  Proof.
    intros Hϕ Hψ Hm. unfold rosser_matrix in Hm. cbn [sat] in Hm.
    destruct Hm as [H1 H2]. split.
    - eapply (bound_ext _ Hϕ); [ | exact H1 ].
      intros [|[|k]] Hk; cbn; reflexivity || lia.
    - intros [v [Hv Hψv]]. apply H2. exists v. split.
      + exact Hv.
      + rewrite sat_comp. eapply (bound_ext _ Hψ); [ | exact Hψv ].
        intros [|[|k]] Hk; cbn; reflexivity || lia.
  Qed.

  Lemma RB_from_matrix B x ϕ ψ ρ (w : D) :
    bounded 2 ϕ -> bounded 2 ψ ->
    (exists k, eval ρ B = w i⊕ k) ->
    sat (Peano.I' I) (w .: eval ρ x .: (fun _ => i0)) (rosser_matrix ϕ ψ) ->
    sat (Peano.I' I) ρ (RB B x ϕ ψ).
  Proof.
    intros Hϕ Hψ Hle Hm.
    destruct (rosser_matrix_sat Hϕ Hψ Hm) as [H1 H2].
    eapply RB_sat_intro; eassumption.
  Qed.

  (** Σ₁-witnessing: a [Q]-proof of a Rosser formula at a numeral yields a
      *standard* witness, which a non-standard [e] therefore bounds. *)
  Lemma matrix_sat_of_prv ϕ ψ n w :
    bounded 2 ϕ -> bounded 2 ψ ->
    Qeq ⊢I (rosser_matrix ϕ ψ)[up (num n)..][(num w)..] ->
    sat (Peano.I' I) (inu w .: inu n .: (fun _ => i0)) (rosser_matrix ϕ ψ).
  Proof.
    intros Hϕ Hψ H.
    pose proof (PA_sat (Qeq_to_PA H) (fun _ => i0)) as Hs.
    rewrite !sat_comp in Hs.
    eapply (bound_ext _ (bounded_rosser_matrix Hϕ Hψ)); [ | exact Hs ].
    intros [|[|k]] Hk; cbn; rewrite ?eval_comp; cbn;
      rewrite ?num_subst, ?eval_num; reflexivity || lia.
  Qed.

  Lemma rosser_witness ϕ ψ n :
    Δ0 ϕ -> Δ0 ψ -> bounded 2 ϕ -> bounded 2 ψ ->
    Qeq ⊢I (rosser ϕ ψ)[(num n)..] ->
    exists w, sat (Peano.I' I) (inu w .: inu n .: (fun _ => i0)) (rosser_matrix ϕ ψ).
  Proof.
    intros Dϕ Dψ Hϕ Hψ H.
    rewrite rosser_unfold in H. cbn [subst_form] in H.
    assert (Hb : bounded 1 ((rosser_matrix ϕ ψ)[up (num n)..])).
    { eapply subst_bounded_max; [ | apply (bounded_rosser_matrix Hϕ Hψ) ].
      intros [|k] Hk; cbn; [ constructor; lia | ].
      destruct k; [ | lia ]. cbn. rewrite num_subst. apply closed_num. }
    destruct (@Σ1_witness intu _
                (Sigma_Delta (Δ0_Qdec (Δ0_subst (Δ0_rosser_matrix Dϕ Dψ) _))) Hb H)
      as [w Hw].
    exists w. now apply matrix_sat_of_prv.
  Qed.

  (** β is a function, read in the model — needed to turn "the value at
      [n] is a successor" into "it is not [0]". *)
  Lemma beta_inj_O :
    PAeq ⊢TI (∀ (∀ (∀ (∀ (betaO $3 $2 $1 → betaO $3 $2 $0 → $1 == $0))))).
  Proof. apply beta_to_PA. unfold betaO, beta3. cbn. apply beta_inj. Qed.

  Lemma betaS_inj (c i r1 r2 : D) : betaS c i r1 -> betaS c i r2 -> r1 = r2.
  Proof.
    intros H1 H2.
    pose proof (PA_sat beta_inj_O (fun _ => i0)) as H. cbn [sat] in H.
    apply (H c i r1 r2); apply betaO_sat; cbn; assumption.
  Qed.

  Lemma zero_neq_succ (x : D) : i0 = iσ x -> False.
  Proof.
    intros Hx.
    pose proof (PA_sat (PAeq_prov PAeq_discr) (fun _ => i0)) as H.
    cbn in H. apply (H x). now symmetry.
  Qed.

  (** ** Theorem 4. *)
  Theorem Tennenbaum_beta :
    @CT_Q_syn intu -> nonStd D -> exists c : D, ~ Dec (beta_zero c).
  Proof.
    intros ct [e He].
    destruct (Δ0_kernel_Insep ct) as (α & β & Dα & Hα & Dβ & Hβ & Hdis & Hsep).
    destruct (Thm3_model Hα Hβ Dα Dβ e e (fun _ => i0)) as [c Hc].
    exists c. intros HDec. apply (Hsep (beta_zero c) HDec).
    - (* the α-side lands on value [0] *)
      intros n Hn.
      assert (Hr : Qeq ⊢I (rosser α β)[(num n)..]).
      { eapply rosser_inherit; try eassumption.
        - now apply Δ0_Qdec.
        - now apply Δ0_Qdec.
        - intros m H1 H2. now apply (Hdis m). }
      destruct (rosser_witness Dα Dβ Hα Hβ Hr) as [w Hw].
      destruct (Hc (inu n)) as [r [Hbeta HV]].
      (* [num_lt_nonStd] must be given [axioms] explicitly: left implicit, its
         [interp] is inferred as [I] rather than [I''] and unification fails. *)
      { apply PAlt_sat. cbn. apply sless_to_ltS. exact (num_lt_nonStd axioms n He). }
      apply Val_sat in HV. destruct HV as [HV0 _].
      assert (Hr0 : r = i0).
      { apply HV0. eapply RB_from_matrix; [ exact Hα | exact Hβ | | exact Hw ].
        cbn. destruct (Tennenbaum_insep.num_le_nonStd axioms w He) as [d Hd].
        now exists d. }
      apply (proj1 (betaO_sat $2 $1 $0
                      (r .: inu n .: c .: e .: e .: (fun _ => i0)))) in Hbeta.
      unfold beta_zero. cbn in Hbeta. now rewrite <- Hr0.
    - (* the β-side lands on value [1], hence not on [0] *)
      intros n Hn Hbz.
      assert (Hr : Qeq ⊢I (rosser β α)[(num n)..]).
      { eapply rosser_inherit; try eassumption.
        - now apply Δ0_Qdec.
        - now apply Δ0_Qdec.
        - intros m H1 H2. now apply (Hdis m). }
      destruct (rosser_witness Dβ Dα Hβ Hα Hr) as [w Hw].
      destruct (Hc (inu n)) as [r [Hbeta HV]].
      (* [num_lt_nonStd] must be given [axioms] explicitly: left implicit, its
         [interp] is inferred as [I] rather than [I''] and unification fails. *)
      { apply PAlt_sat. cbn. apply sless_to_ltS. exact (num_lt_nonStd axioms n He). }
      apply Val_sat in HV. destruct HV as [_ HV1].
      assert (Hr1 : r = iσ i0).
      { apply HV1. eapply RB_from_matrix; [ exact Hβ | exact Hα | | exact Hw ].
        cbn. destruct (Tennenbaum_insep.num_le_nonStd axioms w He) as [d Hd].
        now exists d. }
      apply (proj1 (betaO_sat $2 $1 $0
                      (r .: inu n .: c .: e .: e .: (fun _ => i0)))) in Hbeta.
      cbn in Hbeta. rewrite Hr1 in Hbeta.
      eapply zero_neq_succ.
      eapply betaS_inj; [ exact Hbz | exact Hbeta ].
  Qed.

End Model.
