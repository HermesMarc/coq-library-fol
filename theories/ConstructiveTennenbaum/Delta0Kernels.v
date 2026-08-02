From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.Incompleteness Require Import qdec sigma1 ctq.
From FOL.Tennenbaum Require Import SyntheticInType Church Tennenbaum_insep.
From FOL.ConstructiveTennenbaum Require Import Delta0.
From Stdlib Require Import String List Lia.
Import ListNotations.
Import PaOrderNotation.

Section Kern.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.

  Local Notation "rho '⊨N' phi" :=
    (@sat _ _ nat interp_nat falsity_on rho phi) (at level 20).

  Lemma natle_var rho i j : (rho ⊨N ($i ⧀= $j)) <-> rho i <= rho j.
  Proof.
    unfold PAle. cbn. split.
    - intros [k Hk]. lia.
    - intros H. exists (rho j - rho i). lia.
  Qed.

  Lemma sat_ext' (rho xi : nat -> nat) phi :
    (forall x, rho x = xi x) -> (rho ⊨N phi) -> (xi ⊨N phi).
  Proof. intros H. apply (proj1 (@sat_ext _ _ nat interp_nat falsity_on rho xi phi H)). Qed.

  Lemma Σ1s_normal φ : Σ1s φ -> forall n, bounded n φ ->
    exists ψ, Δ0 ψ /\ bounded (S n) ψ /\
      (forall rho, (rho ⊨N φ) <-> (rho ⊨N (∃ ψ))).
  Proof.
    induction 1 as [α HΣ IH | α HΔ]; intros n Hn.
    - apply bounded_S_quant in Hn.
      destruct (IH _ Hn) as (ψ0 & HΔ0 & Hb0 & Heq).
      exists (∃ (($0 ⧀= $1) ∧ ∃ (($0 ⧀= $2) ∧ ψ0[iter up 2 ↑]))).
      split; [ | split ].
      + apply (Δ0_bex $0), (Δ0_bex $1). now apply Δ0_subst.
      + repeat solve_bounds.
        eapply subst_bounded_max; [ | exact Hb0 ].
        intros [|[|i]] Hi; cbn; constructor; lia.
      + intros rho. split.
        * intros [d Hd]. apply Heq in Hd. destruct Hd as [e He].
          exists (Nat.max d e), d. split; [ apply natle_var; cbn; lia | ].
          exists e. split; [ apply natle_var; cbn; lia | ].
          apply sat_comp. eapply sat_ext'; [ | exact He ].
          intros [|[|i]]; reflexivity.
        * intros [z [d [_ [e [_ He]]]]].
          exists d. apply Heq. exists e.
          apply sat_comp in He. eapply sat_ext'; [ | exact He ].
          intros [|[|i]]; reflexivity.
    - exists (α[↑]). split; [ | split ].
      + now apply Δ0_subst.
      + eapply subst_bounded_max; [ | exact Hn ].
        intros i Hi. cbn. constructor. lia.
      + intros rho. split.
        * intros H. exists 0. apply sat_comp. eapply sat_ext'; [ | exact H ].
          intros i. reflexivity.
        * intros [d Hd]. apply sat_comp in Hd. eapply sat_ext'; [ | exact Hd ].
          intros i. reflexivity.
  Qed.

  Lemma Σ1s_subst φ ρ : Σ1s φ -> Σ1s φ[ρ].
  Proof.
    induction 1 as [α H IH | α H] in ρ |-*.
    - cbn. constructor. apply IH.
    - constructor. now apply Δ0_subst.
  Qed.

  Lemma num_sat_transfer φ ψ m :
    (forall rho, (rho ⊨N φ) <-> (rho ⊨N ψ)) ->
    (interp_nat ⊨= φ[(num m)..]) <-> (interp_nat ⊨= ψ[(num m)..]).
  Proof.
    intros H. split; intros Hs rho; specialize (Hs rho);
      rewrite sat_comp in *; now apply H.
  Qed.

  Context {pei : peirce}.

  (** The numeral-level Δ₀ normal form.  We deliberately do *not* aim for the
      object-level biconditional that [Σ1_compression] proves: that stronger
      statement is what forces the commuted order [⧀='] into the witness, and
      it lands outside the syntactic Δ₀ class.  Inseparability — the only
      thing this is ever used for — is a property of the set of numerals a
      formula proves, so the numeral-indexed equivalence suffices. *)
  Lemma Σ1s_compression_num φ : Σ1s φ -> bounded 1 φ ->
    exists ψ, Δ0 ψ /\ bounded 2 ψ /\
      forall m, Qeq ⊢ φ[(num m)..] <-> Qeq ⊢ (∃ ψ)[(num m)..].
  Proof.
    intros HΣ Hb.
    destruct (Σ1s_normal HΣ Hb) as (ψ & HΔ & Hbψ & Heq).
    assert (HbE : bounded 1 (∃ ψ)) by (constructor; exact Hbψ).
    assert (HΣE : Σ1 (∃ ψ)) by (apply Sigma_exists, Sigma_Delta, Δ0_Qdec, HΔ).
    assert (HΣφ : Σ1 φ) by (now apply Σ1s_Σ1).
    exists ψ. split; [ exact HΔ | split; [ exact Hbψ | ] ].
    intros m.
    assert (Hb0 : forall χ, bounded 1 χ -> bounded 0 (χ[(num m)..])).
    { intros χ Hχ. eapply subst_bounded_max; [ | exact Hχ ].
      intros [|i] Hi; [ apply num_bound | lia ]. }
    split; intros H.
    - apply Σ1_completeness.
      + now apply Σ1_subst.
      + now apply Hb0.
      + apply (proj1 (num_sat_transfer m Heq)).
        apply Σ1_soundness; [ now apply Σ1_subst | now apply Hb0 | exact H ].
    - apply Σ1_completeness.
      + now apply Σ1_subst.
      + now apply Hb0.
      + apply (proj2 (num_sat_transfer m Heq)).
        apply Σ1_soundness; [ now apply Σ1_subst | now apply Hb0 | exact H ].
  Qed.

  (** ** Weak representability with a syntactically Σ₁ witness

      This is [ctq.ctq_weak_repr] with [Σ1] replaced by [Σ1s] throughout:
      the same formula [∃ φ[$0 .: (σ $1)..]] works, one only has to close
      [Σ1s] under substitution ([Σ1s_subst]) and to descend to the
      library's semantic [Σ1] (via [Σ1s_Σ1]) at the single point where
      [Σ1_witness] is invoked. *)
  Lemma ctq_weak_repr_syn (ct : CT_Q_syn) (P : nat -> Prop) :
    enumerable P -> exists φ,
    bounded 1 φ /\ Σ1s φ /\ forall x, P x <-> Qeq ⊢ φ[(num x)..].
  Proof.
    intros [f Hf].
    pose (f' := fun x => match f x with Some y => S y | None => 0 end).
    destruct (ct f') as (φ & Hb & HΣ & Hφ).
    exists (∃(φ[$0 .: (σ $1) ..])).
    repeat apply conj.
    { constructor. eapply subst_bounded_max; [ | eassumption ].
      intros [|[|n]] ?; repeat solve_bounds. }
    { constructor. apply Σ1s_subst, HΣ. }
    intros x. setoid_rewrite Hf.
    split.
    - intros [k Hk]. cbn.
      fexists (num k).
      specialize (Hφ k). fspecialize (Hφ (num (f' k))).
      rewrite num_subst in Hφ.
      replace (φ[_][_][_]) with (φ[num k .: $0 ..][(num (f' k))..]).
      { fapply Hφ. fapply ax_refl. }
      rewrite !subst_comp. eapply bounded_subst; [ eassumption | ].
      intros [|[|n]] ?; cbn; rewrite ?num_subst.
      + reflexivity.
      + unfold f'. rewrite Hk. reflexivity.
      + lia.
    - cbn. intros [k Hk]%Σ1_witness.
      2: { apply Σ1_subst, Σ1_subst, (Σ1s_Σ1 HΣ). }
      2: { rewrite subst_comp. eapply subst_bounded_max; [ | eassumption ].
        intros [|[|n]] ?; cbn.
        - constructor. lia.
        - repeat (solve_bounds; rewrite ?num_subst); apply num_bound.
        - lia. }
      exists k.
      enough (f' k = S x) as H.
      { unfold f' in H. now destruct (f k). }
      apply Q_num_inj.
      specialize (Hφ k). fspecialize (Hφ (num (S x))).
      rewrite num_subst in Hφ.
      fapply ax_sym. fapply Hφ.
      replace (φ[_][_][_]) with (φ[num k .: $0 ..][(σ num x)..]) in Hk; [ easy | ].
      rewrite !subst_comp. eapply bounded_subst; [ eassumption | ].
      intros [|[|n]] ?; cbn; rewrite ?num_subst; easy + lia.
  Qed.

End Kern.

(** * Inseparable formulas with syntactically Δ₀ kernels

    Everything below is intuitionistic ([⊢I]): [Tennenbaum_insep] needs
    soundness for the disjointness of its two predicates, so the peirce
    flag is pinned to [intu] rather than left as a section variable. *)
Section Insep.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.

  (** [Tennenbaum_insep.CT_Insep_pred] is stated in a section that assumes
      a formula representing the irreducible-number enumeration [Irred].
      [CT_Q] supplies one — up to the variable convention: [CT_Q] puts the
      argument at variable 0 ([φ[num x .: $0..]]) whereas the section wants
      it at variable 1 ([ψ[up (num x)..]]).  Swapping the two variables in
      the representing formula bridges the two. *)
  Lemma CT_Insep_pred' : @CT_Q intu -> Insep_pred.
  Proof.
    intros ct. destruct (@prime_div_relation intu ct) as (Π & HΠb & _ & HΠ).
    apply (@CT_Insep_pred (Π[$1 .: $0 ..])); [ | exact ct ].
    split.
    - eapply subst_bounded_max; [ | exact HΠb ].
      intros [|[|i]] Hi; cbn; solve_bounds; lia.
    - intros x.
      replace (Π[$1 .: $0..][up (num x)..]) with (Π[num x .: $0..]).
      { apply HΠ. }
      rewrite subst_comp. eapply bounded_subst; [ exact HΠb | ].
      intros [|[|k]] Hk; cbn; rewrite ?num_subst; try reflexivity; lia.
  Qed.

  (** The syntactic analogue of [Tennenbaum_insep.CT_Insep_form]: the two
      inseparable predicates are represented by *syntactically* Σ₁ formulas. *)
  Lemma CT_Insep_form_syn : @CT_Q_syn intu ->
    exists α β, bounded 1 α /\ Σ1s α /\ bounded 1 β /\ Σ1s β /\
      (forall n, ~ (Qeq ⊢I α[(num n)..] /\ Qeq ⊢I β[(num n)..])) /\
      (forall D, Dec D -> (forall n, Qeq ⊢I α[(num n)..] -> D n) ->
                          (forall n, Qeq ⊢I β[(num n)..] -> ~ D n) -> False).
  Proof.
    intros ct.
    destruct (CT_Insep_pred' (CT_Q_syn_CT_Q ct)) as (A & B & HA & HB & disj & H).
    destruct (@ctq_weak_repr_syn intu ct A HA) as (α & Hα1 & Hα2 & Ha).
    destruct (@ctq_weak_repr_syn intu ct B HB) as (β & Hβ1 & Hβ2 & Hb).
    exists α, β. repeat split; auto.
    - intros n ?. apply (disj n). now rewrite Ha, Hb.
    - setoid_rewrite <-Ha. setoid_rewrite <-Hb. apply H.
  Qed.

  (** ** The deliverable

      A pair of inseparable Σ₁ formulas whose kernels are syntactically
      [Δ0].  Compare [Tennenbaum_insep.Qdec_kernel_Insep], which only gets
      [Qdec] kernels: it goes through the object-level [Σ1_compression],
      whose normal form uses the commuted order [⧀='] and therefore falls
      outside the syntactic Δ₀ class.  Here [Σ1s_compression_num] provides
      instead a *numeral-level* equivalence, which is exactly the shape
      both inseparability clauses need. *)
  Theorem Δ0_kernel_Insep : @CT_Q_syn intu ->
    exists α β, Δ0 α /\ bounded 2 α /\ Δ0 β /\ bounded 2 β /\
      (forall n, ~ (Qeq ⊢I (∃ α)[(num n)..] /\ Qeq ⊢I (∃ β)[(num n)..])) /\
      (forall D, Dec D -> (forall n, Qeq ⊢I (∃ α)[(num n)..] -> D n) ->
                          (forall n, Qeq ⊢I (∃ β)[(num n)..] -> ~ D n) -> False).
  Proof.
    intros ct.
    destruct (CT_Insep_form_syn ct)
      as (α' & β' & Hα1 & Hα2 & Hβ1 & Hβ2 & disj & H).
    destruct (@Σ1s_compression_num intu α' Hα2 Hα1) as (α & HΔa & Hba & Ha).
    destruct (@Σ1s_compression_num intu β' Hβ2 Hβ1) as (β & HΔb & Hbb & Hb).
    exists α, β. repeat split; auto.
    - intros n [H1 H2]. apply (disj n).
      split; [ now apply Ha | now apply Hb ].
    - intros D DD H1 H2. apply (H D DD).
      + intros n Hn. apply H1, Ha, Hn.
      + intros n Hn. apply H2, Hb, Hn.
  Qed.

End Insep.
