(** * Theorem 3: HA-provable β-coding of the bounded Rosser formulas.

    The payoff of the Δ₀ layer.  Because the *bounded* Rosser formulas are
    syntactically Δ₀ (BoundedRosser.v) and Δ₀ formulas are provably decidable
    in HA (Delta0_dec.v), the code [c] can be chosen at each position without
    a case split in the meta-theory — so the conclusion is a clean [∃c], not
    [¬¬∃c] as in the prime-power development.

    The β bookkeeping is *not* here: it is [Coll] of BetaCollection.v, which
    codes an initial segment of any HA-provably total relation.  What is left
    in this file is the RB layer (the bounded Rosser formula with its argument
    made explicit) and one implication — [Val_total] — which says that a pair
    HA decides and proves disjoint admits a value at every point.  That single
    lemma is the entire mathematical content of Theorem 3. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics BetaTheorems.
From FOL.Incompleteness Require Import qdec.
From FOL.ConstructiveTennenbaum Require Import Delta0 Delta0_dec BoundedRosser BetaToPA BetaCollection.
From Stdlib Require Import String List Lia.
Import ListNotations.
Import PaOrderNotation.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Section Thm3.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  (** ** [RB]: the bounded Rosser formula with its *argument* made explicit.

      [rosser_bounded B ϕ ψ] carries its argument in slot [$0], so
      instantiating the argument means substituting into the formula —
      and since [ϕ], [ψ] are opaque [form] variables, that substitution
      is stuck and *stacks*: [ϕ[σ][τ][ρ]…].  Those stacks never collapse
      ([subst_comp] is a propositional equation, not a conversion), so
      nothing one can write by hand is convertible to what the Proofmode
      produces, and [ctx] / [fapply] silently no-op against it.

      [RB B x ϕ ψ] fixes this the same way [betaO] does: the argument [x]
      is a *term parameter*, and [RB_subst] lets any substitution be
      pushed onto the two term arguments instead of into the formula.
      Together with [Opaque RB] below — which stops [cbn] / [simpl_subst]
      from computing a substitution into the body in the first place —
      every occurrence stays in the folded form [RB B x ϕ ψ] with [B],
      [x] normalised terms, which is exactly what [ctx] matches. *)
  Definition RB (B x : term) (ϕ ψ : form) : form :=
    ∃ ($0 ⧀= B`[↑]) ∧ (ϕ[$0 .: (x`[↑])..] ∧ ¬ ∃ ($0 ⧀= $1) ∧ ψ[$0 .: (x`[↑]`[↑])..]).

  (** The bridge back to [BoundedRosser.v].  Note the [B`[↑]]: [RB] takes
      the bound as it is read in the *outer* context, [rosser_bounded]
      takes it one binder further in. *)
  Lemma RB_unfold B x ϕ ψ :
    bounded 2 ϕ -> bounded 2 ψ -> RB B x ϕ ψ = (rosser_bounded (B`[↑]) ϕ ψ)[x..].
  Proof.
    intros Hϕ Hψ. unfold RB, rosser_bounded, rosser_matrix. cbn [subst_form].
    f_equal. f_equal.
    - rewrite le_subst_inst, subst_term_up_shift, shift_subst_term. reflexivity.
    - f_equal.
      + apply (bounded_subst Hϕ). intros [|[|k]] Hk; cbn; reflexivity || lia.
      + f_equal. f_equal.
        * rewrite le_subst_inst. cbn [subst_term]. f_equal.
          rewrite subst_comp. apply (bounded_subst Hψ).
          intros [|[|k]] Hk; cbn; reflexivity || lia.
  Qed.

  (** The whole point: substitution passes to the term arguments. *)
  Lemma RB_subst B x ϕ ψ ξ :
    bounded 2 ϕ -> bounded 2 ψ -> (RB B x ϕ ψ)[ξ] = RB (B`[ξ]) (x`[ξ]) ϕ ψ.
  Proof.
    intros Hϕ Hψ. unfold RB. cbn [subst_form]. f_equal. f_equal.
    - rewrite le_subst_inst, subst_term_up_shift. reflexivity.
    - f_equal.
      + rewrite subst_comp. apply (bounded_subst Hϕ).
        intros [|[|k]] Hk; cbn; [ reflexivity | | lia ].
        rewrite subst_term_up_shift. reflexivity.
      + f_equal. f_equal.
        * rewrite le_subst_inst. cbn [subst_term]. f_equal.
          rewrite subst_comp. apply (bounded_subst Hψ).
          intros [|[|k]] Hk; cbn; [ reflexivity | | lia ].
          rewrite !subst_term_up_shift. reflexivity.
  Qed.

  Lemma RB_bounded k B x ϕ ψ :
    bounded 2 ϕ -> bounded 2 ψ -> bounded_t k B -> bounded_t k x ->
    bounded k (RB B x ϕ ψ).
  Proof.
    intros Hϕ Hψ HB Hx. rewrite (RB_unfold B x Hϕ Hψ).
    eapply subst_bounded_max with (n := S k).
    - intros [|i] Hi; cbn; [ exact Hx | constructor; lia ].
    - apply unary_rosser_bounded; [ assumption | assumption | now apply bounded_t_up ].
  Qed.

  Lemma Δ0_RB B x ϕ ψ :
    bounded 2 ϕ -> bounded 2 ψ -> Δ0 ϕ -> Δ0 ψ -> Δ0 (RB B x ϕ ψ).
  Proof.
    intros Hϕ Hψ H1 H2. rewrite (RB_unfold B x Hϕ Hψ).
    apply Δ0_subst. now apply Δ0_rosser_bounded.
  Qed.

  (** Seal it.  From here on [subst_form] cannot compute into [RB], so
      every substitution instance shows up as [(RB B x ϕ ψ)[ξ]] and is
      re-folded by [RB_subst].  Nothing below needs to look inside. *)
  Opaque RB.

  (** ** The value predicate.

      [Val α β B x y] says "[y] is a correct value at [x] for the pair of
      bounded Rosser formulas at bound [B]": zero if the α-side holds, one if
      the β-side does.  This is the [Ψ] that [Coll] is instantiated at, so it
      carries [B], [x] and [y] as *term* parameters and comes with its
      substitution lemma, exactly like [RB]. *)
  Definition Val (α β : form) (B x y : term) : form :=
    (RB B x α β → y == zero) ∧ (RB B x β α → y == σ zero).

  Lemma Val_subst α β :
    bounded 2 α -> bounded 2 β ->
    forall B x y ξ, (Val α β B x y)[ξ] = Val α β (B`[ξ]) (x`[ξ]) (y`[ξ]).
  Proof.
    intros Hα Hβ B x y ξ. unfold Val. cbn [subst_form].
    rewrite (RB_subst B x ξ Hα Hβ), (RB_subst B x ξ Hβ Hα). reflexivity.
  Qed.

  Lemma eq_bounded k (s t : term) :
    bounded_t k s -> bounded_t k t -> bounded k (s == t).
  Proof.
    intros Hs Ht. apply bounded_atom.
    intros u [->|[->|H]%vec_cons_inv]%vec_cons_inv;
      [ exact Hs | exact Ht | inversion H ].
  Qed.

  Lemma Val_bounded α β :
    bounded 2 α -> bounded 2 β ->
    forall k B x y, bounded_t k B -> bounded_t k x -> bounded_t k y ->
      bounded k (Val α β B x y).
  Proof.
    intros Hα Hβ k B x y HB Hx Hy. unfold Val.
    constructor; constructor.
    - now apply RB_bounded.
    - apply eq_bounded; [ exact Hy | solve_bounds ].
    - now apply RB_bounded.
    - apply eq_bounded; [ exact Hy | solve_bounds ].
  Qed.

  (** ** The one implication that is not bookkeeping.

      If HA decides the β-side and proves the two sides disjoint, then HA
      proves a value exists at every point.  Deciding *one* of the two
      formulas is enough: the decision fixes the value, and whichever clause
      is not the stored value is refuted — by disjointness in the positive
      case, by the failed decision in the negative one.  The four-case split
      of the classical argument collapses to two.

      This is the only place in the development where decidability and
      disjointness are used, and they are used at the same single point. *)
  Lemma Val_total (L : list form) α β B x :
    bounded 2 α -> bounded 2 β -> incl Qeq L ->
    L ⊢ (RB B x β α ∨ ¬ RB B x β α) ->
    L ⊢ (RB B x α β → RB B x β α → ⊥) ->
    L ⊢ (∃ (Val α β (B`[↑]) (x`[↑]) $0)).
  Proof.
    intros Hα Hβ HQ Hdec Hdisj.
    (* [fexists] unfolds the transparent [Val] on its own; what it leaves
       stuck are the two [RB] occurrences, which [RB_subst] re-folds. *)
    fstart. fdestruct Hdec as "[R|R]".
    - (* the β-side holds: store one, refute the α-side by disjointness *)
      fexists (σ zero).
      rewrite (RB_subst (B`[↑]) (x`[↑]) _ Hα Hβ), (RB_subst (B`[↑]) (x`[↑]) _ Hβ Hα).
      rewrite !shift_subst_term. fsplit.
      + fintros "H". fexfalso. fapply Hdisj; ctx.
      + fintros "H". fapply ax_refl.
    - (* the β-side fails: store zero, refute it by the failed decision *)
      fexists zero.
      rewrite (RB_subst (B`[↑]) (x`[↑]) _ Hα Hβ), (RB_subst (B`[↑]) (x`[↑]) _ Hβ Hα).
      rewrite !shift_subst_term. fsplit.
      + fintros "H". fapply ax_refl.
      + fintros "H". fexfalso. fapply "R". ctx.
  Qed.

  (** ** Statement of Theorem 3. *)
  Definition Thm3 (α β : form) : form := Coll (Val α β).



  (** ** Assembling Theorem 3.

      [Thm3_assemble] wants a *list* context, so we exhibit one: the
      induction axiom for the step, the five β-interface facts, the two
      universally quantified side conditions, and [AxD] (the axioms
      [rosser_bounded_disj'] runs over, which contains [Qeq]).  Every
      entry is [PAeq]-provable, so [tprv_list_cut] lifts the result back
      to the theory level. *)

  Lemma Qeq_bounded0 φ : In φ Qeq -> bounded 0 φ.
  Proof.
    unfold Qeq, EQ, Q. cbn. intros H.
    repeat (destruct H as [<-|H]); try solve_bounds; try contradiction.
  Qed.

  Definition AxD : list form :=
    [ax_induction (∀ ((¬($0 ⧀= $1)) ∧ ¬($1 ⧀= $0)) → ⊥)] ++ Qeq.

  Lemma AxD_bounded0 φ : In φ AxD -> bounded 0 φ.
  Proof.
    intros [<-|H]; [ | now apply Qeq_bounded0 ].
    unfold ax_induction, PAle. solve_bounds.
  Qed.

  (** [AxD] is closed, hence stable under substitution — which is what
      lets [subst_Weak] be undone by [Weak]. *)
  Lemma AxD_subst_incl xi : incl (map (subst_form xi) AxD) AxD.
  Proof.
    intros ψ [φ [<- Hφ]]%in_map_iff.
    rewrite (bounded_0_subst _ (AxD_bounded0 Hφ)). exact Hφ.
  Qed.

  Lemma AxD_wf : forall a, In a AxD -> PAeq ⊢T a.
  Proof.
    intros a [<-|H]; [ apply PAeq_prov, PAeq_induction | now apply PAeq_proves_Qeq ].
  Qed.

  (** Disjointness for [RB], at an arbitrary bound and argument.  This is
      [rosser_bounded_disj'] pushed along [x..]; [RB_unfold] is exactly
      the identity that makes the substituted statement folded again. *)
  Lemma RB_disj_AxD B x α β :
    bounded 2 α -> bounded 2 β -> AxD ⊢ (RB B x α β → RB B x β α → ⊥).
  Proof.
    intros Hα Hβ.
    rewrite (RB_unfold B x Hα Hβ), (RB_unfold B x Hβ Hα).
    pose proof (subst_Weak (x..) (rosser_bounded_disj' (B`[↑]) Hα Hβ)) as H.
    cbn [subst_form] in H.
    eapply Weak; [ exact H | apply AxD_subst_incl ].
  Qed.

  (** Both side conditions of [Thm3_step] are families indexed by terms,
      so they must come from a *single* universally quantified formula —
      otherwise no finite context could hold them all. *)
  Lemma RB_disj_all α β :
    bounded 2 α -> bounded 2 β ->
    AxD ⊢ forall_times 2 (RB $1 $0 α β → RB $1 $0 β α → ⊥).
  Proof.
    intros Hα Hβ. apply forall_times_intro'. intros rho.
    cbn [subst_form].
    rewrite (RB_subst $1 $0 (psub 2 rho) Hα Hβ), (RB_subst $1 $0 (psub 2 rho) Hβ Hα).
    cbn [subst_term]. rewrite !psub_lt by lia.
    now apply RB_disj_AxD.
  Qed.

  Lemma RB_dec_all α β :
    bounded 2 α -> bounded 2 β -> Δ0 α -> Δ0 β ->
    PAeq ⊢T forall_times 2 (RB $1 $0 β α ∨ ¬ RB $1 $0 β α).
  Proof.
    intros Hα Hβ Dα Dβ. apply Δ0_dec.
    - now apply Δ0_RB.
    - apply RB_bounded; solve [ assumption | apply bounded_var; lia ].
  Qed.

  Lemma RB_dec_inst (A : list form) α β :
    bounded 2 α -> bounded 2 β ->
    A ⊢ forall_times 2 (RB $1 $0 β α ∨ ¬ RB $1 $0 β α) ->
    forall B x, A ⊢ (RB B x β α ∨ ¬ RB B x β α).
  Proof.
    intros Hα Hβ H B x.
    pose proof (forall_times_elim H (x .: B .: var)) as H'.
    cbn [subst_form] in H'.
    rewrite !(RB_subst $1 $0 _ Hβ Hα) in H'.
    cbn [subst_term] in H'. rewrite !psub_lt in H' by lia.
    cbn [scons] in H'. exact H'.
  Qed.

  Lemma RB_disj_inst (A : list form) α β :
    bounded 2 α -> bounded 2 β ->
    A ⊢ forall_times 2 (RB $1 $0 α β → RB $1 $0 β α → ⊥) ->
    forall B x, A ⊢ (RB B x α β → RB B x β α → ⊥).
  Proof.
    intros Hα Hβ H B x.
    pose proof (forall_times_elim H (x .: B .: var)) as H'.
    cbn [subst_form] in H'.
    rewrite !(RB_subst $1 $0 _ Hα Hβ), !(RB_subst $1 $0 _ Hβ Hα) in H'.
    cbn [subst_term] in H'. rewrite !psub_lt in H' by lia.
    cbn [scons] in H'. exact H'.
  Qed.


  Definition L3 (α β : form) : list form :=
       ax_induction (IndS 1 (Coll_pred (Val α β)))
    :: (<< ∀' a, ∃' c, beta c zero a)
    :: (<< ∀' x, ¬ (x ≺ zero))
    :: (<< ∀' N c a, ∃' c',
          (∀' i, (i ≺ N) → ∃' r, beta c i r ∧ beta c' i r) ∧ beta c' N a)
    :: (<< ∀' c i r1 r2, beta c i r1 → beta c i r2 → (r1 == r2))
    :: (<< ∀' x y, (x ≺ σ y) → ((x == y) ∨ (x ≺ y)))
    :: forall_times 2 (RB $1 $0 β α ∨ ¬ RB $1 $0 β α)
    :: forall_times 2 (RB $1 $0 α β → RB $1 $0 β α → ⊥)
    :: AxD.

  Lemma L3_wf α β :
    bounded 2 α -> bounded 2 β -> Δ0 α -> Δ0 β ->
    forall a, In a (L3 α β) -> PAeq ⊢T a.
  Proof.
    intros Hα Hβ Dα Dβ a.
    intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|H]]]]]]]].
    - apply PAeq_prov, PAeq_induction.
    - apply beta_init_PA.
    - apply nlt_O_PA.
    - apply beta_coding_PA.
    - apply beta_inj_PA.
    - apply lt_S_split_PA.
    - now apply RB_dec_all.
    - eapply tprv_list_cut; [ exact AxD_wf | now apply RB_disj_all ].
    - now apply AxD_wf.
  Qed.

  Lemma incl_Qeq_L3 α β : incl Qeq (L3 α β).
  Proof. intros φ Hφ. unfold L3, AxD. cbn. tauto. Qed.

  (** ** Theorem 3. *)
  Theorem Thm3_prv α β :
    bounded 2 α -> bounded 2 β -> Δ0 α -> Δ0 β -> PAeq ⊢T Thm3 α β.
  Proof.
    intros Hα Hβ Dα Dβ.
    (* [with (A := …)] is needed: left to unification, [L3_wf]'s own [α],
       [β] get solved by whichever [bounded 2 _] hypothesis comes first. *)
    eapply tprv_list_cut with (A := L3 α β); [ now apply L3_wf | ].
    unfold Thm3.
    apply (Coll_assemble (Val_bounded Hα Hβ)).
    - apply Ctx; unfold L3; now left.
    - apply Coll_base; apply Ctx; unfold L3; cbn [In]; tauto.
    - apply (Coll_step (Val_subst Hα Hβ)).
      + apply incl_Qeq_L3.
      + apply Ctx; unfold L3; cbn [In]; tauto.
      + apply Ctx; unfold L3; cbn [In]; tauto.
      + apply Ctx; unfold L3; cbn [In]; tauto.
      + (* the totality hypothesis: [Val_total] at every bound and argument *)
        intros b u. apply Val_total; try assumption.
        * apply incl_Qeq_L3.
        * apply RB_dec_inst; try assumption.
          apply Ctx; unfold L3; cbn [In]; tauto.
        * apply RB_disj_inst; try assumption.
          apply Ctx; unfold L3; cbn [In]; tauto.
  Qed.

End Thm3.
