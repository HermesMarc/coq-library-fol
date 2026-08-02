(** * β-collection: coded initial segments for an arbitrary predicate.

    This file isolates the *bookkeeping* half of the coding argument.  The
    mathematical content of Theorem 3 is a single implication about the
    Rosser formulas (see [Theorem3.v]); everything else is the generic fact
    that Gödel's β-function codes an initial segment of any relation that
    HA proves total:

      HA ⊢ ∀n. ∃c. ∀u ≺ n. ∃r. β(c,u,r) ∧ Ψ(u,r)          (given HA ⊢ ∀u. ∃y. Ψ(u,y))

    That is the β-function form of *bounded collection*, it mentions neither
    Rosser formulas nor decidability, and it is proved once here by object
    induction on [n] using [beta_coding].

    [Ψ] is carried as a Coq function of *term* arguments together with its
    substitution lemma, exactly as [RB] carries its bound and argument in
    [Theorem3.v].  A formula variable would be unusable: substitution into
    an opaque [form] is stuck and stacks, so nothing one writes by hand is
    convertible with what the Proofmode produces.  The first argument of
    [Ψ] is a parameter slot, needed because the intended instance carries
    the Rosser bound [b]; more parameters would go the same way. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics Division BetaTheorems.
From FOL.Incompleteness Require Import qdec.
From FOL.ConstructiveTennenbaum Require Import Delta0 Delta0_dec BoundedRosser BetaToPA.
From Stdlib Require Import String List Lia.
Import ListNotations.
Import PaOrderNotation.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Section BetaObj.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  (** ** Bridging β's HOAS statements into de Bruijn form.

      [Basics.beta] is HOAS, and [bEmbedT : term -> bterm] is a coercion whose
      [conv] clause inserts the term *unshifted*.  Since [beta]'s body opens
      [∃' X N], embedding an object term with free variables directly would
      capture.  Going through [bFree] instead introduces HOAS *levels*, which
      [conv] resolves correctly; the result is closed in exactly 3 slots. *)
  Definition beta3 : form := << Free c i r, beta c i r.

  Definition betaO (c i r : term) : form := beta3[r .: i .: c ..].

  Lemma beta3_bounded : bounded 3 beta3.
  Proof. unfold beta3. cbn. solve_bounds. Qed.

  (** Layout check: [beta3] really has [c = $2], [i = $1], [r = $0], so
      [betaO] lines up with the HOAS statements of the β interface. *)
  Remark beta3_layout : BF ⊢ (∀ (∃ (betaO $0 zero $1))).
  Proof. unfold betaO, beta3. cbn. apply beta_init. Qed.

  (** β's strict order [≺] needs no bridge: since the order consolidation it
      *is* the library's [PAlt], so [⧀] is used directly below and comes with
      [PAlt_subst] / [bounded_PAlt] already proved. *)
  Remark lt_is_PAlt (x y : term) : (<< Free a b, a ≺ b)[y .: x ..] = (x ⧀ y).
  Proof. unfold PAlt. cbn. reflexivity. Qed.

  Lemma betaO_bounded k c i r :
    bounded_t k c -> bounded_t k i -> bounded_t k r -> bounded k (betaO c i r).
  Proof.
    intros Hc Hi Hr. unfold betaO.
    eapply subst_bounded_max; [ | apply beta3_bounded ].
    intros [|[|[|j]]] Hj; cbn; assumption + lia.
  Qed.

  Lemma betaO_subst c i r xi :
    (betaO c i r)[xi] = betaO (c`[xi]) (i`[xi]) (r`[xi]).
  Proof.
    unfold betaO. rewrite subst_comp. apply (bounded_subst beta3_bounded).
    intros [|[|[|k]]] Hk; cbn; reflexivity || lia.
  Qed.

  Lemma subst_term_up_shift (t : term) xi : (t`[↑])`[up xi] = (t`[xi])`[↑].
  Proof. rewrite !subst_term_comp. apply subst_term_ext. intros k. reflexivity. Qed.

  Lemma shift_subst_term (t s : term) : (t`[↑])`[s..] = t.
  Proof. rewrite subst_term_comp. apply subst_term_id. reflexivity. Qed.

  (** ** The β interface, lifted from [BF] to [PAeq].

      Kept in the HOAS shape the β development states them in; the Proofmode
      instantiates them fine, and it saves hand-translating the de Bruijn
      indices of [beta_coding]'s nested block. *)
  Lemma beta_init_PA : PAeq ⊢T (<< ∀' a, ∃' c, beta c zero a).
  Proof. apply beta_to_PA, beta_init. Qed.

  Lemma beta_coding_PA :
    PAeq ⊢T (<< ∀' N c a, ∃' c',
      (∀' i, (i ≺ N) → ∃' r, beta c i r ∧ beta c' i r) ∧ beta c' N a).
  Proof. apply beta_to_PA, beta_coding. Qed.

  Lemma beta_inj_PA : PAeq ⊢T (<< ∀' c i r1 r2, beta c i r1 → beta c i r2 → (r1 == r2)).
  Proof. apply beta_to_PA, beta_inj. Qed.

  Lemma nlt_O_PA : PAeq ⊢T (<< ∀' x, ¬ (x ≺ zero)).
  Proof. apply beta_to_PA, nlt_O. Qed.

  Lemma lt_S_split_PA : PAeq ⊢T (<< ∀' x y, (x ≺ σ y) → ((x == y) ∨ (x ≺ y))).
  Proof. apply beta_to_PA, lt_S_split. Qed.

  (** ** Leibniz transport, done by hand.

      [frewrite] is unusable in this development.  Its [add_shifts] /
      [remove_shifts] machinery matches on the *structure* of the terms
      occurring in the goal, and here every term is an opaque variable
      sitting under a stuck [subst_term] (e.g. [c`[↑]`[↑]]), which those
      Ltac matches do not handle; the tactic then dies with "No matching
      clauses for match".  The [leibniz] lemma that powers it applies
      perfectly well, though, once the formula is presented as [φ[t..]].
      So we present it that way once and for all. *)
  Lemma transport_bwd (A : list form) (φ : form) (i j : term) :
    incl Qeq A -> A ⊢ ((i == j) → φ[j..] → φ[i..]).
  Proof.
    intros HA. apply II, II.
    eapply leibniz with (t := j).
    - do 2 apply incl_tl. exact HA.
    - apply sym; [ do 2 apply incl_tl; exact HA | ].
      apply Ctx. right. now left.
    - apply Ctx. now left.
  Qed.

  Lemma transport_fwd (A : list form) (φ : form) (i j : term) :
    incl Qeq A -> A ⊢ ((i == j) → φ[i..] → φ[j..]).
  Proof.
    intros HA. apply II, II.
    eapply leibniz with (t := i).
    - do 2 apply incl_tl. exact HA.
    - apply Ctx. right. now left.
    - apply Ctx. now left.
  Qed.

  (** Transport of a [betaO] atom along an equation in the index slot:
      [transport_bwd] at a [φ] with a hole there, normalised back into
      folded [betaO] form by [betaO_subst]. *)
  Lemma betaO_index_transport (A : list form) (c i j r : term) :
    incl Qeq A -> A ⊢ ((i == j) → betaO c j r → betaO c i r).
  Proof.
    intros HA.
    pose proof (transport_bwd (betaO (c`[↑]) $0 (r`[↑])) i j HA) as H.
    rewrite !betaO_subst in H. cbn [subst_term] in H.
    rewrite !shift_subst_term in H. exact H.
  Qed.

End BetaObj.

Section Collection.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  (** [Ψ b u y] — the relation to be coded.  [b] is a parameter slot: the
      intended instance is the pair of bounded Rosser formulas at bound [b],
      and the induction below runs on [n] with [b] held fixed. *)
  Variable Ψ : term -> term -> term -> form.
  Hypothesis Ψ_subst : forall b u y ξ, (Ψ b u y)[ξ] = Ψ (b`[ξ]) (u`[ξ]) (y`[ξ]).
  Hypothesis Ψ_bounded : forall k b u y,
    bounded_t k b -> bounded_t k u -> bounded_t k y -> bounded k (Ψ b u y).

  (** Transport along an equation in the index resp. the value slot, exactly
      as [betaO_index_transport]: present [Ψ] as a formula with a hole, let
      [leibniz] do the work, re-fold with [Ψ_subst]. *)
  Lemma Ψ_index_transport (A : list form) (B i j y : term) :
    incl Qeq A -> A ⊢ ((i == j) → Ψ B j y → Ψ B i y).
  Proof.
    intros HA.
    pose proof (transport_bwd (Ψ (B`[↑]) $0 (y`[↑])) i j HA) as H.
    rewrite !Ψ_subst in H. cbn [subst_term] in H.
    rewrite !shift_subst_term in H. exact H.
  Qed.

  Lemma Ψ_value_transport (A : list form) (B i v w : term) :
    incl Qeq A -> A ⊢ ((v == w) → Ψ B i v → Ψ B i w).
  Proof.
    intros HA.
    pose proof (transport_fwd (Ψ (B`[↑]) (i`[↑]) $0) v w HA) as H.
    rewrite !Ψ_subst in H. cbn [subst_term] in H.
    rewrite !shift_subst_term in H. exact H.
  Qed.

  (** ** Statement.

      Layout of [Coll_pred]: [$0 = n], [$1 = b].
        inside [∃ c] : [$0 = c], [$1 = n], [$2 = b]
        inside [∀ u] : [$0 = u], [$1 = c], [$2 = n], [$3 = b]
        inside [∃ r] : [$0 = r], [$1 = u], [$2 = c], [$3 = n], [$4 = b]

      The guard is β's own [≺], so [beta_coding]'s [i ≺ N] premise is
      discharged directly, with no order bridging inside this proof. *)
  Definition Coll_pred : form :=
    ∃ (∀ (($0 ⧀ $2) → ∃ (betaO $2 $1 $0 ∧ Ψ $4 $1 $0))).

  Definition Coll : form := ∀ (∀ Coll_pred).

  Lemma Coll_pred_bounded : bounded 2 Coll_pred.
  Proof.
    unfold Coll_pred. do 2 constructor. constructor.
    - apply bounded_PAlt; apply bounded_var; lia.
    - constructor. constructor.
      + apply betaO_bounded; apply bounded_var; lia.
      + apply Ψ_bounded; apply bounded_var; lia.
  Qed.

  (** The body mentions [$0], [$1], [$2] and [$4] — notably *not* [$3] (the
      induction variable [n]).  So the step substitution, which is the
      identity above slot [0], moves only the guard. *)
  Lemma Coll_pred_step_subst :
    Coll_pred[σ $0 .: ↑] = ∃ (∀ (($0 ⧀ σ $2) → ∃ (betaO $2 $1 $0 ∧ Ψ $4 $1 $0))).
  Proof.
    unfold Coll_pred. cbn [subst_form].
    rewrite PAlt_subst, betaO_subst, Ψ_subst. cbn [subst_term].
    rewrite !up_S. reflexivity.
  Qed.

  (** ** Base case: at [n = 0] the guard [u ≺ 0] is refutable, so any code
      works; take one from [beta_init]. *)
  Lemma Coll_base (L : list form) :
    L ⊢ (<< ∀' a, ∃' c, beta c zero a) ->
    L ⊢ (<< ∀' x, ¬ (x ≺ zero)) ->
    L ⊢ (∀ (Coll_pred[zero..])).
  Proof.
    intros Hinit Hnlt.
    apply AllI_named. intros b.
    unfold Coll_pred. cbn [subst_form].
    fstart.
    fdestruct (Hinit zero) as "[c Hc]".
    fexists c. fintros "u" "Hu". fexfalso.
    fapply (Hnlt u). unfold PAlt. cbn. ctx.
  Qed.

  (** ** The induction step.

      All the content is [beta_coding]: extend the code [c] by one position,
      storing a value supplied by the totality hypothesis.  Below [n] the
      induction hypothesis transfers along the agreement clause, using
      injectivity of β to identify the two values. *)
  Lemma Coll_step (L : list form) :
    incl Qeq L ->
    L ⊢ (<< ∀' N c a, ∃' c',
          (∀' i, (i ≺ N) → ∃' r, beta c i r ∧ beta c' i r) ∧ beta c' N a) ->
    L ⊢ (<< ∀' c i r1 r2, beta c i r1 → beta c i r2 → (r1 == r2)) ->
    L ⊢ (<< ∀' x y, (x ≺ σ y) → ((x == y) ∨ (x ≺ y))) ->
    (forall b u : term, L ⊢ (∃ (Ψ (b`[↑]) (u`[↑]) $0))) ->
    L ⊢ (∀ (∀ (Coll_pred → Coll_pred[σ $0 .: ↑]))).
  Proof.
    intros HQ Hcod Hinj Hsplit Htot.
    rewrite Coll_pred_step_subst. unfold Coll_pred.
    fstart. fintros "b" "n" "IH". fdestruct "IH" as "[c Hc]".
    (* NB [pose proof] first: [fdestruct (Htot b n)] would read [b] and [n]
       as *object* terms instantiating object quantifiers, but [Htot] is a
       Coq-level ∀. *)
    pose proof (Htot b n) as HT. fdestruct HT as "[a Ha]".
    fdestruct (Hcod n c a) as "[c' [Hagree Hnew]]".
    fexists c'. fintros "u" "Hu".
    fdestruct (Hsplit u n) as "[Heq|Hlt]"; [ ctx | | ].
    - (* u = n: the freshly stored value, moved from [n] to [u]. *)
      pose proof (betaO_index_transport c' u n a HQ) as T1.
      pose proof (Ψ_index_transport b u n a HQ) as T2.
      fexists a. fsplit; [ fapply T1; ctx | ].
      (* [Ψ] is opaque, so the five binder instantiations stack on it instead
         of computing.  [Ψ_subst] pushes them onto the term arguments; what
         is left is one term-level normalisation per argument. *)
      rewrite !Ψ_subst. cbn.
      assert (E1 : b`[↑]`[↑]`[↑]`[↑]`[up (up (up n..))]`[up (up c'..)]`[up u..]`[a..] = b) by
        (rewrite !subst_term_comp; apply subst_term_id; intros k; reflexivity).
      rewrite E1, !shift_subst_term. clear E1.
      fapply T2; ctx.
    - (* u < n: transfer the IH from [c] to [c'] along [Hagree]. *)
      fdestruct ("Hc" u) as "[r [Hr HP]]"; [ ctx | ].
      fdestruct ("Hagree" u) as "[r' [Hr1 Hr2]]"; [ ctx | ].
      pose proof (Ψ_value_transport b u r r' HQ) as T3.
      fexists r'. fsplit; [ ctx | ].
      (* Two normalisations here: [E1] for the goal (which went through [c']
         and [r']), [E2] for the induction hypothesis in the context (which
         went through [c] and [r]).  Without [E2] the [Ψ] premise of [T3] is
         not syntactically the context entry and [ctx] leaves an [In] goal. *)
      rewrite !Ψ_subst. cbn.
      assert (E1 : b`[↑]`[↑]`[↑]`[↑]`[up (up (up n..))]`[up (up c'..)]`[up u..]`[r'..] = b) by
        (rewrite !subst_term_comp; apply subst_term_id; intros k; reflexivity).
      assert (E2 : b`[↑]`[↑]`[↑]`[↑]`[up (up (up n..))]`[up (up c..)]`[up u..]`[r..] = b) by
        (rewrite !subst_term_comp; apply subst_term_id; intros k; reflexivity).
      rewrite E1, E2, !shift_subst_term. clear E1 E2.
      fassert (r == r') as "E"; [ fapply (Hinj c u r r'); ctx | ].
      fapply T3; ctx.
  Qed.

  (** ** Assembly.

      The predicate carries the free parameter [b], so plain [ax_induction]
      cannot be generalised over it — natural deduction's [∀]-introduction
      shifts the context and PA's induction schema is not [↑]-closed.
      [forall_induction_L] at [k := 1] binds [b] *inside* the induction
      predicate, making the axiom instance closed. *)
  Lemma Coll_assemble (L : list form) :
    L ⊢ ax_induction (IndS 1 Coll_pred) ->
    L ⊢ (∀ (Coll_pred[zero..])) ->
    L ⊢ (∀ (∀ (Coll_pred → Coll_pred[σ $0 .: ↑]))) ->
    L ⊢ Coll.
  Proof.
    intros Hax Hbase Hstep.
    pose proof (forall_induction_L Coll_pred_bounded Hax) as Hind.
    unfold Coll. apply AllI_named. intros b.
    eapply IE; [ eapply IE; [ apply (AllE b Hind) | apply (AllE b Hbase) ] | ].
    apply (AllE b Hstep).
  Qed.

End Collection.
