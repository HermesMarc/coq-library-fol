(** * Object-level decidability of syntactic Δ₀ formulas.

    The payoff of the syntactic [Δ0] class (Delta0.v): every Δ₀ formula
    is *provably decidable* in HA,

        PAeq ⊢I ∀…, φ ∨ ¬φ,

    by structural induction on the [Δ0] derivation.  This is exactly
    what a constructive (¬¬-free) Rosser/β coding needs, and it is *not*
    available from the semantic [Qdec] (see Delta0.v's header).

    Infrastructure note.  The Proofmode drives list contexts [A ⊢ φ] and
    opaque theory variables, but not the concrete [PAeq] inductive.  So
    axiom-using facts are proved over lists [Γ ++ Qeq] and lifted to
    [PAeq ⊢T] with [PA_extends_Q]; purely-logical closure facts are
    proved over a generic list [A]; and the two are glued at the theory
    level by [tprv_list_cut]. *)

From Equations Require Import Equations.
Require Equations.Type.DepElim.
From FOL.Proofmode Require Import Theories ProofMode Hoas.
From FOL Require Import FullSyntax Arithmetics.
From FOL.BetaFunction Require Import Basics.
From FOL.Incompleteness Require Import qdec.
From FOL.ConstructiveTennenbaum Require Import Delta0.
From Stdlib Require Import String List Lia PeanoNat.
Import ListNotations.
Import PaOrderNotation.
Open Scope PA_Notation.

Ltac custom_fold ::= fold ax_induction in *.
Ltac custom_unfold ::= unfold ax_induction in *.

Section Bridge.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  (** ** Lifting list derivations to the theory [PAeq]

      [PAQ] is a finite list ⊆ [PAeq] that proves Robinson's case axiom;
      [PA_extends_Q] then lifts any proof over [Γ ++ Qeq] to [PAeq] as
      long as the extra premises [Γ] are genuine [PAeq] axioms. *)
  Definition PAQ :=
    ax_zero_succ :: ax_succ_inj :: ax_induction ($0 == zero ∨ (∃ $1 == σ $0)) :: FAeq.

  Lemma PAQ_proves_cases : PAQ ⊢ ax_cases.
  Proof.
    unfold PAQ, ax_induction. cbn -[FAeq]. fstart. fapply "H".
    - fleft. fapply ax_refl.
    - fintros x "[H2|H2]".
      + fright. fexists zero. fapply ax_succ_congr. fapply "H2".
      + fdestruct "H2". fright. fexists (σ x0). fapply ax_succ_congr. fapply "H2".
  Qed.

  Lemma PA_extends_Q φ Γ :
    (Γ ++ Qeq) ⊢ φ ->
    (forall α, List.In α Γ -> PAeq α) ->
    PAeq ⊢T φ.
  Proof.
    intros H1 H2. exists (List.app Γ PAQ). split.
    - intros psi [H|H] % in_app_iff.
      + now apply H2.
      + destruct H as [<-|[<-|[<-|H]]]; eauto using PAeq.
    - apply (prv_cut H1). intros psi [H|H] % in_app_iff.
      + apply Ctx. apply in_app_iff. now left.
      + apply Weak with PAQ; try now apply incl_appr.
        repeat destruct H as [<-|H]; try destruct H.
        all: try now apply Ctx; unfold PAQ, FAeq, EQ, FA; cbn; auto.
        apply PAQ_proves_cases.
  Qed.

  Lemma tprv_list_cut (T : theory) A :
    (forall a, In a A -> T ⊩ a) -> forall φ, A ⊢ φ -> T ⊩ φ.
  Proof.
    induction A as [|a A IH]; intros Hsub φ Hprv.
    - exists nil. split; [ intros ? [] | exact Hprv ].
    - destruct (Hsub a (in_eq a A)) as [B [HBsub HBprv]].
      destruct (IH (fun x Hx => Hsub x (in_cons a x A Hx)) (a → φ) (II Hprv))
        as [C [HCsub HCprv]].
      exists (B ++ C). split.
      + intros x [Hx|Hx]%in_app_iff; auto.
      + eapply IE.
        * eapply Weak; [ apply HCprv | now apply incl_appr ].
        * eapply Weak; [ apply HBprv | now apply incl_appl ].
  Qed.

  Lemma subst_forall_times n φ τ :
    (forall_times n φ)[τ] = forall_times n (φ[iter up n τ]).
  Proof.
    induction n as [|n IH] in φ, τ |- *; [ reflexivity | ].
    change (forall_times (S n) φ) with (∀ (forall_times n φ)).
    change (forall_times (S n) (φ[iter up (S n) τ]))
      with (∀ (forall_times n (φ[iter up (S n) τ]))).
    cbn [subst_form]. rewrite IH.
    change (iter up (S n) τ) with (up (iter up n τ)).
    now rewrite iter_switch.
  Qed.

End Bridge.

(** ** Decidability, at list level

    [Ldec A φ := A ⊢ (φ ∨ ¬φ)].  The propositional connectives preserve
    it; these proofs are pure natural deduction over an arbitrary list. *)
Section ListDec.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  Definition Ldec A φ := A ⊢ (φ ∨ ¬ φ).

  Lemma Ldec_bot A : Ldec A ⊥.
  Proof. unfold Ldec. fstart. fright. fintros "H". fapply "H". Qed.

  Lemma Ldec_and A α β : Ldec A α -> Ldec A β -> Ldec A (α ∧ β).
  Proof.
    unfold Ldec. intros Ha Hb. fstart.
    fassert (α ∨ ¬ α) as "Ha". { fapply Ha. }
    fassert (β ∨ ¬ β) as "Hb". { fapply Hb. }
    fdestruct "Ha" as "[Ha|Ha]".
    - fdestruct "Hb" as "[Hb|Hb]".
      + fleft. fsplit; ctx.
      + fright. fintros "H". fapply "Hb". fdestruct "H" as "[H1 H2]". ctx.
    - fright. fintros "H". fapply "Ha". fdestruct "H" as "[H1 H2]". ctx.
  Qed.

  Lemma Ldec_or A α β : Ldec A α -> Ldec A β -> Ldec A (α ∨ β).
  Proof.
    unfold Ldec. intros Ha Hb. fstart.
    fassert (α ∨ ¬ α) as "Ha". { fapply Ha. }
    fassert (β ∨ ¬ β) as "Hb". { fapply Hb. }
    fdestruct "Ha" as "[Ha|Ha]".
    - fleft. fleft. ctx.
    - fdestruct "Hb" as "[Hb|Hb]".
      + fleft. fright. ctx.
      + fright. fintros "H". fdestruct "H" as "[H|H]".
        * fapply "Ha". ctx.
        * fapply "Hb". ctx.
  Qed.

  Lemma Ldec_impl A α β : Ldec A α -> Ldec A β -> Ldec A (α → β).
  Proof.
    unfold Ldec. intros Ha Hb. fstart.
    fassert (α ∨ ¬ α) as "Ha". { fapply Ha. }
    fassert (β ∨ ¬ β) as "Hb". { fapply Hb. }
    fdestruct "Hb" as "[Hb|Hb]".
    - fleft. fintros "H". ctx.
    - fdestruct "Ha" as "[Ha|Ha]".
      + fright. fintros "H". fapply "Hb". fapply "H". ctx.
      + fleft. fintros "H". fexfalso. fapply "Ha". ctx.
  Qed.

End ListDec.

(** ** Atom decidability, lifted to [PAeq]

    Equality and order are decidable in HA.  Each is first proved as a
    universally-quantified fact over a small list carrying just the one
    induction instance it needs, then instantiated and lifted to [PAeq]
    with [PA_extends_Q]. *)
Section Atoms.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  Definition eqdec_inst := ax_induction (<< Free x, ∀' y, (x == y) ∨ ¬ (x == y)).
  Definition add_O_r_inst := ax_induction (<< Free x, x ⊕ zero == x).
  Definition add_S_r_inst := ax_induction (<< Free x, ∀' y, x ⊕ σ y == σ (x ⊕ y)).
  Definition ledec_inst := ax_induction (∀ (($0 ⧀= $1) ∨ ¬ ($0 ⧀= $1))).
  Definition B0 := ledec_inst :: eqdec_inst :: add_O_r_inst :: add_S_r_inst :: Qeq.

  Definition B0Γ := ledec_inst :: eqdec_inst :: add_O_r_inst :: add_S_r_inst :: nil.
  Lemma B0Γ_PA a : List.In a B0Γ -> PAeq a.
  Proof. intros [<-|[<-|[<-|[<-|[]]]]]; apply PAeq_induction. Qed.

  (** Zero-or-successor, straight from Robinson's case axiom (over [Qeq],
      a suffix of [B0], so [fdestruct (zos _)] weakens automatically). *)
  Lemma zos : Qeq ⊢ (<< ∀' x, (x == zero) ∨ (∃' y, x == σ y)).
  Proof. fstart. fintros "x". fapply ax_cases. Qed.

  Lemma eqdec_all : B0 ⊢ (<< ∀' x y, (x == y) ∨ ¬ (x == y)).
  Proof.
    unfold B0. fstart.
    fapply ((ax_induction (<< Free x, ∀' y, (x == y) ∨ ¬ (x == y)))).
    - fintros "y". fdestruct (zos y) as "[E|[y' E]]".
      + fleft. frewrite "E". fapply ax_refl.
      + fright. frewrite "E". fapply ax_zero_succ.
    - fintros "x" "IH" "y". fdestruct (zos y) as "[E|[y' E]]".
      + fright. frewrite "E". fintros "Hc". feapply ax_zero_succ. feapply ax_sym. fapply "Hc".
      + fspecialize ("IH" y'). fdestruct "IH" as "[IH|IH]".
        * fleft. frewrite "E". frewrite "IH". fapply ax_refl.
        * fright. frewrite "E". fintros "Hc". fapply "IH". fapply ax_succ_inj. fapply "Hc".
  Qed.

  Lemma add_O_r : B0 ⊢ (<< ∀' x, x ⊕ zero == x).
  Proof.
    unfold B0, add_O_r_inst. fstart.
    fapply ((ax_induction (<< Free x, x ⊕ zero == x))).
    - frewrite (ax_add_zero zero). fapply ax_refl.
    - fintros "x" "IH". frewrite (ax_add_rec zero x). frewrite "IH". fapply ax_refl.
  Qed.

  Lemma add_S_r : B0 ⊢ (<< ∀' x y, x ⊕ σ y == σ (x ⊕ y)).
  Proof.
    unfold B0, add_S_r_inst. fstart.
    fapply ((ax_induction (<< Free x, ∀' y, x ⊕ σ y == σ (x ⊕ y)))).
    - fintros "y". frewrite (ax_add_zero (σ y)). frewrite (ax_add_zero y). fapply ax_refl.
    - fintros "x" "IH" "y". frewrite (ax_add_rec (σ y) x). frewrite ("IH" y).
      frewrite (ax_add_rec y x). fapply ax_refl.
  Qed.

  (** Order (⧀=) facts, all over [B0]. *)
  Lemma PAle_zero : B0 ⊢ (∀ (($0 ⧀= zero) → ($0 == zero))).
  Proof.
    fstart. fintros "x" "H". fdestruct "H" as "[d Hd]". fdestruct (zos x) as "[E|[x' E]]".
    - fapply "E".
    - fexfalso. fapply (ax_zero_succ (x' ⊕ d)). feapply ax_trans. fapply "Hd".
      frewrite "E". fapply ax_add_rec.
  Qed.

  Lemma zero_le : B0 ⊢ (∀ (zero ⧀= $0)).
  Proof. fstart. fintros "x". fexists x. feapply ax_sym. fapply ax_add_zero. Qed.

  Lemma le_refl : B0 ⊢ (∀ ($0 ⧀= $0)).
  Proof. fstart. fintros "x". fexists zero. feapply ax_sym. fapply (add_O_r x). Qed.

  Lemma PAle_S : B0 ⊢ (∀ (∀ (($1 ⧀= $0) → ($1 ⧀= σ $0)))).
  Proof.
    fstart. fintros "x" "b" "H". fdestruct "H" as "[d Hd]". fexists (σ d). feapply ax_trans.
    - feapply ax_succ_congr. fapply "Hd".
    - feapply ax_sym. fapply (add_S_r x d).
  Qed.

  Lemma PAle_succ_split :
    B0 ⊢ (∀ (∀ (($1 ⧀= σ $0) → (($1 ⧀= $0) ∨ ($1 == σ $0))))).
  Proof.
    fstart. fintros "x" "y" "H". fdestruct "H" as "[d Hd]". fdestruct (zos d) as "[E|[d' E]]".
    - fright. frewrite <- (add_O_r x). frewrite <- "E". feapply ax_sym. fapply "Hd".
    - fleft. fexists d'. fapply ax_succ_inj. feapply ax_trans. fapply "Hd". frewrite "E".
      fapply (add_S_r x d').
  Qed.

  (** Order decidability, by induction on the bound, using equality
      decidability and the [⧀=] successor split. *)
  Lemma ledec_all : B0 ⊢ (∀ (∀ (($0 ⧀= $1) ∨ ¬ ($0 ⧀= $1)))).
  Proof.
    unfold B0. fstart.
    fapply ((ax_induction (∀ (($0 ⧀= $1) ∨ ¬ ($0 ⧀= $1))))).
    - fintros "x". fassert ((x == zero) ∨ ¬ (x == zero)) as "E".
      { fapply (eqdec_all x zero). }
      fdestruct "E" as "[E|E]".
      + fleft. frewrite "E". fapply (zero_le zero).
      + fright. fintros "Hle". fapply "E". fapply (PAle_zero x). fapply "Hle".
    - fintros "y" "IH" "x". fdestruct ("IH" x) as "[Hle|Hnle]".
      + fleft. fapply (PAle_S x y). fapply "Hle".
      + fassert ((x == σ y) ∨ ¬ (x == σ y)) as "E".
        { fapply (eqdec_all x (σ y)). }
        fdestruct "E" as "[E|E]".
        * fleft. frewrite "E". fapply (le_refl (σ y)).
        * fright. fintros "Hle". fassert ((x ⧀= y) ∨ (x == σ y)) as "D".
          { fapply (PAle_succ_split x y). fapply "Hle". }
          fdestruct "D" as "[D|D]".
          { fapply "Hnle". fapply "D". }
          { fapply "E". fapply "D". }
  Qed.

End Atoms.




(** ** Object-level decidability of every syntactic Δ₀ formula.

    We run the structural induction over an arbitrary list context [L ⊇ B0]
    (so all order/equality induction instances are available by weakening),
    producing [L ⊢ forall_times n (φ ∨ ¬φ)].  The two bounded-quantifier
    cases feed [bex_closen_L]/[ball_closen_L] over [L] extended with the one
    induction axiom they need; the required "decidable matrix" hypothesis is
    supplied from the IH, instantiating the matrix at each witness term (which
    is again Δ₀ by [Δ0_subst]).  Finally the closed result is lifted to the
    theory [PAeq] with [PA_extends_Q]. *)
Section Delta0Dec.
  Existing Instance PA_preds_signature.
  Existing Instance PA_funcs_signature.
  Existing Instance falsity_on.
  Context {p : peirce}.

  Lemma Ldec_eq L s t : incl B0 L -> L ⊢ ((s == t) ∨ ¬ (s == t)).
  Proof. intros HB. eapply Weak; [ | exact HB ]. fstart. fapply (eqdec_all s t). Qed.

  Lemma Ldec_le L s t : incl B0 L -> L ⊢ ((s ⧀= t) ∨ ¬ (s ⧀= t)).
  Proof. intros HB. eapply Weak; [ | exact HB ]. fstart. fapply (ledec_all t s). Qed.

  Lemma incl_Qeq_B0 : incl Qeq B0.
  Proof. change B0 with (B0Γ ++ Qeq). apply incl_appr, incl_refl. Qed.

  Definition BEXPn (n : nat) (α : form) :=
    ∃ (($0 ⧀= $(S n)) ∧ α[iter up (S n) ↑]).

  Definition BALLPn (n : nat) (α : form) :=
    ∀ (($0 ⧀= $(S n)) → α[iter up (S n) ↑]).

  Lemma iter_up_lt k x (rho : nat -> term) : x < k -> iter up k rho x = $x.
  Proof. intros H. exact (@subst_up_var _ k x rho H). Qed.

  Lemma bexpn_inst n α xi :
    bounded (S n) α ->
    (BEXPn n α)[xi] = ∃ (($0 ⧀= (xi n)`[↑]) ∧ α[up xi]).
  Proof.
    intros Hα. unfold BEXPn. cbn [subst_form]. f_equal. f_equal.
    rewrite subst_comp. apply (bounded_subst Hα).
    intros [|k] Hk; [ reflexivity | ].
    unfold funcomp. rewrite iter_up_lt by lia. reflexivity.
  Qed.

  (** Instance-level base case: bounded ∃ over the bound [zero]. *)
  Lemma bex_dec_zero (L : list form) (ψ : form) :
    incl Qeq L ->
    L ⊢ (ψ[zero..] ∨ ¬ ψ[zero..]) ->
    L ⊢ (∀ (($0 ⧀= zero) → ($0 == zero))) ->
    L ⊢ (∀ (zero ⧀= $0)) ->
    L ⊢ ((∃ (($0 ⧀= zero) ∧ ψ)) ∨ ¬ (∃ (($0 ⧀= zero) ∧ ψ))).
  Proof.
    intros HQ Hd0 Hz Hzle. fstart.
    fdestruct Hd0 as "[Hd|Hd]".
    { fleft. fexists zero. fsplit.
      { fapply (Hzle zero). }
      asimpl. ctx. }
    { fright. fintros "[w [Hle Hw]]". fapply "Hd".
      fassert (w == zero) as "E". { fapply (Hz w). asimpl. ctx. }
      pose proof (@Q_leibniz p ψ w zero) as HL.
      asimpl in HL. fapply HL. { ctx. } asimpl. ctx. }
  Qed.

  (** Instance-level step: from decidability of [∃w ≤ b] to [∃w ≤ σb]. *)
  Lemma bex_dec_succ (L : list form) (ψ : form) (b : term) :
    incl Qeq L ->
    L ⊢ (ψ[(σ b)..] ∨ ¬ ψ[(σ b)..]) ->
    L ⊢ (∀ ($0 ⧀= $0)) ->
    L ⊢ (∀ (∀ (($1 ⧀= $0) → ($1 ⧀= σ $0)))) ->
    L ⊢ (∀ (∀ (($1 ⧀= σ $0) → (($1 ⧀= $0) ∨ ($1 == σ $0))))) ->
    L ⊢ ((∃ (($0 ⧀= b`[↑]) ∧ ψ)) ∨ ¬ (∃ (($0 ⧀= b`[↑]) ∧ ψ))) ->
    L ⊢ ((∃ (($0 ⧀= (σ b)`[↑]) ∧ ψ)) ∨ ¬ (∃ (($0 ⧀= (σ b)`[↑]) ∧ ψ))).
  Proof.
    intros HQ Hdb Hrefl HS Hsplit Hprev. fstart.
    fdestruct Hprev as "[IH|IH]".
    { fleft. fdestruct "IH" as "[w [Hle Hw]]". fexists w. fsplit.
      { fapply (HS w b). ctx. }
      ctx. }
    { fdestruct Hdb as "[Hd|Hd]".
      { fleft. fexists (σ b). fsplit.
        { fapply (Hrefl (σ b)). }
        asimpl. ctx. }
      { fright. fintros "[w [Hle Hw]]".
        fassert ((w ⧀= b) ∨ (w == σ b)) as "Hs". { fapply (Hsplit w b). ctx. }
        fdestruct "Hs" as "[Hs|Hs]".
        { fapply "IH". fexists w. fsplit. { ctx. } ctx. }
        { fapply "Hd".
          pose proof (@Q_leibniz p ψ w (σ b)) as HL.
          asimpl in HL. fapply HL. { ctx. } asimpl. ctx. } } }
  Qed.

  Lemma ball_dec_zero (L : list form) (ψ : form) :
    incl Qeq L ->
    L ⊢ (ψ[zero..] ∨ ¬ ψ[zero..]) ->
    L ⊢ (∀ (($0 ⧀= zero) → ($0 == zero))) ->
    L ⊢ (∀ (zero ⧀= $0)) ->
    L ⊢ ((∀ (($0 ⧀= zero) → ψ)) ∨ ¬ (∀ (($0 ⧀= zero) → ψ))).
  Proof.
    intros HQ Hd0 Hz Hzle. fstart.
    fdestruct Hd0 as "[Hd|Hd]".
    { fleft. fintros "w" "Hle". asimpl.
      fassert (w == zero) as "E". { fapply (Hz w). asimpl. ctx. }
      pose proof (@Q_leibniz p ψ zero w) as HL.
      asimpl in HL. fapply HL.
      { feapply ax_sym. fapply "E". }
      { asimpl. ctx. } }
    { fright. fintros "HB". fapply "Hd".
      fspecialize ("HB" zero). asimpl. fapply "HB". fapply (Hzle zero). }
  Qed.

  Lemma ball_dec_succ (L : list form) (ψ : form) (b : term) :
    incl Qeq L ->
    L ⊢ (ψ[(σ b)..] ∨ ¬ ψ[(σ b)..]) ->
    L ⊢ (∀ ($0 ⧀= $0)) ->
    L ⊢ (∀ (∀ (($1 ⧀= $0) → ($1 ⧀= σ $0)))) ->
    L ⊢ (∀ (∀ (($1 ⧀= σ $0) → (($1 ⧀= $0) ∨ ($1 == σ $0))))) ->
    L ⊢ ((∀ (($0 ⧀= b`[↑]) → ψ)) ∨ ¬ (∀ (($0 ⧀= b`[↑]) → ψ))) ->
    L ⊢ ((∀ (($0 ⧀= (σ b)`[↑]) → ψ)) ∨ ¬ (∀ (($0 ⧀= (σ b)`[↑]) → ψ))).
  Proof.
    intros HQ Hdb Hrefl HS Hsplit Hprev. fstart.
    fdestruct Hprev as "[IH|IH]".
    { fdestruct Hdb as "[Hd|Hd]".
      { fleft. fintros "w" "Hle". asimpl.
        fassert ((w ⧀= b) ∨ (w == σ b)) as "Hs". { fapply (Hsplit w b). ctx. }
        fdestruct "Hs" as "[Hs|Hs]".
        { fspecialize ("IH" w). asimpl. fapply "IH". fapply "Hs". }
        { pose proof (@Q_leibniz p ψ (σ b) w) as HL.
          asimpl in HL. fapply HL.
          { feapply ax_sym. fapply "Hs". }
          asimpl. ctx. } }
      { fright. fintros "HB". fapply "Hd".
        fspecialize ("HB" (σ b)). asimpl. fapply "HB". fapply (Hrefl (σ b)). } }
    { fright. fintros "HB". fapply "IH". fintros "w" "Hle".
      fspecialize ("HB" w). asimpl. fapply "HB". fapply (HS w b). ctx. }
  Qed.

  Definition psub (n : nat) (rho : nat -> term) : nat -> term :=
    fun k => if Nat.ltb k n then rho k else $(k - n).

  Lemma psub_lt n rho k : k < n -> psub n rho k = rho k.
  Proof. intros H. unfold psub. now rewrite (proj2 (PeanoNat.Nat.ltb_lt k n) H). Qed.

  Lemma psub_ge n rho k : n <= k -> psub n rho k = $(k - n).
  Proof. intros H. unfold psub. now rewrite (proj2 (PeanoNat.Nat.ltb_ge k n) H). Qed.

  Lemma psub_0 rho k : psub 0 rho k = $k.
  Proof. rewrite psub_ge by lia. f_equal; lia. Qed.

  Lemma psub_shift n rho k : (S >> psub (S n) rho) k = psub n (S >> rho) k.
  Proof.
    unfold funcomp. destruct (PeanoNat.Nat.lt_ge_cases k n) as [H|H].
    - rewrite !psub_lt by lia. reflexivity.
    - rewrite !psub_ge by lia. f_equal; lia.
  Qed.

  Lemma psub_scons n t rho k : (t .: psub n rho) k = psub (S n) (t .: rho) k.
  Proof.
    destruct k as [|j]; cbn [scons].
    - rewrite psub_lt by lia. reflexivity.
    - destruct (PeanoNat.Nat.lt_ge_cases j n) as [H|H].
      + rewrite !psub_lt by lia. reflexivity.
      + rewrite !psub_ge by lia. f_equal; lia.
  Qed.

  Lemma psub_up_scons n rho t k :
    (up (psub n rho) >> subst_term (t..)) k = psub (S n) (t .: rho) k.
  Proof.
    destruct k as [|j].
    - rewrite psub_lt by lia. reflexivity.
    - rewrite <- psub_scons. apply subst_term_shift.
  Qed.

  Lemma forall_times_S (X : form) n : forall_times (S n) X = forall_times n (∀ X).
  Proof. unfold forall_times. apply iter_switch. Qed.

  Lemma forall_times_elim (A : list form) n :
    forall D, A ⊢ forall_times n D -> forall rho, A ⊢ D[psub n rho].
  Proof.
    induction n as [|n IH]; intros D H rho.
    - erewrite subst_ext; [ rewrite subst_var; exact H | apply psub_0 ].
    - rewrite <- (up_decompose (psub (S n) rho) D).
      apply AllE. change (A ⊢ (∀ D)[S >> psub (S n) rho]).
      erewrite subst_ext; [ | apply psub_shift ].
      apply IH. rewrite <- forall_times_S. exact H.
  Qed.

  Lemma forall_times_intro' (A : list form) n :
    forall D, (forall rho, A ⊢ D[psub n rho]) -> A ⊢ forall_times n D.
  Proof.
    induction n as [|n IH]; intros D H.
    - specialize (H var). erewrite subst_ext in H; [ | apply psub_0 ].
      now rewrite subst_var in H.
    - rewrite forall_times_S. apply IH. intros rho.
      cbn [subst_form]. apply AllI_named. intros t.
      rewrite subst_comp, (subst_ext D (psub_up_scons n rho t)). apply H.
  Qed.

  Lemma up_S (xi : nat -> term) j : up xi (S j) = (xi j)`[↑].
  Proof. reflexivity. Qed.

  Lemma iter_up_scons_at n : forall (t : term) (rho : nat -> term),
    (iter up n (t..) >> subst_term (psub n rho)) n = t.
  Proof.
    unfold funcomp. induction n as [|n IH]; intros t rho.
    - apply subst_term_id, psub_0.
    - cbn [iter]. rewrite up_S, subst_term_comp.
      erewrite subst_term_ext; [ apply IH | ].
      intros k. apply psub_shift.
  Qed.

  Lemma iter_up_scons_lt n t rho j : j < n ->
    (iter up n (t..) >> subst_term (psub n rho)) j = psub n rho j.
  Proof. intros H. unfold funcomp. now rewrite iter_up_lt. Qed.

  Lemma up_iter_scons n α t rho : bounded (S n) α ->
    α[up (iter up n (t..) >> subst_term (psub n rho))] = α[up (psub n rho)].
  Proof.
    intros H. apply (bounded_subst H). intros [|j] Hj; [ reflexivity | ].
    rewrite !up_S. f_equal. apply iter_up_scons_lt. lia.
  Qed.

  Lemma bexpn_dec_inst n α xi : bounded (S n) α ->
    (BEXPn n α ∨ ¬ BEXPn n α)[xi]
    = ((∃ (($0 ⧀= (xi n)`[↑]) ∧ α[up xi])) ∨ ¬ (∃ (($0 ⧀= (xi n)`[↑]) ∧ α[up xi]))).
  Proof. intros H. cbn [subst_form]. now rewrite (bexpn_inst xi H). Qed.

  Lemma bexpn_dec_iter n α t rho : bounded (S n) α ->
    (BEXPn n α ∨ ¬ BEXPn n α)[iter up n (t..) >> subst_term (psub n rho)]
    = ((∃ (($0 ⧀= t`[↑]) ∧ α[up (psub n rho)]))
       ∨ ¬ (∃ (($0 ⧀= t`[↑]) ∧ α[up (psub n rho)]))).
  Proof.
    intros H. rewrite (bexpn_dec_inst _ H).
    now rewrite (up_iter_scons t rho H), (iter_up_scons_at n t rho).
  Qed.

  Lemma matrix_inst n α (L : list form) rho t :
    L ⊢ forall_times (S n) (α ∨ ¬ α) ->
    L ⊢ ((α[up (psub n rho)])[t..] ∨ ¬ (α[up (psub n rho)])[t..]).
  Proof.
    intros H. pose proof (forall_times_elim H (t .: rho)) as G.
    cbn [subst_form] in G.
    rewrite !subst_comp, !(subst_ext α (psub_up_scons n rho t)). exact G.
  Qed.

  Lemma step_sub_form (φ : form) (t : term) :
    φ[σ $0 .: S >> var][t..] = φ[(σ t)..].
  Proof. rewrite subst_comp. apply subst_ext. intros [|k]; reflexivity. Qed.

  Lemma bexpn_forall_iter n α (A : list form) (t : term) :
    bounded (S n) α ->
    (forall rho, A ⊢ ((∃ (($0 ⧀= t`[↑]) ∧ α[up (psub n rho)]))
                      ∨ ¬ (∃ (($0 ⧀= t`[↑]) ∧ α[up (psub n rho)])))) ->
    A ⊢ (forall_times n (BEXPn n α ∨ ¬ BEXPn n α))[t..].
  Proof.
    intros H HA. rewrite (subst_forall_times n _ (t..)).
    apply forall_times_intro'. intros rho.
    rewrite subst_comp, (bexpn_dec_iter t rho H). apply HA.
  Qed.

  Lemma bexpn_forall_iter_elim n α (A : list form) (t : term) :
    bounded (S n) α ->
    A ⊢ (forall_times n (BEXPn n α ∨ ¬ BEXPn n α))[t..] ->
    forall rho, A ⊢ ((∃ (($0 ⧀= t`[↑]) ∧ α[up (psub n rho)]))
                     ∨ ¬ (∃ (($0 ⧀= t`[↑]) ∧ α[up (psub n rho)]))).
  Proof.
    intros H HA rho. rewrite (subst_forall_times n _ (t..)) in HA.
    pose proof (forall_times_elim HA rho) as G.
    rewrite subst_comp, (bexpn_dec_iter t rho H) in G. exact G.
  Qed.

  Lemma bex_closen_L (n : nat) (α : form) (L : list form) :
    bounded (S n) α ->
    incl Qeq L ->
    L ⊢ ax_induction (forall_times n (BEXPn n α ∨ ¬ BEXPn n α)) ->
    L ⊢ forall_times (S n) (α ∨ ¬ α) ->
    L ⊢ (∀ (($0 ⧀= zero) → ($0 == zero))) ->
    L ⊢ (∀ ($0 ⧀= $0)) ->
    L ⊢ (∀ (zero ⧀= $0)) ->
    L ⊢ (∀ (∀ (($1 ⧀= $0) → ($1 ⧀= σ $0)))) ->
    L ⊢ (∀ (∀ (($1 ⧀= σ $0) → (($1 ⧀= $0) ∨ ($1 == σ $0))))) ->
    L ⊢ forall_times (S n) (BEXPn n α ∨ ¬ BEXPn n α).
  Proof.
    intros Hb HQ Hind Hdec Hz Hrefl Hzle HS Hsplit.
    eapply IE; [ eapply IE; [ exact Hind | ] | ].
    - eapply bexpn_forall_iter; [ exact Hb | ]. intros rho.
      apply bex_dec_zero.
      + exact HQ.
      + apply matrix_inst, Hdec.
      + exact Hz.
      + exact Hzle.
    - apply AllI_named. intros t. cbn [subst_form]. apply II.
      rewrite step_sub_form.
      eapply bexpn_forall_iter; [ exact Hb | ]. intros rho.
      apply bex_dec_succ.
      + intros a Ha. right. now apply HQ.
      + eapply Weak; [ apply matrix_inst, Hdec | apply incl_tl, incl_refl ].
      + eapply Weak; [ exact Hrefl | apply incl_tl, incl_refl ].
      + eapply Weak; [ exact HS | apply incl_tl, incl_refl ].
      + eapply Weak; [ exact Hsplit | apply incl_tl, incl_refl ].
      + eapply bexpn_forall_iter_elim; [ exact Hb | apply Ctx; now left ].
  Qed.


  Lemma ballpn_inst n α xi :
    bounded (S n) α ->
    (BALLPn n α)[xi] = ∀ (($0 ⧀= (xi n)`[↑]) → α[up xi]).
  Proof.
    intros Hα. unfold BALLPn. cbn [subst_form]. f_equal. f_equal.
    rewrite subst_comp. apply (bounded_subst Hα).
    intros [|k] Hk; [ reflexivity | ].
    unfold funcomp. rewrite iter_up_lt by lia. reflexivity.
  Qed.

  Lemma ballpn_dec_inst n α xi : bounded (S n) α ->
    (BALLPn n α ∨ ¬ BALLPn n α)[xi]
    = ((∀ (($0 ⧀= (xi n)`[↑]) → α[up xi])) ∨ ¬ (∀ (($0 ⧀= (xi n)`[↑]) → α[up xi]))).
  Proof. intros H. cbn [subst_form]. now rewrite (ballpn_inst xi H). Qed.

  Lemma ballpn_dec_iter n α t rho : bounded (S n) α ->
    (BALLPn n α ∨ ¬ BALLPn n α)[iter up n (t..) >> subst_term (psub n rho)]
    = ((∀ (($0 ⧀= t`[↑]) → α[up (psub n rho)]))
       ∨ ¬ (∀ (($0 ⧀= t`[↑]) → α[up (psub n rho)]))).
  Proof.
    intros H. rewrite (ballpn_dec_inst _ H).
    now rewrite (up_iter_scons t rho H), (iter_up_scons_at n t rho).
  Qed.

  Lemma ballpn_forall_iter n α (A : list form) (t : term) :
    bounded (S n) α ->
    (forall rho, A ⊢ ((∀ (($0 ⧀= t`[↑]) → α[up (psub n rho)]))
                      ∨ ¬ (∀ (($0 ⧀= t`[↑]) → α[up (psub n rho)])))) ->
    A ⊢ (forall_times n (BALLPn n α ∨ ¬ BALLPn n α))[t..].
  Proof.
    intros H HA. rewrite (subst_forall_times n _ (t..)).
    apply forall_times_intro'. intros rho.
    rewrite subst_comp, (ballpn_dec_iter t rho H). apply HA.
  Qed.

  Lemma ballpn_forall_iter_elim n α (A : list form) (t : term) :
    bounded (S n) α ->
    A ⊢ (forall_times n (BALLPn n α ∨ ¬ BALLPn n α))[t..] ->
    forall rho, A ⊢ ((∀ (($0 ⧀= t`[↑]) → α[up (psub n rho)]))
                     ∨ ¬ (∀ (($0 ⧀= t`[↑]) → α[up (psub n rho)]))).
  Proof.
    intros H HA rho. rewrite (subst_forall_times n _ (t..)) in HA.
    pose proof (forall_times_elim HA rho) as G.
    rewrite subst_comp, (ballpn_dec_iter t rho H) in G. exact G.
  Qed.

  Lemma ball_closen_L (n : nat) (α : form) (L : list form) :
    bounded (S n) α ->
    incl Qeq L ->
    L ⊢ ax_induction (forall_times n (BALLPn n α ∨ ¬ BALLPn n α)) ->
    L ⊢ forall_times (S n) (α ∨ ¬ α) ->
    L ⊢ (∀ (($0 ⧀= zero) → ($0 == zero))) ->
    L ⊢ (∀ ($0 ⧀= $0)) ->
    L ⊢ (∀ (zero ⧀= $0)) ->
    L ⊢ (∀ (∀ (($1 ⧀= $0) → ($1 ⧀= σ $0)))) ->
    L ⊢ (∀ (∀ (($1 ⧀= σ $0) → (($1 ⧀= $0) ∨ ($1 == σ $0))))) ->
    L ⊢ forall_times (S n) (BALLPn n α ∨ ¬ BALLPn n α).
  Proof.
    intros Hb HQ Hind Hdec Hz Hrefl Hzle HS Hsplit.
    eapply IE; [ eapply IE; [ exact Hind | ] | ].
    - eapply ballpn_forall_iter; [ exact Hb | ]. intros rho.
      apply ball_dec_zero.
      + exact HQ.
      + apply matrix_inst, Hdec.
      + exact Hz.
      + exact Hzle.
    - apply AllI_named. intros t. cbn [subst_form]. apply II.
      rewrite step_sub_form.
      eapply ballpn_forall_iter; [ exact Hb | ]. intros rho.
      apply ball_dec_succ.
      + intros a Ha. right. now apply HQ.
      + eapply Weak; [ apply matrix_inst, Hdec | apply incl_tl, incl_refl ].
      + eapply Weak; [ exact Hrefl | apply incl_tl, incl_refl ].
      + eapply Weak; [ exact HS | apply incl_tl, incl_refl ].
      + eapply Weak; [ exact Hsplit | apply incl_tl, incl_refl ].
      + eapply ballpn_forall_iter_elim; [ exact Hb | apply Ctx; now left ].
  Qed.

  Lemma bounded_bin_inv n α β bop : bounded n (bin bop α β) -> bounded n α /\ bounded n β.
  Proof.
    intros H. inversion H; subst.
    apply Eqdep_dec.inj_pair2_eq_dec in H1, H5; try (intros; decide equality).
    subst. auto.
  Qed.

  (** Every element of [B0] is provable in [PAeq]: the four induction
      instances are axioms, and [Qeq]'s members (including [ax_cases]) are
      [PAeq]-provable via [PA_extends_Q]. *)
  Lemma PAeq_prov a : PAeq a -> PAeq ⊢T a.
  Proof. intros Ha. exists [a]. split; [ intros ? [<-|[]]; exact Ha | apply Ctx; now left ]. Qed.

  Lemma B0_prov a : In a B0 -> PAeq ⊢T a.
  Proof.
    intros Ha. eapply PA_extends_Q with (Γ := B0Γ).
    - apply Ctx. change (B0Γ ++ Qeq) with B0. exact Ha.
    - apply B0Γ_PA.
  Qed.

  (** [PAeq]-provable contexts, closed under the operations used.  No
      boundedness is needed: [∀]-introduction goes through [AllI_named] (which
      quantifies over *all* instances, no eigenvariable/freshness condition)
      and through [ax_induction] inside [bex_closen_L]/[ball_closen_L] (whose
      [∀] comes from the axiom's own conclusion). *)
  Definition wf (A : list form) := forall a, In a A -> PAeq ⊢T a.

  Lemma wf_B0 : wf B0.
  Proof. intros a; apply B0_prov. Qed.

  Lemma wf_app A1 A2 : wf A1 -> wf A2 -> wf (A1 ++ A2).
  Proof. intros P1 P2 a [?|?]%in_app_iff; auto. Qed.

  (** ** The decidability recursion.

      Invariant: [A ⊢ forall_times n (φ ∨ ¬φ)] for any [n] bounding [φ] — i.e.
      decidability closed over *all* of [φ]'s free variables at once.  Closing
      one variable at a time does not work: at a bounded-quantifier node whose
      goal closes [k] variables the matrix must be decided closing [k+1], so
      the arity is forced to be the formula's own [bounded] index.

      Atoms and connectives are pointwise (via [forall_times_intro'] /
      [forall_times_elim], both boundedness-free); the two bounded-quantifier
      nodes hand off to [bex_closen_L] / [ball_closen_L], whose [∀] over the
      bound is produced by [ax_induction] itself — so no eigenvariable
      freshness condition and no context shift anywhere. *)
  Lemma dec_subst (φ : form) xi : (φ ∨ ¬ φ)[xi] = (φ[xi] ∨ ¬ (φ[xi])).
  Proof. reflexivity. Qed.

  Lemma le_subst_inst s t xi : (s ⧀= t)[xi] = ((s`[xi]) ⧀= (t`[xi])).
  Proof. unfold PAle. cbn. asimpl. reflexivity. Qed.

  Lemma ball_subst_inst t α xi :
    (∀ $0 ⧀= t`[↑] → α)[xi] = (∀ ($0 ⧀= (t`[xi])`[↑]) → α[up xi]).
  Proof. unfold PAle. cbn. asimpl. reflexivity. Qed.

  Lemma bex_subst_inst t α xi :
    (∃ ($0 ⧀= t`[↑]) ∧ α)[xi] = (∃ ($0 ⧀= (t`[xi])`[↑]) ∧ α[up xi]).
  Proof. unfold PAle. cbn. asimpl. reflexivity. Qed.

  Lemma Δ0_dec_b φ : Δ0 φ -> forall n, bounded n φ ->
    exists A, wf A /\ A ⊢ forall_times n (φ ∨ ¬ φ).
  Proof.
    induction 1 as [ | s t | s t | α β Hα IHα Hβ IHβ | α β Hα IHα Hβ IHβ
                   | α β Hα IHα Hβ IHβ | t α Hα IHα | t α Hα IHα ];
      intros n Hn.
    - exists B0. split; [ apply wf_B0 | ].
      apply forall_times_intro'. intros rho. rewrite dec_subst. apply Ldec_bot.
    - exists B0. split; [ apply wf_B0 | ].
      apply forall_times_intro'. intros rho. rewrite dec_subst.
      apply Ldec_eq, incl_refl.
    - exists B0. split; [ apply wf_B0 | ].
      apply forall_times_intro'. intros rho.
      rewrite dec_subst, !le_subst_inst. apply Ldec_le, incl_refl.
    - apply bounded_bin_inv in Hn as [H1 H2].
      destruct (IHα n H1) as (A1 & W1 & G1). destruct (IHβ n H2) as (A2 & W2 & G2).
      exists (A1 ++ A2). split; [ apply wf_app; assumption | ].
      apply forall_times_intro'. intros rho.
      pose proof (forall_times_elim G1 rho) as E1.
      pose proof (forall_times_elim G2 rho) as E2.
      rewrite dec_subst in *. cbn [subst_form].
      apply Ldec_and; [ eapply Weak; [ apply E1 | now apply incl_appl ]
                      | eapply Weak; [ apply E2 | now apply incl_appr ] ].
    - apply bounded_bin_inv in Hn as [H1 H2].
      destruct (IHα n H1) as (A1 & W1 & G1). destruct (IHβ n H2) as (A2 & W2 & G2).
      exists (A1 ++ A2). split; [ apply wf_app; assumption | ].
      apply forall_times_intro'. intros rho.
      pose proof (forall_times_elim G1 rho) as E1.
      pose proof (forall_times_elim G2 rho) as E2.
      rewrite dec_subst in *. cbn [subst_form].
      apply Ldec_or; [ eapply Weak; [ apply E1 | now apply incl_appl ]
                     | eapply Weak; [ apply E2 | now apply incl_appr ] ].
    - apply bounded_bin_inv in Hn as [H1 H2].
      destruct (IHα n H1) as (A1 & W1 & G1). destruct (IHβ n H2) as (A2 & W2 & G2).
      exists (A1 ++ A2). split; [ apply wf_app; assumption | ].
      apply forall_times_intro'. intros rho.
      pose proof (forall_times_elim G1 rho) as E1.
      pose proof (forall_times_elim G2 rho) as E2.
      rewrite dec_subst in *. cbn [subst_form].
      apply Ldec_impl; [ eapply Weak; [ apply E1 | now apply incl_appl ]
                       | eapply Weak; [ apply E2 | now apply incl_appr ] ].
    - (* bounded ∀ *)
      apply bounded_S_quant in Hn. apply bounded_bin_inv in Hn as [_ Hb].
      destruct (IHα (S n) Hb) as (A1 & W1 & Hmat).
      pose (L := ax_induction (forall_times n (BALLPn n α ∨ ¬ BALLPn n α)) :: A1 ++ B0).
      assert (HB0L : incl B0 L)
        by (intros a Ha; cbn; right; apply in_or_app; now right).
      assert (Hcl : L ⊢ forall_times (S n) (BALLPn n α ∨ ¬ BALLPn n α)).
      { apply ball_closen_L.
        - exact Hb.
        - intros a Ha. apply HB0L, incl_Qeq_B0, Ha.
        - apply Ctx. now left.
        - eapply Weak; [ apply Hmat | intros a Ha; cbn; right; apply in_or_app; now left ].
        - eapply Weak; [ apply PAle_zero | exact HB0L ].
        - eapply Weak; [ apply le_refl | exact HB0L ].
        - eapply Weak; [ apply zero_le | exact HB0L ].
        - eapply Weak; [ apply PAle_S | exact HB0L ].
        - eapply Weak; [ apply PAle_succ_split | exact HB0L ]. }
      exists L. split.
      + intros a [<-|[Ha|Ha]%in_app_iff].
        * apply PAeq_prov, PAeq_induction.
        * now apply W1.
        * now apply B0_prov.
      + apply forall_times_intro'. intros rho.
        rewrite dec_subst, !ball_subst_inst.
        eapply ballpn_forall_iter_elim; [ exact Hb | ].
        apply (AllE (t`[psub n rho])). exact Hcl.
    - (* bounded ∃ *)
      apply bounded_S_quant in Hn. apply bounded_bin_inv in Hn as [_ Hb].
      destruct (IHα (S n) Hb) as (A1 & W1 & Hmat).
      pose (L := ax_induction (forall_times n (BEXPn n α ∨ ¬ BEXPn n α)) :: A1 ++ B0).
      assert (HB0L : incl B0 L)
        by (intros a Ha; cbn; right; apply in_or_app; now right).
      assert (Hcl : L ⊢ forall_times (S n) (BEXPn n α ∨ ¬ BEXPn n α)).
      { apply bex_closen_L.
        - exact Hb.
        - intros a Ha. apply HB0L, incl_Qeq_B0, Ha.
        - apply Ctx. now left.
        - eapply Weak; [ apply Hmat | intros a Ha; cbn; right; apply in_or_app; now left ].
        - eapply Weak; [ apply PAle_zero | exact HB0L ].
        - eapply Weak; [ apply le_refl | exact HB0L ].
        - eapply Weak; [ apply zero_le | exact HB0L ].
        - eapply Weak; [ apply PAle_S | exact HB0L ].
        - eapply Weak; [ apply PAle_succ_split | exact HB0L ]. }
      exists L. split.
      + intros a [<-|[Ha|Ha]%in_app_iff].
        * apply PAeq_prov, PAeq_induction.
        * now apply W1.
        * now apply B0_prov.
      + apply forall_times_intro'. intros rho.
        rewrite dec_subst, !bex_subst_inst.
        eapply bexpn_forall_iter_elim; [ exact Hb | ].
        apply (AllE (t`[psub n rho])). exact Hcl.
  Qed.

  (** The payoff: every Δ₀ formula is provably decidable in HA, as the
      [∀]-closure over all of its free variables.  [find_bounded] always
      supplies a suitable [n]. *)
  Theorem Δ0_dec φ n : Δ0 φ -> bounded n φ -> PAeq ⊢T forall_times n (φ ∨ ¬ φ).
  Proof.
    intros H Hn. destruct (Δ0_dec_b H Hn) as (A & HAsub & HA).
    eapply tprv_list_cut; [ exact HAsub | exact HA ].
  Qed.

End Delta0Dec.
