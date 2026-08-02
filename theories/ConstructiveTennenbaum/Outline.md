# Outline: a β-function version of Tennenbaum's theorem

Conventions:
- Rosser formulas: `(αᵢ < αⱼ)(x) := ∃w. αᵢ(w,x) ∧ ∀v<w. ¬αⱼ(v,x)`.
- *Bounded* Rosser formulas: `(αᵢ <_b αⱼ)(x) := ∃w<b. αᵢ(w,x) ∧ ∀v<w. ¬αⱼ(v,x)`.
- We always assume `Q ⊆ T`.
- A model is *non-standard* iff there is a *non-standard element* `e`, meaning it satisfies
  `∀n:ℕ. e > n̄`.
- `Δ₀` is the **syntactic** class: `⊥`, `s = t`, `s ≤ t`, closed under `∧ ∨ →` and under the
  bounded quantifiers `∀x ≤ t. _` and `∃x ≤ t. _`. It is an inductive predicate on formulas,
  not a semantic property, so it can be recursed on.

---

This is a result already shown in *Analysis of Tennenbaum's Theorem in constructive Type Theory*:

**Theorem 1.** There are HA-inseparable formulas.

More specifically: there are binary Δ₀-formulas `α₁, α₂` which are disjoint in HA, and for any
`D` with
```
Q ⊢ (α₁ < α₂) ⊆   D
Q ⊢ (α₂ < α₁) ⊆ ¬ D
```
we can conclude that `D` is not decidable.

*Formalisation:* `Delta0Kernels.v`, `Δ0_kernel_Insep` — extracts the two kernels together with
their `Δ₀`-ness and `bounded 2`, from `CT_Q_syn`.

---

## The decidability layer

This is what replaces the classical detour (see the closing remark). Everything downstream —
in particular the clean `∃c` of Theorem 3 — rests on it.

**Lemma D (internal Δ₀-decidability).** For every Δ₀-formula `φ` with free variables among
`x₁ … xₙ`,
```
HA ⊢ ∀x₁ … xₙ. φ ∨ ¬φ
```

*Proof.* Induction on the derivation of `Δ₀ φ`. Atoms are decided by HA's decidable equality
and by trichotomy for `≤`; the propositional cases recombine the two decisions. The two
interesting cases are the bounded quantifiers, and they are proved by an *object-level*
induction on the bound: `∃x ≤ 0. ψ` reduces to `ψ(0)`, and `∃x ≤ σb. ψ` to
`(∃x ≤ b. ψ) ∨ ψ(σb)` using `x ≤ σb → x ≤ b ∨ x = σb`; dually for `∀x ≤ b`. ∎

*Two things this proof has to get right:*

1. **The order relation is fixed.** The bounded quantifiers must be phrased with the same `≤`
   the Δ₀ class recognises (`⧀=`, i.e. `x ≤ y := ∃k. x + k = y`). Q's addition recurses on its
   *first* argument, so the mirrored variant `∃k. k + x = y` is not interchangeable with it
   over Q.
2. **The induction carries parameters.** The predicate being inducted on mentions the free
   variables of `φ` and the bound, so the naive `∀`-generalisation fails: natural deduction's
   `∀`-introduction shifts the context by `↑`, and PA's induction *schema* is not `↑`-closed
   (`(ax_induction ρ)[↑]` never mentions the abstracted variable). The fix used throughout is
   to bind the parameters **inside** the induction predicate, so that the induction axiom
   instance is closed and is therefore a genuine PA axiom.

*Formalisation:* `Delta0_dec.v`,
`Δ0_dec φ n : Δ0 φ -> bounded n φ -> PAeq ⊢T forall_times n (φ ∨ ¬φ)`
(`forall_times n` is the n-fold universal closure). Point 2 is the `psub` / `forall_times_intro'`
machinery there, and the same trick reappears as `forall_induction_L` in `BetaToPA.v`.

---

**Lemma B (why the bound).** For any `b`, the bounded Rosser formula `(αᵢ <_b αⱼ)` is Δ₀, and
```
HA ⊢ ¬∃x. (α₁ <_b α₂)(x) ∧ (α₂ <_b α₁)(x)
```

*Proof.* Δ₀-ness: `αᵢ` is Δ₀ by Theorem 1, the inner `∀v<w` is already a bounded quantifier,
and bounding the *outer* `∃w<b` is exactly what turns the matrix into a Δ₀ formula. (The
unbounded `(αᵢ < αⱼ)` is Σ₁, not Δ₀ — this is the whole reason the bound is introduced.)
Disjointness: dropping a bound only weakens an existential, so `(αᵢ <_b αⱼ) → (αᵢ < αⱼ)`, and
the unbounded Rosser formulas are already disjoint in HA. ∎

*Formalisation:* `BoundedRosser.v`, `Δ0_rosser_bounded` and `rosser_bounded_disj`.

---

## The coding step

The coding step splits into two independent halves: a generic fact about β that mentions
neither Rosser formulas nor decidability (Lemma C1), and a single implication that is the
entire mathematical content of Theorem 3 (Lemma C2).

**Lemma C1 (β-collection).** For any relation `Ψ`,
```
HA ⊢ ∀u. ∃y. Ψ(u,y)   ⟹   HA ⊢ ∀n. ∃c. ∀(u < n). ∃r. β(c,u,r) ∧ Ψ(u,r)
```

*Proof.* Induction on `n`, using the extension property of the Gödel β-function. For `n = 0`
the guard `u < 0` is refutable, so any `c` from `beta_init` will do. For the step `n → σn`, the
induction hypothesis gives a code `c` correct below `n`; take a value `a` at `n` from the
hypothesis and extend `c` to `c'` with `β(c',n) = a` via `beta_coding`. At `n` the stored value
is the witness; below `n` the induction hypothesis transfers from `c` to `c'` along
`beta_coding`'s agreement clause, using functionality of β to identify the two values. ∎

This is the β-function form of **bounded collection**. It is the only place `beta_coding` is
used, and it is reusable: nothing in it is specific to this development.

*Formalisation:* `BetaCollection.v`, `Coll_base` / `Coll_step` / `Coll_assemble`. `Ψ` is
carried as a function of *term* arguments together with its substitution lemma — a formula
variable would be unusable, since substitution into an opaque `form` is stuck and stacks.
The first argument of `Ψ` is a parameter slot, needed because the intended instance carries
the bound `b`.

---

**Lemma C2 (separation gives a value).** Let `Φ₀, Φ₁` be formulas that HA proves separable:
```
HA ⊢ ∀x. ¬Φ₀(x) ∨ ¬Φ₁(x)
```
Then
```
HA ⊢ ∀x. ∃y. (Φ₀(x) → y = 0) ∧ (Φ₁(x) → y = 1)
```

*Proof.* Two lines. In the left case take `y = 1`, in the right case `y = 0`; the clause that
is not the stored value holds vacuously. ∎

Two remarks on the hypothesis.

1. It is not merely sufficient but **equivalent** to what C1 needs: from a value `y`, decide
   `y = 0` (HA has decidable equality) — if `y = 0` then `Φ₁` would give `0 = 1`, so `¬Φ₁`; if
   `y ≠ 0` then `¬Φ₀`. So "HA proves the pair separable" is exactly the right condition.
2. It is *implied by* — and in this development obtained from — decidability of `Φ₁` together
   with disjointness: if `Φ₁(x)` then `¬Φ₀(x)` by disjointness, otherwise `¬Φ₁(x)` directly.
   Note the asymmetry this exposes: only **one** of the two formulas is ever decided, and the
   four-case split of the classical argument (both false / both true / one each) collapses to
   two. Disjointness on its own is cheap and fully intuitionistic (it compares the two Rosser
   witnesses and uses only totality of `≤`); the decision is what costs Lemma D.

*Formalisation:* `Theorem3.v`, `Val_total` — 23 lines, and the only place in the development
where decidability and disjointness are used at all.

---

**Theorem 3.** Let `(αᵢ < αⱼ)` be the Rosser formulas from Theorem 1. Then
```
HA ⊢ ∀ b n. ∃ c. ∀(u < n). ∃r. β(c,u,r)
                 ∧ ((α₁ <_b α₂)(u) → r = 0) ∧ ((α₂ <_b α₁)(u) → r = 1)
```

*Proof.* Fix `b`. Lemma B (disjointness) and Lemma D applied to Lemma B's Δ₀-ness
(decidability of `(α₂ <_b α₁)`) give C2's hypothesis; C2 then gives C1's; C1 concludes. The
result is a clean `∃c`: no double negation is introduced anywhere, because no step argues by
cases in the meta-theory. ∎

> The value is `1`, not merely "some successor". Since the code is *constructed*, one can
> always store exactly `1`; the object-level `∃x. β(c,u) = σx` of an earlier formulation was
> never necessary, and dropping it removes a quantifier from the Π₂ statement, from the
> induction, and from the model transfer in Theorem 4.

*Formalisation:* `Theorem3.v`, `Thm3_prv`, with `Thm3 α β := Coll (Val α β)`. The induction
over `n` carries the parameter `b`, so it goes through `forall_induction_L` rather than plain
`ax_induction`.

---

**Theorem 4.** For every non-standard model `M` there is an element `c : M` such that
`λn. M ⊨ β(c, n̄) = 0` is not recursive.

*Proof.* Let `e > ℕ` be a non-standard element of `M`. Theorem 3 with `b, n := e` gives —
directly, by soundness of an object-level `∃`, with no `¬¬`-elimination and hence no Markov
principle or stability assumption — an element `c : M` such that for every `u : ℕ` there is an
`r : M` with `β(c,ū,r)` and
```
M ⊨ (α₁ <_e α₂)(ū) → r = 0        M ⊨ (α₂ <_e α₁)(ū) → r = 1
```
so that `M ⊨ β(c,ū)=0` in the first case and, by functionality of β together with `0 ≠ 1`,
`M ⊨ β(c,ū)≠0` in the second.
Since the Rosser formulas are Σ₁ we have
```
   Q ⊢ (α₁ < α₂)(ū)
⟹ ∃w:ℕ. Q ⊢ α₁(w̄,ū) ∧ ∀v<w̄. ¬α₂(v,ū)     (a standard witness w)
⟹ M ⊨ (α₁ <_e α₂)(ū)                       (w < e, since e is non-standard)
⟹ M ⊨ β(c,ū)=0
```
and likewise `Q ⊢ (α₂ < α₁)(ū) ⟹ M ⊨ β(c,ū)≠0`. By Theorem 1, `M ⊨ β(c, ·̄)=0` cannot be
recursive. ∎

The assumptions are exactly `CT_Q` — in the syntactic form `CT_Q_syn`, which is what hands
back kernels carrying their `Δ₀`-ness rather than only `Qdec` — and `nonStd M`. No `MP`, no
`Stable std`.

*Formalisation:* `Theorem4.v`, `Tennenbaum_beta`; `Print Assumptions` reports *Closed under the
global context*.

---

## Remark: the route that was abandoned

The original plan went through a *classical* coding lemma
```
PA ⊢ ¬∃x. Φ₀(x) ∧ Φ₁(x) → ∀n. ¬¬∃c. ∀(u<n). (Φ₀(u) → β(c,u)=0) ∧ (Φ₁(u) → β(c,u)≠0)
```
(and its bounded variant), proved by case-splitting on `Φᵢ(n) ∨ ¬Φᵢ(n)` in the meta-theory —
whence the `¬¬`. One then observed that Theorem 3's statement is Π₂, and appealed to the
general conservativity result *a classically provable Π₂ formula is provable in HA* (the
Friedman A-translation) to remove the double negation.

That route is **not** the one taken here, for two reasons. It would require formalising
Friedman's translation, which is a substantial development in its own right and entirely
orthogonal to Tennenbaum's theorem. And it is unnecessary: the double negation was only ever
introduced by a case split on a formula that HA can decide *internally*. Making that
decidability an object-level lemma (Lemma D) removes the `¬¬` at the source rather than
undoing it afterwards, and it is reusable — it is a statement about the whole Δ₀ class, not
about this one Π₂ formula.

The price is that the bound `b` must be carried through everything (Lemma B), since only the
*bounded* Rosser formulas are Δ₀. That is paid back at Theorem 4, where the non-standard
element `e` supplies the bound and the extra `∀b` costs nothing.
