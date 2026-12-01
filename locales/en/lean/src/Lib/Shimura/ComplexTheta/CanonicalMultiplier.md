# Mathematical notes on `CanonicalMultiplier.lean`

Source file `src/Lib/Shimura/ComplexTheta/CanonicalMultiplier.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Frobenius' dimension formula and irreducibility of the theta group (known result; see
> Lib.Shimura.ComplexTheta.ThetaDimension).
> 
> This file: Canonical semicharacter from an endomorphism b with b + b* = 1 for the Riemann form;
> normalised translations and their cocycle.

## `canonicalMultiplier`

> The canonical multiplier x ↦ exp(πi E(bx, x)) attached to a complex-linear endomorphism b of
> V, where E is the Riemann form of B.

**Definition**

Given parameter $x$, define $\mathord{\text{canonicalMultiplier}}\left(x\right)$ as $\left(\mathord{\text{Real.pi}} \cdot I \cdot \mathord{\text{B.riemannForm}}\left(b\left(x\right), x\right)\right).\mathord{\text{exp}}$.

$$
\mathord{\text{canonicalMultiplier}}\left(x\right) = \left(\mathord{\text{Real.pi}} \cdot I \cdot \mathord{\text{B.riemannForm}}\left(b\left(x\right), x\right)\right).\mathord{\text{exp}}
$$

**Lean declaration (line 18)**

```lean
def canonicalMultiplier x := (Real.pi * I * B.riemannForm (b x) x).exp
```

## `normalizedShift`

> Normalised translation: the twisted translation by x, divided by the canonical multiplier
> exp(πi E(bx, x)).

**Definition**

Given parameter $x$, define $\mathord{\text{normalizedShift}}\left(x\right)$ as $\mathord{\text{canonicalMultiplier}}\left(B, b, x\right)^{-1} \cdot \mathord{\text{B.thetaShift}}\left(x\right)$.

$$
\mathord{\text{normalizedShift}}\left(x\right) = \mathord{\text{canonicalMultiplier}}\left(B, b, x\right)^{-1} \cdot \mathord{\text{B.thetaShift}}\left(x\right)
$$

**Lean declaration (line 22)**

```lean
def normalizedShift x := (canonicalMultiplier B b x)⁻¹ • B.thetaShift x
```

## `thetaShift_prod`

> If the pull-backs of the forms B_i along linear maps A_i add up to B', the twisted translate
> by u of the product of the f_i∘A_i is the product of the pulled-back translates of f_i by
> A_i u.

**Lemma**

For any parameter of type $\iota \to \mathord{\text{\_}}$ $B$, parameter of type $\iota \to V' \mathbin{\text{→L}_{\mathbb{C}}} V$ $A$, parameter of type $\iota \to \mathord{\text{\_}}$ $f$, parameter $u$, assuming $\iota$ is a finite type, $\mathord{\text{thetaShift}}\left(\sum_{i} \mathord{\text{pullForm}}\left(A\left(i\right), B\left(i\right)\right), u, \prod_{i} f\left(i\right) \circ A\left(i\right)\right)$ equals $\prod_{i} \mathord{\text{thetaShift}}\left(B\left(i\right), A\left(i, u\right), f\left(i\right)\right) \circ A\left(i\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; B : \iota \to \mathord{\text{\_}},\; A : \iota \to V' \mathbin{\text{→L}_{\mathbb{C}}} V,\; f : \iota \to \mathord{\text{\_}},\; u, \\
\mathord{\text{thetaShift}}\left(\sum_{i} \mathord{\text{pullForm}}\left(A\left(i\right), B\left(i\right)\right), u, \prod_{i} f\left(i\right) \circ A\left(i\right)\right) = \prod_{i} \mathord{\text{thetaShift}}\left(B\left(i\right), A\left(i, u\right), f\left(i\right)\right) \circ A\left(i\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma thetaShift_prod [Fintype ι] {B : ι → _} {A : ι → V' →L[ℂ] V} {f : ι → _} u : thetaShift (∑ i,
    pullForm (A i) (B i)) u (∏ i, f i ∘ A i) = ∏ i, thetaShift (B i) (A i u) (f i) ∘ A i
```

## `mem_thetaSpace_iff_normalizedShift`

> The theta functions for L, B and the canonical multiplier of b are the entire functions
> fixed by the normalised translations by the elements of L.

**Lemma**

$f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\mathord{\text{canonicalMultiplier}}\left(B, b\right)\right)$ if and only if ($\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)$ holds and (For any parameter $l$, if $l$ belongs to $L$, then $\mathord{\text{normalizedShift}}\left(B, b, l, f\right)$ equals $f$)).

$$
f \in \mathord{\text{B.thetaSpace}}\left(\mathord{\text{canonicalMultiplier}}\left(B, b\right)\right) \iff \mathord{\text{Differentiable}}\left(\mathbb{C}, f\right) \land \left(\forall\, l,\quad l \in L \Longrightarrow \mathord{\text{normalizedShift}}\left(B, b, l, f\right) = f\right)
$$

**Lean declaration (line 38)**

```lean
lemma mem_thetaSpace_iff_normalizedShift : f ∈ B.thetaSpace (canonicalMultiplier B b) ↔
  Differentiable ℂ f ∧ ∀ l ∈ L, normalizedShift B b l f = f
```

## `isAppellHumbert_canonicalMultiplier`

> If Re B is symmetric, E(bu, w) + E(u, bw) = E(u, w) for its Riemann form E, and E(bL, L) ⊂
> ℤ, then L, B and the canonical multiplier of b are Appell–Humbert data.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 45)**

```lean
lemma isAppellHumbert_canonicalMultiplier (re : ∀ u w, (B u w).re = (B w u).re) (h : ∀ᵉ (l ∈ L)
  (m ∈ L), ∃ n : ℤ, B.riemannForm (b l) m = n) : IsAppellHumbert B (canonicalMultiplier B b) := by
  simp [isAppellHumbert_iff, ← exp_add, exp_eq_exp_iff_exists_int]
  norm_cast
  grind [riemannForm_swap]
```

## `IsAppellHumbert.normalizedShift_normalizedShift`

> The Heisenberg law: if b + b* = 1 for the Riemann form E of Appell–Humbert data, the
> normalised translations Ũ (`normalizedShift`) satisfy Ũ_x Ũ_y f = exp(2πi E(bx, y))·Ũ_{x+y} f for
> every function f.

**Lemma**

For any parameter $\chi$, parameter of type $\mathord{\text{IsAppellHumbert}}\left(B, \chi\right)$ $h$, $\mathord{\text{normalizedShift}}\left(B, b, x, \mathord{\text{normalizedShift}}\left(B, b, y, f\right)\right)$ equals $\mathord{\text{B.riemannPhase}}\left(b\left(x\right), y\right) \cdot \mathord{\text{normalizedShift}}\left(B, b, x + y, f\right)$.

$$
\begin{gathered}
\forall\, \chi,\; h : \mathord{\text{IsAppellHumbert}}\left(B, \chi\right), \\
\mathord{\text{normalizedShift}}\left(B, b, x, \mathord{\text{normalizedShift}}\left(B, b, y, f\right)\right) = \mathord{\text{B.riemannPhase}}\left(b\left(x\right), y\right) \cdot \mathord{\text{normalizedShift}}\left(B, b, x + y, f\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma IsAppellHumbert.normalizedShift_normalizedShift {χ} (h : IsAppellHumbert B χ) :
  normalizedShift B b x (normalizedShift B b y f) =
  B.riemannPhase (b x) y • normalizedShift B b (x + y) f
```

## Lean context

```lean
noncomputable section

open Complex Finset

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V'] (B : RealComplexForm V) (b :
  V →L[ℂ] V) {L}

attribute [local simp] sum_div exp_sum funext_iff thetaShift_apply exp_neg fieldEq
  canonicalMultiplier normalizedShift exp_add

variable {B : LatticeForm L} {b x y f} (adj : ∀ u w, B.riemannForm (b u) w =
  B.riemannForm u w - B.riemannForm u (b w))

include adj
```
