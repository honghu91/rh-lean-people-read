# Mathematical notes on `HermitianAction.lean`

Source file `src/Lib/Shimura/GoodReduction/HermitianAction.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
> degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).
> 
> This file: Polarised torus with multiplications: canonical multiplier, normalised translations,
> isogeny kernels and degree.

## `IsHermitianAction`

> B is a positive definite hermitian form with Riemann form integral on L, the action F of R
> preserves L with ā adjoint to a, and β̄ = 1 − β.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 20)**

```lean
structure IsHermitianAction where
  map_mem a : ∀ l ∈ L, F a l ∈ L
  conj_symm x y : B x y = conj (B y x)
  pos : ∀ x ≠ 0, 0 < (B x x).re
  adjoint a x y : B (F a x) y = B x (F (star a) y)
  riemannForm_integral : ∀ᵉ (l ∈ L) (m ∈ L), ∃ n : ℤ, B.riemannForm l m = n
  star_eq_one_sub : star β = 1 - β
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{star}}\left(a\right)\ne 0$.

$$
\mathord{\text{star}}\left(a\right)\ne 0
$$

**Lean declaration (line 31)**

```lean
instance : NeZero (star a)
```

## `action_comm`

**Lemma**

For any parameter $r$, $s$, $x$, $F\left(r, F\left(s, x\right)\right)$ equals $F\left(s, F\left(r, x\right)\right)$.

$$
\begin{gathered}
\forall\, r, s, x, \\
F\left(r, F\left(s, x\right)\right) = F\left(s, F\left(r, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma action_comm r s x : F r (F s x) = F s (F r x)
```

## `action_injective`

**Lemma**

$\Uparrow F\left(a\right).\mathord{\text{Injective}}$ holds.

$$
\Uparrow F\left(a\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 37)**

```lean
lemma action_injective : (⇑(F a)).Injective
```

## `action_isInvertible`

**Lemma**

$F\left(a\right).\mathord{\text{IsInvertible}}$ holds.

$$
F\left(a\right).\mathord{\text{IsInvertible}}
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma action_isInvertible : (F a).IsInvertible
```

## `multiplier`

> The canonical multiplier x ↦ exp(πi E(βx, x)) of the hermitian data, where E is the Riemann
> form of B.

**Abbreviation**

Given parameter of type $\mathord{\text{IsHermitianAction}}\left(L, B, F, \beta\right)$ $\mathord{\text{\_}}$, define $\mathord{\text{multiplier}}\left(\mathord{\text{\_}}\right)$ as $\mathord{\text{canonicalMultiplier}}\left(B, F\left(\beta\right)\right)$.

$$
\mathord{\text{multiplier}}\left(\mathord{\text{\_}}\right) = \mathord{\text{canonicalMultiplier}}\left(B, F\left(\beta\right)\right)
$$

**Lean declaration (line 48)**

```lean
@[simp] abbrev multiplier (_ : IsHermitianAction L B F β) := canonicalMultiplier B (F β)
```

## `normShift`

> Normalised translation by x, acting on functions V → ℂ: the twisted translation
> `thetaShift` for B, divided by exp(πi E(βx, x)), E the Riemann form of B.

**Abbreviation**

Given parameter of type $\mathord{\text{IsHermitianAction}}\left(L, B, F, \beta\right)$ $\mathord{\text{\_}}$, define $\mathord{\text{normShift}}\left(\mathord{\text{\_}}\right)$ as $\mathord{\text{normalizedShift}}\left(B, F\left(\beta\right)\right)$.

$$
\mathord{\text{normShift}}\left(\mathord{\text{\_}}\right) = \mathord{\text{normalizedShift}}\left(B, F\left(\beta\right)\right)
$$

**Lean declaration (line 52)**

```lean
@[simp] abbrev normShift (_ : IsHermitianAction L B F β) := normalizedShift B (F β)
```

## `divLattice`

> The lattice a⁻¹L: the additive subgroup of the vectors y of V with ay in L, where a acts
> through F.

**Definition**

Given parameter of type $\mathord{\text{IsHermitianAction}}\left(L, B, F, \beta\right)$ $\mathord{\text{\_}}$, parameter $a$, define $\mathord{\text{divLattice}}\left(\mathord{\text{\_}}, a\right)$ as $\mathord{\text{L.toAddSubgroup.comap}}\left(F\left(a\right).\mathord{\text{toAddMonoidHom}}\right)$.

$$
\mathord{\text{divLattice}}\left(\mathord{\text{\_}}, a\right) = \mathord{\text{L.toAddSubgroup.comap}}\left(F\left(a\right).\mathord{\text{toAddMonoidHom}}\right)
$$

**Lean declaration (line 56)**

```lean
def divLattice (_ : IsHermitianAction L B F β) a := L.toAddSubgroup.comap (F a).toAddMonoidHom
```

## `MulKernel`

> The kernel of multiplication by a on the torus V/L.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 59)**

```lean
abbrev MulKernel := _ ⧸ L.toAddSubgroup.addSubgroupOf (h.divLattice a)
```

## `map_divLattice_mem`

**Lemma**

For any parameter of type $\mathord{\text{h.divLattice}}\left(a\right)$ $z$, $F\left(a, z\right)$ belongs to $L$.

$$
\begin{gathered}
\forall\, z : \mathord{\text{h.divLattice}}\left(a\right), \\
F\left(a, z\right) \in L
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma map_divLattice_mem (z : h.divLattice a) : F a z ∈ L
```

## `out_mem_iff_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{h.MulKernel}}\left(a\right)$ $z$, $\mathord{\text{z.out.1}}$ belongs to $L$ if and only if $z$ equals $0$.

$$
\begin{gathered}
\forall\, z : \mathord{\text{h.MulKernel}}\left(a\right), \\
\mathord{\text{z.out.1}} \in L \iff z = 0
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma out_mem_iff_eq_zero (z : h.MulKernel a) : z.out.1 ∈ L ↔ z = 0
```

## `riemannForm_beta`

**Lemma**

For any parameter $u$, $w$, $\mathord{\text{B.riemannForm}}\left(F\left(\beta, u\right), w\right)$ equals $\mathord{\text{B.riemannForm}}\left(u, w\right) - \mathord{\text{B.riemannForm}}\left(u, F\left(\beta, w\right)\right)$.

$$
\begin{gathered}
\forall\, u, w, \\
\mathord{\text{B.riemannForm}}\left(F\left(\beta, u\right), w\right) = \mathord{\text{B.riemannForm}}\left(u, w\right) - \mathord{\text{B.riemannForm}}\left(u, F\left(\beta, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma riemannForm_beta u w : B.riemannForm (F β u) w =
  B.riemannForm u w - B.riemannForm u (F β w)
```

## `isAppellHumbert`

**Lemma**

$\mathord{\text{IsAppellHumbert}}\left(B, \mathord{\text{h.multiplier}}\right)$ holds.

$$
\mathord{\text{IsAppellHumbert}}\left(B, \mathord{\text{h.multiplier}}\right)
$$

**Lean declaration (line 77)**

```lean
lemma isAppellHumbert : IsAppellHumbert B h.multiplier
```

## `riemannPhase_eq_one`

**Lemma**

For any parameter $a$, assuming $x$ belongs to $\mathord{\text{B.dualLattice}}$ (denoted by $\mathord{\text{hx}}$) and $F\left(\mathord{\text{star}}\left(a\right), y\right)$ belongs to $L$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{B.riemannPhase}}\left(F\left(a, x\right), y\right)$ equals $1$.

$$
\begin{gathered}
\forall\, a,\; \mathord{\text{hx}} : x \in \mathord{\text{B.dualLattice}},\; \mathord{\text{hy}} : F\left(\mathord{\text{star}}\left(a\right), y\right) \in L, \\
\mathord{\text{B.riemannPhase}}\left(F\left(a, x\right), y\right) = 1
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma riemannPhase_eq_one {a} (hx : x ∈ B.dualLattice) (hy : F (star a) y ∈ L) :
  B.riemannPhase (F a x) y = 1
```

## `multiplier_eq_exp`

**Lemma**

$\mathord{\text{h.multiplier}}\left(x\right)$ equals $\mathord{\text{exp}}\left(B\left(x, F\left(\mathord{\text{star}}\left(\beta\right), x\right)\right) - \frac{B\left(x, x\right)}{2}\right)$.

$$
\mathord{\text{h.multiplier}}\left(x\right) = \mathord{\text{exp}}\left(B\left(x, F\left(\mathord{\text{star}}\left(\beta\right), x\right)\right) - \frac{B\left(x, x\right)}{2}\right)
$$

**Lean declaration (line 84)**

```lean
lemma multiplier_eq_exp : h.multiplier x = exp (B x (F (star β) x) - B x x / 2)
```

## `nsmul`

**Lemma**

For any parameter $m$, assuming $m$ does not equal $0$ (denoted by $\mathord{\text{hm}}$), $\mathord{\text{IsHermitianAction}}\left(L, m \cdot B, F, \beta\right)$ holds.

$$
\begin{gathered}
\forall\, m,\; \mathord{\text{hm}} : m \ne 0, \\
\mathord{\text{IsHermitianAction}}\left(L, m \cdot B, F, \beta\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma nsmul {m} (hm : m ≠ 0) : IsHermitianAction L (m • B) F β
```

## `card_mulKernel`

**Lemma**

$\mathord{\text{Nat.card}}\left(\mathord{\text{h.MulKernel}}\left(a\right)\right)$ equals $F\left(a\right).\mathord{\text{det}} \cdot \mathord{\text{conj}}\left(F\left(a\right).\mathord{\text{det}}\right)$.

$$
\mathord{\text{Nat.card}}\left(\mathord{\text{h.MulKernel}}\left(a\right)\right) = F\left(a\right).\mathord{\text{det}} \cdot \mathord{\text{conj}}\left(F\left(a\right).\mathord{\text{det}}\right)
$$

**Lean declaration (line 94)**

```lean
lemma card_mulKernel : Nat.card (h.MulKernel a) = (F a).det * conj (F a).det
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{h.MulKernel}}\left(a\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{h.MulKernel}}\left(a\right)\right)
$$

**Lean declaration (line 97)**

```lean
instance : Fintype (h.MulKernel a)
```

## `normShift_sum_eq_char_smul`

> Let f be fixed by the normalised translations by aL, ξ a character of the finite kernel of a
> on V/L, and s = ∑_k ξ(−k)·(translate of f by ak). If ay ∈ L, the normalised translation by
> ay multiplies s by ξ(y).

**Lemma**

For any parameter of type $\mathord{\text{AddChar}}\left(\mathord{\text{h.MulKernel}}\left(a\right), \mathbb{C}\right)$ $\xi$, parameter of type $\mathord{\text{h.divLattice}}\left(a\right)$ $y$, parameter $s$, assuming For any parameter $l$, if $l$ belongs to $L$, then $\mathord{\text{h.normShift}}\left(F\left(a, l\right), f\right)$ equals $f$ (denoted by $\mathord{\text{hf}}$) and $s$ equals $\sum_{k} \xi\left(-k\right) \cdot \mathord{\text{h.normShift}}\left(F\left(a, \mathord{\text{k.out}}\right), f\right)$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{h.normShift}}\left(F\left(a, y\right), s\right)$ equals $\xi\left(y\right) \cdot s$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \forall\, l,\quad l \in L \Longrightarrow \mathord{\text{h.normShift}}\left(F\left(a, l\right), f\right) = f,\; \xi : \mathord{\text{AddChar}}\left(\mathord{\text{h.MulKernel}}\left(a\right), \mathbb{C}\right),\; y : \mathord{\text{h.divLattice}}\left(a\right),\; s,\; \mathord{\text{hs}} : s = \sum_{k} \xi\left(-k\right) \cdot \mathord{\text{h.normShift}}\left(F\left(a, \mathord{\text{k.out}}\right), f\right), \\
\mathord{\text{h.normShift}}\left(F\left(a, y\right), s\right) = \xi\left(y\right) \cdot s
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma normShift_sum_eq_char_smul (hf : ∀ l ∈ L, h.normShift (F a l) f = f) (ξ :
  AddChar (h.MulKernel a) ℂ) (y : h.divLattice a) {s}
  (hs : s = ∑ k, ξ (-k) • h.normShift (F a k.out) f) : h.normShift (F a y) s = ξ y • s
```

## Lean context

```lean
noncomputable section

open Complex ComplexConjugate QuotientAddGroup LinearMap LinearEquiv NeZero Algebra.IsAlgebraic

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] (L : Submodule ℤ V) (B :
  LatticeForm L) (F : R →+* V →L[ℂ] V) (β : R) [IsDomain R] [Module.Finite ℤ R]

variable {L} {B} {F} {β} {x : V} {y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R)
  [NeZero a]

omit [StarRing R] [IsDomain R] [Module.Finite ℤ R] in

omit [StarRing R] in

omit [StarRing R] in

namespace IsHermitianAction

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in

include h

section

omit [IsDomain R] [Module.Finite ℤ R]

end

variable [IsFullRankLattice L]
```
