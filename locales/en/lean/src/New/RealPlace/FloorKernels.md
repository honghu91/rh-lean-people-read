# Mathematical notes on `FloorKernels.lean`

Source file `src/New/RealPlace/FloorKernels.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Tower method: pairings of kernels bounded floor by floor (see
> New.RealPlace.LocalTheorem).
> 
> This file: Laws of floor kernels; pairing on one floor is integral of next floor's pairings.

## `exists_ne_zero_of_pivotModulus`

**Lemma**

assuming $\mathord{\text{F.pivotModulus}}\left(l, k, g, y\right)$ does not equal $0$ (denoted by $h$), There exists parameter $x$ such that $x$ belongs to $\mathord{\text{GT}}\left(l\right)$ and $k\left(x \cdot g, x \cdot y\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{F.pivotModulus}}\left(l, k, g, y\right) \ne 0, \\
\exists\, x,\quad x \in \mathord{\text{GT}}\left(l\right) \land k\left(x \cdot g, x \cdot y\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma exists_ne_zero_of_pivotModulus (h : F.pivotModulus l k g y ≠ 0) : ∃ x ∈ GT l,
  k (x * g) (x * y) ≠ 0
```

## `lintegral_upperPairing_sq_le`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 23)**

```lean
lemma lintegral_upperPairing_sq_le (hl : l ≤ 𝔰.ϱ) : ∫⁻ σ, ‖F.upperPairing (l + 1) k (σ * g)
  (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤ F.weightedSquareSum k x l g
  / F.floorWeight l g x := by rw [weightedSquareSum]; simp_all [← lintegral_const_mul',
  ENNReal.le_div_iff_mul_le, mul_comm, lintegral_mono_fn', weightedSquare]
```

## `stronglyMeasurable_upperPairing`

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 32)**

```lean
@[fun_prop] lemma stronglyMeasurable_upperPairing : StronglyMeasurable ↿(F.upperPairing l k) :=
  .integral_prod_right (hk.rec (by fun_prop))
```

## `mono`

**Lemma**

assuming $j$ is less than or equal to $l$ (denoted by $h$), $\mathord{\text{F.IsPairingKernel}}\left(l, k, d\right)$ holds.

$$
\begin{gathered}
\forall\, h : j \le l, \\
\mathord{\text{F.IsPairingKernel}}\left(l, k, d\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma mono (h : j ≤ l) : F.IsPairingKernel l k d
```

## `integrable_upperMeasure`

**Lemma**

For any parameter $l$, $g$, $y$, $\mathord{\text{Integrable}}\left(x \mapsto k\left(x \cdot g, x \cdot y\right), \mathord{\text{F.upperMeasure}}\left(l\right)\right)$ holds.

$$
\begin{gathered}
\forall\, l, g, y, \\
\mathord{\text{Integrable}}\left(x \mapsto k\left(x \cdot g, x \cdot y\right), \mathord{\text{F.upperMeasure}}\left(l\right)\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma integrable_upperMeasure l g y : Integrable (fun x ↦ k (x * g) (x * y)) (F.upperMeasure l)
```

## `upperPairing_eq_integral_succ`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 42)**

```lean
lemma upperPairing_eq_integral_succ :
  Integrable (fun σ ↦ F.upperPairing (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) ∧
  F.upperPairing l k g y = ∫ σ, F.upperPairing (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  have I := hk.integrable_upperMeasure l g y
  simp [upperPairing, upperMeasure_eq_succ_mconv, ← mul_assoc] at *
  have J := I.comp_measurable measurable_mul
  use J.integral_prod_right, integral_mconv I ▸ integral_integral_swap J
```

## `enorm_upperPairing_le`

**Lemma**

$\left\lVert \mathord{\text{F.upperPairing}}\left(l, k, g, y\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ is less than or equal to $\mathord{\text{F.pivotModulus}}\left(l, k, g, y\right)$.

$$
\left\lVert \mathord{\text{F.upperPairing}}\left(l, k, g, y\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \le \mathord{\text{F.pivotModulus}}\left(l, k, g, y\right)
$$

**Lean declaration (line 50)**

```lean
lemma enorm_upperPairing_le : ‖F.upperPairing l k g y‖ₑ ≤ F.pivotModulus l k g y
```

## `upperPairing_invariant`

**Lemma**

assuming $j$ is less than or equal to $l$ (denoted by $\mathord{\text{hl}}$) and $s$ belongs to $\mathord{\text{unitriGroup}}\left(l\right) \sqcap \mathord{\text{GT}}\left(j\right)$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{F.upperPairing}}\left(l, k, s \cdot g, s \cdot y\right)$ equals $\mathord{\text{F.upperPairing}}\left(l, k, g, y\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : j \le l,\; \mathord{\text{hs}} : s \in \mathord{\text{unitriGroup}}\left(l\right) \sqcap \mathord{\text{GT}}\left(j\right), \\
\mathord{\text{F.upperPairing}}\left(l, k, s \cdot g, s \cdot y\right) = \mathord{\text{F.upperPairing}}\left(l, k, g, y\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma upperPairing_invariant (hl : j ≤ l) (hs : s ∈ unitriGroup l ⊓ GT j) :
  F.upperPairing l k (s * g) (s * y) = F.upperPairing l k g y
```

## `measurable_weightedSquareSum`

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 63)**

```lean
@[fun_prop] lemma measurable_weightedSquareSum : Measurable ↿(F.weightedSquareSum k · l ·) := by
  fun_induction F.weightedSquareSum k 1 l 1 <;> unfold weightedSquareSum <;> simp_all <;> fun_prop
```

## `weightedSquare_invariant_support`

**Lemma**

$\mathord{\text{unitriGroup}}\left(j + 1\right).\mathord{\text{FixesLeft}}\left(\mathord{\text{F.weightedSquare}}\left(j, k, x\right)\right)$ holds and (For any parameter $g$, if it is not the case that $\mathord{\text{F.IsNear}}\left(j + 1, g\right)$ holds, then $\mathord{\text{F.weightedSquare}}\left(j, k, x, g\right)$ equals $0$).

$$
\mathord{\text{unitriGroup}}\left(j + 1\right).\mathord{\text{FixesLeft}}\left(\mathord{\text{F.weightedSquare}}\left(j, k, x\right)\right) \land \left(\forall\, g,\quad \neg \mathord{\text{F.IsNear}}\left(j + 1, g\right) \Longrightarrow \mathord{\text{F.weightedSquare}}\left(j, k, x, g\right) = 0\right)
$$

**Lean declaration (line 66)**

```lean
lemma weightedSquare_invariant_support : (unitriGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
  ∀ g, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0
```

## `weightedSquareSum_invariant_support`

**Lemma**

For any parameter $x$, $\mathord{\text{unitriGroup}}\left(j\right).\mathord{\text{FixesLeft}}\left(\mathord{\text{F.weightedSquareSum}}\left(k, x, j\right)\right)$ holds and (For any parameter $g$, if it is not the case that $\mathord{\text{F.IsNear}}\left(j, g\right)$ holds, then $\mathord{\text{F.weightedSquareSum}}\left(k, x, j, g\right)$ equals $0$).

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{unitriGroup}}\left(j\right).\mathord{\text{FixesLeft}}\left(\mathord{\text{F.weightedSquareSum}}\left(k, x, j\right)\right) \land \left(\forall\, g,\quad \neg \mathord{\text{F.IsNear}}\left(j, g\right) \Longrightarrow \mathord{\text{F.weightedSquareSum}}\left(k, x, j, g\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma weightedSquareSum_invariant_support x : (unitriGroup j).FixesLeft
  (F.weightedSquareSum k x j) ∧ ∀ g, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0
```

## `pivotModulus_sq_le`

> Cauchy–Schwarz on floor l, for a kernel k (`Level.IsPairingKernel`). If |k_{l+1}(σg, σy)|² ≤
> u(σg)v(σ) on H_l, with u, v measurable and u of mass ≤ K on near points (`Level.FloorMassLe`),
> then (∫|k_{l+1}(σg, σy)| dθ_l)² ≤ K ∫ v dθ_l.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 84)**

```lean
lemma pivotModulus_sq_le {u v} (hK : F.FloorMassLe l K u) (h :
  ∀ σ ∈ GT l, ‖F.upperPairing (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ
  * g) * v σ := by exact fun _ _ ↦ (one_mul _).ge) (hu : Measurable u := by fun_prop) (hv :
  Measurable v := by fun_prop) : F.pivotModulus l k g y ^ 2 ≤ K * ∫⁻ σ, v σ ∂F.floorMeasure l := by
  nth_grw 1 [pivotModulus, ← lintegral_floorMeasure_congr rfl eqOn_indicator,
    ← setLIntegral_eq_of_support_subset, sq_lintegral_le, hK g, restrict_le_self]
  repeat first | fun_prop | simp [indicator, subset_def]; grind [isNear_of_upperPairing_ne_zero,
    zero_le]
```

## `selfNorm_eq_add_succ`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 93)**

```lean
lemma selfNorm_eq_add_succ (hl : l ≤ 𝔰.ϱ) : F.selfNorm l k x = ∫⁻ g, F.weightedSquare l k x
  g ∂descConv F.floorMeasure 0 (l + 1) + F.selfNorm (l + 1) k x := by erw [← lintegral_add_left,
  descConv_succ, lintegral_mconv_symm] <;> first | fun_prop | grind [weightedSquareSum, selfNorm]
```

## `selfNorm_le_selfNorm_zero`

**Lemma**

assuming $l$ is less than or equal to $\mathord{\text{𝔰.n}}$ (denoted by $\mathord{\text{hl}}$), $\mathord{\text{F.selfNorm}}\left(l, k, x\right)$ is less than or equal to $\mathord{\text{F.selfNorm}}\left(0, k, x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : l \le \mathord{\text{𝔰.n}}, \\
\mathord{\text{F.selfNorm}}\left(l, k, x\right) \le \mathord{\text{F.selfNorm}}\left(0, k, x\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma selfNorm_le_selfNorm_zero (hl : l ≤ 𝔰.n) : F.selfNorm l k x ≤ F.selfNorm 0 k x
```

## Lean context

```lean
namespace Level

open MeasureTheory Measure ProbabilityTheory Set

attribute [-simp] Subtype.forall

attribute [local simp] ite_eq_right mul_assoc

variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)

namespace IsPairingKernel

include hk
```
