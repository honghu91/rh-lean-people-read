# Mathematical notes on `WeilOperators.lean`

Source file `src/Lib/Weil/Construction/WeilOperators.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Abstract Weil operators on vacuum coefficients: cocycle, unitarity, intertwining of
> Heisenberg action, continuity.

## `weilOp`

> For an action B with any cocycle c and multiplier Δ, and g in G, the bounded operator v ↦
> Δ(g) ∫ v(y) ρ(gy)vac dμ(y) on the reproducing space.

**Definition**

define $\mathord{\text{weilOp}}$ as $\mathord{\text{B.Δ}}\left(g\right) \cdot \mathord{\text{heisRep.moveBy}}\left(B, g\right).\mathord{\text{integrated.flip}}\left(\mathord{\text{vacElem}}\right)$.

$$
\mathord{\text{weilOp}} = \mathord{\text{B.Δ}}\left(g\right) \cdot \mathord{\text{heisRep.moveBy}}\left(B, g\right).\mathord{\text{integrated.flip}}\left(\mathord{\text{vacElem}}\right)
$$

**Lean declaration (line 23)**

```lean
def weilOp := B.Δ g • (heisRep.moveBy B g).integrated.flip vacElem
```

## `integrated_moveBy_integrated`

**Lemma**

$\mathord{\text{heisRep.moveBy}}\left(B, g\right).\mathord{\text{integrated}}\left(\mathord{\text{heisRep.moveBy}}\left(B, k\right).\mathord{\text{integrated}}\left(w, v\right), x\right)$ equals $\mathord{\text{heisRep.moveBy}}\left(B, g \cdot k\right).\mathord{\text{integrated}}\left(w, \mathord{\text{heisRep.moveBy}}\left(B, g\right).\mathord{\text{integrated}}\left(v, x\right)\right)$.

$$
\mathord{\text{heisRep.moveBy}}\left(B, g\right).\mathord{\text{integrated}}\left(\mathord{\text{heisRep.moveBy}}\left(B, k\right).\mathord{\text{integrated}}\left(w, v\right), x\right) = \mathord{\text{heisRep.moveBy}}\left(B, g \cdot k\right).\mathord{\text{integrated}}\left(w, \mathord{\text{heisRep.moveBy}}\left(B, g\right).\mathord{\text{integrated}}\left(v, x\right)\right)
$$

**Lean declaration (line 25)**

```lean
lemma integrated_moveBy_integrated : (heisRep.moveBy B g).integrated
  ((heisRep.moveBy B k).integrated w v) x = (heisRep.moveBy B (g * k)).integrated w ((heisRep.moveBy
  B g).integrated v x)
```

## `map_integrated_moveBy`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 29)**

```lean
lemma map_integrated_moveBy (T : _ →L[ℂ] ℂ) : T ((heisRep.moveBy B g).integrated w v) = ∫ y,
  w (g⁻¹ • y) * T (heisOp y v) ∂μ
  := .trans (by simp [map_integrated_eq_integral]) ((B.2 g).integral_comp' (f := .smul g) _)
```

## `weilOp_triple`

**Lemma**

$\mathord{\text{weilOp}}\left(B, \left(g \cdot h\right)^{-1}\right) \cdot \mathord{\text{weilOp}}\left(B, g\right) \cdot \mathord{\text{weilOp}}\left(B, h\right)$ equals $c\left(g, h\right) \cdot 1$.

$$
\mathord{\text{weilOp}}\left(B, \left(g \cdot h\right)^{-1}\right) \cdot \mathord{\text{weilOp}}\left(B, g\right) \cdot \mathord{\text{weilOp}}\left(B, h\right) = c\left(g, h\right) \cdot 1
$$

**Lean declaration (line 33)**

```lean
lemma weilOp_triple : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h =
  c g h • 1
```

## `norm_integrated_flip_le`

**Lemma**

For any parameter of type $\mathord{\text{H.Rep}}\left(\mathord{\text{Model}}\left(H\right)\right)$ $R$, $\left\lVert \mathord{\text{R.integrated.flip}}\left(v\right) \right\rVert$ is less than or equal to $\left\lVert v \right\rVert$.

$$
\begin{gathered}
\forall\, R : \mathord{\text{H.Rep}}\left(\mathord{\text{Model}}\left(H\right)\right), \\
\left\lVert \mathord{\text{R.integrated.flip}}\left(v\right) \right\rVert \le \left\lVert v \right\rVert
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma norm_integrated_flip_le (R : H.Rep (Model H)) : ‖R.integrated.flip v‖ ≤ ‖v‖
```

## `modelInner_vacElem`

**Lemma**

$\mathord{\text{he.modelInner}}\left(\mathord{\text{vacElem}}, v\right)$ equals $v\left(0\right)$.

$$
\mathord{\text{he.modelInner}}\left(\mathord{\text{vacElem}}, v\right) = v\left(0\right)
$$

**Lean declaration (line 42)**

```lean
@[simp] lemma modelInner_vacElem : he.modelInner vacElem v =
  v 0
```

## `weilOp_one`

**Lemma**

$\mathord{\text{weilOp}}\left(B, 1\right)$ equals $1$.

$$
\mathord{\text{weilOp}}\left(B, 1\right) = 1
$$

**Lean declaration (line 45)**

```lean
lemma weilOp_one : weilOp B 1 = 1
```

## `weilOp_mul`

> Cocycle relation for the Weil operators ω attached to a vacuum e and an action with cocycle
> c: if c(g,1) = 1 for all g, then ω(g)ω(h) = c(g,h)·ω(gh).

**Lemma**

For any parameter $h$, assuming For any parameter $g$, $c\left(g, 1\right)$ equals $1$ (denoted by $\mathord{\text{h1}}$), $\mathord{\text{weilOp}}\left(B, g\right) \cdot \mathord{\text{weilOp}}\left(B, h\right)$ equals $c\left(g, h\right) \cdot \mathord{\text{weilOp}}\left(B, g \cdot h\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{h1}} : \forall\, g,\quad c\left(g, 1\right) = 1,\; h, \\
\mathord{\text{weilOp}}\left(B, g\right) \cdot \mathord{\text{weilOp}}\left(B, h\right) = c\left(g, h\right) \cdot \mathord{\text{weilOp}}\left(B, g \cdot h\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma weilOp_mul (h1 : ∀ g, c g 1 = 1) h : weilOp B g * weilOp B h = c g h • weilOp B (g * h)
```

## `modelInner_weilOp`

**Lemma**

assuming $c\left(g, 1\right)$ equals $1$ (denoted by $\mathord{\text{h1}}$), $\mathord{\text{modelInner}}\left(\mathord{\text{weilOp}}\left(B, g, v\right), \mathord{\text{weilOp}}\left(B, g, w\right)\right)$ equals $\mathord{\text{modelInner}}\left(v, w\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{h1}} : c\left(g, 1\right) = 1, \\
\mathord{\text{modelInner}}\left(\mathord{\text{weilOp}}\left(B, g, v\right), \mathord{\text{weilOp}}\left(B, g, w\right)\right) = \mathord{\text{modelInner}}\left(v, w\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
@[simp] lemma modelInner_weilOp (h1 : c g 1 = 1) : modelInner (weilOp B g v) (weilOp B g w) =
  modelInner v w
```

## `cocycleRadical`

> For an action with cocycle c satisfying c(g,1)=1 for all g, the subgroup of those s in G
> with c(g,s)=1 for every g.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 61)**

```lean
def cocycleRadical (h1 : ∀ g, c g 1 = 1) : Subgroup G := by
  have H g h k := congr(modelInner (weilOp B (g * h * k) vacElem)
    ($(mul_assoc (weilOp B g) (weilOp B h) (weilOp B k)) vacElem))
  simp_all [weilOp_mul, he.2]; use! {s | ∀ g, c g s = 1}, ?_, h1 <;> grind [inv_mul_cancel]
```

## `weilRep`

> The Weil representation: for an action A with trivial cocycle, the homomorphism from G to
> bounded operators sending g to v ↦ Δ(g) ∫ v(y) ρ(gy)vac dμ(y).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 68)**

```lean
def weilRep := MonoidHom.mk ⟨_, weilOp_one A⟩ (by simp [weilOp_mul])
```

## `modelInner_weilRep`

**Lemma**

$\mathord{\text{modelInner}}\left(\mathord{\text{weilRep}}\left(A, g, v\right), \mathord{\text{weilRep}}\left(A, g, w\right)\right)$ equals $\mathord{\text{modelInner}}\left(v, w\right)$.

$$
\mathord{\text{modelInner}}\left(\mathord{\text{weilRep}}\left(A, g, v\right), \mathord{\text{weilRep}}\left(A, g, w\right)\right) = \mathord{\text{modelInner}}\left(v, w\right)
$$

**Lean declaration (line 70)**

```lean
lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) =
  modelInner v w
```

## `weilRep_heisOp`

**Lemma**

$\mathord{\text{weilRep}}\left(A, g, \mathord{\text{heisOp}}\left(x, v\right)\right)$ equals $\mathord{\text{heisOp}}\left(g \cdot x, \mathord{\text{weilRep}}\left(A, g, v\right)\right)$.

$$
\mathord{\text{weilRep}}\left(A, g, \mathord{\text{heisOp}}\left(x, v\right)\right) = \mathord{\text{heisOp}}\left(g \cdot x, \mathord{\text{weilRep}}\left(A, g, v\right)\right)
$$

**Lean declaration (line 75)**

```lean
lemma weilRep_heisOp : weilRep A g (heisOp x v) =
  heisOp (g • x) (weilRep A g v)
```

## `weilRep_eq_integral`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 78)**

```lean
lemma weilRep_eq_integral : weilRep A g v = A.Δ g • ∫ y, v (g⁻¹ • y) • heisOp y vacElem ∂μ := by
  rw [← (A.2 g).integral_comp' (f := .smul g)]; aesop
```

## `conj_delta_mul_weilRep_vacElem`

**Lemma**

$\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}, \mathord{\text{A.Δ}}\left(g\right)\right) \cdot \mathord{\text{weilRep}}\left(A, g, \mathord{\text{vacElem}}, 0\right)$ equals $1$.

$$
\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}, \mathord{\text{A.Δ}}\left(g\right)\right) \cdot \mathord{\text{weilRep}}\left(A, g, \mathord{\text{vacElem}}, 0\right) = 1
$$

**Lean declaration (line 81)**

```lean
lemma conj_delta_mul_weilRep_vacElem : starRingEnd _ (A.Δ g) * weilRep A g vacElem 0 = 1
```

## `continuous_weilRep`

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 84)**

```lean
@[fun_prop] lemma continuous_weilRep [FirstCountableTopology G] : Continuous ↿(weilRep A · ·) := by
  refine A.4.fst'.smul (continuous_prod_of_continuous_lipschitzWith' _ _ (lipschitzWith_of_opNorm_le
    <| norm_integrated_flip_le _ <| moveBy _ A ·) fun v ↦ continuous_of_dominated ?_ ?_
    (v.2.1.smul_const he.vacElem).norm (.of_forall ?_)) <;> simp [norm_smul] <;> fun_prop
```

## Lean context

```lean
noncomputable section

namespace Heisenberg.IsVacuum

open MeasureTheory Heisenberg.Rep ContinuousLinearMap

variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] {μ : Measure W}
  [μ.IsAddHaarMeasure] {e : W → ℂ} [he : IsVacuum H μ e] {G : Type _} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] [ContinuousSMul G W] {c : G → G → ℂ} (B : H.MultiplierAction μ e G c)
  (A : H.MultiplierAction μ e G) (g : G) (h : G) (k : G) (x) (v : Heisenberg.IsVacuum.Model H)
  (w : Heisenberg.IsVacuum.Model H)

omit [μ.IsAddHaarMeasure] in

attribute [simp] weilOp modelInner_weilRep

attribute [irreducible] weilRep
```
