# Mathematical notes on `CompactDualMeasure.lean`

Source file `src/Lib/DiscreteSeries/Haar/CompactDualMeasure.lean`

Declarations identified: 23.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
> (known result; see Lib.DiscreteSeries.Haar.RegularRepL2).
> 
> This file: Cayley chart density gives Haar measure on U(J); area inequality; invariance under
> isometries.

## `cayleyDenom`

> The matrix 1 − ½J⁻¹Y, where Y is the skew-hermitian matrix `skewOfReal` y attached to the real
> matrix y; the denominator in Cayley's chart.

**Definition**

define $\mathord{\text{cayleyDenom}}$ as $1 - \left(2^{-1} : \mathbb{C}\right) \cdot \left(J^{-1} \cdot \mathord{\text{skewOfReal}}\left(y\right)\right)$.

$$
\mathord{\text{cayleyDenom}} = 1 - \left(2^{-1} : \mathbb{C}\right) \cdot \left(J^{-1} \cdot \mathord{\text{skewOfReal}}\left(y\right)\right)
$$

**Lean declaration (line 21)**

```lean
def cayleyDenom := 1 - (2⁻¹ : ℂ) • (J⁻¹ * skewOfReal y)
```

## `cayleyChart`

> The Cayley chart: the element of U(J) with matrix (1+X)(1−X)⁻¹, X = ½J⁻¹Y, Y = `skewOfReal` y
> skew-hermitian; it is −1 when 1−X is singular.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 28)**

```lean
@[simps! -isSimp coe_val] def cayleyChart : U J :=
  U.of isUnit ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1) <| (cayleyDenom J
  y).nonsing_inv_cancel_or_zero.elim (fun ⟨_, e⟩ ↦ have e := congr((cayleyDenom J y)⁻¹ᴴ * J * $e)
  by have := congr($eᴴ); simp [isHermitian.eq, two_smul] at *; grind) (by aesop)
```

## `cayleyDensity`

> For J and a real matrix y, the real number (|det J|·|det(1−½J⁻¹S)|²)^(−n), S the
> skew-hermitian matrix with coordinates y.

**Abbreviation**

define $\mathord{\text{cayleyDensity}}$ as $\left(\left(\left\lVert \mathord{\text{J.det}} \right\rVert \cdot \left\lVert \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \right\rVert^{2}\right)^{\mathord{\text{card}}\left(n\right)}\right)^{-1}$.

$$
\mathord{\text{cayleyDensity}} = \left(\left(\left\lVert \mathord{\text{J.det}} \right\rVert \cdot \left\lVert \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \right\rVert^{2}\right)^{\mathord{\text{card}}\left(n\right)}\right)^{-1}
$$

**Lean declaration (line 35)**

```lean
abbrev cayleyDensity := ((‖J.det‖ * ‖(cayleyDenom J y).det‖ ^ 2) ^ card n)⁻¹
```

## `sphereDensity`

> The number 2π^k r^{k−1}/(k−1)!; for k ≥ 1 the sphere of radius ρ in ℂ^k has area ρ times its
> value at r = ρ².

**Abbreviation**

Given parameter $k$, real number $r$, define $\mathord{\text{sphereDensity}}\left(k, r\right)$ as $\frac{2 \cdot \mathord{\text{.pi}}^{k}}{\left(k - 1\right).\mathord{\text{factorial}}} \cdot r^{k - 1}$.

$$
\mathord{\text{sphereDensity}}\left(k, r\right) = \frac{2 \cdot \mathord{\text{.pi}}^{k}}{\left(k - 1\right).\mathord{\text{factorial}}} \cdot r^{k - 1}
$$

**Lean declaration (line 39)**

```lean
@[simp] abbrev sphereDensity k (r : ℝ) := 2 * .pi ^ k / (k - 1).factorial * r ^ (k - 1)
```

## `volU`

> The volume ∏_{i<j} 2π^(i+1)/i! of the compact unitary group U(j).

**Definition**

Given parameter $j$, define $\mathord{\text{volU}}\left(j\right)$ as $\prod_{i \in \mathord{\text{.range}}\left(j\right)} \mathord{\text{sphereDensity}}\left(i + 1, 1\right)$.

$$
\mathord{\text{volU}}\left(j\right) = \prod_{i \in \mathord{\text{.range}}\left(j\right)} \mathord{\text{sphereDensity}}\left(i + 1, 1\right)
$$

**Lean declaration (line 42)**

```lean
def volU j := ∏ i ∈ .range j, sphereDensity (i + 1) 1
```

## `haarU`

> The image under Cayley's chart of Lebesgue measure with density `cayleyDensity` divided by vol
> U(n), on the y with det(`cayleyDenom` J y) ≠ 0; for hermitian involutions J, the compact dual
> Haar measure.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 47)**

```lean
def haarU := ((volume.withDensity (.ofReal <| cayleyDensity J · / volU (card n))).comap (↑)).map
    ({y | (cayleyDenom J y).det ≠ 0}.domRestrict (cayleyChart J))
```

## `measureSpaceU`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasureSpace}}\left(U\left(J\right)\right)$.

$$
\mathord{\text{MeasureSpace}}\left(U\left(J\right)\right)
$$

**Lean declaration (line 50)**

```lean
instance measureSpaceU : MeasureSpace (U J)
```

## `volU_pos`

**Lemma**

For any parameter $j$, $0$ is less than $\mathord{\text{volU}}\left(j\right)$.

$$
\begin{gathered}
\forall\, j, \\
0 < \mathord{\text{volU}}\left(j\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
@[simp] lemma volU_pos j : 0 < volU j
```

## `det_cayleyDenom_one_ne_zero`

**Lemma**

$\mathord{\text{cayleyDenom}}\left(1, y\right).\mathord{\text{det}}$ does not equal $0$.

$$
\mathord{\text{cayleyDenom}}\left(1, y\right).\mathord{\text{det}} \ne 0
$$

**Lean declaration (line 54)**

```lean
@[simp] lemma det_cayleyDenom_one_ne_zero : (cayleyDenom 1 y).det ≠ 0
```

## `measurable_cayleyChart`

**Lemma**

$\mathord{\text{Measurable}}\left(\mathord{\text{cayleyChart}}\left(J\right)\right)$ holds.

$$
\mathord{\text{Measurable}}\left(\mathord{\text{cayleyChart}}\left(J\right)\right)
$$

**Lean declaration (line 64)**

```lean
@[fun_prop] lemma measurable_cayleyChart : Measurable (cayleyChart J)
```

## `continuous_cayleyDenom`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{cayleyDenom}}\left(J\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{cayleyDenom}}\left(J\right)\right)
$$

**Lean declaration (line 68)**

```lean
@[fun_prop] lemma continuous_cayleyDenom : Continuous (cayleyDenom J)
```

## `logDerivU_cayleyChart`

> Let J be a hermitian involution and S(y) the skew-hermitian matrix with coordinates y. Where
> det(1−½J⁻¹S(y)) ≠ 0, the Cayley chart is differentiable and Jg⁻¹dg takes the value X*S(v)X
> on a direction v, X = (1−½J⁻¹S(y))⁻¹.

**Lemma**

assuming $\mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}}$ does not equal $0$ (denoted by $h$), $\mathord{\text{DifferentiableAtU}}\left(\mathord{\text{cayleyChart}}\left(J\right), y\right)$ holds and (For any parameter $v$, $\mathord{\text{logDerivU}}\left(\mathord{\text{cayleyChart}}\left(J\right), y, v\right)$ equals $\mathord{\text{cayleyDenom}}\left(J, y\right)^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{skewOfReal}}\left(v\right) \cdot \mathord{\text{cayleyDenom}}\left(J, y\right)^{-1}$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \ne 0, \\
\mathord{\text{DifferentiableAtU}}\left(\mathord{\text{cayleyChart}}\left(J\right), y\right) \land \left(\forall\, v,\quad \mathord{\text{logDerivU}}\left(\mathord{\text{cayleyChart}}\left(J\right), y, v\right) = \mathord{\text{cayleyDenom}}\left(J, y\right)^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{skewOfReal}}\left(v\right) \cdot \mathord{\text{cayleyDenom}}\left(J, y\right)^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma logDerivU_cayleyChart (h : (cayleyDenom J y).det ≠ 0) : DifferentiableAtU (cayleyChart J) y ∧
    ∀ v, logDerivU (cayleyChart J) y v =
  (cayleyDenom J y)⁻¹ᴴ * skewOfReal v * (cayleyDenom J y)⁻¹
```

## `cayleyChartInv`

> For g in U(J), the real n×n matrix of coordinates of the complex matrix 2J(1−2(g+1)⁻¹).

**Definition**

define $\mathord{\text{cayleyChartInv}}$ as $\mathord{\text{skewCoords}}\left(\left(2 : \mathbb{C}\right) \cdot \left(J \cdot \left(1 - \left(2 : \mathbb{C}\right) \cdot \left(\mathord{\text{g.1.1}} + 1\right)^{-1}\right)\right)\right)$.

$$
\mathord{\text{cayleyChartInv}} = \mathord{\text{skewCoords}}\left(\left(2 : \mathbb{C}\right) \cdot \left(J \cdot \left(1 - \left(2 : \mathbb{C}\right) \cdot \left(\mathord{\text{g.1.1}} + 1\right)^{-1}\right)\right)\right)
$$

**Lean declaration (line 84)**

```lean
def cayleyChartInv := skewCoords ((2 : ℂ) • (J * (1 - (2 : ℂ) • (g.1.1 + 1)⁻¹)))
```

## `cayleyChart_injOn`

**Lemma**

$\left\{ y \;\middle|\; \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \ne 0 \right\}.\mathord{\text{InjOn}}\left(\mathord{\text{cayleyChart}}\left(J\right)\right)$ holds.

$$
\left\{ y \;\middle|\; \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \ne 0 \right\}.\mathord{\text{InjOn}}\left(\mathord{\text{cayleyChart}}\left(J\right)\right)
$$

**Lean declaration (line 86)**

```lean
lemma cayleyChart_injOn : {y | (cayleyDenom J y).det ≠ 0}.InjOn (cayleyChart J)
```

## `cayleyChart_cayleyChartInv`

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(\mathord{\text{g.1.1}} + 1\right)$ $h$, $\mathord{\text{cayleyDenom}}\left(J, \mathord{\text{cayleyChartInv}}\left(g\right)\right).\mathord{\text{det}}$ does not equal $0$ and $\mathord{\text{cayleyChart}}\left(J, \mathord{\text{cayleyChartInv}}\left(g\right)\right)$ equals $g$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnit}}\left(\mathord{\text{g.1.1}} + 1\right), \\
\mathord{\text{cayleyDenom}}\left(J, \mathord{\text{cayleyChartInv}}\left(g\right)\right).\mathord{\text{det}} \ne 0 \land \mathord{\text{cayleyChart}}\left(J, \mathord{\text{cayleyChartInv}}\left(g\right)\right) = g
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma cayleyChart_cayleyChartInv (h : IsUnit (g.1.1 + 1)) :
  (cayleyDenom J (cayleyChartInv g)).det ≠ 0 ∧ cayleyChart J (cayleyChartInv g) = g
```

## `measurableEmbedding_cayleyChart`

**Lemma**

$\mathord{\text{MeasurableEmbedding}}\left(\left\{ y \;\middle|\; \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \ne 0 \right\}.\mathord{\text{domRestrict}}\left(\mathord{\text{cayleyChart}}\left(J\right)\right)\right)$ holds.

$$
\mathord{\text{MeasurableEmbedding}}\left(\left\{ y \;\middle|\; \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \ne 0 \right\}.\mathord{\text{domRestrict}}\left(\mathord{\text{cayleyChart}}\left(J\right)\right)\right)
$$

**Lean declaration (line 95)**

```lean
lemma measurableEmbedding_cayleyChart : MeasurableEmbedding ({y | (cayleyDenom J
  y).det ≠ 0}.domRestrict (cayleyChart J))
```

## `lintegral_eq_cayleyChart`

> For a hermitian involution J of size n and any f: U(J) → [0,∞], the integral of f against
> `haarU` equals the integral of (`cayleyDensity` divided by vol U(n)) times f∘`cayleyChart`
> over the real matrices y with det(`cayleyDenom` J y) ≠ 0.
> 
> Known result: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume
> growth.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 105)**

```lean
lemma lintegral_eq_cayleyChart f : lintegral volume f = ∫⁻ y in {y | (cayleyDenom J y).det ≠ 0},
  .ofReal (cayleyDensity J
  y / volU (card n)) * f (cayleyChart J y) := by erw [measurableEmbedding_cayleyChart.lintegral_map,
  ← setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable, ← lintegral_subtype_comap] <;>
  measurability
```

## `cayleyChart_jacobian`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 112)**

```lean
lemma cayleyChart_jacobian {y p L} (hy : HasFDerivAt y L p) {Φ : V → U J'} (h : (cayleyDenom J
  (y p)).det ≠ 0) (E : ∀ᶠ q in nhds p, (Φ q).1.1 = a * cayleyChart J (y q) * b := by simp [*]) :
  DifferentiableAtU Φ p ∧ |(e.symm ∘ₗ skewCoords ∘ₗ logDerivU Φ p).det| =
  |(e.symm ∘ₗ L.1).det| * cayleyDensity J (y p) := by
  obtain ⟨⟨d, l⟩, ⟨⟩⟩ := logDerivU_cayleyChart h,
    hb, by simpa using congr(√‖det $(‹IsHermInvolution J'›.2)‖ ^ card n)
  have D := (((d.hasFDerivAt.comp p hy).const_mul _).mul_const' _).congr_of_eventuallyEq E
  use ⟨_, D⟩; rw [(_ : logDerivU .. = _ ∘ₗ skewOfReal ∘ₗ (ε • L).1),
    abs_det_skew_congruence _ (_ * _)]; rotate_right
  ext1; simpa [D.fderiv, ↓← U.form_mul_inv_eq, E.self_of_nhds] using congr(ε • _ * $(l _) * b)
  simp_all [mul_pow, cayleyDensity, pow_mul, pow_two, LinearMap.comp_smul, e.finrank_eq,
    Module.finrank_matrix, ε.smul_def]; grind
```

## `abs_det_logDerivU_cayleyChart`

> For a hermitian involution J and Y the skew-hermitian matrix with coordinates y, if
> det(1−½J⁻¹Y) ≠ 0 then Cayley's chart is differentiable at y, and the form Jg⁻¹dg in real
> coordinates has absolute determinant (|det J|·|det(1−½J⁻¹Y)|²)^(−n) there.

**Lemma**

assuming $\mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}}$ does not equal $0$ (denoted by $h$), $\mathord{\text{DifferentiableAtU}}\left(\mathord{\text{cayleyChart}}\left(J\right), y\right)$ holds and $\left\lvert \left(\mathord{\text{skewCoords}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{logDerivU}}, \mathord{\text{cayleyChart}}\left(J\right), y\right)\right).\mathord{\text{det}} \right\rvert$ equals $\mathord{\text{cayleyDensity}}\left(J, y\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{cayleyDenom}}\left(J, y\right).\mathord{\text{det}} \ne 0, \\
\mathord{\text{DifferentiableAtU}}\left(\mathord{\text{cayleyChart}}\left(J\right), y\right) \land \left\lvert \left(\mathord{\text{skewCoords}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{logDerivU}}, \mathord{\text{cayleyChart}}\left(J\right), y\right)\right).\mathord{\text{det}} \right\rvert = \mathord{\text{cayleyDensity}}\left(J, y\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma abs_det_logDerivU_cayleyChart (h : (cayleyDenom J y).det ≠ 0) : DifferentiableAtU
  (cayleyChart J) y ∧ |(skewCoords ∘ₗ logDerivU (cayleyChart J) y).det| = cayleyDensity J
  y
```

## `Haar.lintegral_chart_rotate_le`

> Let J be a hermitian involution, Φ: V → U(J) injective and differentiable on a measurable A,
> with Jacobian w for Jg⁻¹dg in measure preserving coordinates e. For almost every real t and
> all f ≥ 0, ∫_A (w(p)/vol U(n)) f(e^{it}Φ(p)) dp ≤ ∫ f d`haarU`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 135)**

```lean
lemma Haar.lintegral_chart_rotate_le [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(@volume V _).IsAddHaarMeasure] (he : MeasurePreserving e) {A} {Φ : V → U J} (hA :
  MeasurableSet A) (hi : A.InjOn Φ) {w : V → ℝ} (hΦ : ∀ p ∈ A, DifferentiableAtU Φ p ∧ |(e.symm ∘ₗ
  skewCoords ∘ₗ logDerivU Φ p).det| = w p) : ∀ᵐ t, ∀ f, ∫⁻ p in A, .ofReal (w p / volU (card n)) * f
  (circleScalar t * Φ p) ≤ lintegral volume f := .mono ((((volume.restrict A).map Φ).ae_ae_comm (by
  measurability)).1 (.of_forall fun x ↦ (((-x.1.1⁻¹).finite_spectrum.countable.preimage_circleMap 0
  one_ne_zero).ae_notMem _).mono fun t h ↦ show IsUnit ((circleScalar t * x :).1.1 + 1) by
  simpa [Algebra.smul_def, circleScalar, circleMap] using (of_not_not h).mul x.1.isUnit)) fun t h
  f ↦ by
  have ⟨O, o, m, h⟩ :=
    ((ae_restrict_mem hA).and (ae_of_ae_map ((isClosedEmbedding_U.continuousOn_iff.2
    (hΦ · · |>.1.continuousAt.continuousWithinAt)).aemeasurable hA) h)).exists_measurable_mem
  have k p u := cayleyChart_cayleyChartInv _ (h p u).2
  have D p u :
    HasFDerivAt (cayleyChartInv <| circleScalar t * Φ ·) _ p := have := (hΦ p (h p u).1).1
    (skewCoords.toContinuousLinearMap.differentiableAt.comp p (by
                    simp [nonsing_inv_eq_ringInverse]; fun_prop (disch := aesop))).hasFDerivAt
  grw [lintegral_eq_cayleyChart, ← he.setLIntegral_comp_preimage_emb (he.1.measurableEmbedding
    e.injective), restrict_mono_ae (s := A) (ae_imp_of_ae_restrict o), setLIntegral_congr_fun m,
    ← lintegral_image_eq_lintegral_abs_det_fderiv_mul _ m (D · · |> (e.symm.toContinuousLinearEquiv
    ).hasFDerivAt.comp _ |>.hasFDerivWithinAt) (.of_comp (g := cayleyChart J ∘ e) (by aesop))]
  gcongr; aesop
  simp +contextual [*, mul_div_assoc, cayleyChart_cayleyChartInv, EqOn,
    (hΦ ..).2 ▸ cayleyChart_jacobian (circleScalar t : U J)⁻¹ 1 1 _ e (D ..) (k ..).1
    (.mono ((((hΦ ..).1.const_mul _).add_const _).continuousAt (h ..).2.unit.nhds) _)]; tauto
```

## `lintegral_comp_le_haarU`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 163)**

```lean
lemma lintegral_comp_le_haarU f : lintegral volume f ≥ ∫⁻ g, f (φ g) := by
  have ⟨t, h, k⟩ := ((lintegral_chart_rotate_le (.refl ..) (.id _) (by measurability)
    (φ.injective.comp_injOn cayleyChart_injOn) (cayleyChart_jacobian a b ε hb _ <|
    hasFDerivAt_id ·)).and ((quasiMeasurePreserving_neg _).ae (lintegral_chart_rotate_le 1 (.id _)
    (by measurability) cayleyChart_injOn (@abs_det_logDerivU_cayleyChart _ _ J' _)))).exists
  simp_all [lintegral_eq_cayleyChart]; convert! (h (f <| _ * ·)).trans (k f)
  ext; simp [circleScalar, Complex.exp_neg]
```

## `measurePreserving_haarU`

> Let J, J' be hermitian involutions, a, b invertible, ε real nonzero, bᴴ(εJ)b = J'. A bijection
> φ: U(J) → U(J') given by g ↦ agb carries the measure `haarU` of U(J) to that of U(J').

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\varphi\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\varphi\right)
$$

**Lean declaration (line 173)**

```lean
lemma measurePreserving_haarU : MeasurePreserving φ
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(U\left(J\right), \mathord{\text{\_}}\right).\mathord{\text{IsHaarMeasure}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(U\left(J\right), \mathord{\text{\_}}\right).\mathord{\text{IsHaarMeasure}}
$$

**Lean declaration (line 181)**

```lean
instance : (@volume (U J) _).IsHaarMeasure
```

## Lean context

```lean
noncomputable section

open Matrix MeasureTheory Measure Set IsHermInvolution Norms.L2Operator ComplexOrder Fintype Haar
  MatMul

section

variable {n} [Fintype.{0} n] (J J' : Matrix n n ℂ) [IsHermInvolution J] (y : Matrix n n ℝ)

attribute [local simp] det_ne_zero inv_smul cayleyDenom Function.comp_def logDerivU InjOn mul_assoc
  subset_def ENNReal.mul_lt_top_iff isUnit_iff_isUnit_det

section

variable {J J' y} (g : U J) [IsHermInvolution J'] (a b : GL n ℂ) (ε : ℝˣ) (φ : U J ≃ U J')
  (hb : b.1ᴴ * ε • J * b = J' := by aesop) (hφ : ∀ g, (φ g).1 = a * g * b := by simp) {V}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : V ≃ₗ[ℝ] Matrix n n ℝ)

omit [IsHermInvolution J] in

include hb in

include hb hφ

end
```
