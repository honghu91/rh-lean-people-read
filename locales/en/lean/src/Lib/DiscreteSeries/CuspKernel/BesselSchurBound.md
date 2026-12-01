# Mathematical notes on `BesselSchurBound.lean`

Source file `src/Lib/DiscreteSeries/CuspKernel/BesselSchurBound.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> Part of: Schur orthogonality; coefficients of integrable discrete series are cusp forms (known
> result; see Lib.DiscreteSeries.CuspKernel.CircleMean).
> 
> This file: Definitions: convolution, Bessel functions, unitary action of U(κ).
> Schur orthogonality: convolution with reproduced functions is an isometry up to the degree.

## `convolve`

> The convolution F*x of a vector-valued function F and a complex function x on G: the
> function y ↦ ∫ x(a⁻¹) F(ya) da.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 15)**

```lean
noncomputable def convolve {G E} [Group G] [MeasureSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : G → E) (x : G → ℂ) y := ∫ a, x a⁻¹ • F (y * a)
```

## `IsBesselFunction`

> Bessel function: F : G₁ → ℂ^I bounded measurable, F(ny) = exp(σ(n) − conj σ(n))F(y) for n in
> `besselU`, σ = `simpleRootSum`, and F(hy) = rep(h)F(y) for h in U(κ).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 22)**

```lean
structure IsBesselFunction (F : 𝔰.G₁ → EuclideanSpace ℂ I) extends IsBoundedMeasurable F where
  map_U : ∀ n ∈ besselU, ∀ y, F (n * y) = wave (simpleRootSum n) • F y
  map_H h y : F (embedH h * y) = toEuclideanCLM (𝕜 := ℂ) (rep h) (F y)
```

## `besselValueRep`

> The unitary matrix representation rep of U(κ), read as a homomorphism to the continuous
> linear operators on the Euclidean space ℂ^I.

**Definition**

define $\mathord{\text{besselValueRep}}$ as $\mathord{\text{Unitary.map}}\left(\mathord{\text{.ofClass}}\left(\mathord{\text{toEuclideanCLM}}\left(\left(\mathord{\text{𝕜}} := \mathbb{C}\right)\right)\right)\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{rep}}\right)$.

$$
\mathord{\text{besselValueRep}} = \mathord{\text{Unitary.map}}\left(\mathord{\text{.ofClass}}\left(\mathord{\text{toEuclideanCLM}}\left(\left(\mathord{\text{𝕜}} := \mathbb{C}\right)\right)\right)\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{rep}}\right)
$$

**Lean declaration (line 28)**

```lean
noncomputable def besselValueRep :=
  (Unitary.map (.ofClass (toEuclideanCLM (𝕜 := ℂ)))).toMonoidHom.comp rep
```

## `lintegral_enorm_sq`

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 46)**

```lean
lemma lintegral_enorm_sq (t : MemLp F ∞ ν) : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν = .ofReal (∫ y, ‖F y‖ ^ 2 ∂ν) := by
  simpa [sq] using (ofReal_integral_norm_eq_lintegral_enorm (h2.norm.mul_of_top_left t.norm)).symm
```

## `IsIdempotentKernel.integral_inv_mul_translate`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 49)**

```lean
lemma IsIdempotentKernel.integral_inv_mul_translate [(@volume G _).IsMulRightInvariant]
    [LocallyCompactSpace G] [PolishSpace G] (K : IsIdempotentKernel ψ) g y : ∫ a, ψ a⁻¹ * ψ
  (g * (a * y)) = ψ g / ψ 1 * ψ y := by simpa using (integral_inv_eq_self ..).trans (K.5 g⁻¹ y)
```

## `convolve_star`

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 53)**

```lean
lemma convolve_star (K : IsIdempotentKernel ψ) (ex : convolve ψ x = x) : convolve (⟪x ·⁻¹, 1⟫_ℂ) ψ =
  (⟪x ·⁻¹, 1⟫_ℂ) := by
  ext y; rw [convolve, ← integral_mul_left_eq_self _ y⁻¹]
  simp [← congrFun ex y⁻¹, ← K.3, ← integral_conj, mul_comm]
```

## `integrable_convolve`

**Lemma**

For any parameter of type $\mathord{\text{Integrable}}\left(x\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{Integrable}}\left(z\right)$ $j$, $\mathord{\text{Integrable}}\left(\mathord{\text{convolve}}\left(x, z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : \mathord{\text{Integrable}}\left(x\right),\; j : \mathord{\text{Integrable}}\left(z\right), \\
\mathord{\text{Integrable}}\left(\mathord{\text{convolve}}\left(x, z\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma integrable_convolve (hx : Integrable x) (j : Integrable z) : Integrable (convolve x z)
```

## `continuous_convolve`

> On a second countable locally compact group G with two-sided Haar measure, for F : G → E
> bounded and strongly measurable, E a Hilbert space, and x integrable, y ↦ ∫ x(a⁻¹) F(ya) da
> is continuous.

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{convolve}}\left(F, x\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{convolve}}\left(F, x\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma continuous_convolve : Continuous (convolve F x)
```

## `convolve_right`

**Lemma**

$\mathord{\text{IsBoundedMeasurable}}\left(\mathord{\text{convolve}}\left(F, x\right)\right)$ holds.

$$
\mathord{\text{IsBoundedMeasurable}}\left(\mathord{\text{convolve}}\left(F, x\right)\right)
$$

**Lean declaration (line 75)**

```lean
lemma convolve_right : IsBoundedMeasurable (convolve F x)
```

## `integrable_smul`

**Lemma**

For any parameter $y$, $\mathord{\text{Integrable}}\left(a \mapsto x\left(a\right) \cdot F\left(y \cdot a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{Integrable}}\left(a \mapsto x\left(a\right) \cdot F\left(y \cdot a\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma integrable_smul y : Integrable fun a ↦ x a • F (y * a)
```

## `convolve_assoc`

**Lemma**

For any parameter of type $\mathord{\text{Integrable}}\left(z\right)$ $j$, $\mathord{\text{convolve}}\left(\mathord{\text{convolve}}\left(F, x\right), z\right)$ equals $\mathord{\text{convolve}}\left(F, \mathord{\text{convolve}}\left(x, z\right)\right)$.

$$
\begin{gathered}
\forall\, j : \mathord{\text{Integrable}}\left(z\right), \\
\mathord{\text{convolve}}\left(\mathord{\text{convolve}}\left(F, x\right), z\right) = \mathord{\text{convolve}}\left(F, \mathord{\text{convolve}}\left(x, z\right)\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma convolve_assoc (j : Integrable z) : convolve (convolve F x) z = convolve F (convolve x
  z)
```

## `lintegral_sq_convolve`

> Schur orthogonality: let ψ be bounded, integrable, hermitian, ∫ψ(a⁻¹)ψ(gay)da = ψ(g)ψ(y)/d,
> F*ψ = F, ψ*x = x, x integrable, F bounded, ν-integrable, left S-equivariant by modulus-one
> factors, ν the measure on S\G. Then ‖F*x‖²_ν = (‖x‖₂²/d)·‖F‖²_ν, with * = `convolve`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 92)**

```lean
lemma lintegral_sq_convolve :
    ∫⁻ y, ‖convolve F x y‖ₑ ^ 2 ∂ν = .ofReal ((∫ y, ‖x y‖ ^ 2) / d * ∫ y, ‖F y‖ ^ 2 ∂ν) := by
  obtain ⟨A, X, i⟩ := hF.convolve_right hx, ex ▸ hb.convolve_right hx,
    hx.comp_inv.inner_const (𝕜 := ℂ) 1
  let f a y := ⟪convolve F x (y * a), x a • F y⟫_ℂ
  have J {a} := hν ▸ identDistrib_orbitMeasure_mul_right a⁻¹ (by simp_all [f, smul_comm (x _),
            mul_left_comm (c _)]) (by fun_prop : StronglyMeasurable (f a)).measurable
  have k : Integrable f.uncurry _ := ((hx.smul_prod h2).norm.const_mul _).mono' ⟨_, by fun_prop,
    .rfl⟩ (.of_forall fun _ ↦ (norm_inner_le_norm ..).trans (by grw [A.2.choose_spec]))
  have g : Integrable (fun a y ↦ f a (y * a⁻¹)).uncurry (volume.prod ν) := (integrable_prod_iff
    ⟨_, by fun_prop, .rfl⟩).2 (by
    simp_all [J.integrable_iff, J.norm.integral_eq, integrable_prod_iff k.1])
  have D {w} (h : Integrable w) g : convolve (convolve ψ w) ψ g = convolve ψ w 1 / d * ψ g := by
    simpa [K.integral_inv_mul_translate, *, div_mul_comm (ψ g), ← mul_assoc (w _)] using
      (_root_.integral_conv (g * ·) K.2.comp_inv h.comp_inv hb).1
  obtain ⟨e, u, _⟩ := integral_integral_swap g, fun y ↦ (integral_inv_eq_self ..).trans
    (integral_inner (𝕜 := ℂ) (hF.integrable_smul hx.comp_inv y) (convolve F x y)), fun y ↦
    congr(starRingEnd ℂ $(integral_inner (A.integrable_smul i.comp_inv y) (F y))), convolve_star K
    ex ▸ X.convolve_assoc i K.2 ▸ ex ▸ hb.convolve_assoc hx i ▸ D (integrable_convolve hx i),
    hF.convolve_assoc hx i
  simp [← integral_conj, J.integral_eq, integral_integral_swap k, funext_iff] at *
  simp [f, *, inner_smul_left, ← integral_conj] at e
  rw_mod_cast [e, eq_comm]
  simpa [f, ← ofReal_norm, u] using ofReal_integral_norm_eq_lintegral_enorm g.integral_prod_right
```

## `lintegral_sq_convolve_convolve_le`

> Under the hypotheses of `IsBoundedMeasurable.lintegral_sq_convolve`, for integrable φ the
> function y ↦ ∫φ(a)(F*x)(ya)da has squared L²(ν) norm at most (‖x‖₂²/d)·(‖F‖²_ν/d)·‖φ‖₂².

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 119)**

```lean
lemma lintegral_sq_convolve_convolve_le (j :
  Integrable z) : ∫⁻ y, ‖convolve (convolve F x) (z ·⁻¹) y‖ₑ ^ 2 ∂ν ≤ .ofReal
  ((∫ y, ‖x y‖ ^ 2) / d) * (.ofReal d⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν) * ∫⁻ y, ‖z y‖ₑ ^ 2 := by
  have i := j.comp_inv; obtain ⟨U, e⟩ := integrable_convolve hx i,
    ex ▸ (hb.convolve_assoc hx i).symm
  cases e ▸ hb.convolve_right U
  have v : IsBoundedMeasurable (⟪convolve x (z ·⁻¹) ·⁻¹, 1⟫_ℂ) := ⟨by fun_prop, by aesop⟩
  have s := sq_lintegral_le (j.1.enorm.pow_const 2)
    ((v.convolve_right hx).memLp_top.aestronglyMeasurable.enorm.pow_const 2) fun _ ↦ by rw
      [← mul_pow, ← enorm_mul]
  grw [v.lintegral_sq_convolve quotMeasure_bot (c := 1), ← enorm_integral_le_lintegral_enorm,
    ofReal_mul', ← mul_rotate',
    sq, ← ofReal_norm, show integral .. = _ by simpa [← Complex.ofReal_pow, integral_complex_ofReal]
    using (congrFun (v.convolve_assoc hx i) 1), ← Complex.re_le_norm] at s
  grw [hF.convolve_assoc, hF.lintegral_sq_convolve hν, ofReal_mul', ← lintegral_enorm_sq,
    ← integral_inv_eq_self, division_def, ofReal_mul, ← ENNReal.mul_div_cancel_right' id
    ofReal_ne_top.elim, div_le_of_le_mul' (by simpa using s), mul_assoc, mul_rotate]
  all_goals first | solve_by_elim [convolve_star, memLp_top,
    U.comp_inv.inner_const] | positivity | simp
```

## Lean context

```lean
open Matrix MeasureTheory ContinuousLinearMap ENNReal InnerProductSpace

variable {𝔰 : Shape} {I} [Fintype I] (rep : U (1 : Matrix 𝔰.κ _ ℂ) →* unitaryGroup I ℂ)

attribute [local simp] Complex.mul_conj' integral_div integral_smul mul_smul convolve
  inner_smul_right mul_assoc mul_div norm_smul

variable {G E} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasureSpace G] {F : G → E}
  [BorelSpace G]
  [(@volume G _).IsHaarMeasure] {x z ψ c : G → ℂ} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {ν} [SFinite ν] {S : Subgroup G} {ρ : Measure S} [SFinite ρ] [HasCutoff ρ G]
  [ρ.IsInvInvariant] (hν : orbitMeasure ρ volume = ν) (hc : ∀ s, ‖c s‖ = 1) (hF :
  IsBoundedMeasurable F) {d : ℝ} (hL : ∀ s ∈ S, ∀ y, F (s * y) = c s • F y) (h2 :
  Integrable F ν) (hx : Integrable x) (K : IsIdempotentKernel ψ)
  (hd : ψ 1 = d) (fx : convolve F ψ = F) (hb : IsBoundedMeasurable ψ) (ex : convolve ψ x = x)

include h2 in

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [(@volume G _).IsHaarMeasure] [InnerProductSpace ℂ E] [CompleteSpace E] [SFinite ν] in

variable [(@volume G _).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]

namespace IsBoundedMeasurable

include hF hx

omit [(@volume G _).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]
  [(@volume G _).IsHaarMeasure] [CompleteSpace E] in

include hν hc hL h2 K hd fx hb ex
```
