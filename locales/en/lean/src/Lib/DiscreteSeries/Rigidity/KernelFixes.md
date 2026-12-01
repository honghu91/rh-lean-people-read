# Mathematical notes on `KernelFixes.lean`

Source file `src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
> vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).
> 
> This file: Discrete series projector on representations: idempotent, fixes highest vectors,
> positivity, kills other K-types.

## `continuous_dsKernel`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{l.dsKernel}}\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{l.dsKernel}}\right)
$$

**Lean declaration (line 17)**

```lean
@[fun_prop] lemma continuous_dsKernel : Continuous l.dsKernel
```

## `conj_dsKernel_neg`

> For a parameter l = 2λ of any gap h, the complex conjugate of e_{−λ}(x) equals e_λ(x) for
> every x in U(diag ε), where e_λ = deg_λ · conj ψ_λ.

**Lemma**

For any parameter $h$, parameter of type $\mathord{\text{l.HasGap}}\left(h\right)$ $\mathord{\text{hg}}$, parameter $x$, $\mathord{\text{conj}}\left(\left(-l\right).\mathord{\text{dsKernel}}\left(x\right)\right)$ equals $\mathord{\text{l.dsKernel}}\left(x\right)$.

$$
\begin{gathered}
\forall\, h,\; \mathord{\text{hg}} : \mathord{\text{l.HasGap}}\left(h\right),\; x, \\
\mathord{\text{conj}}\left(\left(-l\right).\mathord{\text{dsKernel}}\left(x\right)\right) = \mathord{\text{l.dsKernel}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma conj_dsKernel_neg {h} (hg : l.HasGap h) x : conj ((-l).dsKernel x) =
  l.dsKernel x
```

## `integratedRep`

> For a representation π of U(diag ε) by bounded operators and a function f, the operator π(f)
> with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists.

**Definition**

define $\mathord{\text{integratedRep}}$ as $\mathord{\text{strongIntegral}}\left(\mathord{\text{volume}}, g \mapsto f\left(g\right) \cdot \pi\left(g\right)\right)$.

$$
\mathord{\text{integratedRep}} = \mathord{\text{strongIntegral}}\left(\mathord{\text{volume}}, g \mapsto f\left(g\right) \cdot \pi\left(g\right)\right)
$$

**Lean declaration (line 26)**

```lean
noncomputable def integratedRep := strongIntegral volume fun g ↦ f g • π g
```

## `re_integral_pos`

**Lemma**

For any parameter $f$, parameter of type $\mathord{\text{Integrable}}\left(f, \nu\right)$ $i$, assuming $\nu$ is nonzero and For any parameter $w$, $0$ is less than $\mathord{\text{re}}\left(f\left(w\right)\right)$ (denoted by $h$), $0$ is less than $\mathord{\text{integral}}\left(\nu, f\right).\mathord{\text{re}}$.

$$
\begin{gathered}
\forall\, \left[\nu\ne 0\right],\; f,\; i : \mathord{\text{Integrable}}\left(f, \nu\right),\; h : \forall\, w,\quad 0 < \mathord{\text{re}}\left(f\left(w\right)\right), \\
0 < \mathord{\text{integral}}\left(\nu, f\right).\mathord{\text{re}}
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma re_integral_pos [NeZero ν] {f} (i : Integrable f ν) (h : ∀ w, 0 < re (f w)) :
    0 < (integral ν f).re
```

## `HCParam.IsKHighest.integral_conj_weightMinors_smul`

> Let l have some gap, π be as in `IsUnitaryRep` with derivative ρ along ι, and v be K-highest of
> K-dominant weight ν. Then ∫_K conj(m_ν(k)) φ(π(k)ιv) dk = c_ν φ(ιv), c_ν = ∫_K |m_ν|², for
> every continuous linear functional φ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 44)**

```lean
lemma HCParam.IsKHighest.integral_conj_weightMinors_smul {h} {ν : HCParam ε} (hx :
  l.IsKHighest ρ ν v) [hg : l.HasGap h] (hν : IsKDominant ε (-l) ν) (φ :
  _ →L[ℂ] ℂ) : ∫ k, conj (weightMinors ν k) * φ (π k (ι v)) ∂haarK ε = ν.kTypeNormSq * φ (ι v) := by
  simpa [mul_comm] using (isHolOfWeight_coeffMap hg.neg.1 (fun _ ↦ by simpa) (fun _ ↦
    hd.isCoeffMap φ) (.mkPiAlgebra ..)).integral_mul_conj_weightMinors hg.neg.1 hν
```

## `integrable_smul_rep`

**Lemma**

For any parameter $x$, $\mathord{\text{Integrable}}\left(g \mapsto f\left(g\right) \cdot \pi\left(g, x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{Integrable}}\left(g \mapsto f\left(g\right) \cdot \pi\left(g, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma integrable_smul_rep x : Integrable fun g ↦ f g • π g x
```

## `HCParam.HasLargeGap.isIdempotentKernel_dsKernel`

> For n ≥ 1 and l = 2λ of gap 500n³ + A, the function e_λ = deg_λ·conj(ψ_λ) on U(diag ε) is a
> continuous integrable minimal idempotent in the sense of `IsIdempotentKernel`.

**Lemma**

$\mathord{\text{IsIdempotentKernel}}\left(\mathord{\text{l.dsKernel}}\right)$ holds.

$$
\mathord{\text{IsIdempotentKernel}}\left(\mathord{\text{l.dsKernel}}\right)
$$

**Lean declaration (line 64)**

```lean
lemma HCParam.HasLargeGap.isIdempotentKernel_dsKernel : IsIdempotentKernel l.dsKernel
```

## `HCParam.HasLargeGap.exists_bump_conv_dsKernel`

> For n ≥ 1 and l = 2λ of gap 500n³ + A, some smooth compactly supported α on U(diag ε) has ∫
> α(x⁻¹) e_λ(x⁻¹g) dx = e_λ(g) for all g.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 71)**

```lean
lemma HCParam.HasLargeGap.exists_bump_conv_dsKernel : ∃ α : Bumps ε, ∀ g, ∫ x,
  α.1.1 x⁻¹ * l.dsKernel (x⁻¹ * g) = l.dsKernel g := (exists_smear_dsCoeffSmooth_eq hg
  l.dsGenerator).imp fun _ e ↦ (by simpa [↓← dsCoeff_inv, mul_left_comm] using congr($e ·⁻¹))
```

## `exists_integration_by_parts`

> Integration by parts: for λ of gap 500n³+A and π as in `IsUnitaryRep` with derivative ρ along ι,
> some linear P from U(𝔤)ψ_{−λ} to bounded operators has P(ψ_{−λ}) = π(e_λ) and P(f)ι(Yv) =
> −P(Yf)ι(v) for all Y in gl_n(ℂ), f, v.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $P$ such that $\mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}\right)$ equals $P\left(\mathord{\text{dsGenerator}}\right)$ and (For any parameter $Y$, $f$, $v$, $P\left(f, \iota\left(\rho\left(Y, v\right)\right)\right)$ equals $-P\left(\left(-l\right).\mathord{\text{dsAction}}\left(Y, f\right), \iota\left(v\right)\right)$).

$$
\exists\, P : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}\right) = P\left(\mathord{\text{dsGenerator}}\right) \land \left(\forall\, Y, f, v,\quad P\left(f, \iota\left(\rho\left(Y, v\right)\right)\right) = -P\left(\left(-l\right).\mathord{\text{dsAction}}\left(Y, f\right), \iota\left(v\right)\right)\right)
$$

**Lean declaration (line 80)**

```lean
lemma exists_integration_by_parts : ∃ P : _ →ₗ[ℂ] _, integratedRep π l.dsKernel = P dsGenerator ∧
    ∀ Y f v, P f (ι (ρ Y v)) = -P ((-l).dsAction Y f) (ι v)
```

## `integratedRep_dsKernel_casimir`

**Lemma**

$\mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \iota\left(\mathord{\text{ρ.casimirK}}\left(1, v\right)\right)\right)$ equals $\mathord{\text{ofReal}}\left(\mathord{\text{l.casimirValue}}\right) \cdot \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \iota\left(v\right)\right)$.

$$
\mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \iota\left(\mathord{\text{ρ.casimirK}}\left(1, v\right)\right)\right) = \mathord{\text{ofReal}}\left(\mathord{\text{l.casimirValue}}\right) \cdot \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \iota\left(v\right)\right)
$$

**Lean declaration (line 95)**

```lean
lemma integratedRep_dsKernel_casimir : integratedRep π l.dsKernel (ι (ρ.casimirK 1 v)) =
  ofReal l.casimirValue • integratedRep π l.dsKernel (ι v)
```

## `integratedRep_eq_zero_of_notMem_rootCone`

**Lemma**

For any parameter $\nu$, parameter of type $\mathord{\text{l.IsKHighest}}\left(\rho, \nu, v\right)$ $\mathord{\text{hv}}$, parameter $y$, assuming $\nu - \mathord{\text{l.lowestKType}}$ does not belong to $\mathord{\text{l.rootCone}}$ (denoted by $q$), $\mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \pi\left(y, \iota\left(v\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \nu,\; \mathord{\text{hv}} : \mathord{\text{l.IsKHighest}}\left(\rho, \nu, v\right),\; q : \nu - \mathord{\text{l.lowestKType}} \notin \mathord{\text{l.rootCone}},\; y, \\
\mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \pi\left(y, \iota\left(v\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma integratedRep_eq_zero_of_notMem_rootCone {ν} (hv : l.IsKHighest ρ ν v) (q :
  ν - l.lowestKType ∉ l.rootCone) y : integratedRep π l.dsKernel (π y (ι v)) = 0
```

## `coeff_eq_dsCoeff_of_isKHighest`

> Rigidity: let λ have gap 500n³+A, π, B satisfy `IsUnitaryRep` with exponent A, ρ be the
> derivative of π along ι, v K-highest of weight Λ, ι(Ωv) = c·ιv, c ≥ `HCParam.casimirValue` real.
> Then B(ιv, π(g)ιv) = B(ιv, ιv)ψ_λ(g).
> 
> Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
> vectors.

**Lemma**

For any parameter $g$, $B\left(\iota\left(v\right), \pi\left(g, \iota\left(v\right)\right)\right)$ equals $B\left(\iota\left(v\right), \iota\left(v\right)\right) \cdot \mathord{\text{l.dsCoeff}}\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
B\left(\iota\left(v\right), \pi\left(g, \iota\left(v\right)\right)\right) = B\left(\iota\left(v\right), \iota\left(v\right)\right) \cdot \mathord{\text{l.dsCoeff}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma coeff_eq_dsCoeff_of_isKHighest g : B (ι v) (π g (ι v)) = B (ι v) (ι v) * l.dsCoeff g
```

## `integratedRep_fix_of_isKHighest`

> Rigidity: let λ have gap 500n³+A, π satisfy `IsUnitaryRep` with exponent A, ρ be its derivative
> along ι, x K-highest of weight Λ, ι(Ωx) = c·ιx, c ≥ |λ|²−|ρ|². Then π(f) fixes ιx if ‖g‖^A f
> is integrable and f∗e_λ = e_λ.
> 
> Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
> vectors.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 185)**

```lean
lemma integratedRep_fix_of_isKHighest (hr : ∀ g, ∫ y, f y * l.dsKernel (y⁻¹ * g) = l.dsKernel g) :
  integratedRep π f (ι v) = ι v := by
  by_contra k; rcases coeff_eq_dsCoeff_of_isKHighest hg hu hd hv hc hl, hr 1,
    hu.4 _ (sub_ne_zero.2 k)
  simp_all [by simpa using dsCoeff_inv hg, map_integratedRep hu, hu.form_apply_eq_form_inv_apply _
    (π _ _), rep_apply_apply, -map_mul, ← hu.3 _ ((_ : X →L[ℂ] X) _), mul_left_comm (f _)]
```

## `eq_casimirValue_of_ge`

> Rigidity: let ρ differentiate π (`IsUnitaryRep`) along ι, l = 2λ have gap 500n³ + A, v be
> K-highest of weight Λ, and ι(Ωv) = c·ιv for the full Casimir Ω. If c ≥ c(λ) and ιv ≠ 0, then
> c = c(λ).

**Lemma**

assuming $\iota\left(v\right)$ does not equal $0$ (denoted by $o$), $c$ equals $\mathord{\text{l.casimirValue}}$.

$$
\begin{gathered}
\forall\, o : \iota\left(v\right) \ne 0, \\
c = \mathord{\text{l.casimirValue}}
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
lemma eq_casimirValue_of_ge (o : ι v ≠ 0) : c =
  l.casimirValue
```

## Lean context

```lean
open Matrix MeasureTheory ComplexConjugate Complex Norms.L2Operator ComplexOrder GlModule Submodule
  WithLp HCParam

attribute [-simp] _root_.mul_apply

variable {n} [Fintype n] {ε A X} {l : @HCParam n ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)

attribute [local simp] dsKernel mul_assoc maxCompactU.coe_inv weightMinors_pos div_eq_inv_mul
  conj_weightMinors integral_smul integral_add ne_of_gt strongIntegral_apply casimir RingHom.map_mul

variable {π f} [Nonempty n] {M Y W} [AddCommGroup M] [Module ℂ M] {B ι v c} {ρ : GlModule n M}
  (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (hf :
  Integrable fun g ↦ f g * ‖g.1.1‖ ^ A) (hv : l.IsKHighest ρ l.lowestKType v) (hc :
  ι (ρ.casimirK 1 v) = ofReal c • ι v) (hl : l.casimirValue ≤ c)

attribute [local fun_prop] IsUnitaryRep.continuous

include hu hd in

omit [Nonempty n] in

include hu hf in

variable [CompleteSpace X]

include hu hf in lemma map_integratedRep (T : X →L[ℂ] Y) x : T (integratedRep π f x) = ∫ g,
  f g • T (π g x) := by simp [integratedRep, ← T.integral_comp_comm, integrable_smul_rep hu hf]

include hg

include hu hd

include hv in lemma re_integratedRep_dsKernel_pos (hp : ∀ z, z.1.1.PosDef →
    0 < B (ι v) (π z (ι v))) : 0 < (B (ι v) (integratedRep π l.dsKernel (ι v))).re := by
  have hR w g := hv.integral_conj_weightMinors_smul hu hd hg.isKDominant_lowestKType (B w ∘L π g)
  have hL w := congr(conj $(by simpa [hu.form_apply_eq_form_inv_apply] using hR w 1))
  simp [← integral_conj, hu.3, rep_apply_apply, -map_mul] at *
  refine (integral_skew_product (fun q ↦ ((measurePreserving_mul_right _ q.2).mul_left _ q.1⁻¹).2)
    (((B (ι v)).integrable_comp (integrable_smul_rep hu hg.integrable_norm_pow_smul_dsKernel
    (ι v))).comp_snd ((haarK ε).prod (haarK ε)))).elim (re_integral_pos · (fun g ↦
    ?_) |>.trans_eq <| by simp [↓·, map_integratedRep hu hg.integrable_norm_pow_smul_dsKernel])
  obtain ⟨κ, z, hz, ⟨⟨⟩⟩⟩ := exists_polar g
  have P (u : USign ε) := hz.conjTranspose_mul_mul_same (mulVec_injective_of_invertible u)
  simp [fun p ↦ (by simpa using dsCoeff_polar hg (p⁻¹ * κ) ·⁻¹ hz), ← integral_conj, hz.1.eq,
    ← integral_const_mul, ← integral_mul_const, -map_mul]
  rw [integral_integral_swap ?j]; refine re_integral_pos (.integral_prod_right ?j) fun u ↦
    (pos_iff.1 ?_).1
  rw [← integral_mul_left_eq_self _ (κ * u, u), integral_prod_symm _ integrable_of_compactSpace]
  simp [← maxCompactU.coe_inv, mul_left_comm (weightMinors _ (Units.val _)),
    mul_left_comm _ (ofReal _), hL]
  simp [*, -map_mul, rep_apply_apply, ← mul_assoc]
  exact integrable_of_compactSpace (by fun_prop (disch := simp [P, ← mul_assoc]))

include hv hc hl

attribute [local simp] WithLp.ext_iff IsKHighest in

attribute [-simp] Complex.coe_smul coe_inner coe_norm Subtype.forall casimir ne_of_gt in

omit [CompleteSpace X] in

include hf in
```
