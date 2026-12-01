# Mathematical notes on `PeriodDefs.lean`

Source file `src/New/Curve/PeriodDefs.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: The number s₀, an f-th root of `chiFin`(α)⁻¹, and its absolute value. Names for the
> curve, its period and the scale of derivatives.

## `Parameters.vacuumRoot`

> The principal f-th root of the complex number υ(α)⁻¹|α|^(1/2), where α = `Parameters.α` and f
> is the number of infinite places of E.

**Definition**

Given parameter $P$, $s$, define $\mathord{\text{Parameters.vacuumRoot}}\left(P, s\right)$ as $\left(\mathord{\text{chiFin}}\left(\alpha\left(P, s\right)\right)^{-1}\right)^{\left(\mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right) : \mathbb{C}\right)^{-1}}$.

$$
\mathord{\text{Parameters.vacuumRoot}}\left(P, s\right) = \left(\mathord{\text{chiFin}}\left(\alpha\left(P, s\right)\right)^{-1}\right)^{\left(\mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right) : \mathbb{C}\right)^{-1}}
$$

**Lean declaration (line 13)**

```lean
noncomputable def Parameters.vacuumRoot P s := (chiFin (α P s))⁻¹ ^ (numInfPlaces (P.E s) : ℂ)⁻¹
```

## `Parameters.norm_gal_vacuumRoot`

> Every automorphism σ of ℂ over K preserves the absolute value of s₀ = `Parameters.vacuumRoot`:
> |σ(s₀)|² = rootDiscr(E)/√d.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 19)**

```lean
lemma Parameters.norm_gal_vacuumRoot P s (σ : Gal(ℂ/K P)) : ‖σ (vacuumRoot P s)‖ ^ 2 =
  rootDiscr (P.E s) / √P.d := by
  obtain ⟨k, h, ⟨⟩⟩ := WeilData.exists_chiFin_pow_eq_prod (P.α s)
  erw [rootDiscr, ← pow_left_inj₀, div_pow, ← prod_varpi_eq_rootDiscr_pow, pow_right_comm,
    ← norm_pow, ← map_pow]
  simp [vacuumRoot, by simpa [h.ne'] using congr(‖$(σ.commutes ⟨chiFin (P.α s) ^ k, by simp_all
    [prod_phi_eq_norm]⟩)‖)]
  simpa [ideleAbs_toAdele, Finset.prod_pow, infinitePlace_apply_varpi, chiFin, Circle.norm_coe,
    ← InfinitePlace.apply, Finset.prod_nonneg, NeZero.ne, chiAdelic, field] using
    (ideleAbs_eq_prod_of_v_eq_one (x := finIdeleIncl _ * star (finIdeleIncl _) * .map toAdele.1
    (.mk0 _ (P.relDifferentGen_ne_zero s))) (by simpa using v_alpha_mul_relDifferentGen) :)
  repeat positivity
```

## `Parameters.cmCurve`

> A chosen CM datum whose lattice is a complex multiple Ω₀𝓞_K of 𝓞_K: the curve 𝓔 = ℂ/Ω₀𝓞_K.

**Definition**

Given parameter of type $\mathord{\text{Parameters}}$ $P$, define $\mathord{\text{Parameters.cmCurve}}\left(P\right)$ as $\mathord{@}\mathord{\text{QuadField.exists\_latticeModule\_eq\_scaledIdeal}}\left(\mathord{\text{P.d}}, \mathord{\text{\_}}, 1\right).\mathord{\text{choose}}$.

$$
\mathord{\text{Parameters.cmCurve}}\left(P\right) = \mathord{@}\mathord{\text{QuadField.exists\_latticeModule\_eq\_scaledIdeal}}\left(\mathord{\text{P.d}}, \mathord{\text{\_}}, 1\right).\mathord{\text{choose}}
$$

**Lean declaration (line 33)**

```lean
noncomputable def Parameters.cmCurve (P : Parameters) :=
  (@QuadField.exists_latticeModule_eq_scaledIdeal P.d _ 1).choose
```

## `Parameters.Ω₀`

> A chosen nonzero complex number with the lattice of 𝓔 equal to Ω₀𝓞_K.

**Definition**

Given parameter of type $\mathord{\text{Parameters}}$ $P$, define $\mathord{\text{Parameters.Ω₀}}\left(P\right)$ as $\mathord{@}\mathord{\text{QuadField.exists\_latticeModule\_eq\_scaledIdeal}}\left(\mathord{\text{P.d}}, \mathord{\text{\_}}, 1\right).\mathord{\text{choose\_spec.choose}}$.

$$
\mathord{\text{Parameters.Ω₀}}\left(P\right) = \mathord{@}\mathord{\text{QuadField.exists\_latticeModule\_eq\_scaledIdeal}}\left(\mathord{\text{P.d}}, \mathord{\text{\_}}, 1\right).\mathord{\text{choose\_spec.choose}}
$$

**Lean declaration (line 37)**

```lean
noncomputable def Parameters.Ω₀ (P : Parameters) :=
  (@QuadField.exists_latticeModule_eq_scaledIdeal P.d _ 1).choose_spec.choose
```

## `Parameters.areaScale`

> The number (2π/√d)^{1/2}, as a unit of ℂ.

This declaration is shown in the original Lean. Unsupported symbol √.

**Lean declaration (line 41)**

```lean
noncomputable def Parameters.areaScale (P : Parameters) : ℂˣ :=
  .mk0 √(2 * π / √P.d) (by simp [pi_nonneg, NeZero.ne])
```

## `Parameters.periodFactor`

> The number s₁ = s₀/u₀, with s₀ = `Parameters.vacuumRoot` and u₀ the unit chosen from
> `CMLattice.chowla_selberg` for the curve 𝓔 (`Parameters.cmCurve`).

**Definition**

Given parameter of type $\mathord{\text{Parameters}}$ $P$, parameter $s$, define $\mathord{\text{Parameters.periodFactor}}\left(P, s\right)$ as $\frac{\mathord{\text{P.vacuumRoot}}\left(s\right)}{\mathord{\text{P.cmCurve.chowla\_selberg.choose}}}$.

$$
\mathord{\text{Parameters.periodFactor}}\left(P, s\right) = \frac{\mathord{\text{P.vacuumRoot}}\left(s\right)}{\mathord{\text{P.cmCurve.chowla\_selberg.choose}}}
$$

**Lean declaration (line 46)**

```lean
noncomputable def Parameters.periodFactor (P : Parameters) s :=
  P.vacuumRoot s / P.cmCurve.chowla_selberg.choose
```

## `Parameters.jetScale`

> The number per = s₁(2π/√d)^{1/2}/Ω₀, the scale at which Taylor series of theta functions are
> taken.

**Definition**

Given parameter of type $\mathord{\text{Parameters}}$ $P$, parameter $s$, define $\mathord{\text{Parameters.jetScale}}\left(P, s\right)$ as $\frac{\mathord{\text{P.periodFactor}}\left(s\right) \cdot \mathord{\text{P.areaScale}}}{\mathord{\text{P.Ω₀}}}$.

$$
\mathord{\text{Parameters.jetScale}}\left(P, s\right) = \frac{\mathord{\text{P.periodFactor}}\left(s\right) \cdot \mathord{\text{P.areaScale}}}{\mathord{\text{P.Ω₀}}}
$$

**Lean declaration (line 51)**

```lean
noncomputable def Parameters.jetScale (P : Parameters) s := P.periodFactor s * P.areaScale / P.Ω₀
```

## Lean context

```lean
open NumberField Real
```
