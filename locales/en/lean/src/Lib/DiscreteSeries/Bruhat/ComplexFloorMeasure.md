# Mathematical notes on `ComplexFloorMeasure.lean`

Source file `src/Lib/DiscreteSeries/Bruhat/ComplexFloorMeasure.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
> (known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).
> 
> This file: Product of Heisenberg floor measures equals coordinate Haar measure on the unipotent
> group.

## `freeGaussian`

> The Gaussian exp(−π Σ_{b<l}(Σ_i |g_{i,e*_b}|² + (Im g_{e_b,e*_b})²)) on G₁, the inner sum
> over the basis indices i of floor (`floorOf`) greater than b.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 17)**

```lean
noncomputable abbrev freeGaussian l (g : 𝔰.G₁) := ‖rexp (-π * ∑ b with b.1 < l,
  let w :=
    g.1.1 *ᵥ Pi.single (eStar b) 1; ∑ i with b < floorOf i, ‖w i‖ ^ 2 + (w (.inl b)).im ^ 2)‖ₑ
```

## `lintegral_freeGaussian_ascConv`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 21)**

```lean
lemma lintegral_freeGaussian_ascConv {l} (hl : l ≤ 𝔰.ϱ) : ∫⁻ ν : 𝔰.G₁,
  freeGaussian l ν ∂ascConv Place.heisenbergMeasure l = 1 := by
  induction' l with a ih; simp [ascConv, freeGaussian]
  erw [lintegral_mconv_symm, Place.heisenbergMeasure, dite_eq_left, ← volume.map_id, map_prod_map,
    lintegral_map, lintegral_map, lintegral_congr fun x ↦
    lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν h ↦ ?_, lintegral_lintegral_mul,
    lintegral_gaussian_eq_one, ih (by lia), one_mul]; any_goals fun_prop
  push_cast [freeGaussian, ← mulVec_mulVec, heisenbergElem_mulVec]
  rw [← add_sum_erase (a := ⟨a, hl⟩), mul_add, exp_add, enorm_mul, ← sum_subtype_eq_sum_filter]
  congr! <;> try rw [unipotentBelow_mulVec_apply h]
  all_goals simp_all [Complex.conj_eq_iff_im.1 (star_form IsHermUnit.conjTranspose_eq ..), ne_of_gt,
    inclMatrix_val_mulVec, -mulVec_mulVec, Fin.ext_iff, Nat.lt_of_succ_le] <;> grind [floorOf]
```

## `ascConv_heisenbergMeasure_eq_besselHaar`

> The measure `Shape.besselHaar` on 𝖴, viewed on G₁, equals the convolution η₀∗⋯∗η_{ϱ−1} of the
> measures of the floors.
> 
> Known result: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar
> measure.

**Lemma**

$\mathord{\text{ascConv}}\left(\mathord{\text{Place.heisenbergMeasure}}, \mathord{\text{𝔰.ϱ}}\right)$ equals $\mathord{\text{𝔰.besselHaar.map}}\left(\mathord{\text{.val}}\right)$.

$$
\mathord{\text{ascConv}}\left(\mathord{\text{Place.heisenbergMeasure}}, \mathord{\text{𝔰.ϱ}}\right) = \mathord{\text{𝔰.besselHaar.map}}\left(\mathord{\text{.val}}\right)
$$

**Lean declaration (line 39)**

```lean
lemma ascConv_heisenbergMeasure_eq_besselHaar : ascConv Place.heisenbergMeasure 𝔰.ϱ =
  𝔰.besselHaar.map .val
```

## `exists_chart_ascConv_cellLaw`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 54)**

```lean
lemma exists_chart_ascConv_cellLaw j : ∃ g : (Fin j → ℂ) → 𝔰.G₁, Measurable g ∧ (∀ p : ℕ → ℂˣ, j ≤
  𝔰.n → g (p ·) = if j ≤ 𝔰.ϱ then weylElem j p else weylElem 𝔰.ϱ p * cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) ∧ ∀ X,
  Measurable X → ∫⁻ x, X x ∂ascConv cellLaw j = ∫⁻ z, (∏ a : Fin j, cellDensity 𝔰 a (z a)) * X
  (g z)⁻¹ := j.rec ⟨1, by simp! [measurable_one, univ_eq_empty, volume_pi]⟩ fun j ⟨g, m, e⟩ ↦
  ⟨fun z ↦ cellChart 𝔰 j (z (.last j)) * g (z ·.castSucc), by fun_prop,
  by simp! +contextual (disch := with_unfolding_all fun_prop) [lintegral_mconv, *, mul_assoc,
  (measurePreserving_piFinSuccAbove _ (.last j)).symm.lintegral_map_equiv, lintegral_prod_symm,
  volume_pi, lintegral_map, lintegral_withDensity_eq_lintegral_mul,
  Fin.prod_univ_castSucc]; grind [cellChart, weylElem_succ, (commute_weylElem cellChart_mem).eq]⟩
```

## Lean context

```lean
open Matrix MeasureTheory Measure Fintype Real Finset

variable {𝔰 : Shape}

attribute [-instance] MeasurableSingletonClass.toDiscreteMeasurableSpace
```
