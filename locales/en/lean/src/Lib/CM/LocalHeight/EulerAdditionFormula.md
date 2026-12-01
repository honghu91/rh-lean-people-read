# Mathematical notes on `EulerAdditionFormula.lean`

Source file `src/Lib/CM/LocalHeight/EulerAdditionFormula.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion
> translates (known result; see Lib.CM.LocalHeight.IntegralParameter).
> 
> This file: Integral series in the formal parameter along linear forms; Euler's addition formula.

## `multiPhiRing`

> The ring 𝔬[[φ(μ_i)]] of series over ℂ_p: integral power series in the series φ(∑_x μ_{i,x}
> z_x), i ∈ I.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 19)**

```lean
noncomputable def multiPhiRing := ((substAlgHom (a := (taylorVia ιₚ C.translatedWpDeriv).subst ∘
  linearSeries ∘ μ) (by simp)).1.comp (@seriesToCp p ..)).range
```

## `subst_mem_multiPhiRing`

**Lemma**

For any parameter $v$, if $v$ belongs to $\mathord{\text{C.phiSeriesRing}}$, then For any parameter $i$, $\mathord{\text{v.subst}}\left(\mathord{\text{linearSeries}}\left(\mu\left(i\right)\right)\right)$ belongs to $\mathord{\text{C.multiPhiRing}}\left(\mu\right)$.

$$
\begin{gathered}
\forall\, v, \\
v \in \mathord{\text{C.phiSeriesRing}}\;\Longrightarrow \\
\forall\, i, \\
\mathord{\text{v.subst}}\left(\mathord{\text{linearSeries}}\left(\mu\left(i\right)\right)\right) \in \mathord{\text{C.multiPhiRing}}\left(\mu\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma subst_mem_multiPhiRing {v} : v ∈ C.phiSeriesRing → ∀ i,
  v.subst (linearSeries (μ i)) ∈ C.multiPhiRing μ
```

## `translatedWpDeriv_add_mem_multiPhiRing`

> Euler's addition formula, integral form: read in ℂ_p, the series φ(u + w) lies in 𝔬[[φ(u),
> φ(w)]].

This declaration is shown in the original Lean. Unsupported symbol !.

**Lean declaration (line 29)**

```lean
lemma translatedWpDeriv_add_mem_multiPhiRing :
  (taylorVia ιₚ C.translatedWpDeriv).subst (linearSeries 1) ∈ C.multiPhiRing !![1, 0; 0, 1] := by
  convert_to _ ∈ ?S
  let x i : ?S := ⟨_, subst_mem_multiPhiRing _ C.taylorVia_translatedWp_mem_phiSeriesRing i⟩
  let y i : ?S :=
    ⟨_, subst_mem_multiPhiRing _ C.isSeriesGenerator_translatedWpDeriv.generator_mem i⟩
  let a : ?S := ⟨_, .C ⟨_, C.norm_a₁_le_one⟩, rfl⟩
  have (i : Fin 2) := congr(($(C.taylorVia_curve_eq ιₚ)).toMvPowerSeries i)
  let m := univ.prod x
  have ⟨u, hu⟩ := (@IsLocalRing.isUnit_one_sub_self_of_mem_nonunits ?S _ (LocalSubring.range _).2
    m (by simpa [m, x, translatedWp] using ·.map (constantCoeff.domRestrict _))).exists_left_inv
  convert ((1 + m * u) ^ 2 * ((1 + m) * 1 ⬝ᵥ y - a * univ.prod y) + u ^ 3 * ((1 + 1 + 1 + m) *
    1 ⬝ᵥ x + a * a * m) * (x ⬝ᵥ y ∘ rev + a * m)).2
  apply_fun fun E ↦ (E.pderiv 0 - E.pderiv 1, E.rescale (↑)); ext1
  any_goals simp +zetaDelta [PowerSeries.subst, linearSeries, ← PowerSeries.derivative.eq_def,
    Derivation.leibniz_of_mul_eq_one _ congr(($hu).1), Subtype.ext_iff] at *
  simp_all [← PowerSeries.subst.eq_def, ← PowerSeries.toMvPowerSeries_eq_subst, map_ofNat]; grind
  simp [rescale_eq_subst, subst_comp_subst_apply, ← Pi.zero_def, translatedWp, subst_add]
  intro E F h; ext D; induction e : D 0 generalizing D
  simpa [*] using congr(($h).2.coeff D)
  simpa [coeff_pderiv, *, tsub_add_cancel_of_le, Nat.cast_add_one_ne_zero] using
    congr(($h).1.coeff (D - .single 0 1 :))
```

## Lean context

```lean
open MvPowerSeries Finset Fin

namespace CMLattice

variable {d} [PrimeSevenModEight d] {C : CMLattice d} {p} [Fact p.Prime] [PadicPlace p] {I X : Type}
  [Fintype I] [Fintype X] (μ : I → X → ℂ_[p])

attribute [scoped simp low] sum_univ_four PowerSeries.coe_substAlgHom

omit [PrimeSevenModEight d] in
```
