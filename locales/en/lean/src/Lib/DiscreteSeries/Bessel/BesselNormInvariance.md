# Mathematical notes on `BesselNormInvariance.lean`

Source file `src/Lib/DiscreteSeries/Bessel/BesselNormInvariance.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bessel subgroup of a real unitary group: coordinates, Haar measure, Bessel functions
> (known result; see Lib.DiscreteSeries.Bessel.RealMeasures).
> 
> This file: Norms of a Bessel function and of its means are invariant under Bessel subgroup.

## `enorm_integral_besselS_mul`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 15)**

```lean
lemma enorm_integral_besselS_mul (β : _ → ℂ) g {μ : Measure _} :
    ‖∫ y, β y • W (s * g * y) ∂μ‖ₑ = ‖∫ y, β y • W (g * y) ∂μ‖ₑ := by
  obtain ⟨u, a, h, rfl⟩ := exists_besselU_mul_toBesselH hs
  rw [eq_comm, ← (Unitary.linearIsometryEquiv (besselValueRep rep h)).toLinearIsometry.enorm_map,
    ← LinearIsometry.integral_comp_comm]
  simp [mul_assoc, hW.2, hW.3, smul_comm (β _), integral_smul, ← ofReal_norm, norm_smul, a]; rfl
```

## `enorm_besselS_mul`

**Lemma**

For any parameter $y$, $\left\lVert W\left(s \cdot y\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ equals $\left\lVert W\left(y\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$.

$$
\begin{gathered}
\forall\, y, \\
\left\lVert W\left(s \cdot y\right) \right\rVert\left(\mathord{\text{ₑ}}\right) = \left\lVert W\left(y\right) \right\rVert\left(\mathord{\text{ₑ}}\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma enorm_besselS_mul y : ‖W (s * y)‖ₑ = ‖W
  y‖ₑ
```

## Lean context

```lean
namespace IsBesselFunction

open MeasureTheory

variable {𝔰 I} [Fintype I] {rep W} (hW : @IsBesselFunction 𝔰 I _ rep W) {s : 𝔰.G₁} (hs :
  s ∈ besselS)

include hW hs
```
