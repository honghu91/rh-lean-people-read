# Mathematical notes on `BandLimits.lean`

Source file `src/New/RealPlace/BandLimits.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
> New.Filling.FillingData).
> 
> This file: Band limits and energy bound for cut Bessel function at a real place.

## `sieveVector`

> The vector Ξ(p) = ω(p)J_F(γ_p) (`normCorrelation`), with γ_p = w_{(p₁,…,p_ϱ)}·w_ϱ(p_n/min(1,
> |p_n|)), n = ϱ+1, and w_ϱ the boost `cellChart`.

**Definition**

Given parameter $p$, define $\mathord{\text{sieveVector}}\left(p\right)$ as $\mathord{\text{normCorrelation}}\left(\mathord{\text{cellChart}}\left(\mathord{\text{𝔰}}, \mathord{\text{𝔰.ϱ}}, p\left(\mathord{\text{𝔰.ϱ}}\right)\right), F, p\right)$.

$$
\mathord{\text{sieveVector}}\left(p\right) = \mathord{\text{normCorrelation}}\left(\mathord{\text{cellChart}}\left(\mathord{\text{𝔰}}, \mathord{\text{𝔰.ϱ}}, p\left(\mathord{\text{𝔰.ϱ}}\right)\right), F, p\right)
$$

**Lean declaration (line 17)**

```lean
noncomputable def sieveVector p := normCorrelation (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p
```

## `IsCutBessel.continuous_sieveVector`

> If F satisfies `IsCutBessel`, the normalised Bessel integral Ξ(p) = `sieveVector` F p is a
> continuous function of p.

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{sieveVector}}\left(F\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{sieveVector}}\left(F\right)\right)
$$

**Lean declaration (line 26)**

```lean
lemma IsCutBessel.continuous_sieveVector : Continuous (sieveVector F)
```

## `hasBandLimits_of_isCutBessel`

> Let W, F be a cut pair of Bessel functions with the numerical conditions of `IsCutBessel`. If W
> has Schur's bound with constant deg⁻¹|I|, where 0 < deg and deg·Θ ≤ b^{4r²} (Θ =
> `Shape.bandConst`), then F has the band
> limits `HasBandLimits` for some forms J.
> 
> Real-place Bessel integrals: band limits, energy and open-cell bound.

**Lemma**

For any parameter $\mathord{\text{deg}}$, parameter of type $\mathord{\text{SchurLe}}\left(W, \mathord{\text{.ofReal}}\left(\mathord{\text{deg}}^{-1}\right) \cdot \mathord{\text{card}}\left(I\right)\right)$ $\mathord{\text{hS}}$, assuming an instance of $\mathord{\text{Nonempty}}\left(I\right)$ is available and $0$ is less than $\mathord{\text{deg}}$ (denoted by $\mathord{\text{hd}}$) and $\mathord{\text{deg}} \cdot \mathord{\text{𝔰.bandConst}}$ is less than or equal to $b^{4 \cdot \mathord{\text{𝔰.r}}^{2}}$ (denoted by $\mathord{\text{hD}}$), There exists parameter $J$ such that $\mathord{\text{HasBandLimits}}\left(b, F, \mathord{\text{deg}}, J\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(I\right)\right],\; \mathord{\text{deg}},\; \mathord{\text{hd}} : 0 < \mathord{\text{deg}},\; \mathord{\text{hS}} : \mathord{\text{SchurLe}}\left(W, \mathord{\text{.ofReal}}\left(\mathord{\text{deg}}^{-1}\right) \cdot \mathord{\text{card}}\left(I\right)\right),\; \mathord{\text{hD}} : \mathord{\text{deg}} \cdot \mathord{\text{𝔰.bandConst}} \le b^{4 \cdot \mathord{\text{𝔰.r}}^{2}}, \\
\exists\, J,\quad \mathord{\text{HasBandLimits}}\left(b, F, \mathord{\text{deg}}, J\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma hasBandLimits_of_isCutBessel [Nonempty I]
    {deg} (hd : 0 < deg) (hS : SchurLe W (.ofReal deg⁻¹ * card I))
  (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) : ∃ J, HasBandLimits b F deg J
```

## Lean context

```lean
open Matrix MeasureTheory Measure Fintype Real ENNReal InnerProductSpace Finset IsCutBessel Function
  Norms.L2Operator Level Gauge

variable {𝔰 : Shape} {s I} [Fintype I] {rep ρ b n} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
  (hF : IsCutBessel F rep ρ s b W n) {p}

variable (F) in

include hF

attribute [local simp] weylRatio ContinuousLinearMap.inner_map_map_of_mem_unitary upperPairing
  Unitary.map_mem cellDensity sqrt_eq_zero' abs_of_pos normCorrelation embedH_mem_floorGroup
  cellChart_mem weylElem_mul_left_comm
```
