# Mathematical notes on `CellNeighbourhood.lean`

Source file `src/New/RealPlace/CellNeighbourhood.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
> New.Filling.FillingData).
> 
> This file: Jacobian and injectivity of the open-cell double coset chart of U(p,q). Explicit
> perturbation bounds for determinant, inverse and discriminant near an open-cell matrix.

## `openCellChart`

> The chart (Z, η, q, y, q') ↦ u(q)·c(η)·γ_Z·(u(q')·c(y))⁻¹ of G₁, with u = `unipotentOf` and
> c the Cayley chart of H = U(X₀), at η after the coordinate change `skewColumnEquiv`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 15)**

```lean
noncomputable def openCellChart {𝔰 : Shape} := fun (Z, θ, q, η, r) ↦ unipotentOf q * embedH
    (cayleyChart 1 (skewColumnEquiv 𝔰.k₀ (θ, 0))) * gramSection Z *
  (unipotentOf r * embedH (cayleyChart 1 η))⁻¹
```

## `chartCoords`

> The real-linear map from square matrices S to the parameter space of the chart
> `openCellChart` that reads each parameter from a block of S; its Z-component is F'ᴴSF,
> with F = `Shape.frameCols` and F' = `Shape.dualFrameCols`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 30)**

```lean
noncomputable def chartCoords {𝔰 : Shape} := let r i := inr (inl (ite (i = 𝔰.k₀) (inr ()) (inl i)))
  let R S w d := ((skewCoords S).submatrix w w, S.submatrix d w, (skewCoords S).submatrix d d)
  (⟨⟨fun S ↦ (𝔰.dualFrameColsᴴ * S * 𝔰.frameCols, ((skewColumnEquiv 𝔰.k₀).symm (R S r inl).1).1,
    (R S r inl).2, -R S 𝔰.indexX₀ eStar), by simp [R, submatrix_add, ↓neg_add,
         -skewColumnEquiv_spec]⟩, by simp [R, submatrix_smul, -skewColumnEquiv_spec]⟩ : _ →ₗ[ℝ] _)
```

## `besselTangent`

> The real-linear map (η, b, c) ↦ (Wη + Db)Wᴴ + (D·sk(c) − Wbᴴ)Dᴴ, where W, D have columns
> x_i, e*_a and sk is `skewOfReal`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 38)**

```lean
noncomputable def besselTangent {𝔰 : Shape} :=
    (.mk ⟨⟨fun (η, b, c) ↦ (𝔰.definiteCols * η + 𝔰.dualCols * b) * 𝔰.definiteColsᴴ +
  (𝔰.dualCols * skewOfReal c - 𝔰.definiteCols * bᴴ) * 𝔰.dualColsᴴ, by
    simp; grind⟩, by simp [star_trivial, smul_sub]⟩ : Matrix 𝔰.κ _ ℂ × 𝔰.UnipotentParams →L[ℝ] _)
```

## `logDerivU_unipotentOf_mul_embedH`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 43)**

```lean
lemma logDerivU_unipotentOf_mul_embedH {𝔰 : Shape} {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z' : V →L[ℝ] _ × 𝔰.UnipotentParams} {z p} (hz : HasFDerivAt z z'
  p) : let F p := unipotentOf (z p).2 * embedH (cayleyChart 1 (z p).1); DifferentiableAtU F p ∧ ∀ v,
    let (η, b, c) := z' v; logDerivU F p v = besselTangent (logDerivU (cayleyChart 1) (z p).1 η,
      b * (cayleyChart 1 (z p).1).1.1, c + skewCoords (skewAdjointPart ℝ ((z p).2.1 * bᴴ))) := by
  have h := (besselTangent ∘L .inr ..).hasFDerivAt.comp p hz.snd |>.const_mul 𝔰.J₁
  refine (fun h ↦ ⟨⟨_, h⟩, (congr(_ * $h.fderiv ·).trans ?_)⟩) ((((h.add ((h.mul'
    h).const_smul (2⁻¹ : ℂ))).const_add 1).mul' (((besselTangent ∘L .inl ..).hasFDerivAt.comp p
    (((abs_det_logDerivU_cayleyChart (det_cayleyDenom_one_ne_zero _)).1.hasFDerivAt.comp p
    hz.fst).sub_const 1)).const_add 1)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ ?_)) <;> simp [besselTangent, -map_sub, star, J₁_eq, logDerivU] <;> module
```

## `exists_symm_eq_chartCoords_skewOfReal`

**Lemma**

For any parameter $\mathord{\text{𝔰}}$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}}$ $e$ such that $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds and $\Uparrow \mathord{\text{e.symm}}$ equals $\mathord{@}\mathord{\text{chartCoords}}\left(\mathord{\text{𝔰}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewOfReal}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔰}}, \\
\exists\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}},\quad \mathord{\text{MeasurePreserving}}\left(e\right) \land \Uparrow \mathord{\text{e.symm}} = \mathord{@}\mathord{\text{chartCoords}}\left(\mathord{\text{𝔰}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewOfReal}}\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma exists_symm_eq_chartCoords_skewOfReal {𝔰} : ∃ e : _ ≃ₗ[ℝ] _, MeasurePreserving e ∧ ⇑e.symm =
  @chartCoords 𝔰 ∘ₗ skewOfReal
```

## `openCellChart_jacobian`

> For some measure-preserving real-linear identification e of the parameter space, at every p
> with Z in Ω the chart `openCellChart` is differentiable and its logarithmic derivative has
> |det| equal to g(Z)^{|κ|−1} times two Cayley weights `cayleyDensity`; g(Z) = |det Z|² − |D_ϱ|²
> (`gramDiscReal`), D_ϱ the leading principal minor of order ϱ of Z.

**Lemma**

For any parameter of type $\mathord{\text{Shape}}$ $\mathord{\text{𝔰}}$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}}$ $e$ such that $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds and (For any parameter $p$, if $p$ belongs to $\mathord{\text{𝔰.openCell}} \times \mathord{\text{ˢ}}\left(\mathord{\text{Set.univ}}\right)$, then $\mathord{\text{DifferentiableAtU}}\left(\mathord{@}\mathord{\text{openCellChart}}\left(\mathord{\text{𝔰}}\right), p\right)$ holds and $\left\lvert \left(\mathord{\text{e.symm.1}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewCoords}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{logDerivU}}, \mathord{\text{openCellChart}}, p\right)\right).\mathord{\text{det}} \right\rvert$ equals $\mathord{\text{gramDiscReal}}\left(\mathord{\text{p.1}}\right)^{\mathord{\text{𝔰.k}} - 1} \cdot \left(\mathord{\text{cayleyDensity}}\left(1, \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{𝔰.k₀}}, \left(\mathord{\text{p.2.1}}, 0\right)\right)\right) \cdot \mathord{\text{cayleyDensity}}\left(1, \mathord{\text{p.2.2.2.1}}\right)\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{𝔰}} : \mathord{\text{Shape}}, \\
\exists\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}},\quad \mathord{\text{MeasurePreserving}}\left(e\right) \land \left(\forall\, p,\quad p \in \left(\mathord{\text{𝔰.openCell}} \times \mathord{\text{ˢ}}\left(\mathord{\text{Set.univ}}\right)\right) \Longrightarrow \mathord{\text{DifferentiableAtU}}\left(\mathord{@}\mathord{\text{openCellChart}}\left(\mathord{\text{𝔰}}\right), p\right) \land \left\lvert \left(\mathord{\text{e.symm.1}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewCoords}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{logDerivU}}, \mathord{\text{openCellChart}}, p\right)\right).\mathord{\text{det}} \right\rvert = \mathord{\text{gramDiscReal}}\left(\mathord{\text{p.1}}\right)^{\mathord{\text{𝔰.k}} - 1} \cdot \left(\mathord{\text{cayleyDensity}}\left(1, \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{𝔰.k₀}}, \left(\mathord{\text{p.2.1}}, 0\right)\right)\right) \cdot \mathord{\text{cayleyDensity}}\left(1, \mathord{\text{p.2.2.2.1}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma openCellChart_jacobian {𝔰 : Shape} : ∃ e : _ ≃ₗ[ℝ] _, MeasurePreserving e ∧
  ∀ p ∈ 𝔰.openCell ×ˢ Set.univ, DifferentiableAtU (@openCellChart 𝔰) p ∧
  |(e.symm.1 ∘ₗ skewCoords ∘ₗ logDerivU openCellChart p).det| = gramDiscReal p.1 ^ (𝔰.k - 1) *
  (cayleyDensity 1 (skewColumnEquiv 𝔰.k₀ (p.2.1, 0)) * cayleyDensity 1 p.2.2.2.1)
```

## `openCellChart_injOn`

> The chart `openCellChart` is injective where Z lies in the open cell.

**Lemma**

For any parameter of type $\mathord{\text{Shape}}$ $\mathord{\text{𝔰}}$, $\left(\mathord{\text{𝔰.openCell}} \times \mathord{\text{ˢ}}\left(\mathord{\text{Set.univ}}\right)\right).\mathord{\text{InjOn}}\left(\mathord{\text{openCellChart}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔰}} : \mathord{\text{Shape}}, \\
\left(\mathord{\text{𝔰.openCell}} \times \mathord{\text{ˢ}}\left(\mathord{\text{Set.univ}}\right)\right).\mathord{\text{InjOn}}\left(\mathord{\text{openCellChart}}\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma openCellChart_injOn {𝔰 : Shape} : (𝔰.openCell ×ˢ Set.univ).InjOn openCellChart
```

## `mem_openCell_and_bounds_of_near`

> Let M ≥ 8(ϱ+1), 𝗀(Z) ≥ M⁻¹, all |Z_ab| ≤ M², P ≥ M^{9(ϱ+1)} and ‖Z' − Z‖ < P⁻⁶. Then 𝗀(Z') ≥
> 𝗀(Z)/2, Z' lies in Ω (`Shape.openCell`), and ‖Z'⁻¹‖, ‖Z'‖, δ(Z')^{−1/2} ≤ P, with δ =
> `cornerDefect`.

**Lemma**

For any parameter $\mathord{\text{𝔰}}$, $M$, $P$, $Z$, $Z'$, assuming $M^{-1}$ is less than or equal to $\mathord{@}\mathord{\text{gramDiscReal}}\left(\mathord{\text{𝔰}}, Z\right)$ (denoted by $\mathord{\text{hg}}$) and $8 \cdot \left(\mathord{\text{𝔰.ϱ}} + 1\right)$ is less than or equal to $M$ (denoted by $\mathord{\text{hM}}$) and For any parameter $a$, $b$, $\left\lVert Z\left(a, b\right) \right\rVert$ is less than or equal to $M^{2}$ (denoted by $\mathord{\text{hZ}}$) and $M^{9 \cdot \mathord{\text{𝔰.n}}}$ is less than or equal to $P$ (denoted by $\mathord{\text{hP}}$) and $Z'$ belongs to $\mathord{\text{ball}}\left(Z, \left(P^{6}\right)^{-1}\right)$ (denoted by $h$), $\frac{\mathord{\text{gramDiscReal}}\left(Z\right)}{2}$ is less than or equal to $\mathord{\text{gramDiscReal}}\left(Z'\right)$ and $\mathord{\text{IsBoundedInCell}}\left(Z', P\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔰}}, M, P, Z, Z',\; \mathord{\text{hg}} : M^{-1} \le \mathord{@}\mathord{\text{gramDiscReal}}\left(\mathord{\text{𝔰}}, Z\right),\; \mathord{\text{hM}} : 8 \cdot \left(\mathord{\text{𝔰.ϱ}} + 1\right) \le M,\; \mathord{\text{hZ}} : \forall\, a, b,\quad \left\lVert Z\left(a, b\right) \right\rVert \le M^{2},\; \mathord{\text{hP}} : M^{9 \cdot \mathord{\text{𝔰.n}}} \le P,\; h : Z' \in \mathord{\text{ball}}\left(Z, \left(P^{6}\right)^{-1}\right), \\
\frac{\mathord{\text{gramDiscReal}}\left(Z\right)}{2} \le \mathord{\text{gramDiscReal}}\left(Z'\right) \land \mathord{\text{IsBoundedInCell}}\left(Z', P\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma mem_openCell_and_bounds_of_near {𝔰 M P Z Z'} (hg : M⁻¹ ≤
  @gramDiscReal 𝔰 Z) (hM : 8 * (𝔰.ϱ + 1) ≤ M) (hZ : ∀ a b, ‖Z a b‖ ≤ M ^ 2) (hP : M ^ (9 * 𝔰.n) ≤
  P) (h : Z' ∈ ball Z (P ^ 6)⁻¹) : gramDiscReal Z / 2 ≤ gramDiscReal Z' ∧ IsBoundedInCell Z' P
```

## `euclidean_enorm_sq_eq_sum`

**Lemma**

For any parameter $I$, parameter of type $\mathord{\text{EuclideanSpace}}\left(\mathbb{C}, I\right)$ $u$, assuming $I$ is a finite type, $\left\lVert u \right\rVert\left(\mathord{\text{ₑ}}\right)^{2}$ equals $\sum_{i} \left\lVert u\left(i\right) \right\rVert\left(\mathord{\text{ₑ}}\right)^{2}$.

$$
\begin{gathered}
\forall\, I,\; \left[\mathord{\text{Fintype}}\left(I\right)\right],\; u : \mathord{\text{EuclideanSpace}}\left(\mathbb{C}, I\right), \\
\left\lVert u \right\rVert\left(\mathord{\text{ₑ}}\right)^{2} = \sum_{i} \left\lVert u\left(i\right) \right\rVert\left(\mathord{\text{ₑ}}\right)^{2}
\end{gathered}
$$

**Lean declaration (line 165)**

```lean
lemma euclidean_enorm_sq_eq_sum {I} [Fintype I] (u : EuclideanSpace ℂ I) : ‖u‖ₑ ^ 2 =
  ∑ i, ‖u i‖ₑ ^ 2
```

## Lean context

```lean
open Fin Module Complex Finset HasGaussianIntegral Haar MatMul Matrix MeasureTheory Sum
  Norms.L2Operator

set_option synthInstance.maxSize 999

attribute [-simp] Prod.forall map_mul _root_.mul_inv_rev

attribute [local simp] forall_fin_succ' coe_embedH inclMatrix_gram_eq_zero
  inclMatrix_gram_mul_eq_zero inclMatrix_gram_eq_one inclMatrix_gram_mul_eq_self actOnCols
  sectionFrame sectionMatrix val_unipotentOf_coe

open Real Fintype Metric
```
