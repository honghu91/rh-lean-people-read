# Mathematical notes on `Unimodular.lean`

Source file `src/Lib/Adelic/QuotientMeasure/Unimodular.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Known result: invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
> For second countable groups, the quotient integral is integration against a measurable weight of
> total mass one on each orbit, so no orbit space or section is needed to define it. Two vanishing
> lemmas avoid unimodularity. Source: O. Kallenberg, Invariant measures and disintegrations with
> applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310, Lemma
> 2.1 and Theorem 2.4 (as cited in D. Gentner, G. Last, Math. Z. 267 (2011), §2); for the classical
> form, N. Bourbaki, Intégration VII, 1963.
> 
> Known result: Transference theorem comparing the covering radius of a lattice with the first minimum
> of its dual. It is proved here with constant n squared in place of n/2, for any subgroup of a
> Euclidean space whose dual has no short vector, by projecting along a short vector. It is applied to
> hermitian lattices to give short bases. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev bases and
> successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990), 333–348 (sharp
> form in Banaszczyk, Math. Ann. 296 (1993)).
> 
> This file: Proper actions have cutoff weights; discrete subgroups; unfolding a sum over a lattice.
> Covering radius of a subgroup at most n² over the first minimum of its dual. Quotient measure under
> equivariant measure-preserving maps and right translation. Groups with a lattice are unimodular;
> cocompact discrete subgroups have finite covolume.

## `measurePreserving_count`

**Lemma**

For any parameter of type $I \simeq H$ $e$, $\mathord{\text{MeasurePreserving}}\left(e, \mathord{\text{count}}, \mathord{\text{count}}\right)$ holds.

$$
\begin{gathered}
\forall\, e : I \simeq H, \\
\mathord{\text{MeasurePreserving}}\left(e, \mathord{\text{count}}, \mathord{\text{count}}\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma measurePreserving_count (e : I ≃ H) : MeasurePreserving e count count
```

## `integral_count_eq_tsum`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 35)**

```lean
lemma integral_count_eq_tsum (f : I → ℂ) : ∫ x, f x ∂count = ∑' x, f x := by
    simpa using! integral_sum_dirac (c := 1) nofun
```

## `tsum_toReal_smul_of_tsum_eq_one`

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 38)**

```lean
lemma tsum_toReal_smul_of_tsum_eq_one {I} {f : I → ℝ≥0∞} (h : ∑' x, f x = 1) (z : ℂ) : ∑' x,
  (f x).toReal • z = z := by
  simp_all [tsum_mul_right, ← Complex.ofReal_tsum, ← tsum_toReal_eq, ENNReal.ne_top_of_tsum_ne_top]
```

## `hasCutoff_of_proper`

> Proper actions have cutoffs.

**Typeclass instance**

Given an instance of $\mathord{\text{MulAction}}\left(H, X\right)$ is available, an instance of $\mathord{\text{MeasurableSMul₂}}\left(H, X\right)$ is available, parameter $\nu$, an instance of $\mathord{@}\mathord{\text{SFinite}}\left(H, \mathord{\text{\_}}, \nu\right)$ is available, an instance of $\mathord{\text{IsMulRightInvariant}}\left(\nu\right)$ is available, an instance of $\mathord{\text{TopologicalSpace}}\left(X\right)$ is available, an instance of $\mathord{\text{SigmaCompactSpace}}\left(X\right)$ is available, an instance of $\mathord{\text{T2Space}}\left(X\right)$ is available, an instance of $\mathord{\text{OpensMeasurableSpace}}\left(X\right)$ is available, an instance of $\mathord{\text{ProperSMul}}\left(H, X\right)$ is available, an instance of $\mathord{\text{IsFiniteMeasureOnCompacts}}\left(\nu\right)$ is available, $\nu$ is nonzero, provide an instance of $\mathord{\text{HasCutoff}}\left(\nu, X\right)$.

$$
\mathord{\text{HasCutoff}}\left(\nu, X\right)
$$

**Lean declaration (line 43)**

```lean
@[to_additive hasAddCutoff_of_proper] instance hasCutoff_of_proper [MulAction H X]
    [MeasurableSMul₂ H X] {ν} [@SFinite H _ ν] [IsMulRightInvariant ν] [TopologicalSpace X]
    [c : SigmaCompactSpace X] [T2Space X] [OpensMeasurableSpace X] [ProperSMul H X]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] : HasCutoff ν X
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{DiscreteTopology}}\left(H\right)$ is available, provide an instance of $\mathord{\text{IsHaarMeasure}}\left(\mathord{@}\mathord{\text{count}}\left(H, \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{IsHaarMeasure}}\left(\mathord{@}\mathord{\text{count}}\left(H, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 56)**

```lean
@[to_additive] instance [DiscreteTopology H] : IsHaarMeasure (@count H _)
```

## `cosetProdEquiv`

> For a subgroup N of G, the bijection (G/N) × N → G sending (q, u) to u times the inverse of
> the chosen representative of the coset q.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 61)**

```lean
noncomputable abbrev cosetProdEquiv : (G ⧸ N) × N ≃ G := by use fun (q, u) ↦ u * q.out⁻¹,
          fun γ ↦ ⟨↑γ⁻¹, _, QuotientGroup.eq.1 ⟦γ⁻¹⟧.out_eq.symm⟩ <;> aesop_cat
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{Γ.subgroupOf}}\left(N\right)\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{Γ.subgroupOf}}\left(N\right)\right)
$$

**Lean declaration (line 64)**

```lean
instance : DiscreteTopology (Γ.subgroupOf N)
```

## `Instance 3`

This declaration is shown in the original Lean. Unsupported symbol ↥.

**Lean declaration (line 67)**

```lean
instance : DiscreteTopology ↥(Γ ⊓ N) := .of_subset ‹_› (by simp)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{Countable}}\left(\Gamma\right)$.

$$
\mathord{\text{Countable}}\left(\Gamma\right)
$$

**Lean declaration (line 74)**

```lean
@[to_additive] instance : Countable Γ
```

## `instSecondCountableTopologySubtypeMem_new`

**Typeclass instance**

provide an instance of $\mathord{\text{SecondCountableTopology}}\left(N\right)$.

$$
\mathord{\text{SecondCountableTopology}}\left(N\right)
$$

**Lean declaration (line 76)**

```lean
instance instSecondCountableTopologySubtypeMem_new
    : SecondCountableTopology N
```

## `locallyCompactSpace_of_isClosed`

**Typeclass instance**

Given an instance of $\mathord{@}\mathord{\text{IsClosed}}\left(X, \mathord{\text{\_}}, N\right)$ is available, provide an instance of $\mathord{\text{LocallyCompactSpace}}\left(N\right)$.

$$
\mathord{\text{LocallyCompactSpace}}\left(N\right)
$$

**Lean declaration (line 79)**

```lean
instance locallyCompactSpace_of_isClosed [hN : @IsClosed X _ N] :
    LocallyCompactSpace N
```

## `hasCutoff_count`

**Typeclass instance**

provide an instance of $\mathord{\text{HasCutoff}}\left(\mathord{@}\mathord{\text{count}}\left(\Gamma, \mathord{\text{\_}}\right), G\right)$.

$$
\mathord{\text{HasCutoff}}\left(\mathord{@}\mathord{\text{count}}\left(\Gamma, \mathord{\text{\_}}\right), G\right)
$$

**Lean declaration (line 82)**

```lean
@[to_additive addCutoff] instance hasCutoff_count : HasCutoff (@count Γ _) G
```

## `quotMeasure_bot`

**Lemma**

$\mathord{\text{Subgroup.qms}}\left(\bot, \mu\right)$ equals $\mu$.

$$
\mathord{\text{Subgroup.qms}}\left(\bot, \mu\right) = \mu
$$

**Lean declaration (line 84)**

```lean
lemma quotMeasure_bot : Subgroup.qms ⊥ μ = μ
```

## `integral_quotMeasure_tsum`

> Unfolding: for a discrete subgroup Γ of a second countable locally compact group G with left
> Haar measure μ and f integrable, g ↦ ∑_{γ∈Γ} f(γg) is integrable on Γ\G, with integral ∫_G f
> dμ.
> 
> Known result: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 92)**

```lean
lemma integral_quotMeasure_tsum {f : G → ℂ} (h : Integrable f μ) :
  Integrable (fun g ↦ ∑' γ : Γ, f (γ * g))
  (Γ.qms μ) ∧ ∫ g, ∑' γ : Γ, f (γ * g) ∂Γ.qms μ = ∫ g, f g ∂μ := by simpa [← integral_count_eq_tsum]
  using! ((measurePreserving_orbitMeasure.fubini h).imp_left (·.integral_prod_left))
```

## `minkowski_pow_le_abs_det`

> Minkowski's bound. If the nonzero vectors of a lattice Λ with basis b in a Euclidean space
> of dimension m ≥ 1 have length at least ρ > 0, then its covolume |det b|, in orthonormal
> coordinates, is at least (ρ/√m)^m.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 100)**

```lean
lemma minkowski_pow_le_abs_det [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Module.Finite ℝ S]
  {ρ : ℝ} (hρ : 0 < ρ) {m} (hm : 0 < m) {o : OrthonormalBasis (Fin m) ℝ S} {b : Basis _ ℝ S}
  (h : ∀ y ∈ span ℤ (.range b), y ≠ 0 → ρ ≤ ‖y‖) : (ρ / √m) ^ m ≤ |det (of (o.repr <| b ·))| := by
  have := @countable_of_Lindelof_of_discrete
  simpa [*, mul_pow, mul_comm, ENNReal.mul_le_mul_iff_right] using!
    (exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (ZSpan.isAddFundamentalDomain'
    (b.map o.toBasis.equivFun) volume) (by simp) (convex_ball 0 (ρ / √m))).mt (by
    simp [← ZSpan.map]; intros
    grw [h, ← o.1.norm_map, PiLp.norm_eq_of_L2, norm_le_pi_norm] <;> simp_all [field])
```

## `weak_transference`

> Weak transference. Let Λ be a subgroup of a Euclidean space of dimension m ≥ 1 whose dual
> has no nonzero vector shorter than ρ > 0. Then Λ has a nonzero vector shorter than 2m / ρ.

**Lemma**

assuming $0$ is less than $\rho$ (denoted by $\mathord{\text{hρ}}$) and For any parameter $y$, if $y$ belongs to $\mathord{\text{dualSubmodule}}\left(\mathord{\text{innerₗ}}\left(E\right), \Lambda\right)$ and $y$ does not equal $0$, then $\rho$ is less than or equal to $\left\lVert y \right\rVert$ (denoted by $h$) and $0$ is less than $\mathord{\text{finrank}}\left(\mathbb{R}, E\right)$ (denoted by $\mathord{\text{hm}}$), There exists parameter $b$ such that $b$ belongs to $\Lambda$ and ($b$ does not equal $0$ and $\left\lVert b \right\rVert$ is less than $\frac{2 \cdot \mathord{\text{finrank}}\left(\mathbb{R}, E\right)}{\rho}$).

$$
\begin{gathered}
\forall\, \mathord{\text{hρ}} : 0 < \rho,\; h : \forall\, y,\quad y \in \mathord{\text{dualSubmodule}}\left(\mathord{\text{innerₗ}}\left(E\right), \Lambda\right) \Longrightarrow y \ne 0 \Longrightarrow \rho \le \left\lVert y \right\rVert,\; \mathord{\text{hm}} : 0 < \mathord{\text{finrank}}\left(\mathbb{R}, E\right), \\
\exists\, b,\quad b \in \Lambda \land b \ne 0 \land \left\lVert b \right\rVert < \frac{2 \cdot \mathord{\text{finrank}}\left(\mathbb{R}, E\right)}{\rho}
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma weak_transference (hρ : 0 < ρ) (h : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖)
    (hm : 0 < finrank ℝ E) : ∃ b ∈ Λ, b ≠ 0 ∧ ‖b‖ < 2 * finrank ℝ E / ρ
```

## `weak_transference_covering_radius`

> Weak transference for the covering radius. Let Λ be a subgroup of a Euclidean space of
> dimension m whose dual has no nonzero vector shorter than ρ > 0. Then every vector u is
> within m² / ρ of Λ.
> 
> Known result: Transference theorem: covering radius of a lattice against the first minimum of its
> dual.

**Lemma**

For any parameter $u$, assuming $0$ is less than $\rho$ (denoted by $\mathord{\text{hρ}}$) and For any parameter $y$, if $y$ belongs to $\mathord{\text{dualSubmodule}}\left(\mathord{\text{innerₗ}}\left(E\right), \Lambda\right)$ and $y$ does not equal $0$, then $\rho$ is less than or equal to $\left\lVert y \right\rVert$ (denoted by $h$), There exists parameter $x$ such that $x$ belongs to $\Lambda$ and $\left\lVert u - x \right\rVert$ is less than or equal to $\frac{\mathord{\text{finrank}}\left(\mathbb{R}, E\right)^{2}}{\rho}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hρ}} : 0 < \rho,\; h : \forall\, y,\quad y \in \mathord{\text{dualSubmodule}}\left(\mathord{\text{innerₗ}}\left(E\right), \Lambda\right) \Longrightarrow y \ne 0 \Longrightarrow \rho \le \left\lVert y \right\rVert,\; u, \\
\exists\, x,\quad x \in \Lambda \land \left\lVert u - x \right\rVert \le \frac{\mathord{\text{finrank}}\left(\mathbb{R}, E\right)^{2}}{\rho}
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma weak_transference_covering_radius (hρ : 0 < ρ) (h : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 →
  ρ ≤ ‖y‖) u : ∃ x ∈ Λ, ‖u - x‖ ≤ finrank ℝ E ^ 2 / ρ
```

## `identDistrib_orbitMeasure_comp`

> Let σ : (H,ν) → (H',ν'), T : (X,μ) → (Y,μ') preserve measure, T(hx) = σ(h)T(x); ν, μ
> s-finite, ν inversion invariant, μ H-invariant, ν, ν' with cutoffs. For measurable
> H'-invariant F, F∘T and F are identically distributed for the quotient measures.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 153)**

```lean
@[to_additive identDistrib_addOrbitMeasure_comp] lemma identDistrib_orbitMeasure_comp [MulAction H
  X] [MeasurableInv H] [MeasurableSMul₂ H X] {ν : Measure H} [@SFinite H _ ν] [ν.IsInvInvariant]
  {μ : MeasureTheory.Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasCutoff ν X]
  [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' μ'} [HasCutoff ν' Y] {σ} (hσ : MeasurePreserving σ ν ν')
  {T} (hT : MeasurePreserving T μ μ') (h : ∀ h x, T (h • x) = (σ h : H') • T x) {F : Y → Z}
  (hi : ∀ (h : H') y, F (h • y) = F y) (hF : Measurable F := by fun_prop) : IdentDistrib (F <|
  T ·) F (orbitMeasure ν μ) (orbitMeasure ν' μ') := (identDistrib_orbitMeasure_of_unfold hσ
  (by simpa [← h] using! hT.comp measurePreserving_orbitMeasure) hF hT.1 hi).symm
```

## `identDistrib_orbitMeasure_mul_right`

> Let H act on a group X, commuting with right multiplication and admitting a cutoff, with ν
> inversion invariant and μ H-invariant and right invariant. For measurable H-invariant F, the
> functions x ↦ F(xg) and F have the same distribution under `orbitMeasure` ν μ.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 168)**

```lean
lemma identDistrib_orbitMeasure_mul_right [Group X] [MeasurableMul₂ X] [IsScalarTower H X X]
    [μ.IsMulRightInvariant] g {F} (hi : ∀ (h : H) y, F (h • y) = (F y : Z)) (hF : Measurable F :=
    by fun_prop) : IdentDistrib (F <| · * g) F (orbitMeasure ν μ) (orbitMeasure ν μ) :=
  identDistrib_orbitMeasure_comp (.id _) (measurePreserving_mul_right ..) (by aesop) hi
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Γ.qms}}\left(\mu\right)\ne 0$.

$$
\mathord{\text{Γ.qms}}\left(\mu\right)\ne 0
$$

**Lean declaration (line 173)**

```lean
@[to_additive ne_addQuot] instance : NeZero (Γ.qms μ)
```

## `isMulRightInvariant_of_finite_covolume`

> A group with a lattice is unimodular: if Γ is discrete in the locally compact second
> countable Hausdorff group G and Γ\G has finite volume for the left Haar measure μ, then μ is
> right invariant.

**Lemma**

For any parameter of type $\mathord{\text{IsFiniteMeasure}}\left(\mathord{\text{Γ.qms}}\left(\mu\right)\right)$ $\mathord{\text{\_}}$, $\mathord{\text{IsMulRightInvariant}}\left(\mu\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{\_}} : \mathord{\text{IsFiniteMeasure}}\left(\mathord{\text{Γ.qms}}\left(\mu\right)\right), \\
\mathord{\text{IsMulRightInvariant}}\left(\mu\right)
\end{gathered}
$$

**Lean declaration (line 179)**

```lean
lemma isMulRightInvariant_of_finite_covolume (_ : IsFiniteMeasure (Γ.qms μ)) :
    IsMulRightInvariant μ
```

## `Instance 6`

**Typeclass instance**

Given an instance of $\mathord{\text{CompactSpace}}\left(G\right)$ is available, provide an instance of $\mathord{\text{IsMulRightInvariant}}\left(\mu\right)$.

$$
\mathord{\text{IsMulRightInvariant}}\left(\mu\right)
$$

**Lean declaration (line 185)**

```lean
instance [CompactSpace G] : IsMulRightInvariant μ
```

## `Instance 7`

**Typeclass instance**

Given an instance of $\mathord{\text{IsMulRightInvariant}}\left(\mu\right)$ is available, provide an instance of $\mathord{\text{IsInvInvariant}}\left(\mu\right)$.

$$
\mathord{\text{IsInvInvariant}}\left(\mu\right)
$$

**Lean declaration (line 188)**

```lean
instance [IsMulRightInvariant μ] : IsInvInvariant μ
```

## `isFiniteMeasure_quotMeasure_of_cocompact`

> A cocompact discrete subgroup has finite covolume: if Γ is discrete in a second countable
> locally compact group G and a compact set meets every orbit Γg, the quotient of Haar measure
> by Γ is finite.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 197)**

```lean
@[to_additive isFiniteMeasure_addOrbitMeasure] lemma isFiniteMeasure_quotMeasure_of_cocompact :
  Γ.Cocpt → IsFiniteMeasure (Γ.qms μ) | ⟨_, c, h⟩ => ⟨by
  grw [← (measurePreserving_orbitMeasure (ν := @count Γ _) (μ := μ).measure_preimage_le _).trans_lt
    c.measure_lt_top, prod_apply_symm (c.measurableSet.preimage (by fun_prop)), lintegral_count,
    ← measure_iUnion_le, iUnion_eq_univ_iff.2 (by simpa)]⟩
```

## `exists_eq_smul_haar`

> On a second countable locally compact group with a Haar measure μ that is also right
> invariant, every s-finite right invariant measure ν is dμ for some d in [0, ∞].

**Lemma**

For any parameter $\nu$, parameter of type $\mathord{\text{ν.IsMulRightInvariant}}$ $\mathord{\text{\_}}$, assuming an instance of $\mathord{\text{μ.IsMulRightInvariant}}$ is available and an instance of $\mathord{\text{SFinite}}\left(\nu\right)$ is available, There exists parameter of type $\mathord{\text{ENNReal}}$ $d$ such that $\nu$ equals $d \cdot \mu$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{μ.IsMulRightInvariant}}\right],\; \nu,\; \left[\mathord{\text{SFinite}}\left(\nu\right)\right],\; \mathord{\text{\_}} : \mathord{\text{ν.IsMulRightInvariant}}, \\
\exists\, d : \mathord{\text{ENNReal}},\quad \nu = d \cdot \mu
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma exists_eq_smul_haar [μ.IsMulRightInvariant] {ν} [SFinite ν] (_ : ν.IsMulRightInvariant) :
  ∃ d : ENNReal, ν = d • μ
```

## Lean context

```lean
open Module Classical ENNReal Matrix MeasureTheory NeZero ProbabilityTheory Set Submodule
  LinearMap.BilinForm MeasureTheory.Measure

variable {I H X G} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

variable [Group H] [MeasurableMul H] [TopologicalSpace H] (Γ N : Subgroup G) [DiscreteTopology Γ]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ] {E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ}

variable {Γ : Subgroup G} [DiscreteTopology Γ] {H X : Type*} {H' Y Z} [MeasurableSpace H]
  [MeasurableSpace X] [MeasurableSpace H'] [MeasurableSpace Y] [MeasurableSpace Z] [Group H]

variable [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X] {ν} [@SFinite H _ ν]
  [ν.IsInvInvariant] {μ : MeasureTheory.Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
  [HasCutoff ν X] in

variable (μ)
```
