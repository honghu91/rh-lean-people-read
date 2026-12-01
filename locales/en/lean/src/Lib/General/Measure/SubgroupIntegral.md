# Mathematical notes on `SubgroupIntegral.lean`

Source file `src/Lib/General/Measure/SubgroupIntegral.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
> result; see Lib.Adelic.QuotientMeasure.Unimodular).
> 
> This file: Quotient measure defined by a cutoff weight of mass one on each orbit. Haar integrals
> over subgroups: translation, character orthogonality, sums over finite quotients.

## `Subgroup.Cocpt`

> The subgroup N of G is cocompact: there is a compact C ⊂ G such that every g has a translate
> γg in C with γ ∈ N.

**Definition of the proposition**

There exists parameter $C$ such that $\mathord{\text{IsCompact}}\left(C\right)$ holds and (For any parameter $g$, There exists parameter $\gamma$ such that $\gamma$ belongs to $N$ and $\gamma \cdot g$ belongs to $C$).

$$
\exists\, C,\quad \mathord{\text{IsCompact}}\left(C\right) \land \left(\forall\, g,\quad \exists\, \gamma,\quad \gamma \in N \land \gamma \cdot g \in C\right)
$$

**Lean declaration (line 21)**

```lean
@[to_additive] abbrev Subgroup.Cocpt := ∃ C, IsCompact C ∧ ∀ g, ∃ γ ∈ N, γ * g ∈ C
```

## `Subgroup.FixesLeft`

> The function F on G is left invariant under the subgroup N: F(γg) = F(g) for all γ ∈ N and g
> ∈ G.

**Definition of the proposition**

For any parameter $W$, parameter of type $G \to W$ $F$, For any parameter $\gamma$, if $\gamma$ belongs to $N$, then For any parameter $g$, $F\left(\gamma \cdot g\right)$ equals $F\left(g\right)$.

$$
\begin{gathered}
\forall\, W,\; F : G \to W, \\
\forall\, \gamma, \\
\gamma \in N\;\Longrightarrow \\
\forall\, g, \\
F\left(\gamma \cdot g\right) = F\left(g\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] abbrev Subgroup.FixesLeft {W} (F : G → W) := ∀ γ ∈ N, ∀ g, F (γ * g) = F g
```

## `IsCutoff`

> The property that β: X → [0, ∞] is measurable and ∫_H β(hx) dν(h) = 1 for every x in X.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 28)**

```lean
@[to_additive IsAddCutoff] def IsCutoff β := Measurable β ∧ ∀ x : X, ∫⁻ h, β (h • x) ∂ν = 1
```

## `orbitMeasure`

> The measure βμ on X for a chosen cutoff β of the action of (H, ν); integrating an
> H-invariant function against it gives the integral over H\X.

**Abbreviation**

define $\mathord{\text{orbitMeasure}}$ as $\mathord{\text{μ.withDensity}}\left(\mathord{\text{Classical.epsilon}}\left(\mathord{\text{IsCutoff}}\left(\nu\right)\right)\right)$.

$$
\mathord{\text{orbitMeasure}} = \mathord{\text{μ.withDensity}}\left(\mathord{\text{Classical.epsilon}}\left(\mathord{\text{IsCutoff}}\left(\nu\right)\right)\right)
$$

**Lean declaration (line 32)**

```lean
@[to_additive addOrbitMeasure] noncomputable abbrev orbitMeasure :=
  μ.withDensity (Classical.epsilon (IsCutoff ν))
```

## `HasCutoff`

> The hypothesis that the action of H, with measure ν, on X admits a cutoff: a measurable
> weight with integral one over each orbit.

**Abbreviation**

Given parameter $X$, an instance of $\mathord{\text{MeasurableSpace}}\left(X\right)$ is available, an instance of $\mathord{\text{SMul}}\left(H, X\right)$ is available, define $\mathord{\text{HasCutoff}}\left(X\right)$ as $\mathord{\text{Fact}}\left(\exists\, \beta,\quad \mathord{\text{IsCutoff}}\left(\left(X := X\right), \nu, \beta\right)\right)$.

$$
\mathord{\text{HasCutoff}}\left(X\right) = \mathord{\text{Fact}}\left(\exists\, \beta,\quad \mathord{\text{IsCutoff}}\left(\left(X := X\right), \nu, \beta\right)\right)
$$

**Lean declaration (line 37)**

```lean
@[to_additive HasAddCutoff] abbrev HasCutoff X [MeasurableSpace X] [SMul H X] := Fact
    (∃ β, IsCutoff (X := X) ν β)
```

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 40)**

```lean
@[to_additive] instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance
```

## `Instance 2`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 42)**

```lean
@[to_additive] instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance
```

## `Subgroup.qms`

> The measure `orbitMeasure` on G for counting measure on the subgroup N and μ on G: μ weighted by
> a chosen cutoff, computing integrals over N\G.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 46)**

```lean
@[to_additive] noncomputable abbrev Subgroup.qms [MeasurableSpace G]
    (μ : Measure G := by volume_tac) := orbitMeasure (@Measure.count N _) μ
```

## `setIntegral_add_mem`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 53)**

```lean
lemma setIntegral_add_mem (F : V → X) {m} : m ∈ M → ∫ x in M, F (m + x) ∂ν = ∫ x in M, F x ∂ν := by
    simp_all [← (measurePreserving_add_left ..).setIntegral_image_emb
  (measurableEmbedding_addLeft m), preimage, add_mem_cancel_left]
```

## `setIntegral_char`

> Orthogonality of characters: let ν be a translation-invariant Borel measure on V, M an open
> subgroup, and χ(x+y) = χ(x)χ(y) for all x, y in V. Then ∫_M χ dν is ν(M) (read as 0 if
> infinite) if χ = 1 on M, and 0 otherwise.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 60)**

```lean
lemma setIntegral_char (ho : @IsOpen V _ M) {χ : V → ℂ} (h : ∀ x y, χ (x + y) = χ x * χ y) :
    ∫ x in M, χ x ∂ν = ite (∀ x ∈ M, χ x = 1) ↑(ν.real M) 0 := by
  split; simp [setIntegral_congr_fun ho.measurableSet ‹_›]; by_contra
  simp_all [← mul_eq_right₀ this, ← integral_const_mul, ← h, setIntegral_add_mem]
```

## `setIntegral_eq_finsum`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 65)**

```lean
lemma setIntegral_eq_finsum [IsFiniteMeasureOnCompacts ν] [CompleteSpace X] [T2Space V] (hc :
    @IsCompact V _ M) (hL : @IsOpen V _ L) {F : V → X} (hF : ∀ x y : M, -x.1 + y ∈ L → F y = F x) :
    ∫ x in M, F x ∂ν = ν.real (L ∩ M) • ∑ᶠ q : M ⧸ L.addSubgroupOf M, F q.out := by
  have := fintypeOfIndexNeZero (hc.relIndex_ne_zero_add hL)
  rw [setIntegral_congr_fun hc.measurableSet, integral_finsetSum]
  simpa [Finset.smul_sum, hL.measurableSet] using this.sum_congr _ _
    fun q ↦ setIntegral_add_mem (indicator L fun _ ↦ F q.out) (-q.out).2
  all_goals intro x h
  exact (integrableOn_const hc.measure_ne_top).indicator (measurable_const_add _ hL.measurableSet)
  have := (@QuotientAddGroup.eq _ _ (L.addSubgroupOf M) · ⟨x, h⟩ |>.symm)
  simp_all [indicator, mem_addSubgroupOf, ← hF _ ⟨x, h⟩]
```

## Lean context

```lean
open AddSubgroup MeasureTheory Set

attribute [simp] lintegral_count withDensity_smul_measure ENNReal.tsum_prod' ENNReal.tsum_mul_left
  ENNReal.tsum_mul_right

variable {H X G} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H) (μ : Measure X)
  [Group G] (N : Subgroup G) [TopologicalSpace G]

variable {V} {X : Type*} [AddCommGroup V] [MeasurableSpace V] {ν : Measure V} [ν.IsAddLeftInvariant]
  {M L : AddSubgroup V} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [BorelSpace V]
```
