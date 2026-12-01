# Mathematical notes on `PeriodicMean.lean`

Source file `src/Lib/Adelic/QuotientMeasure/PeriodicMean.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
> result; see Lib.Adelic.QuotientMeasure.Unimodular).
> 
> This file: Haar mean of periodic functions on a compact quotient; invariance, iteration, change of
> group.

## `IsContPeriodic`

> The property that a function F on a topological abelian group B is continuous and satisfies
> F(γ+x)=F(x) for all γ in the subgroup B₀ and all x.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 17)**

```lean
def IsContPeriodic := Continuous F ∧ ∀ᵉ (γ ∈ B₀) (x), F (γ + x) = F x
```

## `IsDualFamily.quotMeasurableSpace`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 19)**

```lean
scoped instance IsDualFamily.quotMeasurableSpace : MeasurableSpace (B ⧸ B₀) := borel _
```

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 23)**

```lean
instance : BorelSpace (B ⧸ B₀) := ⟨rfl⟩
```

## `Instance 2`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 25)**

```lean
instance : @IsProbabilityMeasure (B ⧸ B₀) _ (.addHaarMeasure ⊤) := ⟨Measure.addHaarMeasure_self⟩
```

## `quotMean`

> For a subgroup B₀ with B/B₀ compact and F : B → ℂ, the integral of F at chosen coset
> representatives against the Haar probability measure of B/B₀.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 29)**

```lean
noncomputable def quotMean := ∫ q : B ⧸ B₀, F q.out ∂.addHaarMeasure ⊤
```

## `norm_quotMean_le`

**Lemma**

For any parameter $F$, $C$, assuming For any parameter $x$, $\left\lVert F\left(x\right) \right\rVert$ is less than or equal to $C$ (denoted by $h$), $\left\lVert \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, F\right) \right\rVert$ is less than or equal to $C$.

$$
\begin{gathered}
\forall\, F, C,\; h : \forall\, x,\quad \left\lVert F\left(x\right) \right\rVert \le C, \\
\left\lVert \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, F\right) \right\rVert \le C
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma norm_quotMean_le {F C} (h : ∀ x, ‖F x‖ ≤ C) : ‖quotMean B₀ F‖ ≤ C
```

## `quotMean_const_mul`

**Lemma**

For any parameter $c$, $F$, $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \left(c \cdot F\left(\mathord{\cdot}\right)\right)\right)$ equals $c \cdot \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, F\right)$.

$$
\begin{gathered}
\forall\, c, F, \\
\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \left(c \cdot F\left(\mathord{\cdot}\right)\right)\right) = c \cdot \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, F\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
@[simp] lemma quotMean_const_mul c F : quotMean B₀ (c * F ·) = c * quotMean B₀ F
```

## `quotMean_const`

**Lemma**

For any parameter $c$, $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \mathord{\text{\_}} \mapsto c\right)$ equals $c$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \mathord{\text{\_}} \mapsto c\right) = c
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
@[simp] lemma quotMean_const c : quotMean B₀ (fun _ ↦ c) = c
```

## `IsContPeriodic.apply_out_mk`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 44)**

```lean
lemma IsContPeriodic.apply_out_mk x : F (mk x : B ⧸ B₀).out =
  F x := by grind [mk_out_eq_add B₀ x, add_comm, IsContPeriodic]
```

## `IsContPeriodic.continuous_out`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 48)**

```lean
lemma IsContPeriodic.continuous_out : Continuous (F ·.out : B ⧸ B₀ → ℂ) :=
  ⟨(funext h.apply_out_mk ▸ h.1).1⟩
```

## `IsContPeriodic.integrable_out`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 51)**

```lean
lemma IsContPeriodic.integrable_out : Integrable (F ·.out : B ⧸ B₀ → ℂ) (.addHaarMeasure ⊤) :=
  h.continuous_out.integrable_of_hasCompactSupport (.of_compactSpace _)
```

## `quotMean_translate`

**Lemma**

For any parameter $a$, $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \left(F \mathbin{<\!|} \mathord{\cdot} + a\right)\right)$ equals $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, F\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \left(F \mathbin{<\!|} \mathord{\cdot} + a\right)\right) = \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, F\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma quotMean_translate a : quotMean B₀ (F <| · + a) = quotMean B₀ F
```

## `quotMean_quotMean`

> Let φ: A → B, φ′: A′ → B be continuous homomorphisms sending A₀, A₁ into B₀, with φ(A) +
> φ′(A′) = B, quotients compact, A second countable. For continuous B₀-periodic F, the
> iterated mean of F(φa + φ′a′) over A′/A₁, then A/A₀, is the mean of F over B/B₀.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 60)**

```lean
lemma quotMean_quotMean [SecondCountableTopology A] {A'} [AddCommGroup A'] [TopologicalSpace A']
  [IsTopologicalAddGroup A'] A₁ [CompactSpace (_ ⧸ A₁)] (φ : A × A' →+ B) (hφ : Continuous φ) (h₀ :
  ∀ a ∈ A₀, ∀ b ∈ A₁, φ (a, b) ∈ B₀) (hs : Surjective φ) :
  quotMean A₀ (fun a ↦ quotMean A₁ (F <| φ ⟨a, ·⟩)) = quotMean B₀ F := by
  let T := (map (.prod ..) _ φ fun _ k ↦ h₀ _ k.1 _ k.2).comp (prodAddEquiv ..).symm.toAddMonoidHom
  simpa [quotMean, ← h.apply_out_mk, show ∀ x, φ x = T (x.1, x.2) by tauto] using!
    ((T.measurePreserving
  ((isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1 (continuous_mk.comp
  hφ)) ((mk_surjective.comp hs).of_comp (g := .map mk mk)) (by simp)).fubini h.integrable_out).2
```

## `quotMean_comp`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 70)**

```lean
lemma quotMean_comp (h₀ : ∀ a ∈ A₀, φ a ∈ B₀) (hs : Surjective φ) (hφ : Continuous φ := by
    simp; fun_prop) : quotMean A₀ (F <| φ ·) = quotMean B₀ F := by simp [← quotMean_quotMean (A :=
  Unit) ⊤ h _ (φ.comp (.snd ..)) hφ.snd' (fun _ _ ↦ h₀) (by aesop_cat)]
```

## Lean context

```lean
variable {B A} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] (B₀ : AddSubgroup B)
  [CompactSpace (B ⧸ B₀)] (F : B → ℂ) [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] (A₀ : AddSubgroup A) [CompactSpace (A ⧸ A₀)] (φ : A →+ B)

open IsDualFamily MeasureTheory QuotientAddGroup Function

variable {B₀ F} (h : IsContPeriodic B₀ F)

include h

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
```
