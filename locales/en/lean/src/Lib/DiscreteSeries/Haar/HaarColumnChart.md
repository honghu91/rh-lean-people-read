# Mathematical notes on `HaarColumnChart.lean`

Source file `src/Lib/DiscreteSeries/Haar/HaarColumnChart.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
> (known result; see Lib.DiscreteSeries.Haar.RegularRepL2).
> 
> This file: Splitting a skew matrix into one column and block; Jacobian of column chart.

## `Haar.val_ne_and_ne_val`

**Lemma**

For any parameter of type $\mathord{\text{Subtype}}\left(\left(\mathord{\cdot} \ne \mathord{\text{k₀}}\right)\right)$ $i$, $i$ does not equal $\mathord{\text{k₀}}$ and $\mathord{\text{k₀}}$ does not equal $i$.

$$
\begin{gathered}
\forall\, i : \mathord{\text{Subtype}}\left(\left(\mathord{\cdot} \ne \mathord{\text{k₀}}\right)\right), \\
i \ne \mathord{\text{k₀}} \land \mathord{\text{k₀}} \ne i
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
@[scoped simp] lemma Haar.val_ne_and_ne_val (i : Subtype (· ≠ k₀)) : i ≠ k₀ ∧ k₀ ≠ i
```

## `skewColumnEquiv`

> A volume-preserving real linear homeomorphism onto real n×n matrices, inverse to y ↦
> ((y_{k₀k₀}, column k₀ of `skewOfReal` y without its diagonal entry), block of y off k₀).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 18)**

```lean
noncomputable def skewColumnEquiv := (HasGaussianIntegral.exists_measurePreserving_equiv ⟨⟨fun y ↦
  ((y k₀ k₀, (skewOfReal y ·.1 k₀ : Subtype (· ≠ k₀) → ℂ)),
  y.toBlock (· ≠ k₀) (· ≠ k₀)), by aesop⟩, by aesop⟩ (by simp [add_assoc, skewOfReal,
  div_pow, sum_eq_add_sum_subtype_ne _ k₀, ← Finset.sum_add_distrib, RCLike.norm_sq_eq_def]; grind)
  (by simp [finrank_matrix]; zify [@card_pos _ _ ⟨k₀⟩]; lia)).choose.toContinuousLinearEquiv
```

## `skewColumnEquiv_spec`

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}\right)\right)$ holds and (For any parameter $y$, $\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}\right).\mathord{\text{symm}}\left(y\right)$ equals $\left(\left(y\left(\mathord{\text{k₀}}, \mathord{\text{k₀}}\right), \left(\mathord{\text{skewOfReal}}\left(y, \mathord{\cdot}.1, \mathord{\text{k₀}}\right)\right)\right), \mathord{\text{y.toBlock}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$).

$$
\mathord{\text{MeasurePreserving}}\left(\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}\right)\right) \land \left(\forall\, y,\quad \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}\right).\mathord{\text{symm}}\left(y\right) = \left(\left(y\left(\mathord{\text{k₀}}, \mathord{\text{k₀}}\right), \left(\mathord{\text{skewOfReal}}\left(y, \mathord{\cdot}.1, \mathord{\text{k₀}}\right)\right)\right), \mathord{\text{y.toBlock}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 24)**

```lean
@[simp] lemma skewColumnEquiv_spec : MeasurePreserving (skewColumnEquiv k₀) ∧ ∀ y, (skewColumnEquiv
  k₀).symm y = ((y k₀ k₀, (skewOfReal y ·.1 k₀)), y.toBlock _ _)
```

## `skewOfReal_skewColumnEquiv`

**Lemma**

For any parameter $p$, $\mathord{\text{letI}}\left(S\right)$ holds.

$$
\begin{gathered}
\forall\, p, \\
\mathord{\text{letI}}\left(S\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
@[simp] lemma skewOfReal_skewColumnEquiv : ∀ p, letI S
```

## `cayleyChart_col_injective`

> For J = 1, the map sending θ to the k₀-th column of the Cayley chart at the point
> `skewColumnEquiv` k₀ (θ, 0), whose coordinate submatrix off k₀ vanishes, is injective.

**Lemma**

$\left(\theta \mapsto \mathord{\text{cayleyChart}}\left(1, \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}, \left(\theta, 0\right)\right)\right).1.1.\mathord{\text{col}}\left(\mathord{\text{k₀}}\right)\right).\mathord{\text{Injective}}$ holds.

$$
\left(\theta \mapsto \mathord{\text{cayleyChart}}\left(1, \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}, \left(\theta, 0\right)\right)\right).1.1.\mathord{\text{col}}\left(\mathord{\text{k₀}}\right)\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 34)**

```lean
lemma cayleyChart_col_injective :
  (fun θ ↦ (cayleyChart 1 (skewColumnEquiv k₀ (θ, 0))).1.1.col k₀).Injective
```

## `abs_det_logDerivU_col_eq_cayleyDensity`

> For the family θ ↦ Cayley chart of U(n) at `skewColumnEquiv` k₀ (θ,0), the form g⁻¹dg read in
> the column coordinates has absolute determinant the Cayley weight `cayleyDensity` (J = 1) at that
> point.

**Lemma**

For any parameter $\theta$, $\left\lvert \left(\mathord{\text{fst}}\,\ldots \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{\_}}\right).\mathord{\text{symm.1.1}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewCoords}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{logDerivU}}, \mathord{\text{cayleyChart}}\left(1\right), \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}, \left(\theta, 0\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}\right).1.1\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{inl}}\,\ldots\right)\right).\mathord{\text{det}} \right\rvert$ equals $\mathord{\text{cayleyDensity}}\left(1, \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{\_}}, \left(\theta, 0\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \theta, \\
\left\lvert \left(\mathord{\text{fst}}\,\ldots \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{\_}}\right).\mathord{\text{symm.1.1}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewCoords}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{logDerivU}}, \mathord{\text{cayleyChart}}\left(1\right), \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}, \left(\theta, 0\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewColumnEquiv}}\left(\mathord{\text{k₀}}\right).1.1\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{inl}}\,\ldots\right)\right).\mathord{\text{det}} \right\rvert = \mathord{\text{cayleyDensity}}\left(1, \mathord{\text{skewColumnEquiv}}\left(\mathord{\text{\_}}, \left(\theta, 0\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma abs_det_logDerivU_col_eq_cayleyDensity θ : |(fst .. ∘ₗ (skewColumnEquiv _).symm.1.1 ∘ₗ
  skewCoords ∘ₗ logDerivU (cayleyChart 1) (skewColumnEquiv k₀ (θ, 0)) ∘ₗ
  (skewColumnEquiv k₀).1.1 ∘ₗ inl ..).det| = cayleyDensity 1 (skewColumnEquiv _ (θ, 0))
```

## Lean context

```lean
open Haar Matrix MeasureTheory Complex Fintype Module LinearMap Norms.L2Operator MatMul

variable {n} [Fintype n] (k₀ : n)

set_option synthInstance.maxSize 999

omit [Fintype n] in
```
