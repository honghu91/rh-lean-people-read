# Mathematical notes on `LongForms.lean`

Source file `src/New/Endgame/LongForms.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).
> 
> This file: Theorem C (`Data.integral_forms_long`: a lower bound for the covolume of the lifts of an
> almost spanning family of small index), and the family given by Theorems A and B.

## `Data.heightLe_volume_ratio_sq`

> If the twists θ_ι satisfy `Data.IsFitFamily`, the family 𝔷(1)²/𝔷(θ_ι)² of squared ratios of
> volumes (`Data.𝔷`) has height (`HeightLe`) at most 2D(2fa log⁴ b − h_main), where D is
> the dimension of the rows and h_main = `Data.mainHeight`.

**Lemma**

For any parameter $\theta$, parameter of type $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ $o$, $\mathord{\text{HeightLe}}\left(2 \cdot \mathord{\text{D.rowDim}} \cdot \left(2 \cdot \left(\mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right) - \mathord{\text{D.mainHeight}}\right), \iota \mapsto \frac{\mathord{\text{D.𝔷}}\left(\left(1 : \mathord{\text{D.MFoldTwist}}\right)\right)^{2}}{\mathord{\text{D.𝔷}}\left(\theta\left(\iota\right)\right)^{2}}\right)$ holds.

$$
\begin{gathered}
\forall\, \theta,\; o : \mathord{\text{D.IsFitFamily}}\left(\theta\right), \\
\mathord{\text{HeightLe}}\left(2 \cdot \mathord{\text{D.rowDim}} \cdot \left(2 \cdot \left(\mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right) - \mathord{\text{D.mainHeight}}\right), \iota \mapsto \frac{\mathord{\text{D.𝔷}}\left(\left(1 : \mathord{\text{D.MFoldTwist}}\right)\right)^{2}}{\mathord{\text{D.𝔷}}\left(\theta\left(\iota\right)\right)^{2}}\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma Data.heightLe_volume_ratio_sq {θ} (o : D.IsFitFamily θ) : HeightLe (2 * D.rowDim *
  (2 * (D.logB * D.budget) - D.mainHeight)) fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2
```

## `Data.heightLe_volume_rows`

> Let y be n ≥ (1 − 4/b²)·dim(rows) independent rows of index ≤ δ whose untwisted lifts have
> squared covolume ≤ e^V at every σ. For twists θ satisfying `Data.IsFitFamily`, the ratios
> 𝔷(θ_ι)/𝔷(1) have height (`HeightLe`) at most V + 2δ + b·dim(rows).

**Lemma**

For any parameter $\theta$, parameter of type $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ $o$, $\mathord{\text{HeightLe}}\left(V + 2 \cdot \delta + \mathord{\text{D.rowDim}} \cdot \mathord{\text{D.b}}, \iota \mapsto \frac{\mathord{\text{D.𝔷}}\left(\theta\left(\iota\right)\right)}{\mathord{\text{D.𝔷}}\left(\left(1 : \mathord{\text{D.MFoldTwist}}\right)\right)}\right)$ holds.

$$
\begin{gathered}
\forall\, \theta,\; o : \mathord{\text{D.IsFitFamily}}\left(\theta\right), \\
\mathord{\text{HeightLe}}\left(V + 2 \cdot \delta + \mathord{\text{D.rowDim}} \cdot \mathord{\text{D.b}}, \iota \mapsto \frac{\mathord{\text{D.𝔷}}\left(\theta\left(\iota\right)\right)}{\mathord{\text{D.𝔷}}\left(\left(1 : \mathord{\text{D.MFoldTwist}}\right)\right)}\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma Data.heightLe_volume_rows {θ} (o : D.IsFitFamily θ) :
    HeightLe (V + 2 * δ + D.rowDim * D.b) fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist)
```

## `Data.integral_forms_long`

> Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at
> most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main
> − 3fa log⁴ b) ≤ V + 2δ.

**Lemma**

$\mathord{\text{D.rowDim}} \cdot \left(\mathord{\text{D.mainHeight}} - 3 \cdot \left(\mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right)\right)$ is less than or equal to $V + 2 \cdot \delta$.

$$
\mathord{\text{D.rowDim}} \cdot \left(\mathord{\text{D.mainHeight}} - 3 \cdot \left(\mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right)\right) \le V + 2 \cdot \delta
$$

**Lean declaration (line 63)**

```lean
lemma Data.integral_forms_long : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
  V + 2 * δ
```

## `Data.exists_family_covolumeSq_le`

> There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²)
> fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa
> log⁴ b)) at all σ ∈ Aut ℂ.

**Lemma**

For any parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, There exists parameter $n$ such that There exists parameter of type $\mathord{\text{Fin}}\left(n\right) \to \mathord{\text{\_}}$ $y$ such that $\mathord{\text{LinearIndependent}}\left(\mathbb{C}, y\right)$ holds and ($\left(1 - \frac{4}{\mathord{\text{D.b}}^{2}}\right) \cdot \mathord{\text{D.rowDim}}$ is less than or equal to $n$ and ((There exists parameter $\delta$ such that $\delta$ is less than or equal to $5 \cdot \mathord{\text{D.rowDim}} \cdot \mathord{\text{log}}\left(1 + \mathord{\text{D.b}}^{2}\right) \cdot \mathord{\text{D.budget}}$ and $\mathord{\text{D.IndexLe}}\left(y, \delta\right)$ holds) and (For any parameter $\sigma$, $\mathord{\text{covolumeSq}}\left(\mathord{\text{D.Θ}}\left(1\right) \circ y, \sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(n \cdot \left(\mathord{\text{D.mainHeight}} - \mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} + \mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right)\right)$))).

$$
\begin{gathered}
\forall\, D : \mathord{\text{Data}}\left(P\right), \\
\exists\, n,\quad \exists\, y : \mathord{\text{Fin}}\left(n\right) \to \mathord{\text{\_}},\quad \mathord{\text{LinearIndependent}}\left(\mathbb{C}, y\right) \land \left(1 - \frac{4}{\mathord{\text{D.b}}^{2}}\right) \cdot \mathord{\text{D.rowDim}} \le n \land \left(\exists\, \delta,\quad \delta \le 5 \cdot \mathord{\text{D.rowDim}} \cdot \mathord{\text{log}}\left(1 + \mathord{\text{D.b}}^{2}\right) \cdot \mathord{\text{D.budget}} \land \mathord{\text{D.IndexLe}}\left(y, \delta\right)\right) \land \left(\forall\, \sigma,\quad \mathord{\text{covolumeSq}}\left(\mathord{\text{D.Θ}}\left(1\right) \circ y, \sigma\right) \le \mathord{\text{exp}}\left(n \cdot \left(\mathord{\text{D.mainHeight}} - \mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} + \mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma Data.exists_family_covolumeSq_le (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget))
```

## Lean context

```lean
open Finset LinearMap Real Submodule LevelPlaces.LevelForm

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

include i hn I hV

omit I hV i hn
```
