# Mathematical notes on `ClassSumBounds.lean`

Source file `src/Lib/Adelic/Hecke/ClassSumBounds.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
> result; see Lib.Adelic.Hecke.ClassMean).
> 
> This file: Class sums stay integral after clearing automorphism orders; triangle inequality for
> their norms.

## `weylGauge_classSum_le_one`

**Lemma**

For any parameter $g$, parameter $e$, $A$, complex number $c$, assuming an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available and For any parameter $x$, $\mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, x\right)\right)$ divides $A$ (denoted by $\mathord{\text{hA}}$) and For any parameter $x$, $\mathord{\text{weylGauge}}\left(\kappa, e, g, c \cdot f\left(x\right)\right)$ is less than or equal to $1$ (denoted by $h$), $\mathord{\text{weylGauge}}\left(\kappa, e, g, \left(A \cdot c\right) \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right)\right)$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, g,\; e, A,\; \left[\mathord{\text{PadicPlace}}\left(p\right)\right],\; \mathord{\text{hA}} : \forall\, x,\quad \mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, x\right)\right) \mid A,\; c\in \mathbb{C},\; h : \forall\, x,\quad \mathord{\text{weylGauge}}\left(\kappa, e, g, c \cdot f\left(x\right)\right) \le 1, \\
\mathord{\text{weylGauge}}\left(\kappa, e, g, \left(A \cdot c\right) \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right)\right) \le 1
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma weylGauge_classSum_le_one g {e A} [PadicPlace p] (hA : ∀ x,
  Nat.card (classAut Γ K x) ∣ A) {c : ℂ} (h : ∀ x, weylGauge κ e g (c • f x) ≤ 1) : weylGauge κ e g
  ((A * c) • classSum Γ K f) ≤ 1
```

## `sqrt_weylNormSq_classSum_le`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 26)**

```lean
lemma sqrt_weylNormSq_classSum_le (σ : ℂ ≃+* ℂ) (h : ∀ x, √(weylNormSq (σ ∘ f x)) ≤
  B) : √(weylNormSq (σ ∘ classSum Γ K f)) ≤ Nat.card (DoubleCosets Γ K) * B := by
  simp [classSum]; grw [sqrt_weylNormSq_sum_le]
  simp [← algebraMap_smul ℂ]; grw [cast_inv_le_one, h]; simp
```

## Lean context

```lean
open NumberField HasFiniteType Nat

variable {E V} [Field E] [CMType E] [Fintype V] {p} [Fact (Nat.Prime p)] {κ : InfinitePlace E → _}
  {G} [Group G] [TopologicalSpace G] {Γ K} [@HasFiniteType G _ Γ K _] {B} {f : G →
  WeylIndex V κ → ℂ}
```
