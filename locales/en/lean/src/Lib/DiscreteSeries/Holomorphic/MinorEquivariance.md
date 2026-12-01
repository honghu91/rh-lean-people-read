# Mathematical notes on `MinorEquivariance.lean`

Source file `src/Lib/DiscreteSeries/Holomorphic/MinorEquivariance.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Holomorphic discrete series: highest coefficient and reproducing property (known
> result; see Lib.DiscreteSeries.Holomorphic.HolomorphicExtension).
> 
> This file: Sums and products of holomorphic functions; semi-invariance of products of minors.

## `IsHolOfWeight.sum`

**Lemma**

For any parameter $\iota$, $T$, parameter of type $\iota \to \mathord{\text{\_}}$ $f$, parameter of type $\iota \to \mathbb{C}$ $c$, parameter of type $\forall\, i,\quad \mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, f\left(i\right)\right)$ $h$, $\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, \left(\sum_{i \in T} c\left(i\right) \cdot f\left(i, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota, T,\; f : \iota \to \mathord{\text{\_}},\; c : \iota \to \mathbb{C},\; h : \forall\, i,\quad \mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, f\left(i\right)\right), \\
\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, \left(\sum_{i \in T} c\left(i\right) \cdot f\left(i, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma IsHolOfWeight.sum {ι T} {f : ι → _} (c : ι → ℂ) (h : ∀ i, IsHolOfWeight ε o u (f i)) :
  IsHolOfWeight ε o u (∑ i ∈ T, c i * f i ·)
```

## `IsHolOfWeight.mul`

**Lemma**

For any parameter $v$, $F$, $G$, parameter of type $\mathord{\text{o.Injective}}$ $\mathord{\text{ho}}$, if $\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, F\right)$ holds and $\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, v, G\right)$ holds, then $\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u + v, F \cdot G\right)$ holds.

$$
\begin{gathered}
\forall\, v, F, G,\; \mathord{\text{ho}} : \mathord{\text{o.Injective}}, \\
\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, F\right)\;\Longrightarrow \\
\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, v, G\right)\;\Longrightarrow \\
\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u + v, F \cdot G\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma IsHolOfWeight.mul {v F G} (ho : o.Injective) : IsHolOfWeight ε o u F → IsHolOfWeight ε o v G →
  IsHolOfWeight ε o (u + v) (F * G)
```

## `IsKDominant.weightMinors_mul_borel`

**Lemma**

For any parameter of type $\mathord{\text{IsBorelMatrix}}\left(o, b\right)$ $h$, $\mathord{\text{weightMinors}}\left(w, x \cdot b\right)$ equals $\mathord{\text{weightMinors}}\left(w, x\right) \cdot \mathord{\text{diagChar}}\left(w, b\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsBorelMatrix}}\left(o, b\right), \\
\mathord{\text{weightMinors}}\left(w, x \cdot b\right) = \mathord{\text{weightMinors}}\left(w, x\right) \cdot \mathord{\text{diagChar}}\left(w, b\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma IsKDominant.weightMinors_mul_borel (h : IsBorelMatrix o b) : weightMinors w (x * b) =
  weightMinors w x * diagChar w b
```

## `IsKDominant.weightMinors_oppBorel_mul`

**Lemma**

For any parameter of type $\mathord{\text{IsBorelMatrix}}\left(-o, b\right)$ $h$, $\mathord{\text{weightMinors}}\left(w, b \cdot x\right)$ equals $\mathord{\text{diagChar}}\left(w, b\right) \cdot \mathord{\text{weightMinors}}\left(w, x\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsBorelMatrix}}\left(-o, b\right), \\
\mathord{\text{weightMinors}}\left(w, b \cdot x\right) = \mathord{\text{diagChar}}\left(w, b\right) \cdot \mathord{\text{weightMinors}}\left(w, x\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma IsKDominant.weightMinors_oppBorel_mul (h : IsBorelMatrix (-o) b) : weightMinors w (b * x) =
  diagChar w b * weightMinors w x
```

## Lean context

```lean
attribute [fun_prop] analyticAt_fst analyticAt_snd analyticAt_weightMinors
  ContinuousLinearMap.analyticAt

variable {n} [Fintype n] {ε o w} (ho : o.Injective) (hw : IsKDominant ε o w) {x b : Matrix n n ℂ}
  (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε) {Φ : Type} [Fintype Φ] {u : Φ → _}

open Matrix

include ho hw hx hb
```
