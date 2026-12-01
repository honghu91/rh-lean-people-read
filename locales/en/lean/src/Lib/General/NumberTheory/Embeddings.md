# Mathematical notes on `Embeddings.lean`

Source file `src/Lib/General/NumberTheory/Embeddings.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Complex embeddings of a totally complex field come in conjugate pairs.

## `conjugate_ne_self`

**Lemma**

For any parameter $\sigma$, $\mathord{@}\mathord{\text{conjugate}}\left(E, \mathord{\text{\_}}, \sigma\right)$ does not equal $\sigma$.

$$
\begin{gathered}
\forall\, \sigma, \\
\mathord{@}\mathord{\text{conjugate}}\left(E, \mathord{\text{\_}}, \sigma\right) \ne \sigma
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
@[simp, grind] lemma conjugate_ne_self σ : @conjugate E _ σ ≠ σ
```

## `prod_embeddings_eq_prod_pairs`

**Lemma**

For any parameter $M$, parameter of type $\left(E \mathbin{\text{→+*}} \mathbb{C}\right) \to M$ $F$, assuming an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available and an instance of $\mathord{\text{CommMonoid}}\left(M\right)$ is available, $\prod_{\sigma} F\left(\sigma\right)$ equals $\prod_{v} F\left(\Phi\left(v\right)\right) \cdot F\left(\mathord{\text{conjugate}}\left(\Phi\left(v\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField}}\left(E\right)\right],\; \left[\mathord{\text{PlaceEmbedding}}\left(E\right)\right],\; M,\; \left[\mathord{\text{CommMonoid}}\left(M\right)\right],\; F : \left(E \mathbin{\text{→+*}} \mathbb{C}\right) \to M, \\
\prod_{\sigma} F\left(\sigma\right) = \prod_{v} F\left(\Phi\left(v\right)\right) \cdot F\left(\mathord{\text{conjugate}}\left(\Phi\left(v\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
@[to_additive] lemma prod_embeddings_eq_prod_pairs [NumberField E]
  [PlaceEmbedding E] {M} [CommMonoid M] (F : (E →+* ℂ) → M) : ∏ σ, F σ = ∏ v, F (Φ v) * F (conjugate
  (Φ v))
```

## `roots_map_conjugate`

**Lemma**

For any parameter of type $E\left[X\right]$ $P$, parameter $\sigma$, $\mathord{\text{P.map}}\left(\mathord{\text{conjugate}}\left(\sigma\right)\right).\mathord{\text{roots}}$ equals $\mathord{\text{P.map}}\left(\sigma\right).\mathord{\text{roots.map}}\left(\mathord{\text{star}}\right)$.

$$
\begin{gathered}
\forall\, P : E\left[X\right],\; \sigma, \\
\mathord{\text{P.map}}\left(\mathord{\text{conjugate}}\left(\sigma\right)\right).\mathord{\text{roots}} = \mathord{\text{P.map}}\left(\sigma\right).\mathord{\text{roots.map}}\left(\mathord{\text{star}}\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma roots_map_conjugate (P : E[X]) σ : (P.map (conjugate σ)).roots = (P.map σ).roots.map star
```

## Lean context

```lean
open NumberField Polynomial ComplexEmbedding InfinitePlace Finset IsTotallyComplex

variable {E} [Field E] [IsTotallyComplex E]

omit [IsTotallyComplex E] in
```
