# Mathematical notes on `ClassCountBound.lean`

Source file `src/New/Core/ClassCountBound.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
> theorems (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: Crude explicit bound for the class number of the standard unimodular hermitian genus.

## `Space.card_classes_le`

> If N is a nonzero natural number in the different of E and f is the number of infinite
> places, then the standard definite hermitian space of rank n has at most (1 + 2(6N(fn)²)³)^{4fn²}
> classes Γ\G_f/K, K = `Kf` the stabiliser of the standard lattice.

**Lemma**

For any parameter $E$, parameter $N$, parameter $n$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $N$ is nonzero and $\uparrow N$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right)$ (denoted by $h$) and $n$ is a finite type, $\mathord{\text{.card}}\left(\mathord{\text{StdClasses}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)\right)$ is less than or equal to $\left(1 + 2 \cdot \mathord{\text{shortBasisConst}}\left(E, n, N\right)^{3}\right)^{4 \cdot \mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)^{2}}$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; N,\; \left[N\ne 0\right],\; h : \uparrow N \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right),\; n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right], \\
\mathord{\text{.card}}\left(\mathord{\text{StdClasses}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)\right) \le \left(1 + 2 \cdot \mathord{\text{shortBasisConst}}\left(E, n, N\right)^{3}\right)^{4 \cdot \mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)^{2}}
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma Space.card_classes_le {E} [Field E] [CMType E] {N}
    [NeZero N] (h : ↑N ∈ differentIdeal ℤ (𝓞 E)) {n} [Fintype n] : .card (StdClasses
    (Kf E n)) ≤ (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * numInfPlaces E * card n ^ 2)
```

## Lean context

```lean
open NumberField Matrix Fintype DoubleCoset Units
```
