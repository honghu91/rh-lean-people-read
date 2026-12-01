# Mathematical notes on `DisjointUnions.lean`

Source file `src/Lib/General/Algebra/DisjointUnions.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).

## `H.sigma_bijective`

> Cohomology turns disjoint unions into products: the map H^n(∐ X_i, F) → ∏ H^n(X_i, F) given
> by pull-back along the inclusions is bijective.

**Lemma**

For any parameter $C$, parameter $\iota$, parameter $X$, $F$, $n$, assuming an instance of $\mathord{\text{Category}}\left(C\right)$ is available, $\mathord{\text{Bijective}}\left(x, i \mapsto \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{@}\mathord{\text{sigma.ι}}\left(C, \mathord{\text{\_}}, \iota, X, i\right)\right), n, x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, C,\; \left[\mathord{\text{Category}}\left(C\right)\right],\; \iota,\; X, F, n, \\
\mathord{\text{Bijective}}\left(x, i \mapsto \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{@}\mathord{\text{sigma.ι}}\left(C, \mathord{\text{\_}}, \iota, X, i\right)\right), n, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 9)**

```lean
lemma H.sigma_bijective {C} [Category C] {ι} X F n :
    Bijective fun x i ↦ map F (freeAb.map (@sigma.ι C _ ι X i)) n x
```

## Lean context

```lean
open CategoryTheory Abelian.Ext Function Comparison LongExactSeq ShortComplex
```
