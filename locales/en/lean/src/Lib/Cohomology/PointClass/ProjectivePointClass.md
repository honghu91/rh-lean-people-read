# Mathematical notes on `ProjectivePointClass.lean`

Source file `src/Lib/Cohomology/PointClass/ProjectivePointClass.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Hodge–Tate map does not kill the class of a point of projective space.

## `projSpace.hodgeTateMap_pointClass_ne_zero`

> For a field k with an embedding in Q̄_p and any k-point z of projective d-space
> `projSpace`, the Hodge–Tate map of weight d does not kill the class cl(z) ∈ Hdg^d.
> 
> Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.

**Lemma**

For any parameter $p$, $k$, parameter $d$, parameter $z$, assuming $k$ is a field and an instance of $\mathord{\text{EmbeddedInQpBar}}\left(p, k\right)$ is available, $\mathord{\text{hodgeTateMap}}\left(d, \mathord{\text{pointClass}}\left(\left(X := \mathord{\text{projSpace}}\left(k, d\right)\right), d, z\right)\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, p, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{EmbeddedInQpBar}}\left(p, k\right)\right],\; d,\; z, \\
\mathord{\text{hodgeTateMap}}\left(d, \mathord{\text{pointClass}}\left(\left(X := \mathord{\text{projSpace}}\left(k, d\right)\right), d, z\right)\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma projSpace.hodgeTateMap_pointClass_ne_zero {p k} [Field k] [EmbeddedInQpBar p k] {d} z :
  hodgeTateMap d (pointClass (X := projSpace k d) d z) ≠ 0
```

## Lean context

```lean
open CategoryTheory Finset CartesianMonoidalCategory CommAlgCat Fin Polynomial

set_option backward.isDefEq.respectTransparency false

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
```
