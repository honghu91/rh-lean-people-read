# Mathematical notes on `PointClassProduct.lean`

Source file `src/Lib/Cohomology/PointClass/PointClassProduct.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Hodge class of a point of a product is the product of point classes.

## `IsPointSum.cup_pointClass`

> The product of point classes is a point class: over a field k of characteristic 0, if X and
> Y have atlases of dimensions d and 1, then cl(z) × cl(w) = cl(z, w) in Hdg^{d+1}(X × Y) for
> k-points z, w.

**Lemma**

For any parameter $k$, parameter $d$, $X$, $Y$, parameter $z$, assuming $k$ is a field and an instance of $\mathord{\text{CharZero}}\left(k\right)$ is available and an instance of $\mathord{\text{HasAtlas}}\left(d, X\right)$ is available and an instance of $\mathord{\text{HasAtlas}}\left(1, Y\right)$ is available, $\mathord{\text{.map}}\left(\mathord{\text{freeAb.prod}}\left(X, Y\right), \mathord{\text{cup}}\left(\mathord{@}\mathord{\text{exteriorAlg}}\left(k, \mathord{\text{\_}}\right).\mathord{\text{mulPairing}}, \mathord{\text{pointClass}}\left(d, \mathord{\text{z.1}}\right), \mathord{\text{pointClass}}\left(1, \mathord{\text{z.2}}\right), \mathord{\text{add\_comm}}\,\ldots\right)\right)$ equals $\mathord{\text{pointClass}}\left(\mathord{\text{\_}}, z\right)$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{CharZero}}\left(k\right)\right],\; d, X, Y,\; \left[\mathord{\text{HasAtlas}}\left(d, X\right)\right],\; \left[\mathord{\text{HasAtlas}}\left(1, Y\right)\right],\; z, \\
\mathord{\text{.map}}\left(\mathord{\text{freeAb.prod}}\left(X, Y\right), \mathord{\text{cup}}\left(\mathord{@}\mathord{\text{exteriorAlg}}\left(k, \mathord{\text{\_}}\right).\mathord{\text{mulPairing}}, \mathord{\text{pointClass}}\left(d, \mathord{\text{z.1}}\right), \mathord{\text{pointClass}}\left(1, \mathord{\text{z.2}}\right), \mathord{\text{add\_comm}}\,\ldots\right)\right) = \mathord{\text{pointClass}}\left(\mathord{\text{\_}}, z\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma IsPointSum.cup_pointClass {k} [Field k] [CharZero k] {d X Y} [HasAtlas d X] [HasAtlas 1 Y]
  z : .map (freeAb.prod X Y) (cup (@exteriorAlg k _).mulPairing (pointClass d z.1)
  (pointClass 1 z.2) (add_comm ..)) = pointClass _ z
```

## Lean context

```lean
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor relFreeAb Classical

set_option backward.isDefEq.respectTransparency false
```
