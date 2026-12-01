# Mathematical notes on `ModelExistence.lean`

Source file `src/Lib/Shimura/IntegralModel/ModelExistence.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation.
> Here the smooth proper base is a closure of theta values with no moduli property, and the congruence
> relation at good split places is part of the statement. The covers are reduced projective closures
> of tuples of isogenous points, are Galois on points in characteristic zero, and are not claimed
> smooth. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties, 2001,
> III.4; Kottwitz, Points on some Shimura varieties over finite fields, JAMS 5 (1992), §5.
> 
> This file: Integral Kuga-Sato model with Hecke covers and congruence relation exists.

## `exists_model`

> Given a universal family for D over R (`UniversalFamily`), if the level 𝔑 is neat, β = (1 +
> √−d₀)/2 and every safe place is good for D, then for any positive finite number of marked
> points there is a model of level 𝔑 over R (`Model`).
> 
> Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation.

**Lemma**

For any parameter $E$, parameter $\mathord{\text{d₀}}$, parameter $R$, parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, parameter of type $\mathord{\text{UniversalFamily}}\left(D, R\right)$ $U$, parameter of type $\mathord{\text{IsNeat}}\left(\mathord{\text{D.Index}}, \mathord{\text{D.𝔑}}\right)$ $\mathord{\text{hN}}$, parameter of type $\forall\, w,\quad \mathord{\text{IsSafe}}\left(\mathord{\text{D.𝔑}}, w\right) \Longrightarrow \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{w.1}}\right)$ $\mathord{\text{hG}}$, parameter $\nu$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and an instance of $\mathord{\text{HasQuadSubfield}}\left(\mathord{\text{\_}}, E\right)$ is available and $\mathord{\text{D.β}}$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{QuadField.c₀}}\left(\mathord{\text{d₀}}\right)\right)$ (denoted by $\mathord{\text{hβ}}$) and $\nu$ is nonzero, $\mathord{\text{Nonempty}}\left(\mathord{\text{Model}}\left(\mathord{\text{D.Index}}, \mathord{\text{d₀}}, \mathord{\text{D.𝔑}}, \nu, R\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; \mathord{\text{d₀}},\; \left[\mathord{\text{HasQuadSubfield}}\left(\mathord{\text{\_}}, E\right)\right],\; R,\; D : \mathord{\text{PEL}}\left(E\right),\; U : \mathord{\text{UniversalFamily}}\left(D, R\right),\; \mathord{\text{hN}} : \mathord{\text{IsNeat}}\left(\mathord{\text{D.Index}}, \mathord{\text{D.𝔑}}\right),\; \mathord{\text{hβ}} : \mathord{\text{D.β}} = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{QuadField.c₀}}\left(\mathord{\text{d₀}}\right)\right),\; \mathord{\text{hG}} : \forall\, w,\quad \mathord{\text{IsSafe}}\left(\mathord{\text{D.𝔑}}, w\right) \Longrightarrow \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{w.1}}\right),\; \nu,\; \left[\nu\ne 0\right], \\
\mathord{\text{Nonempty}}\left(\mathord{\text{Model}}\left(\mathord{\text{D.Index}}, \mathord{\text{d₀}}, \mathord{\text{D.𝔑}}, \nu, R\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma exists_model {E} [Field E] [CMBase E] {d₀} [HasQuadSubfield _ E]
  {R} {D : PEL E} (U : UniversalFamily D R) (hN : IsNeat D.Index D.𝔑) (hβ : D.β =
  algebraMap _ _ (QuadField.c₀ d₀))
  (hG : ∀ w, IsSafe D.𝔑 w → D.IsGoodAt w.1) ν [NeZero ν] : Nonempty (Model D.Index d₀ D.𝔑 ν R)
```

## Lean context

```lean
open Algebra _root_.RingHom CategoryTheory Classical ReducedClosure UniversalFamily Filter Finset
  Function IsLocalRing NumberField QuotientGroup AlgebraicGeometry.Spec Category

attribute [-simp] sup_of_le_left sup_of_le_right

attribute [local simp] datumPoint_eq_iff ModuliPoint.act ModuliPoint.isLevelIso_iff QuotientGroup.eq
  ratConj mul_assoc
```
