# Mathematical notes on `ProperAtlas.lean`

Source file `src/Lib/General/Geometry/ProperAtlas.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Primitive comparison theorem and period isomorphism (known result; see
> Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).
> 
> This file: Smooth proper schemes are separated functors with finite étale atlases and affine
> covers.

## `isOpenSub_of_landsIn`

**Lemma**

For any parameter $Z$, parameter of type $\forall\, A,\quad \mathord{@}\mathord{\text{PointsIn}}\left(k, \mathord{\text{\_}}, R, \mathord{\text{\_}}, W, A\right) \Longrightarrow \left(\mathord{\text{Spec}}\left(\left\langle A \right\rangle\right) \longrightarrow Z\right)$ $t$, parameter $V$, parameter $U$, assuming For any parameter $A$, $B$, $\varphi$, $x$, $\mathord{@}t\left(B, \mathord{\text{.map}}\left(\varphi, x\right)\right)$ equals $\mathord{\text{specMap}}\left(\mathord{\text{φ.hom}}\right) \gg \mathord{@}t\left(A, x\right)$ (denoted by $\mathord{\text{ht}}$) and For any parameter $A$, $x$, $x$ belongs to $U\left(A\right)$ if and only if $\mathord{\text{LandsIn}}\left(t\left(x\right), V\right)$ holds (denoted by $h$), $\mathord{\text{IsOpenSub}}\left(U\right)$ holds.

$$
\begin{gathered}
\forall\, Z,\; t : \forall\, A,\quad \mathord{@}\mathord{\text{PointsIn}}\left(k, \mathord{\text{\_}}, R, \mathord{\text{\_}}, W, A\right) \Longrightarrow \left(\mathord{\text{Spec}}\left(\left\langle A \right\rangle\right) \longrightarrow Z\right),\; \mathord{\text{ht}} : \forall\, A, B, \varphi, x,\quad \mathord{@}t\left(B, \mathord{\text{.map}}\left(\varphi, x\right)\right) = \mathord{\text{specMap}}\left(\mathord{\text{φ.hom}}\right) \gg \mathord{@}t\left(A, x\right),\; V,\; U,\; h : \forall\, A, x,\quad x \in U\left(A\right) \iff \mathord{\text{LandsIn}}\left(t\left(x\right), V\right), \\
\mathord{\text{IsOpenSub}}\left(U\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma isOpenSub_of_landsIn {Z} (t : ∀ {A}, @PointsIn k _ R _ W A → (Spec ⟨A⟩ ⟶ Z)) (ht : ∀ A B φ x,
  @t B (.map φ x) = specMap φ.hom ≫ @t A x) {V} U (h : ∀ A x, x ∈ U A ↔ LandsIn (t x) V) : IsOpenSub
  U
```

## `isSepFunctor_algPoints`

**Typeclass instance**

Given an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)$ is available, provide an instance of $\mathord{\text{IsSepFunctor}}\left(\mathord{\text{algPointsOf}}\left(k, R, W\right)\right)$.

$$
\mathord{\text{IsSepFunctor}}\left(\mathord{\text{algPointsOf}}\left(k, R, W\right)\right)
$$

**Lean declaration (line 26)**

```lean
instance isSepFunctor_algPoints [IsProper W.hom] : IsSepFunctor (algPointsOf k R W)
```

## `hasAtlas_algPoints`

> If W is proper over Spec R and its base change to the R-algebra k is smooth of relative
> dimension d, then the functor of points of W on k-algebras has an atlas of dimension d.

**Lemma**

For any parameter $d$, assuming an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)$ is available and an instance of $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{snd}}\left(\mathord{\text{W.hom}}, \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\left(R, k\right)\right)\right)\right)$ is available, $\mathord{\text{HasAtlas}}\left(d, \mathord{\text{algPointsOf}}\left(k, R, W\right)\right)$ holds.

$$
\begin{gathered}
\forall\, d,\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)\right],\; \left[h : \mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{snd}}\left(\mathord{\text{W.hom}}, \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\left(R, k\right)\right)\right)\right)\right], \\
\mathord{\text{HasAtlas}}\left(d, \mathord{\text{algPointsOf}}\left(k, R, W\right)\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma hasAtlas_algPoints d [IsProper W.hom] [h : SmoothOfRelativeDimension d (snd
    W.hom (specMap (algebraMap R k)))] : HasAtlas d (algPointsOf k R W)
```

## `isAffinelyCovered_algPoints`

> If every ring ι(c) satisfies `IsComparableRing`, the points of a proper R-scheme W on these
> rings are the restriction of a separated functor onto which the points of one affine scheme
> surject at every ι(c) (`IsAffinelyCovered`).

**Lemma**

For any parameter $C$, parameter of type $C \mathbin{\text{⥤}} \mathord{\text{CommAlg}}\left(k\right)$ $\iota$, parameter of type $\forall\, c,\quad \mathord{\text{IsComparableRing}}\left(\mathord{@}\mathord{\text{id}}\left(\iota\left(c\right)\right)\right)$ $h$, parameter $W$, assuming an instance of $\mathord{\text{Category}}\left(C\right)$ is available and an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)$ is available, $\mathord{\text{IsAffinelyCovered}}\left(\iota, \mathord{\text{algPointsOf}}\left(k, R, W\right)\right)$ holds.

$$
\begin{gathered}
\forall\, C,\; \left[\mathord{\text{Category}}\left(C\right)\right],\; \iota : C \mathbin{\text{⥤}} \mathord{\text{CommAlg}}\left(k\right),\; h : \forall\, c,\quad \mathord{\text{IsComparableRing}}\left(\mathord{@}\mathord{\text{id}}\left(\iota\left(c\right)\right)\right),\; W,\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)\right], \\
\mathord{\text{IsAffinelyCovered}}\left(\iota, \mathord{\text{algPointsOf}}\left(k, R, W\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma isAffinelyCovered_algPoints {C} [Category C] {ι : C ⥤ CommAlg k} (h : ∀ c,
  IsComparableRing (@id (ι c))) W [IsProper W.hom] : IsAffinelyCovered ι (algPointsOf k R W)
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry Limits PrimeSpectrum Spec pullback Over Category RingHom
  CommAlgCat HasRingHomProperty ULift

variable {k} [CommRing k] {R : CommRingCat} [Algebra R k] {W}

attribute [local simp] map_inj ConcreteCategory.hom_ext_iff landsIn_opensRange

attribute [local simp ←] Spec.map_comp
```
