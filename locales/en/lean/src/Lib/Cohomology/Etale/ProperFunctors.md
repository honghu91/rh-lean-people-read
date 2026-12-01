# Mathematical notes on `ProperFunctors.lean`

Source file `src/Lib/Cohomology/Etale/ProperFunctors.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> Part of: Proper base change; invariance under extension of algebraically closed fields (known
> result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).
> 
> This file: Proper functors: fibre products, base change, dense images, cover by the space of
> places.

## `isRelAffine_pointMap`

**Lemma**

For any parameter $y$, $\mathord{@}\mathord{\text{IsRelAffine}}\left(\mathord{\text{reprBy}}\left(T\right), Z, \mathord{\text{pointMap}}\left(y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, y, \\
\mathord{@}\mathord{\text{IsRelAffine}}\left(\mathord{\text{reprBy}}\left(T\right), Z, \mathord{\text{pointMap}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma isRelAffine_pointMap y : @IsRelAffine (reprBy T) Z (pointMap y)
```

## `of_isPullback`

> Let Z be a functor proper over D, W proper over T, Y → W with Y proper over T, and Z → W
> compatible with a ring map ψ: T → D. Then the fibre product V = Z ×_W Y is proper over D.

**Lemma**

For any parameter $V$, $W$, $b$, $v$, $q$, $p$, $u$, parameter of type $\mathord{@}\mathord{\text{IsProperOver}}\left(W, T, b\right)$ $\mathord{\text{hb}}$, parameter of type $\mathord{@}\mathord{\text{IsPullback}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, V, Z, Y, W, q, v, u, p\right)$ $H$, parameter of type $\mathord{\text{IsProperOver}}\left(p \gg b\right)$ $\mathord{\text{ht}}$, parameter $\psi$, assuming $u \gg b$ equals $s \gg \mathord{\text{reprMap}}\left(\psi\right)$ (denoted by $w$), $\mathord{\text{IsProperOver}}\left(q \gg s\right)$ holds.

$$
\begin{gathered}
\forall\, V, W, b, v, q, p, u,\; \mathord{\text{hb}} : \mathord{@}\mathord{\text{IsProperOver}}\left(W, T, b\right),\; H : \mathord{@}\mathord{\text{IsPullback}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, V, Z, Y, W, q, v, u, p\right),\; \mathord{\text{ht}} : \mathord{\text{IsProperOver}}\left(p \gg b\right),\; \psi,\; w : u \gg b = s \gg \mathord{\text{reprMap}}\left(\psi\right), \\
\mathord{\text{IsProperOver}}\left(q \gg s\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma of_isPullback {V W b v q p u} (hb : @IsProperOver W T b) (H : @IsPullback _ _ V Z Y W q v u p)
  (ht : IsProperOver (p ≫ b)) ψ (w : u ≫ b = s ≫ reprMap ψ) : IsProperOver (q ≫ s)
```

## `baseChange`

> Properness is stable under base change: if Z is proper over D via s: Z → h_D and φ: D → T is
> a ring homomorphism, then Z ×_{h_D} h_T is proper over T via its second projection to h_T.

**Lemma**

For any parameter $\varphi$, $\mathord{\text{IsProperOver}}\left(\mathord{\text{fibreProd.snd}}\left(s, \mathord{@}\mathord{\text{reprMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, D, T, \varphi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi, \\
\mathord{\text{IsProperOver}}\left(\mathord{\text{fibreProd.snd}}\left(s, \mathord{@}\mathord{\text{reprMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, D, T, \varphi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma baseChange φ : IsProperOver (fibreProd.snd s (@reprMap _ _ D T φ))
```

## `hasCohomDenseImage_of_surjective`

> Let c: Y → Z be a map over D with Y and Z both proper in the sense of `IsProperOver`. If c
> is onto on points in every algebraically closed field, its image is dense for coefficients
> in locally constant Λ-valued functions.

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{IsProperOver}}\left(Y, D, c \gg s\right)$ $h'$, parameter of type $\forall\, k,\;\left[\mathord{\text{Field}}\left(k\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\quad \Uparrow c\left(\left\langle k \right\rangle\right).\mathord{\text{Surjective}}$ $H$, $\mathord{\text{HasCohomDenseImage}}\left(\Lambda, c\right)$ holds.

$$
\begin{gathered}
\forall\, h' : \mathord{@}\mathord{\text{IsProperOver}}\left(Y, D, c \gg s\right),\; H : \forall\, k,\;\left[\mathord{\text{Field}}\left(k\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\quad \Uparrow c\left(\left\langle k \right\rangle\right).\mathord{\text{Surjective}}, \\
\mathord{\text{HasCohomDenseImage}}\left(\Lambda, c\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma hasCohomDenseImage_of_surjective (h' : @IsProperOver Y D (c ≫ s)) (H : ∀ k [Field k]
  [IsAlgClosed k], (⇑(c ⟨k⟩)).Surjective) : HasCohomDenseImage Λ c
```

## `exists_placeSpace_cover`

> For Z proper over D there are a ring P of dimension ≤ 0 with algebraically closed residue
> fields, ξ ∈ Z(P), and z ∈ Z(T), T = `ResiduePlace.prodValRing`, agreeing with ξ over ∏ κ(q), whose
> space of places `ResiduePlace.placeSpace` has dense image in Z for Λ.

**Lemma**

There exists parameter $P$, $\xi$, $z$ such that $\mathord{\text{HasCohomDenseImage}}\left(\Lambda, \mathord{@}\mathord{\text{placeSpaceMap}}\left(Z, D, P, s, \xi, z\right)\right)$ holds.

$$
\exists\, P, \xi, z,\quad \mathord{\text{HasCohomDenseImage}}\left(\Lambda, \mathord{@}\mathord{\text{placeSpaceMap}}\left(Z, D, P, s, \xi, z\right)\right)
$$

**Lean declaration (line 58)**

```lean
lemma exists_placeSpace_cover : ∃ P ξ z, HasCohomDenseImage Λ (@placeSpaceMap Z D P s ξ z)
```

## `isCohomContinuous`

> A functor of points Z that is proper over D in the sense of `IsProperOver` has the
> continuity property `IsCohomContinuous` for filtered limits, with coefficients in locally
> constant Λ-valued functions.

**Lemma**

$\mathord{\text{IsCohomContinuous}}\left(\Lambda, Z\right)$ holds.

$$
\mathord{\text{IsCohomContinuous}}\left(\Lambda, Z\right)
$$

**Lean declaration (line 80)**

```lean
lemma isCohomContinuous : IsCohomContinuous Λ Z
```

## Lean context

```lean
namespace IsProperOver

open CategoryTheory CartesianMonoidalCategory CommRingCat Functor ResiduePlace Pi Limits

variable {Y Z D T s Λ c} (h : @IsProperOver Z D s)

include h
```
