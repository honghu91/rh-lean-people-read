# Mathematical notes on `ProperSchemes.lean`

Source file `src/Lib/General/Geometry/ProperSchemes.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: A proper scheme has closed diagonal and valuative lifting from one affine atlas.

## `exists_finiteType_atlas`

> For X proper over Spec R there is a morphism a: Spec T → X, locally of finite type, through
> which every morphism Spec O → X factors, for all rings O satisfying `IsComparableRing`.

**Lemma**

assuming an instance of $\mathord{\text{IsProper}}\left(s\right)$ is available, There exists parameter $T$, $a$ such that $\mathord{@}\mathord{\text{LocallyOfFiniteType}}\left(\mathord{\text{\_}}, X, a\right)$ holds and (For any parameter $O$, if $\mathord{\text{IsComparableRing}}\left(\mathord{@}\mathord{\text{id}}\left(\mathord{\text{carrier}}\left(O\right)\right)\right)$ holds, then For any parameter $z$, There exists parameter $u$ such that $\mathord{@}\mathord{\text{map}}\left(T, O, u\right) \gg a$ equals $z$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsProper}}\left(s\right)\right], \\
\exists\, T, a,\quad \mathord{@}\mathord{\text{LocallyOfFiniteType}}\left(\mathord{\text{\_}}, X, a\right) \land \left(\forall\, O,\quad \mathord{\text{IsComparableRing}}\left(\mathord{@}\mathord{\text{id}}\left(\mathord{\text{carrier}}\left(O\right)\right)\right) \Longrightarrow \left(\forall\, z,\quad \exists\, u,\quad \mathord{@}\mathord{\text{map}}\left(T, O, u\right) \gg a = z\right)\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma exists_finiteType_atlas [IsProper s] : ∃ T a, @LocallyOfFiniteType _ X a ∧ ∀ O,
    IsComparableRing (@id (carrier O)) → ∀ z, ∃ u, @map T O u ≫ a = z
```

## `isProperOver_pointsToBase`

> If s: X → Spec R is a proper morphism of schemes, then the functor of points of X over R is
> proper in the sense of `IsProperOver`.

**Lemma**

assuming an instance of $\mathord{\text{IsProper}}\left(s\right)$ is available, $\mathord{\text{IsProperOver}}\left(\mathord{\text{pointsToBase}}\left(s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsProper}}\left(s\right)\right], \\
\mathord{\text{IsProperOver}}\left(\mathord{\text{pointsToBase}}\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma isProperOver_pointsToBase [IsProper s] :
  IsProperOver (pointsToBase s)
```

## Lean context

```lean
open CategoryTheory Limits AlgebraicGeometry CommRingCat Scheme Spec terminal Ideal TopologicalSpace
  PrimeSpectrum Set Cofan.IsColimit IsOpenImmersion Fintype prod

variable {X R} (s : X ⟶ Spec R)
```
