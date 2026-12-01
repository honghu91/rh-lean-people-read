# Mathematical notes on `ChartedSchemes.lean`

Source file `src/Lib/General/Geometry/ChartedSchemes.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> Part of: Faltings' toric towers and their Koszul complexes (known result; see
> Lib.PadicComparison.ToricTower.CrystallineLines).
> 
> This file: Bijectivity of a comparison defines a closed class; charted schemes (`IsCharted`).

## `Comparison.isClosedClass`

> Given a comparison c from F to F' along φ, functors ψ, ψ' to D and η: ψ' → ψ∘φ, the property
> of N on D that c along N(η) is bijective in every degree holds for 0 and passes along short
> exact sequences (`IsClosedClass`).

**Lemma**

$\mathord{\text{IsClosedClass}}\left(N \mapsto \mathord{\text{c.IsBijective}}\left(\left(N := \psi \mathbin{\text{⋙}} N\right), \mathord{\text{whiskerRight}}\left(\eta, N\right)\right)\right)$ holds.

$$
\mathord{\text{IsClosedClass}}\left(N \mapsto \mathord{\text{c.IsBijective}}\left(\left(N := \psi \mathbin{\text{⋙}} N\right), \mathord{\text{whiskerRight}}\left(\eta, N\right)\right)\right)
$$

**Lean declaration (line 23)**

```lean
lemma Comparison.isClosedClass : IsClosedClass fun N ↦ c.IsBijective (N :=
  ψ ⋙ N) (whiskerRight η N)
```

## `Comparison.IsBijectiveOn`

> For η: ψ' → ψ∘φ and a set-valued functor P on D, the comparison H^n(P∘ψ, F) → H^n(P∘ψ', F')
> induced by c and η is bijective for every n.

**Abbreviation**

Given parameter $P$, define $\mathord{\text{Comparison.IsBijectiveOn}}\left(P\right)$ as $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \psi \mathbin{\text{⋙}} P\right), \mathord{\text{whiskerRight}}\left(\eta, P\right)\right)\right)$.

$$
\mathord{\text{Comparison.IsBijectiveOn}}\left(P\right) = \mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \psi \mathbin{\text{⋙}} P\right), \mathord{\text{whiskerRight}}\left(\eta, P\right)\right)\right)
$$

**Lean declaration (line 28)**

```lean
abbrev Comparison.IsBijectiveOn P := c.IsBijective (freeAbMap (Y := ψ ⋙ P) (whiskerRight η P))
```

## `IsCharted`

> Y is charted over the R-algebra k: some subfunctor of the functor of points of Y on
> k-algebras satisfies `IsCharting`.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 32)**

```lean
class IsCharted {R} (Y : Over (Spec R)) k [CommRing k] [Algebra R k] where
  exists_isCharting : ∃ V, @IsCharting k _ (algPointsOf k R Y) V
```

## Lean context

```lean
open CategoryTheory Functor AlgebraicGeometry

variable {C C' D} [Category C] [Category C'] [Category D] {F F'} (c : Comparison F F') {ψ : C ⥤ D}
  {ψ' : C' ⥤ D} (η : ψ' ⟶ c.φ ⋙ ψ)
```
