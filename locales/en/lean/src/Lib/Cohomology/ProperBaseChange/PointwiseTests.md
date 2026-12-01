# Mathematical notes on `PointwiseTests.lean`

Source file `src/Lib/Cohomology/ProperBaseChange/PointwiseTests.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Proper base change; invariance under extension of algebraically closed fields (known
> result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).
> 
> This file: Proper base change with supports: classes detected on geometric points, field-extension
> invariance.

## `isProperOver_projLinePow`

**Lemma**

For any parameter $\iota$, $\mathord{\text{IsProperOver}}\left(\mathord{\text{zIsInitial.op.isTerminalObj}}\left(\mathord{\text{uliftCoyoneda}}, \mathord{\text{\_}}\right).\mathord{\text{from}}\left(\mathord{\text{projLinePow}}\left(\iota\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota, \\
\mathord{\text{IsProperOver}}\left(\mathord{\text{zIsInitial.op.isTerminalObj}}\left(\mathord{\text{uliftCoyoneda}}, \mathord{\text{\_}}\right).\mathord{\text{from}}\left(\mathord{\text{projLinePow}}\left(\iota\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma isProperOver_projLinePow ι :
  IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda _).from (projLinePow ι))
```

## `residueTest`

> For a test c over A and a prime P of c, the map of tests over A from c to its residue field
> at P, as an object under c.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 28)**

```lean
def residueTest (c : TestOver A) (P : PrimeSpectrum c.1) : Under c :=
  .mk (Y := ⟨.of A P.1.ResidueField, have := (c.2.exists_valuationSubring_atPrime
    P).1; isTest_of_preValuationRing⟩) ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩
```

## `IsDetectedAtPoints`

> Each class in Extⁿ(ℤ[Hom(c, g(−))], F), c a test, vanishes at the residue fields of an open
> set of primes, all primes only if zero; and maps of field tests induce bijections on these
> groups.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 35)**

```lean
def IsDetectedAtPoints F := (∀ c n x, let z := {P | H.map F (freeAb.map
    (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}; IsOpen z ∧ (z = .univ → x = 0)) ∧ ∀ V
  k (φ : V ⟶ k), IsField V.1 → IsField k.1 → IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))
```

## `IdealFamily.pullToTests`

> From ideals I indexed by the points of X × Spec A in rings, the family assigning to a test B
> over A and x ∈ X(B) the ideal of I at x and the structure map A → B.

This declaration is shown in the original Lean. Unsupported term $.

**Lean declaration (line 41)**

```lean
def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=
  I.whisker (sectionLift (ringOf (testOfPoint A X))
  ⟨(·.2, ⟨ofHom _⟩), fun f ↦ congr(⟨$(f.2), ⟨ofHom $(f.1.1.1.comp_algebraMap)⟩⟩)⟩)
```

## `IdealFamily.isDetectedAtPoints_of_proper`

> Proper base change: ℓ invertible in A, X proper over ℤ. On pairs (test over A, point of X),
> if β from locally constant ℤ/ℓ-valued functions to F is bijective where I vanishes, and this
> locus is dense for F, then F satisfies `IsDetectedAtPoints`.

**Lemma**

For any parameter of type $\mathord{\text{IdealFamily}}\left(\mathord{\text{\_}}\right)$ $I$, parameter $p$, parameter of type $\mathord{@}\mathord{\text{IsProperOver}}\left(X, \left\langle \mathbb{Z} \right\rangle, p\right)$ $\mathord{\text{hX}}$, parameter $F$, parameter of type $\mathord{\text{locConstAlong}}\left(\mathord{\text{testOfPoint}}\left(A, X\right)\right) \longrightarrow F$ $\beta$, parameter of type $\forall\, a,\quad \mathord{\text{I.pullToTests.I}}\left(a\right) = \bot \Longrightarrow \mathord{\text{Bijective}}\left(\beta\left(a\right)\right)$ $\mathord{\text{hβ}}$, parameter of type $\mathord{\text{IsCohomDense}}\left(F, \mathord{\text{I.pullToTests.botLocus}}\right)$ $\mathord{\text{hΓ}}$, assuming an instance of $\mathord{\text{InvertsPrime}}\left(A, \mathord{\text{ℓ}}\right)$ is available, $\mathord{\text{IsDetectedAtPoints}}\left(\mathord{\text{testOfPoint}}\left(A, X\right), F\right)$ holds.

$$
\begin{gathered}
\forall\, I : \mathord{\text{IdealFamily}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{InvertsPrime}}\left(A, \mathord{\text{ℓ}}\right)\right],\; p,\; \mathord{\text{hX}} : \mathord{@}\mathord{\text{IsProperOver}}\left(X, \left\langle \mathbb{Z} \right\rangle, p\right),\; F,\; \beta : \mathord{\text{locConstAlong}}\left(\mathord{\text{testOfPoint}}\left(A, X\right)\right) \longrightarrow F,\; \mathord{\text{hβ}} : \forall\, a,\quad \mathord{\text{I.pullToTests.I}}\left(a\right) = \bot \Longrightarrow \mathord{\text{Bijective}}\left(\beta\left(a\right)\right),\; \mathord{\text{hΓ}} : \mathord{\text{IsCohomDense}}\left(F, \mathord{\text{I.pullToTests.botLocus}}\right), \\
\mathord{\text{IsDetectedAtPoints}}\left(\mathord{\text{testOfPoint}}\left(A, X\right), F\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma IdealFamily.isDetectedAtPoints_of_proper (I : IdealFamily _) [InvertsPrime A ℓ] {p} (hX :
  @IsProperOver X ⟨ℤ⟩ p) {F} (β : locConstAlong (testOfPoint A X) ⟶ F) (hβ : ∀ a,
  I.pullToTests.I a = ⊥ → Bijective (β a)) (hΓ : IsCohomDense F I.pullToTests.botLocus) :
  IsDetectedAtPoints (testOfPoint A X) F
```

## Lean context

```lean
open AddEquiv CategoryTheory CommRingCat Function Ideal projLine MonoidalCategory

variable {A} [CommRing A] {D} [Category D] (g : D ⥤ TestOver A) {X} (I :
  IdealFamily (elementsProj (X ⊗ reprBy (of A)))) {ℓ : ℕ}
```
