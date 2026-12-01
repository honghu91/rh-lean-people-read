# Mathematical notes on `SmoothBaseChange.lean`

Source file `src/Lib/Cohomology/SmoothBaseChange/SmoothBaseChange.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Smooth base change, stating that restriction to the generic fibre is bijective on
> cohomology. Here it is proved for schemes covered by finitely many pieces étale over tori, not
> assumed proper, over the valuation ring of a place above p of an algebraic closure of Q, with
> constant coefficients F_ℓ and ℓ invertible. It is deduced from proper base change and duality on
> products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2 (1973); Stacks Project Tag
> 0EYQ; for the route through the class of the diagonal Zavyalov, Poincaré duality in abstract
> 6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv 2410.08200).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Duality comparison globalised; smooth schemes over valuation rings keep cohomology on the
> generic fibre.

## `ComparedTheory.mem_of_isClosedClass_of_isCharting`

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{IsClosedClass}}\left(P\right)$ $c$, parameter $k$, parameter $X$, parameter of type $P\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(\mathord{\text{.ofSelf}}\left(A\right)\right)\right)\right)$ $h$, assuming an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available and For any parameter $X$, $P\left(\mathord{\text{freeAb}}\left(X\right)\right)$ holds if and only if $\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{offClosedFibre}}\left(X\right)\right)\right)$ holds (denoted by $b$) and $k$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, A\right)$ is available and There exists parameter $V$ such that $\mathord{@}\mathord{\text{IsCharting}}\left(k, \mathord{\text{\_}}, X, V\right)$ holds (denoted by $T$), $P\left(\mathord{\text{freeAb}}\left(\left(\iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(k, A\right)\right) \mathbin{\text{⋙}} X\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PreValuationRing}}\left(A\right)\right],\; P,\; c : \mathord{\text{IsClosedClass}}\left(P\right),\; b : \forall\, X,\quad P\left(\mathord{\text{freeAb}}\left(X\right)\right) \iff \mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{offClosedFibre}}\left(X\right)\right)\right),\; k,\; \left[\mathord{\text{CommRing}}\left(k\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, A\right)\right],\; X,\; T : \exists\, V,\quad \mathord{@}\mathord{\text{IsCharting}}\left(k, \mathord{\text{\_}}, X, V\right),\; h : P\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(\mathord{\text{.ofSelf}}\left(A\right)\right)\right)\right), \\
P\left(\mathord{\text{freeAb}}\left(\left(\iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(k, A\right)\right) \mathbin{\text{⋙}} X\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma ComparedTheory.mem_of_isClosedClass_of_isCharting [PreValuationRing A] {P} (c : IsClosedClass
  P) (b : ∀ {X}, P (freeAb X) ↔ D.IsGood (relFreeAb (offClosedFibre X))) {k} [CommRing k] [Algebra k
  A] {X} (T : ∃ V, @IsCharting k _ X V) (h : P (freeAb (reprBy (.ofSelf A)))) : P (freeAb ((ι _ ⋙
  restrictAlg k A) ⋙ X))
```

## `algToBaseChange`

> For Y over R, the map sending a point of Y over R in an A-algebra c to the point of the base
> change Y_A given by it and the structure map A → c.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 55)**

```lean
noncomputable def algToBaseChange : algPointsOf A R Y ⟶ forget₂ .. ⋙ geomPoints R A Y :=
  ⟨fun c ↦ ↾(⟨(⟨_⟩, ⟨ofHom _⟩), congr(⟨$(Spec.homEquiv.eq_symm_apply.1 ·.1.w)⟩)⟩), fun _ _ f ↦ by
  ext; exact baseChangeOf.ext rfl (f.1.2 · |>.symm)⟩
```

## `isBijective_algToBaseChange`

**Lemma**

For any parameter $F$, $\mathord{\text{Comparison.restrict}}\left(\mathord{\text{TestOver.toTest}}\left(A\right), F\right).\mathord{\text{IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \mathord{\text{testIncl}} \mathbin{\text{⋙}} \mathord{\text{\_}}\right), \iota\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(\mathord{\text{algToBaseChange}}\left(A, Y\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F, \\
\mathord{\text{Comparison.restrict}}\left(\mathord{\text{TestOver.toTest}}\left(A\right), F\right).\mathord{\text{IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \mathord{\text{testIncl}} \mathbin{\text{⋙}} \mathord{\text{\_}}\right), \iota\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(\mathord{\text{algToBaseChange}}\left(A, Y\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma isBijective_algToBaseChange F : (Comparison.restrict (TestOver.toTest A) F).IsBijective
  (freeAbMap (Y := testIncl ⋙ _) ((ι _).whiskerLeft (algToBaseChange A Y)))
```

## `isCohomEquiv_generic_fibre`

> Let A be a valuation subring of Ω and an R-algebra, with a prime p in its maximal ideal and
> ℓ invertible. If the R-scheme Y satisfies `IsCharted` over R, then pull-back Hⁿ(Y_A,
> ℤ/ℓ) → Hⁿ(Y_Ω, ℤ/ℓ) is bijective for all n.
> 
> Known result: Smooth base change: restriction to the generic fibre is bijective on cohomology.

**Lemma**

For any parameter of type $\mathord{\text{ClosurePlace}}$ $A$, natural number $p$, parameter of type $\mathord{\text{IsUnit}}\left(\left(\mathord{\text{ℓ}} : A\right)\right)$ $\mathord{\text{hℓ}}$, parameter $Y$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and $\mathord{\text{A.valuation}}\left(p\right)$ is less than $1$ (denoted by $\mathord{\text{hp}}$) and an instance of $\mathord{\text{Algebra}}\left(R, A\right)$ is available and an instance of $\mathord{\text{IsCharted}}\left(Y, R\right)$ is available, $\mathord{\text{Components}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \left(Y := \mathord{\text{geomPoints}}\left(R, A, Y\right)\right), \mathord{\text{baseChangeTransition}}\left(\mathord{\text{\_}}, \mathord{\text{ofHom}}\left(\mathord{\text{A.subtype}}\right), \mathord{\text{rfl}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, A : \mathord{\text{ClosurePlace}},\; p\in \mathbb{N},\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \mathord{\text{hp}} : \mathord{\text{A.valuation}}\left(p\right) < 1,\; \mathord{\text{hℓ}} : \mathord{\text{IsUnit}}\left(\left(\mathord{\text{ℓ}} : A\right)\right),\; \left[\mathord{\text{Algebra}}\left(R, A\right)\right],\; Y,\; \left[\mathord{\text{IsCharted}}\left(Y, R\right)\right], \\
\mathord{\text{Components}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \left(Y := \mathord{\text{geomPoints}}\left(R, A, Y\right)\right), \mathord{\text{baseChangeTransition}}\left(\mathord{\text{\_}}, \mathord{\text{ofHom}}\left(\mathord{\text{A.subtype}}\right), \mathord{\text{rfl}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma isCohomEquiv_generic_fibre {A : ClosurePlace} {p : ℕ} [Fact p.Prime] (hp :
  A.valuation p < 1) (hℓ : IsUnit (ℓ : A)) [Algebra R A] Y [IsCharted Y R] :
  Components ⟨ZMod ℓ⟩ (Y := geomPoints R A Y) (baseChangeTransition _ (ofHom A.subtype) rfl)
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry ObjectProperty Function Ideal nonZeroDivisors Algebra
  PrimeSpectrum CommRingCat Set Localization TensorProduct IsSmoothAt Comparison

set_option backward.isDefEq.respectTransparency false

section

variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A}
  (D : ComparedTheory g)

end

variable {ℓ} [ThePrime ℓ] {R : CommRingCat} (A) [CommRing A] [Algebra R A] (Y : Over (Spec R))
```
