# Mathematical notes on `LocalTerms.lean`

Source file `src/Lib/General/Geometry/LocalTerms.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and correspondences
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Functor of points on k-algebras; module-valued coefficient functors with scalar action.
> Global functions on the projective line are constants (polynomials in X and 1/X). Points, tangent
> polynomial at a coincidence, null local terms, congruence relation, Galois coverings.

## `moduleCoeff`

> A functor F from C to k-modules, regarded as a functor to abelian groups, so that it can
> serve as the coefficients of cohomology.

**Definition**

define $\mathord{\text{moduleCoeff}}$ as $\mathord{\text{liftCoeff}}\left(F \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots\right)$.

$$
\mathord{\text{moduleCoeff}} = \mathord{\text{liftCoeff}}\left(F \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots\right)
$$

**Lean declaration (line 17)**

```lean
def moduleCoeff := liftCoeff (F ⋙ forget₂ ..)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeffAction}}\left(k, \mathord{\text{moduleCoeff}}\left(F\right)\right)$.

$$
\mathord{\text{CoeffAction}}\left(k, \mathord{\text{moduleCoeff}}\left(F\right)\right)
$$

**Lean declaration (line 19)**

```lean
instance : CoeffAction k (moduleCoeff F)
```

## `CommAlg`

> The category of (small) commutative algebras over a commutative ring k.

**Abbreviation**

Given parameter $k$, $k$ is a commutative ring, define $\mathord{\text{CommAlg}}\left(k\right)$ as $\mathord{\text{CommAlgCat}}.\{\text{0 , 0}\}\left(k\right)$.

$$
\mathord{\text{CommAlg}}\left(k\right) = \mathord{\text{CommAlgCat}}.\{\text{0 , 0}\}\left(k\right)
$$

**Lean declaration (line 23)**

```lean
abbrev CommAlg k [CommRing k] := CommAlgCat.{0,0} k
```

## `CommAlg.homOfRingHom`

> For k-algebras A and T, a ring homomorphism f: A → T compatible with the structure maps from
> k, viewed as a morphism of k-algebras.

**Abbreviation**

Given parameter of type $\mathord{\text{CommAlg}}\left(k\right)$ $A$, $T$, parameter $f$, $e$, define $\mathord{\text{CommAlg.homOfRingHom}}\left(A, T, f, e\right)$ as $\left(\mathord{\text{ConcreteCategory.ofHom}}\left(\left\langle f, e \right\rangle\right) : A \longrightarrow T\right)$.

$$
\mathord{\text{CommAlg.homOfRingHom}}\left(A, T, f, e\right) = \left(\mathord{\text{ConcreteCategory.ofHom}}\left(\left\langle f, e \right\rangle\right) : A \longrightarrow T\right)
$$

**Lean declaration (line 27)**

```lean
abbrev CommAlg.homOfRingHom {A T : CommAlg k} f e := (ConcreteCategory.ofHom ⟨f, e⟩ : A ⟶ T)
```

## `restrictAlg`

> Restriction of scalars along k → k': the functor regarding a commutative k'-algebra as a
> k-algebra.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 33)**

```lean
def restrictAlg : CommAlg k' ⥤ CommAlg k := .mk (id (@.of _ _ · _ {Algebra.restrictScalars .. with
  smul := (algebraMap k k' · • ·)})) (@id _ fun f ↦ CommAlg.homOfRingHom _ fun _ ↦ f.1.2 _)
```

## `specAlg`

> For an R-algebra k, the contravariant functor from commutative k-algebras to schemes over
> Spec R sending A to Spec A, with structure map given by R → k → A.

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 38)**

```lean
noncomputable def specAlg : CommAlg k ⥤ (Over (Spec R))ᵒᵖ := { restrictAlg .. ⋙
  (algSpec R).rightOp with obj A := ⟨.mk (Spec.map (CommRingCat.ofHom ((algebraMap k A).comp _)))⟩ }
```

## `algPoints`

> For an R-algebra k, the functor sending a scheme X over Spec R to its functor of points A ↦
> X(A) on commutative k-algebras A.

**Definition**

define $\mathord{\text{algPoints}}$ as $\mathord{\text{uliftYoneda}}.\{\text{1}\} \mathbin{\text{⋙}} \mathord{\text{restrictAlong}}\left(\mathord{\text{specAlg}}\left(k, R\right)\right)$.

$$
\mathord{\text{algPoints}} = \mathord{\text{uliftYoneda}}.\{\text{1}\} \mathbin{\text{⋙}} \mathord{\text{restrictAlong}}\left(\mathord{\text{specAlg}}\left(k, R\right)\right)
$$

**Lean declaration (line 43)**

```lean
noncomputable def algPoints := uliftYoneda.{1} ⋙ restrictAlong (specAlg k R)
```

## `algPointsOf`

> For an R-algebra k and a scheme X over Spec R, the functor sending a commutative k-algebra A
> to the set X(A) of morphisms Spec A → X over Spec R.

**Abbreviation**

define $\mathord{\text{algPointsOf}}$ as $\mathord{\text{algPoints}}\left(k, R\right).\mathord{\text{obj}}$.

$$
\mathord{\text{algPointsOf}} = \mathord{\text{algPoints}}\left(k, R\right).\mathord{\text{obj}}
$$

**Lean declaration (line 47)**

```lean
noncomputable abbrev algPointsOf := (algPoints k R).obj
```

## `eq_C_of_toLaurent_eq`

> If polynomials P, Q over k satisfy P(T) = Q(T⁻¹) as Laurent polynomials, then P and Q are
> the same constant; this is the statement H⁰(ℙ¹, 𝒪) = k.

**Lemma**

For any type $k$, parameter of type $k\left[X\right]$ $P$, $Q$, assuming $k$ is a commutative ring and $\mathord{\text{toLaurent}}\left(P\right)$ equals $\mathord{\text{invert}}\left(\mathord{\text{Q.toLaurent}}\right)$ (denoted by $h$), There exists parameter $c$ such that $\left(P, Q\right)$ equals $\left(\mathord{\text{.C}}\left(c\right), \mathord{\text{.C}}\left(c\right)\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{Type}},\; \left[\mathord{\text{CommRing}}\left(k\right)\right],\; P, Q : k\left[X\right],\; h : \mathord{\text{toLaurent}}\left(P\right) = \mathord{\text{invert}}\left(\mathord{\text{Q.toLaurent}}\right), \\
\exists\, c,\quad \left(P, Q\right) = \left(\mathord{\text{.C}}\left(c\right), \mathord{\text{.C}}\left(c\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma eq_C_of_toLaurent_eq {k : Type} [CommRing k] (P Q : k[X]) (h : toLaurent P =
    invert Q.toLaurent) : ∃ c, (P, Q) = (.C c, .C c)
```

## `fst_surjective_and_kerIdeal_sq`

**Lemma**

$\mathord{@}\mathord{\text{fst}}\left(k, M\right).\mathord{\text{Surjective}}$ holds and $\mathord{\text{kerIdeal}}\left(k, M\right)^{2}$ equals $\bot$.

$$
\mathord{@}\mathord{\text{fst}}\left(k, M\right).\mathord{\text{Surjective}} \land \mathord{\text{kerIdeal}}\left(k, M\right)^{2} = \bot
$$

**Lean declaration (line 58)**

```lean
lemma fst_surjective_and_kerIdeal_sq : (@fst k M).Surjective ∧ kerIdeal k M ^ 2 = ⊥
```

## `SqZeroExt.fst`

> The k-algebra homomorphism k ⊕ M → k from the trivial square-zero extension, sending (a, m)
> to a.

**Definition**

define $\mathord{\text{SqZeroExt.fst}}$ as $\mathord{\text{ofHom}}\left(\mathord{\text{fstHom}}\left(k, k, M\right)\right)$.

$$
\mathord{\text{SqZeroExt.fst}} = \mathord{\text{ofHom}}\left(\mathord{\text{fstHom}}\left(k, k, M\right)\right)
$$

**Lean declaration (line 63)**

```lean
def SqZeroExt.fst := ofHom (fstHom k k M)
```

## `PointsIn`

> The points X(A) of a scheme X over Spec R with values in the k-algebra A, that is, the
> morphisms Spec A → X over Spec R.

**Abbreviation**

Given parameter $X$, $A$, define $\mathord{\text{PointsIn}}\left(X, A\right)$ as $\mathord{\text{algPointsOf}}\left(k, R, X, A\right)$.

$$
\mathord{\text{PointsIn}}\left(X, A\right) = \mathord{\text{algPointsOf}}\left(k, R, X, A\right)
$$

**Lean declaration (line 67)**

```lean
abbrev PointsIn X A := algPointsOf k R X A
```

## `PointsIn.map`

> For a k-algebra homomorphism φ: A → B and a point y in W(A), the point in W(B) obtained by
> composing y with Spec φ.

**Abbreviation**

Given parameter of type $A \longrightarrow B$ $\varphi$, define $\mathord{\text{PointsIn.map}}\left(\varphi\right)$ as $\mathord{\text{algPointsOf}}\,\ldots.\mathord{\text{map}}\left(\varphi\right)$ with values of type $\mathord{\text{PointsIn}}\left(W, A\right) \to \mathord{\text{PointsIn}}\left(W, B\right)$.

$$
\mathord{\text{PointsIn.map}}\left(\varphi\right) = \mathord{\text{algPointsOf}}\,\ldots.\mathord{\text{map}}\left(\varphi\right)
$$

**Lean declaration (line 71)**

```lean
noncomputable abbrev PointsIn.map (φ : A ⟶ B) : PointsIn W A → PointsIn W B :=
  (algPointsOf ..).map φ
```

## `IsTangentPoly`

> For some finitely generated k-module T of rank d, v in W(k ⊕ T^*) over y and A in End T: on
> the points v(x) of W(k[ε]), x in T, x ↦ c(v(x)) is injective, u(v(x)) = c(v(Ax)), and P(t) =
> P(0) det(1 − tA) on k.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 77)**

```lean
def IsTangentPoly {W Z : CommAlg k ⥤ Type 1} d (c u : W ⟶ Z) y P := ∃ᵉ (T : FGModuleCat k) (v)
  (A : End k T), let f x := W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T x))) v
  finrank k T = d ∧ W.map SqZeroExt.fst v = y ∧ (c _ ∘ f).Injective ∧
    (∀ φ, u _ (f φ) = c _ (f (A φ))) ∧ ∀ t, Polynomial.eval t P = P.eval 0 * (1 - t • A).det
```

## `IsNullFamily`

> ∑ a_i[u_i] is h-null: for all c, P, if each coincidence c(y) = u_i(y), y ∈ W(k), a_i ≠ 0,
> has d-dimensional tangent polynomial P (`IsTangentPoly`), P(1) ≠ 0, they are finitely
> many and ∑ a_i[z^h]P/P(1) = 0.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 85)**

```lean
def IsNullFamily {k I : Type} [Field k] [Algebra R k] (u : I → (W ⟶ Z)) (a : I →₀ k) d h := ∀ c,
  let S := {y : Σ _ : a.support, PointsIn .. | y.2.1 ≫ c = y.2.1 ≫ u y.1}; ∀ P : _ → _, (∀ y ∈ S,
    IsTangentPoly d ((algPoints k R).map c) ((algPoints ..).map (u y.1)) y.2 (P y) ∧
    (P y).eval 1 ≠ 0) → S.Finite ∧ ∑ᶠ y ∈ S, a y.1 * (P y).coeff h / (P y).eval 1 = 0
```

## `CongruenceRelation`

> Congruence relation: ∑ mᵢ [Frob_p^(aᵢ) uᵢ(x)] = 0 as a formal sum, for every field k of
> characteristic p and every k-point x of W killing 𝔭.

**Definition**

Given parameter $I$, $I$ is a finite type, parameter $m$, parameter of type $\mathord{\text{Set}}\left(R\right)$ $\mathord{\text{𝔭}}$, parameter $p$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(p\right)\right)$ is available, parameter of type $I \to \mathbb{N}$ $a$, parameter of type $\mathord{\text{\_}} \to \left(W \longrightarrow Z\right)$ $u$, define $\mathord{\text{CongruenceRelation}}\left(I, m, \mathord{\text{𝔭}}, p, a, u\right)$ as $\forall\, k,\;\left[\mathord{\text{Field}}\left(k\right)\right],\;\left[\mathord{\text{CharP}}\left(k, p\right)\right],\;x,\quad \left(\forall\, r,\quad r \in \mathord{\text{𝔭}} \Longrightarrow \mathord{\text{Spec.preimage}}\left(x \gg \mathord{\text{W.hom}}\right).\mathord{\text{hom}}\left(r\right) = 0\right) \Longrightarrow \mathord{\text{Cancels}}\left(m, i \mapsto \mathord{\text{Spec.map}}\left(\mathord{\text{CommRingCat.ofHom}}\left(\mathord{\text{iterateFrobenius}}\left(k, p, a\left(i\right)\right)\right)\right) \gg x \gg u\left(i\right).\mathord{\text{left}}\right)$.

$$
\mathord{\text{CongruenceRelation}}\left(I, m, \mathord{\text{𝔭}}, p, a, u\right) = \forall\, k,\;\left[\mathord{\text{Field}}\left(k\right)\right],\;\left[\mathord{\text{CharP}}\left(k, p\right)\right],\;x,\quad \left(\forall\, r,\quad r \in \mathord{\text{𝔭}} \Longrightarrow \mathord{\text{Spec.preimage}}\left(x \gg \mathord{\text{W.hom}}\right).\mathord{\text{hom}}\left(r\right) = 0\right) \Longrightarrow \mathord{\text{Cancels}}\left(m, i \mapsto \mathord{\text{Spec.map}}\left(\mathord{\text{CommRingCat.ofHom}}\left(\mathord{\text{iterateFrobenius}}\left(k, p, a\left(i\right)\right)\right)\right) \gg x \gg u\left(i\right).\mathord{\text{left}}\right)
$$

**Lean declaration (line 92)**

```lean
def CongruenceRelation {I} [Fintype I] m (𝔭 : Set R) p [Fact (Nat.Prime p)] (a : I → ℕ) (u : _ →
  (W ⟶ Z)) := ∀ k [Field k] [CharP k p] x, (∀ r ∈ 𝔭, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
  Cancels m fun i ↦ Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left
```

## `IsGaloisCovering`

> A covering: the finite group Δ acts on W over c: W → Z, c is surjective, and two points of W
> in a field of characteristic 0 with the same image under c differ by exactly one element of
> Δ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 99)**

```lean
structure IsGaloisCovering {Δ : FiniteGrp.{0}} (a : Δ →* End W) where
  comp_eq δ : (a δ).asHom ≫ c = c
  onto_geometric : Surjective c.left
  torsor k [Field k] [CharZero k] (x y : Spec ⟨k⟩ ⟶ _) : x ≫ c.1 = y ≫ c.1 → ∃! g,
    x ≫ (a g).asHom.1 = y
```

## Lean context

```lean
open AlgebraicGeometry CategoryTheory Polynomial LaurentPolynomial CommAlgCat TrivSqZeroExt Module

variable {k} [CommRing.{0} k] {C} [Category.{0,1} C] (F : C ⥤ ModuleCat k)

variable (k k') [CommRing.{0} k'] [Algebra k k'] (R : CommRingCat.{0}) [Algebra R k]

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k
  M] {R : CommRingCat} [Algebra R k] {Z W : Over (Spec R)} {A B : CommAlg k} (c : W ⟶ Z)
```
