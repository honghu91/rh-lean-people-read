# Mathematical notes on `TestCohomology.lean`

Source file `src/Lib/Cohomology/Etale/TestCohomology.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Test rings, functors of points, locally constant coefficients, cohomology as Ext.

## `IsAICLocal`

> A is an absolutely integrally closed local domain: a local domain in which every monic
> polynomial of positive degree has a root.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 15)**

```lean
class IsAICLocal extends IsDomain A, IsLocalRing A, IsAIC A
```

## `IsTest`

> A is a test ring: reduced, absolutely integrally closed, and any a, b admit an idempotent e
> with a ∣ eb and b ∣ (1 − e)a.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 19)**

```lean
structure IsTest extends IsAIC A where
  (isComparableRing : IsComparableRing (· : A → A)) isReduced : IsReduced A
```

## `TestRing`

> The category of test rings (`IsTest`), as a full subcategory of commutative
> rings.

**Abbreviation**

define $\mathord{\text{TestRing}}$ as $\mathord{@}\mathord{\text{ObjectProperty.FullSubcategory}}\left(\mathord{\text{CommRingCat}}.\{\text{0}\}, \mathord{\text{\_}}, \left(\mathord{\text{IsTest}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{TestRing}} = \mathord{@}\mathord{\text{ObjectProperty.FullSubcategory}}\left(\mathord{\text{CommRingCat}}.\{\text{0}\}, \mathord{\text{\_}}, \left(\mathord{\text{IsTest}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 24)**

```lean
abbrev TestRing := @ObjectProperty.FullSubcategory CommRingCat.{0} _ (IsTest ·)
```

## `testIncl`

> The inclusion functor from the category of test rings into the category of commutative
> rings.

**Abbreviation**

define $\mathord{\text{testIncl}}$ as $\mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{TestRing}} \mathbin{\text{⥤}} \mathord{\text{CommRingCat}}$.

$$
\mathord{\text{testIncl}} = \mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 28)**

```lean
abbrev testIncl : TestRing ⥤ CommRingCat := ObjectProperty.ι _
```

## `PointFunctor`

> The category of covariant functors from (small) commutative rings to sets of the next
> universe.

**Abbreviation**

define $\mathord{\text{PointFunctor}}$ as $\mathord{\text{CommRingCat}}.\{\text{0}\} \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)$.

$$
\mathord{\text{PointFunctor}} = \mathord{\text{CommRingCat}}.\{\text{0}\} \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)
$$

**Lean declaration (line 32)**

```lean
abbrev PointFunctor := CommRingCat.{0} ⥤ Type 1
```

## `locConstSpec`

> For an abelian group Λ, the functor on commutative rings sending A to the group of locally
> constant functions Spec A → Λ.

**Definition**

define $\mathord{\text{locConstSpec}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{AddCommGrpCat.ofHom}} \mathbin{<\!|} \mathord{\text{LocallyConstant.comapAddMonoidHom}}\left(\left(Z := \Lambda\right), \left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_comap}}\left(\mathord{\cdot}.\mathord{\text{hom}}\right) \right\rangle\right)\right)\right)$ with values of type $\mathord{\text{CommRingCat}}.\{\text{0}\} \mathbin{\text{⥤}} \mathord{\text{Ab}}$.

$$
\mathord{\text{locConstSpec}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{AddCommGrpCat.ofHom}} \mathbin{<\!|} \mathord{\text{LocallyConstant.comapAddMonoidHom}}\left(\left(Z := \Lambda\right), \left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_comap}}\left(\mathord{\cdot}.\mathord{\text{hom}}\right) \right\rangle\right)\right)\right)
$$

**Lean declaration (line 39)**

```lean
def locConstSpec : CommRingCat.{0} ⥤ Ab := .mk _
    (AddCommGrpCat.ofHom <| LocallyConstant.comapAddMonoidHom (Z := Λ) ⟨_, continuous_comap ·.hom⟩)
```

## `locConstCoeff`

> For an abelian group Λ, the coefficient functor on test rings sending A to the group of
> locally constant functions Spec A → Λ.

**Definition**

define $\mathord{\text{locConstCoeff}}$ as $\mathord{\text{liftCoeff}}\left(\mathord{\text{testIncl}} \mathbin{\text{⋙}} \mathord{\text{locConstSpec}}\left(\Lambda\right)\right)$.

$$
\mathord{\text{locConstCoeff}} = \mathord{\text{liftCoeff}}\left(\mathord{\text{testIncl}} \mathbin{\text{⋙}} \mathord{\text{locConstSpec}}\left(\Lambda\right)\right)
$$

**Lean declaration (line 44)**

```lean
def locConstCoeff := liftCoeff (testIncl ⋙ locConstSpec Λ)
```

## `mapOnTests`

> For a map u: X → Y of set-valued functors on rings, its restriction to a map of functors on
> test rings.

**Abbreviation**

define $\mathord{\text{mapOnTests}}$ as $\mathord{\text{testIncl.whiskerLeft}}\left(u\right)$.

$$
\mathord{\text{mapOnTests}} = \mathord{\text{testIncl.whiskerLeft}}\left(u\right)
$$

**Lean declaration (line 48)**

```lean
abbrev mapOnTests := testIncl.whiskerLeft u
```

## `HV.map`

> For u: X → Y and each degree i, the pull-back homomorphism H^i(Y, Λ) → H^i(X, Λ) on
> cohomology computed on test rings.

**Abbreviation**

define $\mathord{\text{HV.map}}$ as $\mathord{\text{H.map}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \mathord{\text{freeAb.map}}\left(\mathord{\text{mapOnTests}}\left(u\right)\right)\right)$.

$$
\mathord{\text{HV.map}} = \mathord{\text{H.map}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \mathord{\text{freeAb.map}}\left(\mathord{\text{mapOnTests}}\left(u\right)\right)\right)
$$

**Lean declaration (line 52)**

```lean
noncomputable abbrev HV.map := H.map (locConstCoeff Λ) (freeAb.map (mapOnTests u))
```

## `Components`

> The property of a map u: X → Y of functors on rings that pull-back H^i(Y, Λ) → H^i(X, Λ) is
> bijective for all i.

**Abbreviation**

define $\mathord{\text{Components}}$ as $\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \mathord{\text{freeAb.map}}\left(\mathord{\text{mapOnTests}}\left(u\right)\right)\right)$.

$$
\mathord{\text{Components}} = \mathord{\text{IsCohomEquiv}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \mathord{\text{freeAb.map}}\left(\mathord{\text{mapOnTests}}\left(u\right)\right)\right)
$$

**Lean declaration (line 56)**

```lean
abbrev Components := IsCohomEquiv (locConstCoeff Λ) (freeAb.map (mapOnTests u))
```

## `HasCohomDenseImage`

> The image of u : X → Y, restricted to test rings, is dense in Y (`IsCohomDense`) for the
> coefficient functor of locally constant functions Spec A → Λ.

**Abbreviation**

define $\mathord{\text{HasCohomDenseImage}}$ as $\mathord{\text{IsCohomDense}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \mathord{\text{.range}}\left(\mathord{\text{mapOnTests}}\left(u\right)\right)\right)$.

$$
\mathord{\text{HasCohomDenseImage}} = \mathord{\text{IsCohomDense}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \mathord{\text{.range}}\left(\mathord{\text{mapOnTests}}\left(u\right)\right)\right)
$$

**Lean declaration (line 60)**

```lean
abbrev HasCohomDenseImage := IsCohomDense (locConstCoeff Λ) (.range (mapOnTests u))
```

## `pointsToBase`

> For a morphism s: X → Spec R, the map from the functor of points of X to h_R sending x ∈
> X(A) to the ring map R → A of s∘x.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 64)**

```lean
noncomputable def pointsToBase {X R} (s : X ⟶ Spec R) : Scheme.Spec.rightOp ⋙ uliftYoneda X ⟶ reprBy
  R := ⟨fun _ ↦ ↾(⟨Spec.preimage <| ·.1 ≫ s⟩), by delta reprBy reprFunctor; aesop⟩
```

## `baseRingMap`

> For s: X → h_R and a point x ∈ X(B), the ring homomorphism R → B that is the image of x
> under s.

**Definition**

Given parameter of type $X\left(B\right)$ $x$, define $\mathord{\text{baseRingMap}}\left(x\right)$ as $s\left(B, x\right).1$ with values of type $R \longrightarrow B$.

$$
\mathord{\text{baseRingMap}}\left(x\right) = s\left(B, x\right).1
$$

**Lean declaration (line 69)**

```lean
def baseRingMap (x : X B) : R ⟶ B := (s B x).1
```

## `baseRingMap_map`

**Lemma**

For any parameter $B'$, parameter $f$, $x$, $\mathord{\text{baseRingMap}}\left(s, \mathord{@}\mathord{\text{X.map}}\left(B, B', f, x\right)\right)$ equals $\mathord{\text{baseRingMap}}\left(s, x\right) \gg f$.

$$
\begin{gathered}
\forall\, B',\; f, x, \\
\mathord{\text{baseRingMap}}\left(s, \mathord{@}\mathord{\text{X.map}}\left(B, B', f, x\right)\right) = \mathord{\text{baseRingMap}}\left(s, x\right) \gg f
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
@[simp] lemma baseRingMap_map {B'} f x : baseRingMap s (@X.map B B' f x) =
  baseRingMap s x ≫ f
```

## `zeroPoints`

> For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B) whose structure map R
> → B sends I to 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 76)**

```lean
def zeroPoints := Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, baseRingMap s x a = 0}) (by aesop)
```

## `unitPoints`

> For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B) whose structure map R
> → B sends every element of I to a unit.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 80)**

```lean
def unitPoints :=
  Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, IsUnit (baseRingMap s x a)}) (by simp_all [IsUnit.map])
```

## `baseChangeOf`

> For s: X → h_R and a ring map φ: R → B, the base change X_B = X ×_{h_R} h_B.

**Abbreviation**

define $\mathord{\text{baseChangeOf}}$ as $\mathord{\text{fibreProd}}\left(s, \mathord{\text{reprMap}}\left(\varphi\right)\right)$.

$$
\mathord{\text{baseChangeOf}} = \mathord{\text{fibreProd}}\left(s, \mathord{\text{reprMap}}\left(\varphi\right)\right)
$$

**Lean declaration (line 84)**

```lean
abbrev baseChangeOf := fibreProd s (reprMap φ)
```

## Lean context

```lean
open PrimeSpectrum AlgebraicGeometry CategoryTheory

variable (A) [CommRing A]

variable (Λ : Ab.{0}) {X Y : PointFunctor} (u : X ⟶ Y) {R} (s : X ⟶ reprBy R) (I : Set R) {B} (φ :
  R ⟶ B)
```
