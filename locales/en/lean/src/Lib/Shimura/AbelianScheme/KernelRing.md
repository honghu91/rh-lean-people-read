# Mathematical notes on `KernelRing.lean`

Source file `src/Lib/Shimura/AbelianScheme/KernelRing.lean`

Declarations identified: 30.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion
> (known result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Abelian schemes with ring action, translations, Picard pairing, parallelogram law:
> definitions. Spec of algebras as schemes over a ring; full faithfulness. Kernel of a finite
> homomorphism is the spectrum of a finite algebra.

## `abbrev`

> A commutative group object.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 17)**

```lean
class abbrev AddObj := AddGrpObj A, IsCommAddMonObj A
```

## `ModuleObj`

> An action of the commutative ring O on a commutative group object A: O-module structures on
> all groups Hom(T, A), functorial in T.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 25)**

```lean
class ModuleObj [AddObj A] where
  [homModule (T) : Module O (T ⟶ A)]
  comp_smul {T' T} (a : T' ⟶ T) (c : O) x : a ≫ (c • x : _ ⟶ A) = c • a ≫ x
```

## `IsAbelianScheme`

> The commutative group scheme A over S is an abelian scheme: it is smooth and proper over S,
> and multiplication by every m ≠ 0 is surjective.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 33)**

```lean
class IsAbelianScheme extends AddObj A, Smooth A.hom, IsProper A.hom where
  nsmul_surjective : ∀ m ≠ 0, Surjective (m • 𝟙 A).left
```

## `IsGroupBaseChange`

> The morphism p : B → A makes B the base change of A along b : S' → S, and composing with p is
> R-linear on U-points for every S'-scheme U.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 41)**

```lean
structure IsGroupBaseChange {B} [AddObj B] [ModuleObj R B] (p :
  (CategoryTheory.Over.map b).obj B ⟶ A) where
  isPullback : IsPullback p.left B.hom A.hom b
  linear {U} : IsLinearMap R (@(CategoryTheory.Over.map b).map U _ · ≫ p)
```

## `IsAdditive`

> The morphism f : A → B of commutative group objects is a homomorphism: composing with f is
> additive on U-points for every U.

**Abbreviation**

define $\mathord{\text{IsAdditive}}$ as $\mathord{\text{IsAddMonHom}}\left(f\right)$.

$$
\mathord{\text{IsAdditive}} = \mathord{\text{IsAddMonHom}}\left(f\right)
$$

**Lean declaration (line 48)**

```lean
abbrev IsAdditive := IsAddMonHom f
```

## `abbrev`

> Isogenies: finite, flat and surjective homomorphisms.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 51)**

```lean
class abbrev IsIsogeny := IsAddMonHom f, IsFinite f.left, Flat f.left, Surjective f.left
```

## `IsLinear`

> The morphism f from A to B is a homomorphism of group objects that commutes with
> multiplication by every c in R.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 55)**

```lean
class IsLinear extends IsAddMonHom f where smul_id_comp (c : R) : (c • 𝟙 A) ≫ f = c • f
```

## `IsLinear.smul_comp`

**Lemma**

For any parameter $t$, assuming an instance of $\mathord{\text{IsLinear}}\left(f\right)$ is available, $\left(c \cdot t : T \longrightarrow A\right) \gg f$ equals $c \cdot t \gg f$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsLinear}}\left(f\right)\right],\; t, \\
\left(c \cdot t : T \longrightarrow A\right) \gg f = c \cdot t \gg f
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
@[simp] lemma IsLinear.smul_comp [h : IsLinear f] t : (c • t : T ⟶ A) ≫ f = c • t ≫ f
```

## `isAdditive_of_universal`

> A morphism f : A → B of commutative group schemes that is additive on the two projections A
> × A → A is a homomorphism.

**Lemma**

assuming $\left(\mathord{\text{fst}}\left(A, A\right) + \mathord{\text{snd}}\,\ldots\right) \gg f$ equals $\mathord{\text{fst}}\,\ldots \gg f + \mathord{\text{snd}}\,\ldots \gg f$ (denoted by $h$), $\mathord{\text{IsAdditive}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, h : \left(\mathord{\text{fst}}\left(A, A\right) + \mathord{\text{snd}}\,\ldots\right) \gg f = \mathord{\text{fst}}\,\ldots \gg f + \mathord{\text{snd}}\,\ldots \gg f, \\
\mathord{\text{IsAdditive}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma isAdditive_of_universal (h : (fst A A + snd ..) ≫ f = fst .. ≫ f + snd .. ≫ f) :
  IsAdditive f
```

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 70)**

```lean
instance (priority := low) : ModuleObj ℤ A := ⟨by simp⟩
```

## `pullbackAddObj`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 75)**

```lean
@[irreducible] instance pullbackAddObj : AddObj ((pullback b).obj A) where
  add_comm := by simp [← LaxBraided.braided_assoc, ↓← Functor.map_comp, IsCommAddMonObj.add_comm]
```

## `Instance 2`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 78)**

```lean
instance : ModuleObj R ((pullback b).obj A) where
  homModule _ := AddEquiv.module _ (.symm ⟨(mapPullbackAdj b).homEquiv .., by
          delta pullbackAddObj; simp [Adjunction.homEquiv, Functor.map_add']⟩)
  comp_smul := by simp [smul_def, ← homEquiv_naturality_left, homEquiv_counit]
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{IsIso}}\left(f\right)$ is available, provide an instance of $\mathord{\text{IsIso}}\left(\mathord{\text{f.left}}\right)$.

$$
\mathord{\text{IsIso}}\left(\mathord{\text{f.left}}\right)
$$

**Lean declaration (line 85)**

```lean
instance [IsIso f] : IsIso f.left
```

## `Instance 4`

**Typeclass instance**

Given an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{X.hom}}\right)$ is available, an instance of $\mathord{\text{IsSeparated}}\left(\mathord{\text{Y.hom}}\right)$ is available, provide an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{f.1}}\right)$.

$$
\mathord{\text{IsProper}}\left(\mathord{\text{f.1}}\right)
$$

**Lean declaration (line 87)**

```lean
instance [IsProper X.hom] [IsSeparated Y.hom] : IsProper f.1
```

## `Instance 5`

**Typeclass instance**

Given parameter $X$, $Y$, $S$, $d$, parameter $f$, $g$, an instance of $\mathord{@}\mathord{\text{SmoothOfRelativeDimension}}\left(d, X, S, f\right)$ is available, provide an instance of $\mathord{@}\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{\_}}, Y, \mathord{\text{Limits.pullback.snd}}\left(f, g\right)\right)$.

$$
\mathord{@}\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{\_}}, Y, \mathord{\text{Limits.pullback.snd}}\left(f, g\right)\right)
$$

**Lean declaration (line 89)**

```lean
instance {X Y S d} f g [@SmoothOfRelativeDimension d X S f] :
    @SmoothOfRelativeDimension d _ Y (Limits.pullback.snd f g)
```

## `specOver`

> The spectrum of an R-algebra B, as a scheme over Spec R.

**Abbreviation**

Given parameter $R$, $B$, an instance of $\mathord{\text{CommRing}}.\{\text{0}\}\left(R\right)$ is available, $B$ is a commutative ring, an instance of $\mathord{\text{Algebra}}\left(R, B\right)$ is available, define $\mathord{\text{specOver}}\left(R, B\right)$ as $\mathord{\text{CategoryTheory.Over.mk}}\left(\mathord{\text{Spec.map}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{algebraMap}}\left(R, B\right)\right)\right)\right)$.

$$
\mathord{\text{specOver}}\left(R, B\right) = \mathord{\text{CategoryTheory.Over.mk}}\left(\mathord{\text{Spec.map}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{algebraMap}}\left(R, B\right)\right)\right)\right)
$$

**Lean declaration (line 94)**

```lean
abbrev specOver R B [CommRing.{0} R] [CommRing B] [Algebra R B] :=
  CategoryTheory.Over.mk (Spec.map (ofHom (algebraMap R B)))
```

## `translation`

> Translation by a section z of A over S: the S-morphism x ↦ x + z from A to itself.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 98)**

```lean
@[simp] abbrev translation := 𝟙 A + toUnit A ≫ z
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsIso}}\left(\mathord{\text{translation}}\left(z\right)\right)$.

$$
\mathord{\text{IsIso}}\left(\mathord{\text{translation}}\left(z\right)\right)
$$

**Lean declaration (line 100)**

```lean
instance : IsIso (translation z)
```

## `atPoint`

> For c in Pic A and a T-point x of A, the pull-back x^*c in Pic T.

**Definition**

define $\mathord{\text{atPoint}}$ as $\mathord{\text{c.pull}}\left(\mathord{\text{x.left}}\right)$.

$$
\mathord{\text{atPoint}} = \mathord{\text{c.pull}}\left(\mathord{\text{x.left}}\right)
$$

**Lean declaration (line 105)**

```lean
def atPoint := c.pull x.left
```

## `pairing`

> For c in Pic A and T-points x, y of A, the class ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in
> Pic T.

**Definition**

define $\mathord{\text{pairing}}$ as $\mathord{\text{c.atPoint}}\left(x + y\right) - \mathord{\text{c.atPoint}}\left(x\right) - \mathord{\text{c.atPoint}}\left(y\right) + \mathord{\text{c.atPoint}}\left(0\right)$.

$$
\mathord{\text{pairing}} = \mathord{\text{c.atPoint}}\left(x + y\right) - \mathord{\text{c.atPoint}}\left(x\right) - \mathord{\text{c.atPoint}}\left(y\right) + \mathord{\text{c.atPoint}}\left(0\right)
$$

**Lean declaration (line 109)**

```lean
def pairing := c.atPoint (x + y) - c.atPoint x - c.atPoint y + c.atPoint 0
```

## `ParallelogramLaw`

> The parallelogram law for a class c in Pic A: (x+y)^*c + (x−y)^*c + 2·0^*c = 2(x^*c + y^*c)
> in Pic T for all T-points x, y of A and all S-schemes T.

**Definition of the proposition**

For any parameter $T$, parameter $x$, $y$, $\mathord{@}\mathord{\text{atPoint}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, T, c, x + y\right) + \mathord{\text{c.atPoint}}\left(x - y\right) + 2 \cdot \mathord{\text{c.atPoint}}\left(0\right)$ equals $2 \cdot \left(\mathord{\text{c.atPoint}}\left(x\right) + \mathord{\text{c.atPoint}}\left(y\right)\right)$.

$$
\begin{gathered}
\forall\, T,\; x, y, \\
\mathord{@}\mathord{\text{atPoint}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, T, c, x + y\right) + \mathord{\text{c.atPoint}}\left(x - y\right) + 2 \cdot \mathord{\text{c.atPoint}}\left(0\right) = 2 \cdot \left(\mathord{\text{c.atPoint}}\left(x\right) + \mathord{\text{c.atPoint}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
def ParallelogramLaw := ∀ ⦃T⦄ x y,
  @atPoint _ _ T c (x + y) + c.atPoint (x - y) + 2 • c.atPoint 0 = 2 • (c.atPoint x + c.atPoint y)
```

## `specOver.map`

> For an R-algebra homomorphism φ: C→D, the induced morphism Spec D → Spec C of schemes over
> Spec R.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 123)**

```lean
def specOver.map : specOver R D ⟶ specOver R C :=
  Over.homMk (Spec.map (ofHom φ)) (by simp [← Spec.map_comp, ← ofHom_comp])
```

## `specOver.map_comp`

**Lemma**

$\mathord{\text{map}}\left(\psi\right) \gg \mathord{\text{map}}\left(\varphi\right)$ equals $\mathord{\text{map}}\left(\mathord{\text{ψ.comp}}\left(\varphi\right)\right)$.

$$
\mathord{\text{map}}\left(\psi\right) \gg \mathord{\text{map}}\left(\varphi\right) = \mathord{\text{map}}\left(\mathord{\text{ψ.comp}}\left(\varphi\right)\right)
$$

**Lean declaration (line 126)**

```lean
@[reassoc] lemma specOver.map_comp : map ψ ≫ map φ = map (ψ.comp φ)
```

## `specOver.map_id`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 129)**

```lean
@[simp] lemma specOver.map_id : map (.id R C) = 𝟙 _ := OverMorphism.ext (Spec.map_id _)
```

## `specOver.map_bijective`

**Lemma**

$\left(\mathord{\text{map}} : \left(C \mathbin{\text{→ₐ}_{R}} D\right) \to \mathord{\text{\_}}\right).\mathord{\text{Bijective}}$ holds.

$$
\left(\mathord{\text{map}} : \left(C \mathbin{\text{→ₐ}_{R}} D\right) \to \mathord{\text{\_}}\right).\mathord{\text{Bijective}}
$$

**Lean declaration (line 131)**

```lean
lemma specOver.map_bijective : (map : (C →ₐ[R] D) → _).Bijective
```

## `locallyOfFinitePresentation_left`

**Lemma**

assuming an instance of $\mathord{\text{LocallyOfFiniteType}}\left(\mathord{\text{B.hom}}\right)$ is available and an instance of $\mathord{\text{LocallyOfFinitePresentation}}\left(\mathord{\text{A.hom}}\right)$ is available, $\mathord{\text{LocallyOfFinitePresentation}}\left(\mathord{\text{f.left}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[g : \mathord{\text{LocallyOfFiniteType}}\left(\mathord{\text{B.hom}}\right)\right],\; \left[h : \mathord{\text{LocallyOfFinitePresentation}}\left(\mathord{\text{A.hom}}\right)\right], \\
\mathord{\text{LocallyOfFinitePresentation}}\left(\mathord{\text{f.left}}\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma locallyOfFinitePresentation_left [g : LocallyOfFiniteType B.hom] [h :
  LocallyOfFinitePresentation A.hom] :
  LocallyOfFinitePresentation f.left
```

## `exists_isPullback_SpecMap`

**Lemma**

For any parameter $X$, $Y$, parameter $f$, parameter $C$, parameter $i$, assuming an instance of $\mathord{@}\mathord{\text{IsAffineHom}}.\{\text{0}\}\left(X, Y, f\right)$ is available, There exists parameter $P$, $\varphi$, $j$ such that $\mathord{\text{IsPullback}}\left(j, \mathord{@}\mathord{\text{Spec.map}}\left(C, P, \varphi\right), f, i\right)$ holds.

$$
\begin{gathered}
\forall\, X, Y,\; f,\; \left[\mathord{@}\mathord{\text{IsAffineHom}}.\{\text{0}\}\left(X, Y, f\right)\right],\; C,\; i, \\
\exists\, P, \varphi, j,\quad \mathord{\text{IsPullback}}\left(j, \mathord{@}\mathord{\text{Spec.map}}\left(C, P, \varphi\right), f, i\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma exists_isPullback_SpecMap {X Y} f [@IsAffineHom.{0} X Y f] {C} i :
    ∃ P φ j, IsPullback j (@Spec.map C P φ) f i
```

## `eq_zero_iff_factors_zero_section`

**Lemma**

assuming an instance of $\mathord{\text{AddObj}}\left(B\right)$ is available, $f$ equals $0$ if and only if (There exists parameter $l$ such that $l \gg \zeta\left[B\right].\mathord{\text{left}}$ equals $\mathord{\text{f.left}}$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{AddObj}}\left(B\right)\right], \\
f = 0 \iff \left(\exists\, l,\quad l \gg \zeta\left[B\right].\mathord{\text{left}} = \mathord{\text{f.left}}\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma eq_zero_iff_factors_zero_section [AddObj B] : f = 0 ↔ ∃ l, l ≫ ζ[B].left = f.left
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{IsClosedImmersion}}\left(\zeta\left[B\right].\mathord{\text{left}}\right)$.

$$
\mathord{\text{IsClosedImmersion}}\left(\zeta\left[B\right].\mathord{\text{left}}\right)
$$

**Lean declaration (line 150)**

```lean
instance : IsClosedImmersion ζ[B].left
```

## `exists_finite_kernel_ring`

> Let B be a separated commutative group scheme over R and f : A → B finite. The fibre of f
> over the zero section is represented by a closed subscheme Spec S of A, S a finite
> R-algebra, flat if f is flat.

**Lemma**

For any parameter of type $\mathord{\text{IsFinite}}\left(\mathord{\text{f.left}}\right)$ $F$, There exists parameter of type $\mathord{\text{CommAlgCat}}\left(R\right)$ $S$, parameter of type $\mathord{\text{specOver}}\left(R, S\right) \longrightarrow A$ $\iota$ such that $\mathord{\text{Module.Finite}}\left(R, S\right)$ holds and ((assuming an instance of $\mathord{\text{Flat}}\left(\mathord{\text{f.left}}\right)$ is available, $\mathord{\text{Module.Flat}}\left(R, S\right)$ holds) and ($\mathord{\text{IsClosedImmersion}}\left(\mathord{\text{ι.left}}\right)$ holds and ($\iota \gg f$ equals $0$ and (For any parameter $T$, parameter of type $T \longrightarrow A$ $y$, if $y \gg f$ equals $0$, then There exists parameter $z$ such that $z \gg \iota$ equals $y$)))).

$$
\begin{gathered}
\forall\, F : \mathord{\text{IsFinite}}\left(\mathord{\text{f.left}}\right), \\
\exists\, S : \mathord{\text{CommAlgCat}}\left(R\right),\;\iota : \mathord{\text{specOver}}\left(R, S\right) \longrightarrow A,\quad \mathord{\text{Module.Finite}}\left(R, S\right) \land \left(\forall\, \left[\mathord{\text{Flat}}\left(\mathord{\text{f.left}}\right)\right],\quad \mathord{\text{Module.Flat}}\left(R, S\right)\right) \land \mathord{\text{IsClosedImmersion}}\left(\mathord{\text{ι.left}}\right) \land \iota \gg f = 0 \land \left(\forall\, T,\;y : T \longrightarrow A,\quad y \gg f = 0 \Longrightarrow \left(\exists\, z,\quad z \gg \iota = y\right)\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma exists_finite_kernel_ring (F : IsFinite f.left) : ∃ (S : CommAlgCat R) (ι : specOver R S ⟶ A),
  Module.Finite R S ∧ (∀ [Flat f.left], Module.Flat R S) ∧ IsClosedImmersion ι.left ∧ ι ≫ f = 0 ∧
  ∀ ⦃T⦄ (y : T ⟶ A), y ≫ f = 0 → ∃ z, z ≫ ι = y
```

## Lean context

```lean
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Adjunction
  CommRingCat Over Equiv Obj AddMonObj AddGrpObj Functor Over.OverMorphism Spec MorphismProperty

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

attribute [instance] Hom.addCommGroup

attribute [reducible, instance] ModuleObj.homModule

variable {A B T X Y : Over S} [AddObj A] [AddObj B] {R : outParam _} [CommRing R] [ModuleObj R A]
  [ModuleObj R B] (c : R) (f : A ⟶ B)

variable {f}

attribute [simp] comp_add ModuleObj.comp_smul add_comp comp_neg comp_sub sub_comp comp_nsmul
  nsmul_comp comp_zsmul zsmul_comp

omit [ModuleObj R A] in instance [IsAdditive f] : IsAdditive (c • f) :=
  isAdditive_of_universal (by simp)

variable (c : Pic A.left) (x y : T ⟶ A) (f : X ⟶ Y) (z : 𝟙_ _ ⟶ A)

namespace Pic

end Pic

variable {R C D : Type} [CommRing R] [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
  {E : Type} [CommRing E] [Algebra R E] (φ : C →ₐ[R] D) (ψ : D →ₐ[R] E)

variable {R : _} [CommRing R] {A B : Over (Spec ⟨R⟩)} {f : A ⟶ B}

variable [AddObj B] [IsSeparated B.hom]
```
