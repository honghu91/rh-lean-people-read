# Mathematical notes on `AcyclicTests.lean`

Source file `src/Lib/Cohomology/Etale/AcyclicTests.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> Part of: Proper base change; invariance under extension of algebraically closed fields (known
> result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).
> 
> This file: Relatively representable (affine) maps of functors on rings: pullbacks, closed and open
> loci. Tests are acyclic; tests and locally constant functions commute with filtered colimits.

## `IsRelAffine`

> The property of a map X → Y of set-valued functors on rings that its pull-back along every
> point h_A → Y is representable, of the form h_B → h_A.

**Abbreviation**

define $\mathord{\text{IsRelAffine}}$ as $\mathord{\text{reprFunctor.relativelyRepresentable}}$ with values of type $\mathord{\text{MorphismProperty}}\left(\mathord{\text{PointFunctor}}\right)$.

$$
\mathord{\text{IsRelAffine}} = \mathord{\text{reprFunctor.relativelyRepresentable}}
$$

**Lean declaration (line 19)**

```lean
abbrev IsRelAffine : MorphismProperty PointFunctor := reprFunctor.relativelyRepresentable
```

## `IsRelAffine.baseChange`

**Lemma**

if $\mathord{\text{IsRelAffine}}\left(p\right)$ holds and $\mathord{\text{IsPullback}}\left(v, q, p, u\right)$ holds, then $\mathord{@}\mathord{\text{IsRelAffine}}\left(V, W, q\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsRelAffine}}\left(p\right)\;\Longrightarrow \\
\mathord{\text{IsPullback}}\left(v, q, p, u\right)\;\Longrightarrow \\
\mathord{@}\mathord{\text{IsRelAffine}}\left(V, W, q\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma IsRelAffine.baseChange : IsRelAffine p → IsPullback v q p u → @IsRelAffine V W q
```

## `IsRelAffine.comp`

**Lemma**

if $\mathord{@}\mathord{\text{IsRelAffine}}\left(W, X, v\right)$ holds and $\mathord{\text{IsRelAffine}}\left(p\right)$ holds, then $\mathord{\text{IsRelAffine}}\left(v \gg p\right)$ holds.

$$
\begin{gathered}
\mathord{@}\mathord{\text{IsRelAffine}}\left(W, X, v\right)\;\Longrightarrow \\
\mathord{\text{IsRelAffine}}\left(p\right)\;\Longrightarrow \\
\mathord{\text{IsRelAffine}}\left(v \gg p\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma IsRelAffine.comp : @IsRelAffine W X v → IsRelAffine p → IsRelAffine (v ≫ p)
```

## `unitPoints_le_range_reprMap`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 27)**

```lean
lemma unitPoints_le_range_reprMap L [CommRing L] [Algebra R L] M [IsLocalization (R := R) M L] :
  unitPoints (𝟙 _) M ≤ .range (reprMap (ofHom (algebraMap R L))) := fun _ _ _ ↦
  ⟨⟨_⟩, congr(⟨ofHom $(lift_comp (by simpa))⟩)⟩
```

## `isRelAffine_of_zero_unit_locus`

**Lemma**

For any parameter $U$, assuming For any parameter $R$, parameter $y$, There exists parameter of type $\mathord{\text{Set}}\left(\mathord{\text{\_}}\right)$ $A$, $N$ such that For any parameter $B$, $f$, $\mathord{@}\mathord{\text{Y.map}}\left(R, B, f, y\right)$ belongs to $U\left(B\right)$ if and only if ((For any parameter $a$, if $a$ belongs to $A$, then $f\left(a\right)$ equals $0$) and (For any parameter $a$, if $a$ belongs to $N$, then $\mathord{\text{IsUnit}}\left(f\left(a\right)\right)$ holds)) (denoted by $h$), $\mathord{\text{IsRelAffine}}\left(\mathord{\text{Subfunctor.ι}}\left(U\right)\right)$ holds.

$$
\begin{gathered}
\forall\, U,\; h : \forall\, R,\;y,\quad \exists\, A, N : \mathord{\text{Set}}\left(\mathord{\text{\_}}\right),\quad \forall\, B, f,\quad \mathord{@}\mathord{\text{Y.map}}\left(R, B, f, y\right) \in U\left(B\right) \iff \left(\forall\, a,\quad a \in A \Longrightarrow f\left(a\right) = 0\right) \land \left(\forall\, a,\quad a \in N \Longrightarrow \mathord{\text{IsUnit}}\left(f\left(a\right)\right)\right), \\
\mathord{\text{IsRelAffine}}\left(\mathord{\text{Subfunctor.ι}}\left(U\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma isRelAffine_of_zero_unit_locus {U} (h : ∀ {R} y, ∃ A N : Set _, ∀ B f, @Y.map R B f y ∈ U B ↔
  (∀ a ∈ A, f a = 0) ∧ ∀ a ∈ N, IsUnit (f a)) : IsRelAffine (Subfunctor.ι U)
```

## `isRelAffine_zeroPoints`

**Lemma**

$\mathord{\text{IsRelAffine}}\left(\mathord{\text{zeroPoints}}\left(s, I\right).\iota\right)$ holds.

$$
\mathord{\text{IsRelAffine}}\left(\mathord{\text{zeroPoints}}\left(s, I\right).\iota\right)
$$

**Lean declaration (line 42)**

```lean
lemma isRelAffine_zeroPoints : IsRelAffine (zeroPoints s I).ι
```

## `isFilteredColimit_locConstSpec`

**Lemma**

For any parameter of type $\mathord{\text{Cocone}}\left(L\right)$ $c$, assuming For any parameter of type $\mathord{\text{c.pt}}$ $y$, There exists parameter $j$, $x$ such that $\mathord{\text{c.ι}}\left(j, x\right)$ equals $y$ (denoted by $s$) and For any parameter $j$, $x$, if $\mathord{\text{c.ι}}\left(j, x\right)$ equals $0$, then There exists parameter $i$, $f$ such that $\mathord{@}\mathord{\text{L.map}}\left(j, i, f, x\right)$ equals $0$ (denoted by $h$), $\mathord{\text{IsFilteredColimit}}\left(\mathord{\text{locConstSpec}}\left(\Lambda\right).\mathord{\text{mapCocone}}\left(c\right)\right)$ holds.

$$
\begin{gathered}
\forall\, c : \mathord{\text{Cocone}}\left(L\right),\; s : \forall\, y : \mathord{\text{c.pt}},\quad \exists\, j, x,\quad \mathord{\text{c.ι}}\left(j, x\right) = y,\; h : \forall\, j, x,\quad \mathord{\text{c.ι}}\left(j, x\right) = 0 \Longrightarrow \left(\exists\, i, f,\quad \mathord{@}\mathord{\text{L.map}}\left(j, i, f, x\right) = 0\right), \\
\mathord{\text{IsFilteredColimit}}\left(\mathord{\text{locConstSpec}}\left(\Lambda\right).\mathord{\text{mapCocone}}\left(c\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma isFilteredColimit_locConstSpec {c : Cocone L} (s : ∀ y : c.pt, ∃ j x, c.ι j x = y) (h : ∀ j x,
  c.ι j x = 0 → ∃ i f, @L.map j i f x = 0) : IsFilteredColimit ((locConstSpec Λ).mapCocone c)
```

## `locConstClass`

> For q: T → h_B on test rings, the map from locally constant functions Spec B → Λ to Hⁿ(T,
> Λ): pull-back along q for n = 0, zero for n > 0.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 62)**

```lean
noncomputable def locConstClass : ∀ n, locConstSpec Λ B →+ H (freeAb T) (locConstCoeff Λ) n
  | 0 => .comp (.mk' mk₀ mk₀_add)
    ((Comparison.homOfValue ⟨testIncl, 𝟙 (_ ⋙ liftCoeff _)⟩ q).comp (.mk' _ (by tauto))) | _ => 0
```

## `IsAcyclicOver`

> Property of q: T → h_B on tests: pull-back LC(Spec B, Λ) → H^0(T, Λ) is bijective and H^n(T,
> Λ) = 0 for n > 0.

**Definition of the proposition**

For any parameter $\Lambda$, $\mathord{\text{Injective}}\left(\mathord{@}\mathord{\text{locConstClass}}\left(\Lambda, B, T, q, 0\right)\right)$ holds and (For any parameter $n$, $\mathord{\text{Surjective}}\left(\mathord{@}\mathord{\text{locConstClass}}\left(\Lambda, B, T, q, n\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \Lambda, \\
\mathord{\text{Injective}}\left(\mathord{@}\mathord{\text{locConstClass}}\left(\Lambda, B, T, q, 0\right)\right) \land \left(\forall\, n,\quad \mathord{\text{Surjective}}\left(\mathord{@}\mathord{\text{locConstClass}}\left(\Lambda, B, T, q, n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
def IsAcyclicOver Λ := Injective (@locConstClass Λ B T q 0) ∧ ∀ n,
  Surjective (@locConstClass Λ B T q n)
```

## `map_locConstClass`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 73)**

```lean
lemma map_locConstClass {e f f'} (h : ∀ c x, (locConstSpec Λ).map (q c (e c x)).1 f = (locConstSpec
  Λ).map (q' c x).1 f') : ∀ n, .map _ (freeAb.map e) n (locConstClass q n f) = locConstClass q' n f'
  | 0 => (mk₀_comp_mk₀ ..).trans (congrArg _ (freeAb.hom_ext fun _ _ ↦ congr(⟨$(by tauto)⟩)))
  | _+1 => map_zero _
```

## `bijective_const_of_isDomain`

**Lemma**

For any parameter $\Lambda$, assuming an instance of $\mathord{\text{IsDomain}}\left(B\right)$ is available, $\mathord{\text{Bijective}}\left(\left(\left(\left\langle \mathord{\text{.const}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right) \right\rangle : \Lambda \to \mathord{\text{ULift}}.\{\text{1}\}\left(\mathord{\text{LocallyConstant}}\left(\mathord{\text{PrimeSpectrum}}\left(B\right), \Lambda\right)\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \Lambda,\; \left[\mathord{\text{IsDomain}}\left(B\right)\right], \\
\mathord{\text{Bijective}}\left(\left(\left(\left\langle \mathord{\text{.const}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right) \right\rangle : \Lambda \to \mathord{\text{ULift}}.\{\text{1}\}\left(\mathord{\text{LocallyConstant}}\left(\mathord{\text{PrimeSpectrum}}\left(B\right), \Lambda\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma bijective_const_of_isDomain {Λ} [IsDomain B] :
  Bijective (⟨.const _ ·⟩ : Λ → ULift.{1} (LocallyConstant
  (PrimeSpectrum B) Λ))
```

## `IsAcyclicOver.isCohomEquiv`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 82)**

```lean
lemma IsAcyclicOver.isCohomEquiv (a : IsDomain B) (b : IsDomain B') u (h : IsAcyclicOver q Λ)
    (h' : IsAcyclicOver q' Λ) : IsCohomEquiv (locConstCoeff Λ) (@freeAb.map T' T u)
  | 0 => (bijective_iff_of_comm_sq (by exact fun _ ↦ map_locConstClass (by tauto) 0) (.comp ⟨h.1,
    h.2 0⟩ (down_bijective.comp bijective_const_of_isDomain)) (.comp ⟨h'.1,
    h'.2 0⟩ (down_bijective.comp bijective_const_of_isDomain))).1 bijective_id
  | _+1 => ⟨(h.2 _).forall₂.2 (by tauto), (h'.2 _).forall.2 fun _ ↦ ⟨_, map_zero _⟩⟩
```

## `IsTest.filtered_colimit`

> A filtered colimit of test rings is a test ring.

**Lemma**

For any parameter of type $\forall\, j,\quad \mathord{\text{IsTest}}\left(\mathord{\text{L.obj}}\left(j\right)\right)$ $h$, $\mathord{\text{IsTest}}\left(\uparrow \mathord{\text{colimit}}\left(L\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, j,\quad \mathord{\text{IsTest}}\left(\mathord{\text{L.obj}}\left(j\right)\right), \\
\mathord{\text{IsTest}}\left(\uparrow \mathord{\text{colimit}}\left(L\right)\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma IsTest.filtered_colimit (h : ∀ j, IsTest (L.obj j)) : IsTest ↑(colimit L)
```

## `IsAcyclicOver.of_bijective`

> If B is a test ring and q : T → h_B is bijective on points in every test ring, then H⁰(T, Λ)
> is, via q, the group of locally constant functions Spec B → Λ, and Hⁿ(T, Λ) = 0 for n > 0.

**Lemma**

For any parameter of type $\mathord{\text{IsTest}}\left(B\right)$ $h$, parameter of type $\forall\, C,\quad \mathord{\text{Bijective}}\left(q\left(C\right)\right)$ $b$, $\mathord{\text{IsAcyclicOver}}\left(q, \Lambda\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsTest}}\left(B\right),\; b : \forall\, C,\quad \mathord{\text{Bijective}}\left(q\left(C\right)\right), \\
\mathord{\text{IsAcyclicOver}}\left(q, \Lambda\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma IsAcyclicOver.of_bijective (h : IsTest B) (b : ∀ {C}, Bijective (q C)) : IsAcyclicOver q Λ
```

## `onTests`

> The functor restricting a set-valued functor on commutative rings to the full subcategory of
> test rings, by precomposition with the inclusion.

**Abbreviation**

define $\mathord{\text{onTests}}$ as $\mathord{\text{restrictAlong}}\left(\left(D := \mathord{\text{Type}}\left(1\right)\right), \mathord{\text{testIncl}}\right)$.

$$
\mathord{\text{onTests}} = \mathord{\text{restrictAlong}}\left(\left(D := \mathord{\text{Type}}\left(1\right)\right), \mathord{\text{testIncl}}\right)
$$

**Lean declaration (line 111)**

```lean
abbrev onTests := restrictAlong (D := Type 1) testIncl
```

## `continuousUpTo_locConstCoeff`

> If a test ring A is the filtered colimit, as a ring, of test rings A_j, then the
> Λ-cohomology H^n(h_A) on test rings is the colimit of the H^n(h_{A_j}), for every n.

**Lemma**

For any parameter of type $\forall\, j,\quad \mathord{\text{IsTest}}\left(L\left(j\right)\right)$ $h$, For any parameter $r$, $\mathord{\text{ContinuousUpTo}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \left(\mathord{\text{reprFunctor}} \mathbin{\text{⋙}} \mathord{\text{onTests}}\right).\mathord{\text{mapCone}}\left(\mathord{\text{cocone}}\left(L\right).\mathord{\text{op}}\right), r\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, j,\quad \mathord{\text{IsTest}}\left(L\left(j\right)\right), \\
\forall\, r, \\
\mathord{\text{ContinuousUpTo}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \left(\mathord{\text{reprFunctor}} \mathbin{\text{⋙}} \mathord{\text{onTests}}\right).\mathord{\text{mapCone}}\left(\mathord{\text{cocone}}\left(L\right).\mathord{\text{op}}\right), r\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma continuousUpTo_locConstCoeff (h : ∀ j, IsTest (L j)) :
    ∀ r, ContinuousUpTo (locConstCoeff Λ) ((reprFunctor ⋙ onTests).mapCone (cocone L).op) r
```

## Lean context

```lean
open CategoryTheory CommRingCat IsLocalization Ideal Quotient

variable {X Y W V : PointFunctor} {p : X ⟶ Y} {u : W ⟶ Y} {q v R} (s : X ⟶ reprBy R) (I)

open Limits colimit Concrete Function Abelian.Ext LocallyConstant PrimeSpectrum Comparison ULift
  IsFiltered

variable {Λ : Ab} {J B B' T T'} (q : T ⟶ testIncl ⋙ reprBy B) {q' :
  T' ⟶ testIncl ⋙ reprBy B'} [SmallCategory J] [IsFiltered J] {L : J ⥤ CommRingCat}

variable {q}
```
