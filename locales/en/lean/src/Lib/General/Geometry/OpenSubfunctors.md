# Mathematical notes on `OpenSubfunctors.lean`

Source file `src/Lib/General/Geometry/OpenSubfunctors.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Functor-of-points basics: open and separated subfunctors, étale charts, atlases,
> complements of points.

## `HodgeTest`

> A test for Hodge cohomology over k: a commutative k-algebra A and a finite index set ι,
> standing for the pair (A, M) with M = A^ι.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 18)**

```lean
structure HodgeTest where (baseAlg : CommAlg k) (Index) [fintypeIndex : Fintype
                            Index] [linearOrderIndex : LinearOrder Index]
```

## `affineSpace`

> Affine d-space: the functor A ↦ A^d on k-algebras.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 24)**

```lean
def affineSpace : CommAlg k ⥤ Type 1 := .mk (ULift <| Fin d → ·) fun f ↦ ↾(⟨f ∘ ·.1⟩)
```

## `unimodular`

> The subfunctor of affine d-space of vectors whose entries generate the unit ideal: the
> complement of the origin.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 30)**

```lean
def unimodular {d} : Subfunctor (affineSpace k d) :=
  ⟨fun _ ↦ {v | span (range v.1) = ⊤}, by delta affineSpace; simp_all⟩
```

## `structureMap`

> The structure map k → A of a k-algebra A.

**Abbreviation**

define $\mathord{\text{structureMap}}$ as $\mathord{\text{ofHom}}\left(\mathord{\text{Algebra.ofId}}\,\ldots\right)$ with values of type $\mathord{\text{of}}\left(k, k\right) \longrightarrow A$.

$$
\mathord{\text{structureMap}} = \mathord{\text{ofHom}}\left(\mathord{\text{Algebra.ofId}}\,\ldots\right)
$$

**Lean declaration (line 34)**

```lean
@[simp] abbrev structureMap : of k k ⟶ A := ofHom (Algebra.ofId ..)
```

## `fieldLocus`

> The subfunctor of points x in X(A) whose image in X(K) satisfies P for every map from A to a
> field K.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 38)**

```lean
def fieldLocus : Subfunctor X := ⟨fun _ ↦ {x | ∀ K φ, IsField K.1 → P K (X.map φ x)},
  by grind [=_ X.map_comp_apply]⟩
```

## `ComesFromPoints`

> For a set s of k-points of X and a k-algebra K, the point x of X(K) is the image of some
> point of s.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Set}}\left(\mathord{\text{\_}}\right)$ $s$, parameter $K$, parameter of type $X\left(K\right)$ $x$, There exists parameter $z$ such that $z$ belongs to $s$ and $x$ equals $\mathord{\text{X.map}}\left(\mathord{\text{structureMap}}, z\right)$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{Set}}\left(\mathord{\text{\_}}\right),\; K,\; x : X\left(K\right), \\
\exists\, z,\quad z \in s \land x = \mathord{\text{X.map}}\left(\mathord{\text{structureMap}}, z\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
def ComesFromPoints (s : Set _) K (x : X K) := ∃ z ∈ s, x = X.map structureMap z
```

## `offPoints`

> For a set s of k-points of X, the subfunctor of points none of whose values in fields comes
> from s.

**Definition**

Given parameter $s$, define $\mathord{\text{offPoints}}\left(s\right)$ as $\mathord{@}\mathord{\text{fieldLocus}}\left(k, \mathord{\text{\_}}, X, \left(\neg \mathord{\text{ComesFromPoints}}\left(s, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{offPoints}}\left(s\right) = \mathord{@}\mathord{\text{fieldLocus}}\left(k, \mathord{\text{\_}}, X, \left(\neg \mathord{\text{ComesFromPoints}}\left(s, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 47)**

```lean
def offPoints s := @fieldLocus k _ X (¬ComesFromPoints s · ·)
```

## `IsOpenSub`

> V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A such that, for φ: A → B,
> φ(x) ∈ V(B) iff φ(I)B = B.

**Definition of the proposition**

For any parameter $A$, $x$, There exists parameter $I$ such that For any parameter $B$, $\varphi$, $\mathord{@}\mathord{\text{X.map}}\left(A, B, \varphi, x\right)$ belongs to $V\left(B\right)$ if and only if $\mathord{\text{map}}\left(\mathord{\text{φ.hom}}, I\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, A, x, \\
\exists\, I,\quad \forall\, B, \varphi,\quad \mathord{@}\mathord{\text{X.map}}\left(A, B, \varphi, x\right) \in V\left(B\right) \iff \mathord{\text{map}}\left(\mathord{\text{φ.hom}}, I\right) = \top
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
def IsOpenSub := ∀ A x, ∃ I, ∀ B φ, @X.map A B φ x ∈ V B ↔ map φ.hom I = ⊤
```

## `IsSepFunctor`

> X is separated: for x, y in X(A) there is an ideal J of A such that φ: A → B makes x and y
> equal exactly when φ kills J.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 57)**

```lean
class IsSepFunctor where exists_ideal A x y : ∃ J, ∀ B φ, @X.map A B φ x = X.map φ y ↔ J ≤ ker φ.hom
```

## `IsAffinelyCovered`

> The functor X on k-algebras is separated, and for some k-algebra B and y in X(B) the map h_B
> → X given by y is onto at every algebra ι(c).

**Definition of the proposition**

For any parameter $X$, $\mathord{\text{IsSepFunctor}}\left(X\right)$ holds and (There exists parameter $B$, $y$ such that $\mathord{\text{IsPointwiseSurjective}}\left(\mathord{\text{ι.whiskerLeft}}\left(\mathord{@}\mathord{\text{pointMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, B, y\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, X, \\
\mathord{\text{IsSepFunctor}}\left(X\right) \land \left(\exists\, B, y,\quad \mathord{\text{IsPointwiseSurjective}}\left(\mathord{\text{ι.whiskerLeft}}\left(\mathord{@}\mathord{\text{pointMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, B, y\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
def IsAffinelyCovered X := IsSepFunctor X ∧ ∃ B y,
  IsPointwiseSurjective (ι.whiskerLeft (@pointMap _ _ X B y))
```

## `HasCoveringPoints`

> Every k-algebra B with a map to some ι(c) has a map y : B → ι(c') such that each map B →
> ι(A) is ι(f) ∘ y for some f : c' → A.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 66)**

```lean
class HasCoveringPoints where
  exists_surjective_point B {c} (z : (ι ⋙ reprBy B) c) : ∃ᵉ (c') (y : (ι ⋙ reprBy B) c'),
    IsPointwiseSurjective (pointMap y)
```

## `offDiagonal`

> The complement of the diagonal in X × X: pairs of points whose values in every field are
> distinct.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 72)**

```lean
def offDiagonal := @fieldLocus k _ (X ⊗ X) fun _ x ↦ x.1 ≠ x.2
```

## `EtaleChart`

> A chart of X: a k-algebra R with finitely many étale coordinates and a point y in X(R) that
> embeds Spec R as an open subfunctor.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 76)**

```lean
structure EtaleChart where
  (R) point : X R
  coordinate : Fin d → R
  etale : (MvPolynomial.aeval (R := k) coordinate).1.Etale
  injective A : Injective (@X.map R A · point)
  isOpenSub : IsOpenSub (.range (pointMap point))
```

## `IsSquareZero`

> φ: A → B is a square-zero extension: surjective, with kernel of square zero.

**Definition of the proposition**

$\mathord{\text{Surjective}}\left(\varphi\right)$ holds and $\mathord{\text{ker}}\left(\mathord{\text{φ.hom}}\right)^{2}$ equals $\bot$.

$$
\mathord{\text{Surjective}}\left(\varphi\right) \land \mathord{\text{ker}}\left(\mathord{\text{φ.hom}}\right)^{2} = \bot
$$

**Lean declaration (line 86)**

```lean
def IsSquareZero := Surjective φ ∧ ker φ.hom ^ 2 = ⊥
```

## `EtaleChart.locus`

> For a chart (R,y) of X, the open subfunctor that is the image of Spec R → X, φ ↦ φ(y).

**Abbreviation**

define $\mathord{\text{EtaleChart.locus}}$ as $\mathord{\text{Subfunctor.range}}\left(\mathord{\text{pointMap}}\left(\mathord{\text{a.point}}\right)\right)$.

$$
\mathord{\text{EtaleChart.locus}} = \mathord{\text{Subfunctor.range}}\left(\mathord{\text{pointMap}}\left(\mathord{\text{a.point}}\right)\right)
$$

**Lean declaration (line 89)**

```lean
abbrev EtaleChart.locus := Subfunctor.range (pointMap a.point)
```

## `EtaleChart.mono_pointMap`

**Typeclass instance**

provide an instance of $\mathord{\text{Mono}}\left(\mathord{\text{pointMap}}\left(\mathord{\text{a.point}}\right)\right)$.

$$
\mathord{\text{Mono}}\left(\mathord{\text{pointMap}}\left(\mathord{\text{a.point}}\right)\right)
$$

**Lean declaration (line 91)**

```lean
instance EtaleChart.mono_pointMap : Mono (pointMap a.point)
```

## `EtaleChart.eq_comp_of_map_point_eq`

**Lemma**

For any parameter $\psi$, $\chi$, assuming $\mathord{\text{X.map}}\left(\chi, \mathord{\text{a.point}}\right)$ equals $\mathord{\text{X.map}}\left(\varphi, \mathord{\text{X.map}}\left(\psi, \mathord{\text{a.point}}\right)\right)$ (denoted by $e$), $\chi$ equals $\psi \gg \varphi$.

$$
\begin{gathered}
\forall\, \psi, \chi,\; e : \mathord{\text{X.map}}\left(\chi, \mathord{\text{a.point}}\right) = \mathord{\text{X.map}}\left(\varphi, \mathord{\text{X.map}}\left(\psi, \mathord{\text{a.point}}\right)\right), \\
\chi = \psi \gg \varphi
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma EtaleChart.eq_comp_of_map_point_eq {ψ χ} (e : X.map χ a.point = X.map φ (X.map ψ a.point)) :
  χ = ψ ≫ φ
```

## `projSpace.span_eq_top_of_isUnit`

**Lemma**

For any parameter $i$, if $\mathord{\text{IsUnit}}\left(v\left(i\right)\right)$ holds, then $\mathord{\text{span}}\left(\mathord{\text{range}}\left(v\right)\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{IsUnit}}\left(v\left(i\right)\right)\;\Longrightarrow \\
\mathord{\text{span}}\left(\mathord{\text{range}}\left(v\right)\right) = \top
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma projSpace.span_eq_top_of_isUnit i : IsUnit (v i) → span (range v) = ⊤
```

## `map_eq_top_iff_fields`

**Lemma**

$\mathord{\text{I.map}}\left(\mathord{\text{φ.hom}}\right)$ equals $\top$ if and only if (For any parameter $K$, parameter of type $B \longrightarrow K$ $\psi$, if $\mathord{\text{IsField}}\left(K\right)$ holds, then it is not the case that $I$ is less than or equal to $\mathord{\text{ker}}\left(\left(\varphi \gg \psi\right).\mathord{\text{hom}}\right)$).

$$
\mathord{\text{I.map}}\left(\mathord{\text{φ.hom}}\right) = \top \iff \left(\forall\, K,\;\psi : B \longrightarrow K,\quad \mathord{\text{IsField}}\left(K\right) \Longrightarrow \neg I \le \mathord{\text{ker}}\left(\left(\varphi \gg \psi\right).\mathord{\text{hom}}\right)\right)
$$

**Lean declaration (line 100)**

```lean
lemma map_eq_top_iff_fields : I.map φ.hom = ⊤ ↔ ∀ K (ψ : B ⟶ K), IsField K → ¬I ≤
  ker (φ ≫ ψ).hom
```

## `IsOpenSub.fieldLocus_le`

**Lemma**

if $\mathord{\text{IsOpenSub}}\left(V\right)$ holds, then $\mathord{\text{fieldLocus}}\left(V\right)$ is less than or equal to $V$.

$$
\begin{gathered}
\mathord{\text{IsOpenSub}}\left(V\right)\;\Longrightarrow \\
\mathord{\text{fieldLocus}}\left(V\right) \le V
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma IsOpenSub.fieldLocus_le : IsOpenSub V → fieldLocus V ≤ V
```

## `IsOpenSub.exists_basicOpen`

**Lemma**

For any parameter of type $\mathord{\text{IsOpenSub}}\left(V\right)$ $h$, parameter $x$, parameter of type $\mathord{\text{IsField}}\left(B\right)$ $k$, assuming $\mathord{\text{X.map}}\left(\varphi, x\right)$ belongs to $V\left(B\right)$ (denoted by $e$), There exists parameter $f$ such that $\varphi\left(f\right)$ does not equal $0$ and (For any parameter $B$, $\psi$, if $\mathord{\text{IsUnit}}\left(\psi\left(f\right)\right)$ holds, then $\mathord{\text{X.map}}\left(\psi, x\right)$ belongs to $V\left(B\right)$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsOpenSub}}\left(V\right),\; x,\; k : \mathord{\text{IsField}}\left(B\right),\; e : \mathord{\text{X.map}}\left(\varphi, x\right) \in V\left(B\right), \\
\exists\, f,\quad \varphi\left(f\right) \ne 0 \land \left(\forall\, B, \psi,\quad \mathord{\text{IsUnit}}\left(\psi\left(f\right)\right) \Longrightarrow \mathord{\text{X.map}}\left(\psi, x\right) \in V\left(B\right)\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma IsOpenSub.exists_basicOpen (h : IsOpenSub V) x (k : IsField B) (e : X.map φ x ∈ V B) : ∃ f,
  φ f ≠ 0 ∧ ∀ B ψ, IsUnit (ψ f) → X.map ψ x ∈ V B
```

## `isOpenSub_fieldLocus`

**Lemma**

assuming For any parameter $A$, $x$, There exists parameter $J$ such that For any parameter $K$, $\varphi$, if $\mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right)$ holds, then $P\left(K, \mathord{@}\mathord{\text{X.map}}\left(A, K, \varphi, x\right)\right)$ holds if and only if it is not the case that $J$ is less than or equal to $\mathord{\text{ker}}\left(\mathord{\text{φ.hom}}\right)$ (denoted by $h$), $\mathord{\text{IsOpenSub}}\left(\mathord{\text{fieldLocus}}\left(P\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, A, x,\quad \exists\, J,\quad \forall\, K, \varphi,\quad \mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right) \Longrightarrow \left(P\left(K, \mathord{@}\mathord{\text{X.map}}\left(A, K, \varphi, x\right)\right) \iff \neg J \le \mathord{\text{ker}}\left(\mathord{\text{φ.hom}}\right)\right), \\
\mathord{\text{IsOpenSub}}\left(\mathord{\text{fieldLocus}}\left(P\right)\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma isOpenSub_fieldLocus (h : ∀ A x, ∃ J, ∀ K φ, IsField K.1 →
  (P K (@X.map A K φ x) ↔ ¬J ≤ ker φ.hom)) :
  IsOpenSub (fieldLocus P)
```

## `IsOpenSub.mem_of_isSquareZero`

**Lemma**

For any parameter of type $\mathord{\text{IsOpenSub}}\left(V\right)$ $h$, parameter of type $\mathord{\text{IsSquareZero}}\left(\varphi\right)$ $s$, parameter $x$, if $\mathord{\text{X.map}}\left(\varphi, x\right)$ belongs to $V\left(B\right)$, then $x$ belongs to $V\left(A\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsOpenSub}}\left(V\right),\; s : \mathord{\text{IsSquareZero}}\left(\varphi\right),\; x, \\
\mathord{\text{X.map}}\left(\varphi, x\right) \in V\left(B\right)\;\Longrightarrow \\
x \in V\left(A\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma IsOpenSub.mem_of_isSquareZero (h : IsOpenSub V) (s : IsSquareZero φ) x : X.map φ x ∈ V B →
  x ∈ V A
```

## `IsOpenSub.inf`

**Lemma**

For any parameter $W$, parameter of type $\mathord{\text{IsOpenSub}}\left(V\right)$ $h$, parameter of type $\mathord{\text{IsOpenSub}}\left(W\right)$ $h'$, $\mathord{\text{IsOpenSub}}\left(V \sqcap W\right)$ holds.

$$
\begin{gathered}
\forall\, W,\; h : \mathord{\text{IsOpenSub}}\left(V\right),\; h' : \mathord{\text{IsOpenSub}}\left(W\right), \\
\mathord{\text{IsOpenSub}}\left(V \sqcap W\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma IsOpenSub.inf {W} (h : IsOpenSub V) (h' : IsOpenSub W) : IsOpenSub (V ⊓ W)
```

## `IsOpenSub.preimage`

**Lemma**

For any parameter of type $\mathord{\text{IsOpenSub}}\left(V\right)$ $h$, parameter $u$, $\mathord{@}\mathord{\text{IsOpenSub}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, Y, \mathord{\text{V.preimage}}\left(u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsOpenSub}}\left(V\right),\; u, \\
\mathord{@}\mathord{\text{IsOpenSub}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, Y, \mathord{\text{V.preimage}}\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma IsOpenSub.preimage (h : IsOpenSub V) u : @IsOpenSub _ _ Y (V.preimage u)
```

## `IsOpenSub.whisker_restrictAlg`

**Lemma**

For any parameter $E$, parameter of type $\mathord{\text{IsOpenSub}}\left(V\right)$ $h$, assuming $E$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, E\right)$ is available, $\mathord{\text{IsOpenSub}}\left(\mathord{\text{V.whisker}}\left(\mathord{\text{restrictAlg}}\left(k, E\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{CommRing}}\left(E\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, E\right)\right],\; h : \mathord{\text{IsOpenSub}}\left(V\right), \\
\mathord{\text{IsOpenSub}}\left(\mathord{\text{V.whisker}}\left(\mathord{\text{restrictAlg}}\left(k, E\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma IsOpenSub.whisker_restrictAlg {E} [CommRing E] [Algebra k E] (h : IsOpenSub V) :
  IsOpenSub (V.whisker (restrictAlg k E))
```

## `map_map_structureMap`

**Lemma**

For any parameter $z$, $\mathord{\text{X.map}}\left(\varphi, \mathord{\text{X.map}}\left(\mathord{\text{structureMap}}, z\right)\right)$ equals $\mathord{\text{X.map}}\left(\mathord{\text{structureMap}}, z\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{X.map}}\left(\varphi, \mathord{\text{X.map}}\left(\mathord{\text{structureMap}}, z\right)\right) = \mathord{\text{X.map}}\left(\mathord{\text{structureMap}}, z\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
@[simp] lemma map_map_structureMap z : X.map φ (X.map structureMap z) = X.map structureMap z
```

## `isOpenSub_offPoints`

**Lemma**

For any parameter of type $\mathord{\text{Set}}\left(\mathord{\text{\_}}\right)$ $s$, assuming an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available and an instance of $\mathord{\text{Finite}}\left(s\right)$ is available, $\mathord{@}\mathord{\text{IsOpenSub}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, \mathord{\text{offPoints}}\left(s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSepFunctor}}\left(X\right)\right],\; s : \mathord{\text{Set}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{Finite}}\left(s\right)\right], \\
\mathord{@}\mathord{\text{IsOpenSub}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, \mathord{\text{offPoints}}\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma isOpenSub_offPoints [IsSepFunctor X] {s : Set _} [Finite s] :
  @IsOpenSub _ _ X (offPoints s)
```

## `isOpenSub_offDiagonal`

**Lemma**

assuming an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available, $\mathord{\text{IsOpenSub}}\left(\mathord{\text{offDiagonal}}\left(X\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSepFunctor}}\left(X\right)\right], \\
\mathord{\text{IsOpenSub}}\left(\mathord{\text{offDiagonal}}\left(X\right)\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma isOpenSub_offDiagonal [IsSepFunctor X] : IsOpenSub (offDiagonal X)
```

## `mem_offDiagonal_of_ne`

**Lemma**

For any parameter of type $\mathord{\text{IsField}}\left(A\right)$ $k$, parameter $x$, $y$, assuming an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available and $x$ does not equal $y$ (denoted by $e$), $\left(x, y\right)$ belongs to $\mathord{\text{offDiagonal}}\left(X, A\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSepFunctor}}\left(X\right)\right],\; k : \mathord{\text{IsField}}\left(A\right),\; x, y,\; e : x \ne y, \\
\left(x, y\right) \in \mathord{\text{offDiagonal}}\left(X, A\right)
\end{gathered}
$$

**Lean declaration (line 139)**

```lean
lemma mem_offDiagonal_of_ne [IsSepFunctor X] (k : IsField A) {x y} (e : x ≠ y) : (x,
  y) ∈ offDiagonal X A
```

## `isLocallyEverything_of_open_cover`

> Let Θ: C → k-algebras and T ⊂ X∘Θ be such that each field point of X lies in an open O with
> O∘Θ ⊂ T. Then for y in X(Θc) and m maximal in Θc, some f ∉ m has y in T wherever f becomes a
> unit.

**Lemma**

For any parameter of type $C \mathbin{\text{⥤}} \mathord{\text{\_}}$ $\Theta$, parameter $T$, assuming For any parameter $K$, if $\mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right)$ holds, then For any parameter $x$, There exists parameter $O$ such that $\mathord{@}\mathord{\text{IsOpenSub}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, O\right)$ holds and ($x$ belongs to $O\left(K\right)$ and $\mathord{\text{O.whisker}}\left(\Theta\right)$ is less than or equal to $T$) (denoted by $H$), $\mathord{\text{IsLocallyEverything}}\left(\Theta \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots, T\right)$ holds.

$$
\begin{gathered}
\forall\, \Theta : C \mathbin{\text{⥤}} \mathord{\text{\_}},\; T,\; H : \forall\, K,\quad \mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right) \Longrightarrow \left(\forall\, x,\quad \exists\, O,\quad \mathord{@}\mathord{\text{IsOpenSub}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, O\right) \land x \in O\left(K\right) \land \mathord{\text{O.whisker}}\left(\Theta\right) \le T\right), \\
\mathord{\text{IsLocallyEverything}}\left(\Theta \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots, T\right)
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma isLocallyEverything_of_open_cover {Θ : C ⥤ _} {T} (H : ∀ K, IsField K.1 → ∀ x, ∃ O,
  @IsOpenSub _ _ X O ∧ x ∈ O K ∧ O.whisker Θ ≤ T) : IsLocallyEverything (Θ ⋙ forget₂ ..) T
```

## `IsChartCovered`

> X is covered by charts with d étale coordinates: every point of X with values in a k-algebra
> that is a field lies in such a chart.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 155)**

```lean
class IsChartCovered where exists_chart K : IsField K.1 → ∀ x, ∃ a : EtaleChart d X, x ∈ a.locus K
```

## `HasAtlas`

> X is separated and has finitely many charts, each with exactly d étale coordinates, that
> contain every field-valued point.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 159)**

```lean
class HasAtlas extends IsSepFunctor X where
  exists_finite_charts : ∃ᵉ (n) (a : Fin n → EtaleChart d X), ∀ K, IsField K.1 → ∀ x, ∃ i,
    x ∈ (a i).locus K
```

## Lean context

```lean
open CategoryTheory Function Set MonoidalCategory CommAlgCat RingHom Ideal Quotient

attribute [local simp] eq_zero_iff_mem Ideal.map_top range_comp

attribute [local simp ←] map_eq_bot_iff_le_ker map_mapₐ map_span comap_map_of_surjective'

variable {C} [Category C] (k) [CommRing k] (d : outParam ℕ)

attribute [instance] HodgeTest.fintypeIndex HodgeTest.linearOrderIndex

variable {k} {X Y : CommAlg k ⥤ Type 1} (V : Subfunctor X) {A B : CommAlg k} (P : ∀ K, X K → _)

variable (X) (ι : C ⥤ CommAlg k)

variable {X P d V} (a : EtaleChart d X) (I : Ideal A) (φ : A ⟶ B) {v : Fin d → A}

variable (d X)
```
