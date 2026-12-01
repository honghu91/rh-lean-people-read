# Mathematical notes on `TestCover.lean`

Source file `src/Lib/PadicComparison/Descent/TestCover.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
> Lib.PadicComparison.Descent.AlmostAcyclic).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: One test covers all points; dévissage from representables to affinely covered
> functors.

## `exists_cell_over`

> If B is p-torsion-free and m is a prime ideal of B containing p, there are a cell W
> (`IsCell`) and a ring map B → W sending every element of m to a non-unit.

**Lemma**

For any parameter $B$, parameter $m$, parameter of type $\mathord{\text{IsPrime}}\left(m\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{IsSMulRegular}}\left(B, p\right)$ $h$, assuming an instance of $\mathord{\text{CommRing}}.\{\text{0}\}\left(B\right)$ is available and $\uparrow p$ belongs to $m$ (denoted by $\mathord{\text{hp}}$), There exists parameter $W$ such that There exists parameter of type $\mathord{\text{CommRing}}\left(W\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{IsCell}}\left(p, W\right)$ $\mathord{\text{\_}}$, parameter of type $B \mathbin{\text{→+*}} W$ $y$ such that For any parameter $z$, if $z$ belongs to $m$, then it is not the case that $\mathord{\text{IsUnit}}\left(y\left(z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B,\; \left[\mathord{\text{CommRing}}.\{\text{0}\}\left(B\right)\right],\; m,\; \mathord{\text{\_}} : \mathord{\text{IsPrime}}\left(m\right),\; h : \mathord{\text{IsSMulRegular}}\left(B, p\right),\; \mathord{\text{hp}} : \uparrow p \in m, \\
\exists\, W,\quad \exists\, \mathord{\text{\_}} : \mathord{\text{CommRing}}\left(W\right),\;\mathord{\text{\_}} : \mathord{\text{IsCell}}\left(p, W\right),\;y : B \mathbin{\text{→+*}} W,\quad \forall\, z,\quad z \in m \Longrightarrow \neg \mathord{\text{IsUnit}}\left(y\left(z\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma exists_cell_over {B} [CommRing.{0} B] {m} (_ : IsPrime m) (h : IsSMulRegular B p)
    (hp : ↑p ∈ m) : ∃ W, ∃ (_ : CommRing W) (_ : IsCell p W) (y : B →+* W),
  ∀ z ∈ m, ¬IsUnit (y z)
```

## `exists_padicTest_cover`

> an algebra with a point in some test has a point through which every point factors

**Typeclass instance**

provide an instance of $\mathord{\text{HasCoveringPoints}}\left(\mathord{\text{algFunctor}}\right)$.

$$
\mathord{\text{HasCoveringPoints}}\left(\mathord{\text{algFunctor}}\right)
$$

**Lean declaration (line 55)**

```lean
instance exists_padicTest_cover : HasCoveringPoints algFunctor
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{algFunctor.Full}}$.

$$
\mathord{\text{algFunctor.Full}}
$$

**Lean declaration (line 69)**

```lean
instance : algFunctor.Full
```

## `FP.isClosedClass`

> Flat base change (`FP`) defines a closed class of functors from C to abelian
> groups: it holds 0 and, for M' ⊂ M with M' in it, holds M exactly if it holds M/M'.

**Lemma**

$\mathord{@}\mathord{\text{IsClosedClass}}\left(C, \mathord{\text{\_}}, \mathord{\text{FP}}\right)$ holds.

$$
\mathord{@}\mathord{\text{IsClosedClass}}\left(C, \mathord{\text{\_}}, \mathord{\text{FP}}\right)
$$

**Lean declaration (line 73)**

```lean
lemma FP.isClosedClass : @IsClosedClass C _ FP
```

## `isAffinelyCovered_reprBy`

> For a functor ι from C to commutative A-algebras and any A-algebra B, the functor
> Hom(B, −) is affinely covered along ι (`IsAffinelyCovered`).

**Lemma**

For any parameter $B$, $\mathord{\text{IsAffinelyCovered}}\left(\iota, \mathord{\text{reprBy}}\left(B\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B, \\
\mathord{\text{IsAffinelyCovered}}\left(\iota, \mathord{\text{reprBy}}\left(B\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma isAffinelyCovered_reprBy B : IsAffinelyCovered ι (reprBy B)
```

## `IsAffinelyCovered.devissage_bijective`

> Let ι be full and faithful with `HasCoveringPoints`, let f satisfy `Devissage`. If f is
> bijective in all degrees on Z[h_c] for every object c, it is so on Z[Y] for every Y satisfying
> `IsAffinelyCovered`.

**Lemma**

For any parameter $M$, $N$, $f$, parameter of type $\mathord{@}\mathord{\text{Devissage}}\left(C, \mathord{\text{\_}}, M, N, f\right)$ $h$, parameter of type $\forall\, c,\quad \mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb.obj}}\left(\mathord{\text{reprBy}}\left(c\right)\right)\right)\right)$ $\mathord{\text{rp}}$, parameter of type $\mathord{\text{IsAffinelyCovered}}\left(\iota, Y\right)$ $k$, $\mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb.obj}}\left(\iota \mathbin{\text{⋙}} Y\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, M, N, f,\; h : \mathord{@}\mathord{\text{Devissage}}\left(C, \mathord{\text{\_}}, M, N, f\right),\; \mathord{\text{rp}} : \forall\, c,\quad \mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb.obj}}\left(\mathord{\text{reprBy}}\left(c\right)\right)\right)\right),\; k : \mathord{\text{IsAffinelyCovered}}\left(\iota, Y\right), \\
\mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb.obj}}\left(\iota \mathbin{\text{⋙}} Y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma IsAffinelyCovered.devissage_bijective {M N f} (h : @Devissage C _ M N f) (rp : ∀ c,
  AllBijective (f (freeAb.obj (reprBy c)))) (k : IsAffinelyCovered ι Y) :
  AllBijective (f (freeAb.obj (ι ⋙ Y)))
```

## `IsAffinelyCovered.hasFlatBaseChange`

> Let ι from C to A-algebras be fully faithful, and suppose each A-algebra B with a point in
> some ι(c) has one point through which all its points factor. If Y is affinely covered
> (`IsAffinelyCovered`), then ℤ[Y] has flat base change.

**Lemma**

For any parameter of type $\mathord{\text{IsAffinelyCovered}}\left(\iota, Y\right)$ $k$, $\mathord{\text{FP}}\left(\mathord{\text{freeAb}}\left(\iota \mathbin{\text{⋙}} Y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k : \mathord{\text{IsAffinelyCovered}}\left(\iota, Y\right), \\
\mathord{\text{FP}}\left(\mathord{\text{freeAb}}\left(\iota \mathbin{\text{⋙}} Y\right)\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma IsAffinelyCovered.hasFlatBaseChange (k : IsAffinelyCovered ι Y) :
  FP (freeAb (ι ⋙ Y))
```

## `hasFlatBaseChange_of_iso_reprBy`

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 116)**

```lean
lemma hasFlatBaseChange_of_iso_reprBy {B Y} (e : algFunctor ⋙ reprBy B ≅ Y) : FP (freeAb Y) :=
  (FP.isClosedClass.iff_of_isIso (freeAb.map e.1)).1 (isAffinelyCovered_reprBy B).hasFlatBaseChange
```

## Lean context

```lean
open Function Pi CategoryTheory CommAlgCat Envelope Filter Ideal IsLocalization Quot Ten PadicTest
  ValuationRing Limits ShortComplex Subfunctor Ideal.Quotient

attribute [-simp] Nat.cast_eq_zero isUnit_map_iff

variable {p} [ThePrime p] {C} [Category C] {A} [CommRing A] {ι : C ⥤ CommAlg A} [ι.Full]

omit [ThePrime p] in

attribute [local simp↓] smodEq_span_pow_iff_dvd

omit [ι.Full] in

variable [ι.Faithful] [HasCoveringPoints ι] {Y}
```
