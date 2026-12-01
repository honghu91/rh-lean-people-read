# Mathematical notes on `ContinuityAtlas.lean`

Source file `src/Lib/Cohomology/Etale/ContinuityAtlas.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
> limits. Here cohomology is defined as Ext of presheaves on rings whose local rings are valuation
> rings of algebraically closed fields. Descent, excision, transfer and limits are proved from this
> definition, and equality with étale cohomology is neither proved nor used. Source: Scholze,
> Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent and limits from
> finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170 (2021), Prop
> 5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds, 7.15-7.16.
> 
> This file: Cohomology turns filtered limits of relatively affine functors into colimits; base change
> functors.

## `HV.map_comp`

**Lemma**

For any parameter $\Lambda$, $n$, parameter $x$, $\mathord{\text{map}}\left(\Lambda, u \gg s, n, x\right)$ equals $\mathord{\text{map}}\left(\Lambda, u, n, \mathord{\text{map}}\left(\Lambda, s, n, x\right)\right)$.

$$
\begin{gathered}
\forall\, \Lambda, n,\; x, \\
\mathord{\text{map}}\left(\Lambda, u \gg s, n, x\right) = \mathord{\text{map}}\left(\Lambda, u, n, \mathord{\text{map}}\left(\Lambda, s, n, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma HV.map_comp {Λ n} x : map Λ (u ≫ s) n x = map Λ u n (map Λ s n x)
```

## `baseChangeOf.ext`

**Lemma**

For any parameter $A$, $R$, $s$, $\varphi$, $B$, parameter of type $\mathord{@}\mathord{\text{baseChangeOf}}\left(X, R, s, A, \varphi, B\right)$ $x$, $y$, assuming $\mathord{\text{x.1.1}}$ equals $\mathord{\text{y.1.1}}$ (denoted by $h$) and For any parameter $a$, $\mathord{\text{x.1.2.1.hom}}\left(a\right)$ equals $\mathord{\text{y.1.2.1.hom}}\left(a\right)$ (denoted by $e$), $x$ equals $y$.

$$
\begin{gathered}
\forall\, A, R, s, \varphi, B,\; x, y : \mathord{@}\mathord{\text{baseChangeOf}}\left(X, R, s, A, \varphi, B\right),\; h : \mathord{\text{x.1.1}} = \mathord{\text{y.1.1}},\; e : \forall\, a,\quad \mathord{\text{x.1.2.1.hom}}\left(a\right) = \mathord{\text{y.1.2.1.hom}}\left(a\right), \\
x = y
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma baseChangeOf.ext {A R s φ B} {x y : @baseChangeOf X R s A φ B} (h : x.1.1 = y.1.1) (e : ∀ a,
  x.1.2.1.hom a = y.1.2.1.hom a) : x = y
```

## `pullbackOver`

> For s: X → Y, the base change functor from functors over Y to functors over X, sending E → Y
> to X ×_Y E → X.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 31)**

```lean
def pullbackOver : Over Y ⥤ Over X := .mk (.mk <| fibreProd.fst s ·.3)
  fun f ↦ homMk (.mk fun _ ↦ ↾(⟨(_, f.1 _ _), congr(($f.w) _ _) ▸ ·.2⟩))
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{pullbackOver}}\left(s\right).\mathord{\text{IsRightAdjoint}}$.

$$
\mathord{\text{pullbackOver}}\left(s\right).\mathord{\text{IsRightAdjoint}}
$$

**Lean declaration (line 34)**

```lean
instance : (pullbackOver s).IsRightAdjoint
```

## `IsCohomContinuous`

> Continuity over X: for every filtered inverse system of functors relatively representable
> (affine) over X, the Λ-cohomology on test rings of the limit is the colimit of the cohomologies.

**Definition**

Given parameter $\Lambda$, $X$, define $\mathord{\text{IsCohomContinuous}}\left(\Lambda, X\right)$ as $\forall\, J,\;\left[\mathord{\text{SmallCategory}}\left(J\right)\right],\;\left[\mathord{\text{IsFiltered}}\left(J\right)\right],\;D,\;c : \mathord{\text{Cone}}\left(D\right),\quad \mathord{\text{IsLimit}}\left(\mathord{\text{forget}}\left(X\right).\mathord{\text{mapCone}}\left(c\right)\right) \Longrightarrow \left(\forall\, j : \mathord{\text{Jᵒᵖ}},\quad \mathord{\text{IsRelAffine}}\left(D\left(j\right).\mathord{\text{hom}}\right)\right) \Longrightarrow \left(\forall\, r,\quad \mathord{\text{ContinuousUpTo}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \left(\mathord{\text{forget}}\left(X\right) \mathbin{\text{⋙}} \mathord{\text{onTests}}\right).\mathord{\text{mapCone}}\left(c\right), r\right)\right)$.

$$
\mathord{\text{IsCohomContinuous}}\left(\Lambda, X\right) = \forall\, J,\;\left[\mathord{\text{SmallCategory}}\left(J\right)\right],\;\left[\mathord{\text{IsFiltered}}\left(J\right)\right],\;D,\;c : \mathord{\text{Cone}}\left(D\right),\quad \mathord{\text{IsLimit}}\left(\mathord{\text{forget}}\left(X\right).\mathord{\text{mapCone}}\left(c\right)\right) \Longrightarrow \left(\forall\, j : \mathord{\text{Jᵒᵖ}},\quad \mathord{\text{IsRelAffine}}\left(D\left(j\right).\mathord{\text{hom}}\right)\right) \Longrightarrow \left(\forall\, r,\quad \mathord{\text{ContinuousUpTo}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), \left(\mathord{\text{forget}}\left(X\right) \mathbin{\text{⋙}} \mathord{\text{onTests}}\right).\mathord{\text{mapCone}}\left(c\right), r\right)\right)
$$

**Lean declaration (line 39)**

```lean
def IsCohomContinuous Λ X := ∀ ⦃J⦄ [SmallCategory J] [IsFiltered J] ⦃D⦄ ⦃c : Cone D⦄,
  IsLimit ((forget X).mapCone c) → (∀ j : Jᵒᵖ, IsRelAffine (D j).hom) → ∀ r,
  ContinuousUpTo (locConstCoeff Λ) ((forget X ⋙ onTests).mapCone c) r
```

## `IsCohomContinuous.of_isRelAffine`

> If q: X → Y is relatively representable (affine) and Λ-cohomology is continuous over Y, that is,
> turns filtered limits of functors affine over Y into colimits (`IsCohomContinuous`), then it is
> continuous over X.

**Lemma**

For any parameter of type $\mathord{\text{IsRelAffine}}\left(q\right)$ $h$, parameter of type $\mathord{\text{IsCohomContinuous}}\left(\Lambda, Y\right)$ $\mathord{\text{hY}}$, $\mathord{\text{IsCohomContinuous}}\left(\Lambda, X\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsRelAffine}}\left(q\right),\; \mathord{\text{hY}} : \mathord{\text{IsCohomContinuous}}\left(\Lambda, Y\right), \\
\mathord{\text{IsCohomContinuous}}\left(\Lambda, X\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma IsCohomContinuous.of_isRelAffine (h : IsRelAffine q) (hY : IsCohomContinuous Λ Y) :
  IsCohomContinuous Λ X
```

## `HV.antitoneFamily`

> For a decreasing family V of subfunctors of Y, the direct system a ↦ H^n(V_a, Λ) with
> restriction maps, computed on test rings with locally constant Λ-valued coefficients.

**Abbreviation**

Given parameter $\Lambda$, $n$, define $\mathord{\text{HV.antitoneFamily}}\left(\Lambda, n\right)$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{hV}}\left(\mathord{\cdot}.\mathord{\text{le}}\right) \mathbin{|\!>} \mathord{\text{homOfLe}} \mathbin{|\!>} \mathord{\text{.op}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{onTests.op}} \mathbin{\text{⋙}} \mathord{\text{cohFunctor}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), n, \left\langle \mathord{\text{freeAb}} \right\rangle\right)$.

$$
\mathord{\text{HV.antitoneFamily}}\left(\Lambda, n\right) = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{hV}}\left(\mathord{\cdot}.\mathord{\text{le}}\right) \mathbin{|\!>} \mathord{\text{homOfLe}} \mathbin{|\!>} \mathord{\text{.op}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{onTests.op}} \mathbin{\text{⋙}} \mathord{\text{cohFunctor}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), n, \left\langle \mathord{\text{freeAb}} \right\rangle\right)
$$

**Lean declaration (line 54)**

```lean
noncomputable abbrev HV.antitoneFamily Λ n :=
  .mk _ (hV ·.le |> homOfLe |>.op) ⋙ onTests.op ⋙ cohFunctor (locConstCoeff Λ) n ⟨freeAb⟩
```

## `IsCohomContinuous.isFilteredColimit_antitoneFamily`

**Lemma**

For any parameter $J$, parameter of type $J \mathbin{\text{⥤}} \alpha$ $D$, parameter of type $\mathord{\text{IsCohomContinuous}}\left(\Lambda, Y\right)$ $h$, parameter of type $\forall\, j,\quad \mathord{\text{IsRelAffine}}\left(V\left(j\right).\iota\right)$ $\mathord{\text{ht}}$, parameter of type $\mathord{\text{Cocone}}\left(D\right)$ $m$, parameter $n$, assuming an instance of $\mathord{\text{SmallCategory}}\left(J\right)$ is available and an instance of $\mathord{\text{IsFiltered}}\left(J\right)$ is available and For any parameter $A$, $x$, if (For any parameter $j$, $x$ belongs to $V\left(D\left(j\right), A\right)$), then $x$ belongs to $V\left(\mathord{\text{m.1}}, A\right)$ (denoted by $e$), $\mathord{\text{IsFilteredColimit}}\left(\mathord{\text{HV.antitoneFamily}}\left(\mathord{\text{hV}}, \Lambda, n\right).\mathord{\text{mapCocone}}\left(m\right)\right)$ holds.

$$
\begin{gathered}
\forall\, J,\; \left[\mathord{\text{SmallCategory}}\left(J\right)\right],\; \left[\mathord{\text{IsFiltered}}\left(J\right)\right],\; D : J \mathbin{\text{⥤}} \alpha,\; h : \mathord{\text{IsCohomContinuous}}\left(\Lambda, Y\right),\; \mathord{\text{ht}} : \forall\, j,\quad \mathord{\text{IsRelAffine}}\left(V\left(j\right).\iota\right),\; m : \mathord{\text{Cocone}}\left(D\right),\; e : \forall\, A, x,\quad \left(\forall\, j,\quad x \in V\left(D\left(j\right), A\right)\right) \Longrightarrow x \in V\left(\mathord{\text{m.1}}, A\right),\; n, \\
\mathord{\text{IsFilteredColimit}}\left(\mathord{\text{HV.antitoneFamily}}\left(\mathord{\text{hV}}, \Lambda, n\right).\mathord{\text{mapCocone}}\left(m\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma IsCohomContinuous.isFilteredColimit_antitoneFamily {J} [SmallCategory J] [IsFiltered J] {D :
  J ⥤ α} (h : IsCohomContinuous Λ Y) (ht : ∀ j, IsRelAffine (V j).ι) {m : Cocone D} (e : ∀ {A x},
  (∀ j, x ∈ V (D j) A) → x ∈ V m.1 A) {n} : IsFilteredColimit ((HV.antitoneFamily hV Λ n).mapCocone
  m)
```

## `baseChangeFunctor`

> For s: X → h_R, the contravariant functor sending an R-algebra S to the functor X ×_{h_R}
> h_S, forgetting its projection to X.

**Definition**

define $\mathord{\text{baseChangeFunctor}}$ as $\left(\mathord{\text{opEquivOpUnder}}\left(R\right).2 \mathbin{\text{⋙}} \mathord{\text{post}}\left(\mathord{\text{uliftCoyoneda}}\right) \mathbin{\text{⋙}} \mathord{\text{pullbackOver}}\left(s\right)\right) \mathbin{\text{⋙}} \mathord{\text{forget}}\left(X\right)$.

$$
\mathord{\text{baseChangeFunctor}} = \left(\mathord{\text{opEquivOpUnder}}\left(R\right).2 \mathbin{\text{⋙}} \mathord{\text{post}}\left(\mathord{\text{uliftCoyoneda}}\right) \mathbin{\text{⋙}} \mathord{\text{pullbackOver}}\left(s\right)\right) \mathbin{\text{⋙}} \mathord{\text{forget}}\left(X\right)
$$

**Lean declaration (line 67)**

```lean
def baseChangeFunctor := ((opEquivOpUnder R).2 ⋙ post uliftCoyoneda ⋙ pullbackOver s) ⋙ forget X
```

## `baseChangeTransition`

> For X over h_R and a homomorphism f: S → T of R-algebras, the induced map of base changes
> X_T → X_S.

**Abbreviation**

Given parameter $a$, $b$, parameter of type $S \longrightarrow T$ $f$, $a \gg f$ equals $b$ (denoted by $h$), define $\mathord{\text{baseChangeTransition}}\left(a, b, f, h\right)$ as $\mathord{\text{baseChangeFunctor}}\left(s\right).\mathord{\text{map}}\left(\left(\mathord{\text{Under.homMk}}\left(f, h\right) : \mathord{\text{Under.mk}}\left(a\right) \longrightarrow \mathord{\text{.mk}}\left(b\right)\right).\mathord{\text{op}}\right)$ with values of type $\mathord{\text{baseChangeOf}}\left(s, b\right) \longrightarrow \mathord{\text{baseChangeOf}}\left(s, a\right)$.

$$
\mathord{\text{baseChangeTransition}}\left(a, b, f, h\right) = \mathord{\text{baseChangeFunctor}}\left(s\right).\mathord{\text{map}}\left(\left(\mathord{\text{Under.homMk}}\left(f, h\right) : \mathord{\text{Under.mk}}\left(a\right) \longrightarrow \mathord{\text{.mk}}\left(b\right)\right).\mathord{\text{op}}\right)
$$

**Lean declaration (line 71)**

```lean
abbrev baseChangeTransition {a b} (f : S ⟶ T) (h : a ≫ f = b) : baseChangeOf s b ⟶ baseChangeOf s
  a := (baseChangeFunctor s).map (Under.homMk f h : Under.mk a ⟶ .mk b).op
```

## `IsCohomContinuous.isFilteredColimit_adjoin`

> If Λ-cohomology is continuous over X → h_R (`IsCohomContinuous`), S is an R-algebra and T an
> S-algebra, then the cohomology of X_T is the colimit of the cohomologies of X_{S'} over the
> subalgebras S' of T generated over S by finite subsets.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomContinuous}}\left(\Lambda, X\right)$ $h$, parameter $T$, parameter $a$, $n$, assuming $T$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(S, T\right)$ is available, $\mathord{\text{IsFilteredColimit}}\left(\left(\left(\left(\mathord{\text{baseChangeFunctor}}\left(s\right) \mathbin{\text{⋙}} \mathord{\text{onTests}}\right).\mathord{\text{rightOp}} \mathbin{\text{⋙}} \mathord{\text{cohFunctor}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), n, \left\langle \mathord{\text{freeAb}} \right\rangle\right)\right).\mathord{\text{mapCocone}}\left(\left(\mathord{\text{Under.map}}\left(a\right).\mathord{\text{mapCocone}}\left(\left(J := \mathord{\text{Finset}}\left(T\right)\right), \left(\left(F := \mathord{\text{.mk}}\left(\left(\mathord{\text{S.mkUnder}} \mathbin{<\!|} \mathord{\text{adjoin}}\left(S, \left(A := T\right), \mathord{\cdot}\right)\right), \left(\mathord{\text{adjoin\_mono}}\left(\mathord{\cdot}.\mathord{\text{le}}\right) \mathbin{|\!>} \mathord{\text{inclusion}} \mathbin{|\!>} \mathord{\text{.toUnder}}\right)\right)\right)\right), \left\langle \mathord{\text{\_}}, \mathord{\text{.mk}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{val}}\left(\mathord{\text{\_}}\right).\mathord{\text{toUnder}}\right) \right\rangle\right)\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomContinuous}}\left(\Lambda, X\right),\; T,\; \left[\mathord{\text{CommRing}}\left(T\right)\right],\; \left[\mathord{\text{Algebra}}\left(S, T\right)\right],\; a, n, \\
\mathord{\text{IsFilteredColimit}}\left(\left(\left(\left(\mathord{\text{baseChangeFunctor}}\left(s\right) \mathbin{\text{⋙}} \mathord{\text{onTests}}\right).\mathord{\text{rightOp}} \mathbin{\text{⋙}} \mathord{\text{cohFunctor}}\left(\mathord{\text{locConstCoeff}}\left(\Lambda\right), n, \left\langle \mathord{\text{freeAb}} \right\rangle\right)\right).\mathord{\text{mapCocone}}\left(\left(\mathord{\text{Under.map}}\left(a\right).\mathord{\text{mapCocone}}\left(\left(J := \mathord{\text{Finset}}\left(T\right)\right), \left(\left(F := \mathord{\text{.mk}}\left(\left(\mathord{\text{S.mkUnder}} \mathbin{<\!|} \mathord{\text{adjoin}}\left(S, \left(A := T\right), \mathord{\cdot}\right)\right), \left(\mathord{\text{adjoin\_mono}}\left(\mathord{\cdot}.\mathord{\text{le}}\right) \mathbin{|\!>} \mathord{\text{inclusion}} \mathbin{|\!>} \mathord{\text{.toUnder}}\right)\right)\right)\right), \left\langle \mathord{\text{\_}}, \mathord{\text{.mk}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{val}}\left(\mathord{\text{\_}}\right).\mathord{\text{toUnder}}\right) \right\rangle\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma IsCohomContinuous.isFilteredColimit_adjoin (h : IsCohomContinuous Λ X) T [CommRing T] [Algebra
  S T] a n : IsFilteredColimit (((baseChangeFunctor s ⋙ onTests).rightOp ⋙ cohFunctor (locConstCoeff
  Λ) n ⟨freeAb⟩).mapCocone ((Under.map a).mapCocone (J := Finset T) (F := .mk (S.mkUnder <| adjoin S
  (A := T) ·) (adjoin_mono ·.le |> inclusion |>.toUnder)) ⟨_, .mk fun _ ↦ (val _).toUnder⟩))
```

## `IsCohomContinuous.of_atlas`

> If q: h_T → Y is relatively representable (affine) with dense image on test rings for
> locally constant Λ-valued functions, then Λ-cohomology turns small filtered limits of
> functors affine over Y into colimits (`IsCohomContinuous`).
> 
> Known result: Descent of torsion étale cohomology along v-covers; excision, transfer, limits.

**Lemma**

For any parameter $q$, parameter of type $\mathord{@}\mathord{\text{IsRelAffine}}\left(\mathord{\text{reprBy}}\left(T\right), Y, q\right)$ $r$, parameter of type $\mathord{\text{HasCohomDenseImage}}\left(\Lambda, q\right)$ $\mathord{\text{hq}}$, $\mathord{\text{IsCohomContinuous}}\left(\Lambda, Y\right)$ holds.

$$
\begin{gathered}
\forall\, q,\; r : \mathord{@}\mathord{\text{IsRelAffine}}\left(\mathord{\text{reprBy}}\left(T\right), Y, q\right),\; \mathord{\text{hq}} : \mathord{\text{HasCohomDenseImage}}\left(\Lambda, q\right), \\
\mathord{\text{IsCohomContinuous}}\left(\Lambda, Y\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma IsCohomContinuous.of_atlas {q} (r : @IsRelAffine (reprBy T) Y q) (hq : HasCohomDenseImage Λ
  q) : IsCohomContinuous Λ Y
```

## Lean context

```lean
open CategoryTheory Limits IsLimit colimit Functor essImage Over Comma Subfunctor Subalgebra Algebra
  CostructuredArrow.CreatesConnected Types FilteredColimit Preorder

attribute [local simp] OverMorphism.ext_iff fibreProd

variable {X Y W : PointFunctor} (u : W ⟶ X) (s : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false

variable {Λ R} {S : CommRingCat} (s : X ⟶ reprBy R) {T} {q : X ⟶ Y} {α} [Preorder α]
  {V : α → Subfunctor Y} (hV : Antitone V)
```
