# Mathematical notes on `FilteredColimits.lean`

Source file `src/Lib/Cohomology/Etale/FilteredColimits.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Commutation of cohomology with filtered limits descends along Čech covers.

## `IsFilteredColimit`

> A cocone of abelian groups is a filtered colimit elementwise: an element mapping to 0 in the
> vertex dies at a later stage, and every element of the vertex comes from some stage.

**Definition of the proposition**

For any parameter of type $J \mathbin{\text{⥤}} \mathord{\text{Ab}}$ $X$, parameter of type $\mathord{\text{Cocone}}\left(X\right)$ $c$, (For any parameter $j$, $x$, if $\mathord{\text{c.ι}}\left(j, x\right)$ equals $0$, then There exists parameter $i$, $f$ such that $\mathord{@}\mathord{\text{X.map}}\left(j, i, f, x\right)$ equals $0$) and (For any parameter of type $\mathord{\text{c.pt}}$ $y$, There exists parameter $j$, $x$ such that $\mathord{\text{c.ι}}\left(j, x\right)$ equals $y$).

$$
\begin{gathered}
\forall\, X : J \mathbin{\text{⥤}} \mathord{\text{Ab}},\; c : \mathord{\text{Cocone}}\left(X\right), \\
\left(\forall\, j, x,\quad \mathord{\text{c.ι}}\left(j, x\right) = 0 \Longrightarrow \left(\exists\, i, f,\quad \mathord{@}\mathord{\text{X.map}}\left(j, i, f, x\right) = 0\right)\right) \land \left(\forall\, y : \mathord{\text{c.pt}},\quad \exists\, j, x,\quad \mathord{\text{c.ι}}\left(j, x\right) = y\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
def IsFilteredColimit {X : J ⥤ Ab} (c : Cocone X) :=
  (∀ j x, c.ι j x = 0 → ∃ i f, @X.map j i f x = 0) ∧ ∀ y : c.pt, ∃ j x, c.ι j x = y
```

## `cohFunctor`

> The contravariant functor sending Φ: T → (functors from C to abelian groups) to the
> contravariant functor t ↦ Ext^n(Φ(t),F) from T to abelian groups.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
abbrev cohFunctor F n := opHom T (AbFunctor C) ⋙ (whiskeringRight ..) ⟨_, (ofHom <| map F ·.unop n),
  by aesop, fun _ _ ↦ ext (map_comp _ _)⟩
```

## `ContinuousUpTo`

> For a cone over a cofiltered system D_j and a level r, the condition `BijectiveUpTo` at
> level r for the canonical maps colim_j H^n(D_j,F) → H^n(vertex,F).

**Definition**

Given parameter $F$, parameter of type $\mathord{\text{Cone}}\left(D\right)$ $c$, define $\mathord{\text{ContinuousUpTo}}\left(F, c\right)$ as $\mathord{\text{BijectiveUpTo}}\left(n \mapsto \mathord{\text{desc}}\left(\mathord{\text{\_}}, \mathord{\text{cohFunctor}}\left(F, n, \left\langle \mathord{\text{freeAb}} \right\rangle\right).\mathord{\text{mapCocone}}\left(\mathord{\text{coconeRightOpOfCone}}\left(c\right)\right)\right)\right)$.

$$
\mathord{\text{ContinuousUpTo}}\left(F, c\right) = \mathord{\text{BijectiveUpTo}}\left(n \mapsto \mathord{\text{desc}}\left(\mathord{\text{\_}}, \mathord{\text{cohFunctor}}\left(F, n, \left\langle \mathord{\text{freeAb}} \right\rangle\right).\mathord{\text{mapCocone}}\left(\mathord{\text{coconeRightOpOfCone}}\left(c\right)\right)\right)\right)
$$

**Lean declaration (line 31)**

```lean
def ContinuousUpTo F (c : Cone D) := BijectiveUpTo fun n ↦
  desc _ ((cohFunctor F n ⟨freeAb⟩).mapCocone (coconeRightOpOfCone c))
```

## `isFilteredColimit_iff_bijective`

> For a diagram X of abelian groups over a small filtered category, a cocone c satisfies the
> elementwise conditions `IsFilteredColimit` if and only if the induced map from the colimit of X
> to the vertex of c is bijective.

**Lemma**

For any parameter of type $J \mathbin{\text{⥤}} \mathord{\text{Ab}}.\{\text{2}\}$ $X$, parameter $c$, $\mathord{\text{IsFilteredColimit}}\left(c\right)$ holds if and only if $\mathord{\text{Bijective}}\left(\mathord{\text{desc}}\left(X, c\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X : J \mathbin{\text{⥤}} \mathord{\text{Ab}}.\{\text{2}\},\; c, \\
\mathord{\text{IsFilteredColimit}}\left(c\right) \iff \mathord{\text{Bijective}}\left(\mathord{\text{desc}}\left(X, c\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma isFilteredColimit_iff_bijective {X : J ⥤ Ab.{2}} {c} : IsFilteredColimit c ↔
  Bijective (desc X c)
```

## `ContinuousUpTo.of_cech`

> Take a cone over a cofiltered system of covers E_j → Y_j whose vertex is a cover. If
> `ContinuousUpTo` holds at level r+1 for the E_j and at level r for all fibre powers with at least
> one factor, it holds at level r+1 for the Y_j.

**Lemma**

For any parameter of type $\mathord{\text{Jᵒᵖ}} \mathbin{\text{⥤}} \mathord{\text{\_}}$ $A$, parameter of type $\mathord{\text{Cone}}\left(A\right)$ $a$, parameter of type $\forall\, j,\quad \mathord{\text{IsCover}}\left(F, A\left(j\right).\mathord{\text{hom}}\right)$ $\mathord{\text{hp}}$, parameter of type $\mathord{\text{IsCover}}\left(F, \mathord{\text{a.pt.hom}}\right)$ $\mathord{\text{hq}}$, parameter $r$, parameter of type $\mathord{\text{ContinuousUpTo}}\left(F, \mathord{\text{leftFunc.mapCone}}\left(a\right), r\right)$ $\mathord{\text{h₀}}$, parameter of type $\forall\, m,\quad \mathord{\text{ContinuousUpTo}}\left(F, \mathord{\text{cechFunctor}}\left(m\right).\mathord{\text{mapCone}}\left(a\right), r - 1\right)$ $h$, $\mathord{\text{ContinuousUpTo}}\left(F, \mathord{\text{rightFunc.mapCone}}\left(a\right), r\right)$ holds.

$$
\begin{gathered}
\forall\, A : \mathord{\text{Jᵒᵖ}} \mathbin{\text{⥤}} \mathord{\text{\_}},\; a : \mathord{\text{Cone}}\left(A\right),\; \mathord{\text{hp}} : \forall\, j,\quad \mathord{\text{IsCover}}\left(F, A\left(j\right).\mathord{\text{hom}}\right),\; \mathord{\text{hq}} : \mathord{\text{IsCover}}\left(F, \mathord{\text{a.pt.hom}}\right),\; r,\; \mathord{\text{h₀}} : \mathord{\text{ContinuousUpTo}}\left(F, \mathord{\text{leftFunc.mapCone}}\left(a\right), r\right),\; h : \forall\, m,\quad \mathord{\text{ContinuousUpTo}}\left(F, \mathord{\text{cechFunctor}}\left(m\right).\mathord{\text{mapCone}}\left(a\right), r - 1\right), \\
\mathord{\text{ContinuousUpTo}}\left(F, \mathord{\text{rightFunc.mapCone}}\left(a\right), r\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma ContinuousUpTo.of_cech {A : Jᵒᵖ ⥤ _} (a : Cone A) (hp : ∀ j, IsCover F (A j).hom) (hq :
  IsCover F a.pt.hom) {r} (h₀ : ContinuousUpTo F (leftFunc.mapCone a) r) (h : ∀ m,
  ContinuousUpTo F ((cechFunctor m).mapCone a) (r - 1)) :
  ContinuousUpTo F (rightFunc.mapCone a) r
```

## Lean context

```lean
noncomputable section

open CategoryTheory Limits Function Functor AddCommGrpCat MorphismProperty colimit Arrow
  LongExactSeq H Comparison

variable {C} [Category C] {F : AbFunctor C} {J} [SmallCategory.{0} J] [IsFiltered J]
  {D : Jᵒᵖ ⥤ C ⥤ Type 1} {T} [Category* T]

attribute [local instance] preservesSmallestFilteredColimits_of_preservesFilteredColimits
```
