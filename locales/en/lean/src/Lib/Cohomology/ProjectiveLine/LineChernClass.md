# Mathematical notes on `LineChernClass.lean`

Source file `src/Lib/Cohomology/ProjectiveLine/LineChernClass.lean`

Declarations identified: 50.
Declarations shown in the original Lean: 15.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p coefficients)
> (known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).
> 
> This file: Kummer sequence, trivialised Tate twist, and its cup action on torsion coefficient
> theories. Projective line as functor, cocycle of O(1), first Chern class and its cup operator.

## `kummerSeq`

> The Kummer short complex T → Hom(ℚ, G_m) → G_m of functors along g, formed by evaluation at
> 1 and its kernel T, the Tate module.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 23)**

```lean
abbrev kummerSeq := kerComplex (M := .mk (AddCommGrpCat.of <| ℚ →+ (ringOf g ⋙ Gm) ·) fun f ↦ ofHom
    (.compHom ((_ ⋙ Gm).map f).hom)) (G := _ ⋙ Gm) {app _ := ofHom (.eval 1)}
```

## `tateModule`

> The Tate module of the multiplicative group: the functor sending c to the group of
> homomorphisms χ from ℚ to the units of g(c) with χ(1) = 1.

**Abbreviation**

define $\mathord{\text{tateModule}}$ as $\mathord{\text{kummerSeq}}\left(g\right).\mathord{\text{X₁}}$.

$$
\mathord{\text{tateModule}} = \mathord{\text{kummerSeq}}\left(g\right).\mathord{\text{X₁}}
$$

**Lean declaration (line 28)**

```lean
abbrev tateModule := (kummerSeq g).X₁
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{HasFlatValues}}\left(\mathord{\text{tateModule}}\left(g\right)\right)$.

$$
\mathord{\text{HasFlatValues}}\left(\mathord{\text{tateModule}}\left(g\right)\right)
$$

**Lean declaration (line 30)**

```lean
instance : HasFlatValues (tateModule g)
```

## `shortExact_kummerSeq`

> For a functor g from C to tests over A, the Kummer sequence 0 → T → Hom(ℚ, G_m) → G_m → 0 of
> functors along g is short exact; T is the Tate module and the last map is evaluation at 1.

**Lemma**

For any parameter of type $C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right)$ $g$, $\mathord{\text{kummerSeq}}\left(g\right).\mathord{\text{ShortExact}}$ holds.

$$
\begin{gathered}
\forall\, g : C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right), \\
\mathord{\text{kummerSeq}}\left(g\right).\mathord{\text{ShortExact}}
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma shortExact_kummerSeq (g : C ⥤ TestOver A) : (kummerSeq g).ShortExact
```

## `cyclotomicRootSystem`

> A chosen homomorphism χ from ℚ to the units of A with χ(1) = 1 and χ(1/ℓ) a root of the ℓ-th
> cyclotomic polynomial.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 47)**

```lean
def cyclotomicRootSystem : {χ : Multiplicative ℚ →* Aˣ // χ (.ofAdd 1) = 1 ∧
  (cyclotomic ℓ A).IsRoot (χ (.ofAdd (1 / ℓ)))} := Nonempty.some
  ((IsAIC.exists_root _ (cyclotomic.monic ℓ A) (by simp [natDegree_cyclotomic, pos])).elim fun ζ h ↦
  (exists_compatible_roots (.ofMul (.ofPowEqOne ζ ℓ (isRoot_of_unity_of_root_cyclotomic
  (by aesop) h) (ne ℓ)))).elim fun x _ ↦ ⟨(ℓ • x).toMultiplicativeLeft, by simpa [← map_nsmul, *]⟩)
```

## `tateGen`

> The section of the Tate module `tateModule` given by a chosen χ: ℚ → Aˣ with χ(1) = 1 and
> χ(1/ℓ) a root of the ℓ-th cyclotomic polynomial.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 56)**

```lean
def tateGen : freeAb (pointFunctor C) ⟶ tateModule g := freeAb.desc (fun c _ ↦
  ⟨.comp (.mk' .up (by tauto)) ((Units.map (algebraMap A (g c).1).1).comp _).toAdditiveRight,
  congrArg _ (congr(Units.map _ $(cyclotomicRootSystem.2.1)).trans
  (map_one _))⟩) (by intros; congr; ext; exact Gm.ext.2 ((g.map _).1.hom.2 _).symm)
```

## `isCohomEquiv_tateGen`

> Let ℓ be invertible in A. If ℓ kills S' and F satisfies Zariski descent along g, then the map
> S' → S'⊗T, x ↦ x⊗ε (T the Tate module, ε = `tateGen`), induces bijections on all Ext^n(−, F).

**Lemma**

For any parameter of type $\mathord{\text{HasZariskiDescent}}\left(\mathord{\text{ringOf}}\left(g\right), F\right)$ $\mathord{\text{hF}}$, assuming For any parameter $c$, parameter of type $S'\left(c\right)$ $x$, $\mathord{\text{ℓ}} \cdot x$ equals $0$ (denoted by $\mathord{\text{hS}}$), $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{tensorPoint}}\left(\mathord{\text{tateGen}}\left(g\right), S'\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \forall\, c,\;x : S'\left(c\right),\quad \mathord{\text{ℓ}} \cdot x = 0,\; \mathord{\text{hF}} : \mathord{\text{HasZariskiDescent}}\left(\mathord{\text{ringOf}}\left(g\right), F\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{tensorPoint}}\left(\mathord{\text{tateGen}}\left(g\right), S'\right)\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma isCohomEquiv_tateGen (hS : ∀ c (x : S' c), ℓ • x = 0) (hF : HasZariskiDescent (ringOf g) F) :
  IsCohomEquiv F (tensorPoint (tateGen g) S')
```

## `TorsionCoeff.tateAction`

> The action of the Tate module T on a coefficient M: the class in Ext⁰(M⊗T, M) whose
> pull-back along x ↦ x⊗ε, ε = `tateGen`, is the identity.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 94)**

```lean
def TorsionCoeff.tateAction (M : TorsionCoeff g) :=
  Function.surjInv (isCohomEquiv_tateGen M.killed M.zariski_descent 0).2 (.mk₀ (𝟙 _))
```

## `TorsionCoeff.tateGen_comp_tateAction`

**Lemma**

For any parameter $y$, $\mathord{\text{pullbackAlong}}\left(\mathord{\text{tensorPoint}}\left(\mathord{\text{tateGen}}\left(g\right), S'\right), \mathord{\text{.comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, y\right), \mathord{\text{K.tateAction.toTotalH}}\right)\right)$ equals $y$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{pullbackAlong}}\left(\mathord{\text{tensorPoint}}\left(\mathord{\text{tateGen}}\left(g\right), S'\right), \mathord{\text{.comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, y\right), \mathord{\text{K.tateAction.toTotalH}}\right)\right) = y
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma TorsionCoeff.tateGen_comp_tateAction y : pullbackAlong (tensorPoint (tateGen g) S') (.comp
  (.map _ y) K.tateAction.toTotalH) = y
```

## `TorsionCoeff.tateAction_comm`

> For coefficients K along g and M' along g∘φ, every class T in total Ext(K∘φ, M') commutes
> with the actions `TorsionCoeff.tateAction` of the Tate module: T∘μ_K = μ_{M'}∘(T⊗1).

**Lemma**

$\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \mathord{\text{K.tateAction.toTotalH}}\right)$ equals $\mathord{\text{.comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, T\right), \mathord{\text{M'.tateAction.toTotalH}}\right)$.

$$
\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \mathord{\text{K.tateAction.toTotalH}}\right) = \mathord{\text{.comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, T\right), \mathord{\text{M'.tateAction.toTotalH}}\right)
$$

**Lean declaration (line 106)**

```lean
lemma TorsionCoeff.tateAction_comm : mapThenComp (restrictAlong φ) T K.tateAction.toTotalH =
  .comp (.map _ T) M'.tateAction.toTotalH
```

## `TorsionCoeff.mulClass`

> For S flat, ξ in total Ext(P, T), T the Tate module: y ↦ y·ξ from total Ext(S, M) to Ext(S ⊗
> P, M), composing S ⊗ ξ, y ⊗ T, `TorsionCoeff.tateAction`.

**Definition**

Given parameter of type $\mathord{\text{AbFunctor}}\left(C\right)$ $S$, $P$, parameter of type $\mathord{\text{TorsionCoeff}}\left(g\right)$ $M$, an instance of $\mathord{\text{HasFlatValues}}\left(S\right)$ is available, parameter of type $\mathord{\text{TotalH}}\left(P, \mathord{\text{\_}}\right)$ $\xi$, define $\mathord{\text{TorsionCoeff.mulClass}}\left(S, P, M, \xi\right)$ as $\mathord{\text{ξ.map}}\left(\mathord{\text{abTensor}}\left(S\right)\right).\mathord{\text{comp.comp}}\left(\mathord{\text{mapThenComp}}\left(\mathord{\text{abTensor.flip}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.tateAction.toTotalH}}\right)\right)$.

$$
\mathord{\text{TorsionCoeff.mulClass}}\left(S, P, M, \xi\right) = \mathord{\text{ξ.map}}\left(\mathord{\text{abTensor}}\left(S\right)\right).\mathord{\text{comp.comp}}\left(\mathord{\text{mapThenComp}}\left(\mathord{\text{abTensor.flip}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.tateAction.toTotalH}}\right)\right)
$$

**Lean declaration (line 114)**

```lean
def TorsionCoeff.mulClass {S P : AbFunctor C} (M : TorsionCoeff g) [HasFlatValues S] (ξ : TotalH P
  _) := (ξ.map (abTensor S)).comp.comp (mapThenComp (abTensor.flip _) M.tateAction.toTotalH)
```

## `TorsionCoeff.mulClass_naturality`

**Lemma**

For any parameter $C$, $C'$, parameter $\mathord{\text{ℓ}}$, $A$, parameter of type $C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right)$ $g$, parameter of type $\mathord{\text{AbFunctor}}\left(C\right)$ $S$, $P$, parameter of type $\mathord{\text{TorsionCoeff}}\left(g\right)$ $K$, parameter of type $C' \mathbin{\text{⥤}} C$ $\varphi$, parameter of type $\mathord{\text{TorsionCoeff}}\left(\varphi \mathbin{\text{⋙}} g\right)$ $M'$, parameter of type $\mathord{\text{TotalH}}\left(\varphi \mathbin{\text{⋙}} \mathord{\text{K.F}}, \mathord{\text{M'.F}}\right)$ $T$, parameter $\xi$, $y$, assuming an instance of $\mathord{\text{Category}}\left(C\right)$ is available and an instance of $\mathord{\text{Category}}\left(C'\right)$ is available and $A$ is a commutative ring and an instance of $\mathord{\text{InvertsPrime}}\left(A, \mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{HasFlatValues}}\left(S\right)$ is available, $\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \mathord{\text{K.mulClass}}\left(\xi, y\right)\right)$ equals $\mathord{\text{M'.mulClass}}\left(\left(S := \varphi \mathbin{\text{⋙}} S\right), \left(P := \varphi \mathbin{\text{⋙}} P\right), \mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), \xi\right), \mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, y\right)\right)$.

$$
\begin{gathered}
\forall\, C, C',\; \left[\mathord{\text{Category}}\left(C\right)\right],\; \left[\mathord{\text{Category}}\left(C'\right)\right],\; \mathord{\text{ℓ}}, A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; g : C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right),\; \left[u : \mathord{\text{InvertsPrime}}\left(A, \mathord{\text{ℓ}}\right)\right],\; S, P : \mathord{\text{AbFunctor}}\left(C\right),\; K : \mathord{\text{TorsionCoeff}}\left(g\right),\; \varphi : C' \mathbin{\text{⥤}} C,\; M' : \mathord{\text{TorsionCoeff}}\left(\varphi \mathbin{\text{⋙}} g\right),\; T : \mathord{\text{TotalH}}\left(\varphi \mathbin{\text{⋙}} \mathord{\text{K.F}}, \mathord{\text{M'.F}}\right),\; \left[\mathord{\text{HasFlatValues}}\left(S\right)\right],\; \xi, y, \\
\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \mathord{\text{K.mulClass}}\left(\xi, y\right)\right) = \mathord{\text{M'.mulClass}}\left(\left(S := \varphi \mathbin{\text{⋙}} S\right), \left(P := \varphi \mathbin{\text{⋙}} P\right), \mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), \xi\right), \mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma TorsionCoeff.mulClass_naturality {C C'} [Category C] [Category C'] {ℓ A} [CommRing A] {g :
  C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S P : AbFunctor C} (K : TorsionCoeff g) (φ : C' ⥤ C) (M' :
  TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ K.F) M'.F) [HasFlatValues S] ξ y : mapThenComp
  (restrictAlong φ) T (K.mulClass ξ y) = M'.mulClass (S := φ ⋙ S) (P := φ ⋙ P) (.map (restrictAlong
  φ) ξ) (mapThenComp (restrictAlong φ) T y)
```

## `Theory.mulClass_congr_of_eq_on_zeros`

> Let ξ be a class in H² with values in the Tate module, relative to the locus where J is the
> unit ideal. If a, a': S' → S (S, S' flat) agree wherever J_c = 0, then (a^*y)·ξ = (a'⊗1)^*(y·ξ)
> for every class y.

**Lemma**

For any parameter of type $\mathord{\text{AbFunctor}}\left(C\right)$ $S$, $S'$, parameter of type $\mathord{\text{Theory}}\left(g\right)$ $\Theta$, parameter of type $\mathord{\text{IdealFamily}}\left(\mathord{\text{ringOf}}\left(g\right)\right)$ $J$, parameter of type $H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{J.topLocus}}\right), \mathord{\text{\_}}, 2\right)$ $\xi$, parameter of type $S' \longrightarrow S$ $a$, $a'$, parameter $y$, assuming an instance of $\mathord{\text{HasFlatValues}}\left(S\right)$ is available and an instance of $\mathord{\text{HasFlatValues}}\left(S'\right)$ is available and For any parameter $c$, if $\mathord{\text{J.I}}\left(c\right)$ equals $\bot$, then $a\left(c\right)$ equals $a'\left(c\right)$ (denoted by $h$), $\mathord{\text{Θ.mulClass}}\left(\mathord{\text{ξ.toTotalH}}, \mathord{\text{pullbackAlong}}\left(a, y\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{abTensor.map}}\left(a', \mathord{\text{\_}}\right), \mathord{\text{Θ.mulClass}}\left(\mathord{\text{ξ.toTotalH}}, y\right)\right)$.

$$
\begin{gathered}
\forall\, S, S' : \mathord{\text{AbFunctor}}\left(C\right),\; \left[\mathord{\text{HasFlatValues}}\left(S\right)\right],\; \left[\mathord{\text{HasFlatValues}}\left(S'\right)\right],\; \Theta : \mathord{\text{Theory}}\left(g\right),\; J : \mathord{\text{IdealFamily}}\left(\mathord{\text{ringOf}}\left(g\right)\right),\; \xi : H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{J.topLocus}}\right), \mathord{\text{\_}}, 2\right),\; a, a' : S' \longrightarrow S,\; h : \forall\, c,\quad \mathord{\text{J.I}}\left(c\right) = \bot \Longrightarrow a\left(c\right) = a'\left(c\right),\; y, \\
\mathord{\text{Θ.mulClass}}\left(\mathord{\text{ξ.toTotalH}}, \mathord{\text{pullbackAlong}}\left(a, y\right)\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{abTensor.map}}\left(a', \mathord{\text{\_}}\right), \mathord{\text{Θ.mulClass}}\left(\mathord{\text{ξ.toTotalH}}, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma Theory.mulClass_congr_of_eq_on_zeros {S S' : AbFunctor C} [HasFlatValues S] [HasFlatValues S']
  (Θ : Theory g) (J : IdealFamily (ringOf g)) (ξ : H (relFreeAb J.topLocus) _ 2)
  {a a' : S' ⟶ S} (h : ∀ c, J.I c = ⊥ → a c = a' c) y : Θ.mulClass ξ.toTotalH (pullbackAlong a y) =
  pullbackAlong (abTensor.map a' _) (Θ.mulClass ξ.toTotalH y)
```

## `projLineSetoid`

> The equivalence relation (1 + uv)v' = v(1 + u'v') on pairs (u, v) in B × B: equality of the
> points (1 + uv : v) of the projective line.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 150)**

```lean
def projLineSetoid B [CommRing.{0} B] : Setoid (B × B) :=
    ⟨fun x y ↦ (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2), by grind [Equivalence.mk]⟩
```

## `projLine`

> The projective line as a functor on rings: B goes to the set of points (1 + uv : v) with u,
> v in B, that is, pairs (u, v) modulo `projLineSetoid`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 155)**

```lean
def projLine : PointFunctor := by refine ⟨(ULift <| Quotient <| projLineSetoid ·),
  fun f ↦ ↾(⟨·.1.map (.map f.hom f.hom) fun
  _ _ (h : _ = _) ↦ by simpa using! congr(f $h)⟩), ?_, ?_⟩ <;> intros <;> ext ⟨⟨⟩⟩ <;> rfl
```

## `projLinePow`

> The ι-fold power of the projective line `projLine`: the functor sending a ring B to
> the families of points of P¹(B) indexed by ι.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 164)**

```lean
def projLinePow (ι : Type) : PointFunctor := .mk (ι → projLine ·) fun f ↦ ↾(projLine.map f <| · ·)
```

## `testOfPoint`

> For a functor of points X, the projection (c, x) ↦ c from pairs of a test c over A and x ∈
> X(c) to tests over A.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 168)**

```lean
abbrev testOfPoint A [CommRing A] X := elementsProj (ringOf (𝟭 (TestOver A)) ⋙ X) ⋙ 𝟭 _
```

## `projLineAlong`

> The projective line along g: the set-valued functor on C sending c to P¹(g(c)), with P¹ the
> functor `projLine` on rings.

**Abbreviation**

define $\mathord{\text{projLineAlong}}$ as $\mathord{\text{ringOf}}\left(g\right) \mathbin{\text{⋙}} \mathord{\text{projLine}}$.

$$
\mathord{\text{projLineAlong}} = \mathord{\text{ringOf}}\left(g\right) \mathbin{\text{⋙}} \mathord{\text{projLine}}
$$

**Lean declaration (line 172)**

```lean
abbrev projLineAlong := ringOf g ⋙ projLine
```

## `projLine.unimodularRow`

> For a point q of P¹(B) with chosen representing pair (u, v), its row (1 + uv, v) in B × B of
> homogeneous coordinates.

**Definition**

define $\mathord{\text{projLine.unimodularRow}}$ as $\left(1 + \mathord{\text{q.1.out.1}} \cdot \mathord{\text{q.1.out.2}}, \mathord{\text{q.1.out.2}}\right)$.

$$
\mathord{\text{projLine.unimodularRow}} = \left(1 + \mathord{\text{q.1.out.1}} \cdot \mathord{\text{q.1.out.2}}, \mathord{\text{q.1.out.2}}\right)
$$

**Lean declaration (line 176)**

```lean
def projLine.unimodularRow := (1 + q.1.out.1 * q.1.out.2, q.1.out.2)
```

## `projLine.exists_unit_smul_unimodularRow`

> For a pair x = (u, v) in a commutative ring B, the row (1 + uv, v) is a unit of B times the
> chosen row `projLine.unimodularRow` of the point of P¹(B) represented by x.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 180)**

```lean
lemma projLine.exists_unit_smul_unimodularRow (x : B × B) : ∃ ε : Bˣ, (1 + x.1 * x.2, x.2) =
  ε.1 • unimodularRow ⟨⟦x⟧⟩ :=
  have ⟨y, _, (_ : _ = _)⟩ := exists_eq_left'.2 ((projLineSetoid B).symm' (Quotient.mk_out x))
  by use ⟨1 + (x - y).1 * x.2, 1 + (y - x).1 * y.2, ?_, ?_⟩ <;> simp [unimodularRow] <;> grind
```

## `projLine.smul_unimodularRow_inj`

**Lemma**

For any parameter $q$, $q'$, parameter of type $\mathord{\text{Bˣ}}$ $a$, $b$, assuming $\mathord{\text{a.1}} \cdot \mathord{@}\mathord{\text{unimodularRow}}\left(B, q\right)$ equals $\mathord{\text{b.1}} \cdot \mathord{\text{unimodularRow}}\left(q'\right)$ (denoted by $h$), $a$ equals $b$ and $q$ equals $q'$.

$$
\begin{gathered}
\forall\, q, q',\; a, b : \mathord{\text{Bˣ}},\; h : \mathord{\text{a.1}} \cdot \mathord{@}\mathord{\text{unimodularRow}}\left(B, q\right) = \mathord{\text{b.1}} \cdot \mathord{\text{unimodularRow}}\left(q'\right), \\
a = b \land q = q'
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
lemma projLine.smul_unimodularRow_inj {q q'} {a b : Bˣ} (h : a.1 • @unimodularRow B q =
  b.1 • unimodularRow q') : a = b ∧ q = q'
```

## `projLine.rowUnit`

> For f: B → B' and q in P¹(B), a chosen unit ε of B' such that the image under f of the row
> of q is ε times the row of f(q).

**Definition**

define $\mathord{\text{projLine.rowUnit}}$ as $\mathord{@}\mathord{\text{FreeAbelianGroup.lift}}\left(\mathord{\text{\_}}, \mathord{\text{Gm}}\left(B'\right), \mathord{\text{\_}}, q : \mathord{\text{projLine}}\left(B\right) \mapsto \left\langle \mathord{\text{exists\_unit\_smul\_unimodularRow}}\left(\mathord{\text{q.1.out.map}}\left(f, f\right)\right).\mathord{\text{choose}} \right\rangle\right)$.

$$
\mathord{\text{projLine.rowUnit}} = \mathord{@}\mathord{\text{FreeAbelianGroup.lift}}\left(\mathord{\text{\_}}, \mathord{\text{Gm}}\left(B'\right), \mathord{\text{\_}}, q : \mathord{\text{projLine}}\left(B\right) \mapsto \left\langle \mathord{\text{exists\_unit\_smul\_unimodularRow}}\left(\mathord{\text{q.1.out.map}}\left(f, f\right)\right).\mathord{\text{choose}} \right\rangle\right)
$$

**Lean declaration (line 192)**

```lean
def projLine.rowUnit := @FreeAbelianGroup.lift _ (Gm B') _ fun q :
    projLine B ↦ ⟨(exists_unit_smul_unimodularRow (q.1.out.map f f)).choose⟩
```

## `projLine.unimodularRow_map`

**Lemma**

$\mathord{\text{unimodularRow}}\left(q\right).\mathord{\text{map}}\left(f, f\right)$ equals $\mathord{\text{rowUnit}}\left(f, \mathord{\text{.of}}\left(q\right)\right).1.\mathord{\text{toMul.1}} \cdot \mathord{\text{unimodularRow}}\left(\mathord{\text{projLine.map}}\left(f, q\right)\right)$.

$$
\mathord{\text{unimodularRow}}\left(q\right).\mathord{\text{map}}\left(f, f\right) = \mathord{\text{rowUnit}}\left(f, \mathord{\text{.of}}\left(q\right)\right).1.\mathord{\text{toMul.1}} \cdot \mathord{\text{unimodularRow}}\left(\mathord{\text{projLine.map}}\left(f, q\right)\right)
$$

**Lean declaration (line 195)**

```lean
lemma projLine.unimodularRow_map : (unimodularRow q).map f f = (rowUnit f (.of q)).1.toMul.1 •
  unimodularRow (projLine.map f q)
```

## `projLine.add_rowUnit_eq`

**Lemma**

For any parameter $q'$, $a$, $b$, assuming $\left(\mathord{\text{a.1}} \cdot \mathord{\text{unimodularRow}}\left(q\right)\right).\mathord{\text{map}}\left(f, f\right)$ equals $\mathord{\text{b.1}} \cdot \mathord{\text{unimodularRow}}\left(q'\right)$ (denoted by $k$), $\mathord{\text{Gm.map}}\left(f, \left\langle a \right\rangle\right) + \mathord{\text{rowUnit}}\left(f, \mathord{\text{.of}}\left(q\right)\right)$ equals $\left\langle b \right\rangle$.

$$
\begin{gathered}
\forall\, q', a, b,\; k : \left(\mathord{\text{a.1}} \cdot \mathord{\text{unimodularRow}}\left(q\right)\right).\mathord{\text{map}}\left(f, f\right) = \mathord{\text{b.1}} \cdot \mathord{\text{unimodularRow}}\left(q'\right), \\
\mathord{\text{Gm.map}}\left(f, \left\langle a \right\rangle\right) + \mathord{\text{rowUnit}}\left(f, \mathord{\text{.of}}\left(q\right)\right) = \left\langle b \right\rangle
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma projLine.add_rowUnit_eq {q' a b} (k : (a.1 • unimodularRow q).map f f =
  b.1 • unimodularRow q') : Gm.map f ⟨a⟩ + rowUnit f (.of q) = ⟨b⟩
```

## `projLine.affinePt`

> The point (x : 1) of the projective line over B.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 204)**

```lean
def projLine.affinePt : projLine B := ⟨⟦(x - 1, 1)⟧⟩
```

## `projLine.map_affinePt`

**Lemma**

$\mathord{\text{projLine.map}}\left(f, \mathord{\text{affinePt}}\left(x\right)\right)$ equals $\mathord{\text{affinePt}}\left(f\left(x\right)\right)$.

$$
\mathord{\text{projLine.map}}\left(f, \mathord{\text{affinePt}}\left(x\right)\right) = \mathord{\text{affinePt}}\left(f\left(x\right)\right)
$$

**Lean declaration (line 206)**

```lean
lemma projLine.map_affinePt : projLine.map f (affinePt x) =
  affinePt (f x)
```

## `projLine.isUnit_unimodularRow_affinePt_iff`

**Lemma**

For any parameter of type $B$ $x$, $\mathord{\text{IsUnit}}\left(\mathord{\text{unimodularRow}}\left(\mathord{\text{affinePt}}\left(x\right)\right).1\right)$ holds if and only if $\mathord{\text{IsUnit}}\left(x\right)$ holds.

$$
\begin{gathered}
\forall\, x : B, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{unimodularRow}}\left(\mathord{\text{affinePt}}\left(x\right)\right).1\right) \iff \mathord{\text{IsUnit}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma projLine.isUnit_unimodularRow_affinePt_iff {x : B} : IsUnit (unimodularRow (affinePt x)).1 ↔
  IsUnit x
```

## `projLine.affinePt_injective`

**Lemma**

$\mathord{@}\mathord{\text{affinePt}}\left(B\right).\mathord{\text{Injective}}$ holds.

$$
\mathord{@}\mathord{\text{affinePt}}\left(B\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 213)**

```lean
lemma projLine.affinePt_injective : (@affinePt B).Injective
```

## `projLine.affinePt_eq_map`

**Lemma**

For any parameter $x$, assuming $f\left(\mathord{\text{unimodularRow}}\left(q\right).1\right)$ equals $f\left(\mathord{\text{unimodularRow}}\left(q\right).2\right) \cdot x$ (denoted by $h$), $\mathord{\text{affinePt}}\left(x\right)$ equals $\mathord{\text{projLine.map}}\left(f, q\right)$.

$$
\begin{gathered}
\forall\, x,\; h : f\left(\mathord{\text{unimodularRow}}\left(q\right).1\right) = f\left(\mathord{\text{unimodularRow}}\left(q\right).2\right) \cdot x, \\
\mathord{\text{affinePt}}\left(x\right) = \mathord{\text{projLine.map}}\left(f, q\right)
\end{gathered}
$$

**Lean declaration (line 216)**

```lean
lemma projLine.affinePt_eq_map x (h : f (unimodularRow q).1 = f (unimodularRow q).2 * x) : affinePt
  x = projLine.map f q
```

## `projLine.isUnit_unimodularRow_map`

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(f\left(\mathord{\text{unimodularRow}}\left(q\right).1\right)\right)$ $h$, $\mathord{\text{IsUnit}}\left(\mathord{\text{unimodularRow}}\left(\mathord{\text{projLine.map}}\left(f, q\right)\right).1\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnit}}\left(f\left(\mathord{\text{unimodularRow}}\left(q\right).1\right)\right), \\
\mathord{\text{IsUnit}}\left(\mathord{\text{unimodularRow}}\left(\mathord{\text{projLine.map}}\left(f, q\right)\right).1\right)
\end{gathered}
$$

**Lean declaration (line 219)**

```lean
lemma projLine.isUnit_unimodularRow_map (h : IsUnit (f (unimodularRow q).1)) : IsUnit (unimodularRow
  (projLine.map f q)).1
```

## `projLine.affineChart`

> The subfunctor of the projective line of points whose row has a unit as first coordinate:
> the complement of (0 : 1).

**Definition**

define $\mathord{\text{projLine.affineChart}}$ as $\left\langle \mathord{\text{\_}} \mapsto \left\{ q \;\middle|\; \mathord{\text{IsUnit}}\left(\mathord{\text{unimodularRow}}\left(q\right).1\right) \right\}, \left(\mathord{\text{isUnit\_unimodularRow\_map}}\left(\mathord{\cdot}, \mathord{\cdot}\right) \circ \mathord{\text{.map}}\left(\mathord{\text{\_}}\right)\right) \right\rangle$ with values of type $\mathord{\text{Subfunctor}}\left(\mathord{\text{projLine}}\right)$.

$$
\mathord{\text{projLine.affineChart}} = \left\langle \mathord{\text{\_}} \mapsto \left\{ q \;\middle|\; \mathord{\text{IsUnit}}\left(\mathord{\text{unimodularRow}}\left(q\right).1\right) \right\}, \left(\mathord{\text{isUnit\_unimodularRow\_map}}\left(\mathord{\cdot}, \mathord{\cdot}\right) \circ \mathord{\text{.map}}\left(\mathord{\text{\_}}\right)\right) \right\rangle
$$

**Lean declaration (line 224)**

```lean
def projLine.affineChart : Subfunctor projLine :=
  ⟨fun _ ↦ {q | IsUnit (unimodularRow q).1}, (isUnit_unimodularRow_map · · ∘ .map _)⟩
```

## `projLine.basePt`

> The section of the projective line along g whose value at every object c is the base point
> (1 : 1) over the ring g(c).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 229)**

```lean
def projLine.basePt : (projLineAlong g).sections :=
  ⟨fun _ ↦ affinePt 1, fun _ ↦ by simp [map_affinePt]⟩
```

## `projLine.cocycle`

> The 1-cocycle from ℤ[P¹] to G_m along g sending a morphism f and a point q to the transition
> unit `projLine.rowUnit` of the chosen rows.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 234)**

```lean
def projLine.cocycle : Cocycle (freeAb (projLineAlong g)) (ringOf g ⋙ Gm) :=
  ⟨(ofHom <| rowUnit <| (ringOf g).map ·), by intros; ext : 2; exact
  (add_rowUnit_eq _ _ (by erw [← unimodularRow_map, ← unimodularRow_map]; simp!)).symm⟩
```

## `etaClass`

> The class η in Ext²(ℤ[P¹], T) along g, T the Tate module of G_m: the Yoneda product of the
> class of the cocycle of O(1) and the Kummer class.

**Definition**

define $\mathord{\text{etaClass}}$ as $\mathord{\text{projLine.cocycle}}\left(g\right).\mathord{\text{shortExact\_extension.extClass.comp}}\left(\mathord{\text{shortExact\_kummerSeq}}\left(\mathord{\text{\_}}\right).\mathord{\text{extClass}}, \mathord{\text{rfl}}\right)$ with values of type $H\left(\mathord{\text{freeAb}}\left(\mathord{\text{projLineAlong}}\left(g\right)\right), \mathord{\text{tateModule}}\left(g\right), 2\right)$.

$$
\mathord{\text{etaClass}} = \mathord{\text{projLine.cocycle}}\left(g\right).\mathord{\text{shortExact\_extension.extClass.comp}}\left(\mathord{\text{shortExact\_kummerSeq}}\left(\mathord{\text{\_}}\right).\mathord{\text{extClass}}, \mathord{\text{rfl}}\right)
$$

**Lean declaration (line 240)**

```lean
@[irreducible] def etaClass : H (freeAb (projLineAlong g)) (tateModule g) 2 :=
  (projLine.cocycle g).shortExact_extension.extClass.comp (shortExact_kummerSeq _).extClass rfl
```

## `TorsionCoeff.etaTensor`

> A chosen family of classes S ⊗ η in Ext²(S ⊗ ℤ[P¹], S ⊗ T), for all S and all functors to
> tests over A, with the compatibilities of `exists_tensor_class`.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 245)**

```lean
abbrev TorsionCoeff.etaTensor :=
  Classical.indefiniteDescription _ (exists_tensor_class (etaClass (𝟭 (TestOver A))))
```

## `etaHomClass`

> The family `TorsionCoeff.etaTensor` along g: for each S, the chosen class S ⊗ η in
> Ext²(S ⊗ ℤ[P¹], S ⊗ T), with T the Tate module `tateModule`.

**Definition**

define $\mathord{\text{etaHomClass}}$ as $\mathord{\text{TorsionCoeff.etaTensor.1}}\left(C, g\right)$.

$$
\mathord{\text{etaHomClass}} = \mathord{\text{TorsionCoeff.etaTensor.1}}\left(C, g\right)
$$

**Lean declaration (line 250)**

```lean
def etaHomClass := TorsionCoeff.etaTensor.1 C g
```

## `freeAbSectionMap`

> For a section q of a set-valued functor Y, the morphism from the constant functor ℤ = ℤ[pt]
> to ℤ[Y] sending the generator at c to [q(c)].

**Abbreviation**

Given parameter of type $\mathord{\text{Y.sections}}$ $q$, define $\mathord{\text{freeAbSectionMap}}\left(q\right)$ as $\mathord{\text{freeAb.map}}\left(\mathord{\text{sectionMap}}\left(q\right)\right)$.

$$
\mathord{\text{freeAbSectionMap}}\left(q\right) = \mathord{\text{freeAb.map}}\left(\mathord{\text{sectionMap}}\left(q\right)\right)
$$

**Lean declaration (line 256)**

```lean
abbrev freeAbSectionMap (q : Y.sections) := freeAb.map (sectionMap q)
```

## `map_restrictAlong_etaClass`

**Lemma**

For any parameter $C$, $C'$, parameter $A$, parameter of type $C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right)$ $g$, parameter of type $C' \mathbin{\text{⥤}} C$ $\varphi$, assuming an instance of $\mathord{\text{Category}}\left(C\right)$ is available and an instance of $\mathord{\text{Category}}\left(C'\right)$ is available and $A$ is a commutative ring, $\mathord{\text{TotalH.map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)$ equals $\mathord{\text{etaClass}}\left(\varphi \mathbin{\text{⋙}} g\right).\mathord{\text{toTotalH}}$.

$$
\begin{gathered}
\forall\, C, C',\; \left[\mathord{\text{Category}}\left(C\right)\right],\; \left[\mathord{\text{Category}}\left(C'\right)\right],\; A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; g : C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right),\; \varphi : C' \mathbin{\text{⥤}} C, \\
\mathord{\text{TotalH.map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right) = \mathord{\text{etaClass}}\left(\varphi \mathbin{\text{⋙}} g\right).\mathord{\text{toTotalH}}
\end{gathered}
$$

**Lean declaration (line 258)**

```lean
lemma map_restrictAlong_etaClass {C C'} [Category C] [Category C'] {A} [CommRing A] {g :
  C ⥤ TestOver A} (φ : C' ⥤ C) : TotalH.map (restrictAlong φ) (etaClass g).toTotalH =
  (etaClass (φ ⋙ g)).toTotalH
```

## `map_etaClass_eq_zero_of_coboundary`

**Lemma**

For any parameter of type $\mathord{\text{freeAb}}\left(Y\right) \longrightarrow \mathord{\text{\_}}$ $b$, parameter of type $\forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $u$, assuming For any parameter $c$, $d$, $f$, $x$, $\left(\mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{Gm}}\right).\mathord{\text{map}}\left(f, u\left(c, x\right)\right)$ equals $\mathord{\text{projLine.cocycle}}\left(g\right).\mathord{\text{component}}\left(f, b\left(c, \mathord{\text{.of}}\left(x\right)\right)\right) + u\left(d, \mathord{\text{Y.map}}\left(f, x\right)\right)$ (denoted by $h$), $\mathord{\text{H.map}}\left(\mathord{\text{\_}}, b, 2, \mathord{\text{etaClass}}\left(g\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, b : \mathord{\text{freeAb}}\left(Y\right) \longrightarrow \mathord{\text{\_}},\; u : \forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathord{\text{\_}},\; h : \forall\, c, d, f, x,\quad \left(\mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{Gm}}\right).\mathord{\text{map}}\left(f, u\left(c, x\right)\right) = \mathord{\text{projLine.cocycle}}\left(g\right).\mathord{\text{component}}\left(f, b\left(c, \mathord{\text{.of}}\left(x\right)\right)\right) + u\left(d, \mathord{\text{Y.map}}\left(f, x\right)\right), \\
\mathord{\text{H.map}}\left(\mathord{\text{\_}}, b, 2, \mathord{\text{etaClass}}\left(g\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 262)**

```lean
lemma map_etaClass_eq_zero_of_coboundary (b : freeAb Y ⟶ _) (u : ∀ _ _, _) (h : ∀ c d f x,
  (_ ⋙ Gm).map f (u c x) = (projLine.cocycle g).component f (b c (.of x)) + u d (Y.map f x)) :
  H.map _ b 2 (etaClass g) = 0
```

## `comp_etaClass_eq_zero_of_isUnit`

**Lemma**

For any parameter of type $Y \longrightarrow \mathord{\text{projLineAlong}}\left(g\right)$ $b$, parameter of type $\forall\, c, x,\quad \mathord{\text{IsUnit}}\left(\mathord{\text{projLine.unimodularRow}}\left(b\left(c, x\right)\right).1\right)$ $h$, $\mathord{\text{pullbackAlong}}\left(\mathord{\text{freeAb.map}}\left(b\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)$ equals $0$.

$$
\begin{gathered}
\forall\, b : Y \longrightarrow \mathord{\text{projLineAlong}}\left(g\right),\; h : \forall\, c, x,\quad \mathord{\text{IsUnit}}\left(\mathord{\text{projLine.unimodularRow}}\left(b\left(c, x\right)\right).1\right), \\
\mathord{\text{pullbackAlong}}\left(\mathord{\text{freeAb.map}}\left(b\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right) = 0
\end{gathered}
$$

**Lean declaration (line 268)**

```lean
lemma comp_etaClass_eq_zero_of_isUnit (b : Y ⟶ projLineAlong g) (h : ∀ c x,
  IsUnit (projLine.unimodularRow (b c x)).1) :
  pullbackAlong (freeAb.map b) (etaClass g).toTotalH = 0
```

## `exists_etaClass_supported_diagonal`

> For sections q, q' of P¹ along g there are compatible ideals J_c, with q = q' wherever J_c =
> 0, such that q^*η + q'^*η (η = `etaClass`) comes from H² relative to the locus where
> J is the unit ideal.

**Lemma**

For any parameter of type $\mathord{\text{projLineAlong}}\left(g\right).\mathord{\text{sections}}$ $q$, $q'$, There exists parameter of type $\mathord{\text{IdealFamily}}\left(\mathord{\text{ringOf}}\left(g\right)\right)$ $J$ such that (For any parameter $c$, if $\mathord{\text{J.I}}\left(c\right)$ equals $\bot$, then $\mathord{\text{q.1}}\left(c\right)$ equals $\mathord{\text{q'.1}}\left(c\right)$) and (There exists parameter $\xi$ such that $\mathord{\text{pullbackAlong}}\left(\mathord{\text{relFreeAb.π}}\left(\mathord{\text{J.topLocus}}\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, 2, \xi\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{freeAbSectionMap}}\left(q\right) + \mathord{\text{freeAbSectionMap}}\left(q'\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)$).

$$
\begin{gathered}
\forall\, q, q' : \mathord{\text{projLineAlong}}\left(g\right).\mathord{\text{sections}}, \\
\exists\, J : \mathord{\text{IdealFamily}}\left(\mathord{\text{ringOf}}\left(g\right)\right),\quad \left(\forall\, c,\quad \mathord{\text{J.I}}\left(c\right) = \bot \Longrightarrow \mathord{\text{q.1}}\left(c\right) = \mathord{\text{q'.1}}\left(c\right)\right) \land \left(\exists\, \xi,\quad \mathord{\text{pullbackAlong}}\left(\mathord{\text{relFreeAb.π}}\left(\mathord{\text{J.topLocus}}\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, 2, \xi\right)\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{freeAbSectionMap}}\left(q\right) + \mathord{\text{freeAbSectionMap}}\left(q'\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 277)**

```lean
lemma exists_etaClass_supported_diagonal (q q' : (projLineAlong g).sections) : ∃ J : IdealFamily
  (ringOf g), (∀ c, J.I c = ⊥ → q.1 c = q'.1 c) ∧ ∃ ξ, pullbackAlong (relFreeAb.π J.topLocus)
  (.of _ 2 ξ) = pullbackAlong (freeAbSectionMap q + freeAbSectionMap q') (etaClass g).toTotalH
```

## `TorsionCoeff.etaAt`

> The homomorphism sending b: ℤ[pt] → ℤ[P¹] to the class in Ext²(M, M) given by M ⊗ b, then M
> ⊗ η, then the action `TorsionCoeff.tateAction` of the Tate module.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 295)**

```lean
@[irreducible] def TorsionCoeff.etaAt (M : TorsionCoeff g) :
  (freeAb (pointFunctor C) ⟶ freeAb (projLineAlong g)) →+ H M.F M.F 2 := .mk'
  (fun b ↦ H.map _ (tensorPoint b _) 2 ((etaHomClass g _).comp M.tateAction rfl)) fun a b ↦ by
  simp [H.map, ← Ext.add_comp, ← Ext.mk₀_add]; congr; ext; apply tmul_add
```

## `TorsionCoeff.comp_etaAt`

**Lemma**

For any parameter $b$, $y$, $\mathord{\text{TotalH.comp}}\left(y, \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{tensorPoint}}\left(b, S'\right), \mathord{\text{TotalH.comp}}\left(\mathord{\text{etaHomClass}}\left(g, S'\right).\mathord{\text{toTotalH}}, \mathord{\text{mapThenComp}}\left(\mathord{\text{abTensor.flip}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.tateAction.toTotalH}}, y\right)\right)\right)$.

$$
\begin{gathered}
\forall\, b, y, \\
\mathord{\text{TotalH.comp}}\left(y, \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{tensorPoint}}\left(b, S'\right), \mathord{\text{TotalH.comp}}\left(\mathord{\text{etaHomClass}}\left(g, S'\right).\mathord{\text{toTotalH}}, \mathord{\text{mapThenComp}}\left(\mathord{\text{abTensor.flip}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.tateAction.toTotalH}}, y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 300)**

```lean
lemma TorsionCoeff.comp_etaAt b y : TotalH.comp y (M.etaAt b).toTotalH = pullbackAlong
  (tensorPoint b S') (TotalH.comp (etaHomClass g S').toTotalH (mapThenComp (abTensor.flip _)
  M.tateAction.toTotalH y))
```

## `TorsionCoeff.etaAt_naturality`

**Lemma**

For any parameter of type $\mathord{\text{TorsionCoeff}}\left(\varphi \mathbin{\text{⋙}} g\right)$ $M'$, parameter of type $\mathord{\text{TotalH}}\left(\varphi \mathbin{\text{⋙}} \mathord{\text{M.F}}, \mathord{\text{M'.F}}\right)$ $T$, parameter $b$, $\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right)$ equals $\mathord{\text{TotalH.comp}}\left(T, \mathord{\text{M'.etaAt}}\left(\mathord{\text{φ.whiskerLeft}}\left(b\right)\right).\mathord{\text{toTotalH}}\right)$.

$$
\begin{gathered}
\forall\, M' : \mathord{\text{TorsionCoeff}}\left(\varphi \mathbin{\text{⋙}} g\right),\; T : \mathord{\text{TotalH}}\left(\varphi \mathbin{\text{⋙}} \mathord{\text{M.F}}, \mathord{\text{M'.F}}\right),\; b, \\
\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right) = \mathord{\text{TotalH.comp}}\left(T, \mathord{\text{M'.etaAt}}\left(\mathord{\text{φ.whiskerLeft}}\left(b\right)\right).\mathord{\text{toTotalH}}\right)
\end{gathered}
$$

**Lean declaration (line 305)**

```lean
lemma TorsionCoeff.etaAt_naturality (M' : TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ M.F) M'.F) b :
    mapThenComp (restrictAlong φ) T (M.etaAt b).toTotalH =
  TotalH.comp T (M'.etaAt (φ.whiskerLeft b)).toTotalH
```

## `TorsionCoeff.mulClass_eq_comp_etaAt`

**Lemma**

For any parameter of type $\mathord{\text{TotalH}}\left(P, \mathord{\text{\_}}\right)$ $\xi$, parameter $\rho$, parameter $b$, parameter $y$, assuming $\mathord{\text{pullbackAlong}}\left(\rho, \xi\right)$ equals $\mathord{\text{pullbackAlong}}\left(b, \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)$ (denoted by $e$), $\mathord{\text{pullbackAlong}}\left(\mathord{\text{tensorPoint}}\left(\rho, S\right), \mathord{\text{M.mulClass}}\left(\xi, y\right)\right)$ equals $\mathord{\text{TotalH.comp}}\left(y, \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right)$.

$$
\begin{gathered}
\forall\, \xi : \mathord{\text{TotalH}}\left(P, \mathord{\text{\_}}\right),\; \rho,\; b,\; e : \mathord{\text{pullbackAlong}}\left(\rho, \xi\right) = \mathord{\text{pullbackAlong}}\left(b, \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right),\; y, \\
\mathord{\text{pullbackAlong}}\left(\mathord{\text{tensorPoint}}\left(\rho, S\right), \mathord{\text{M.mulClass}}\left(\xi, y\right)\right) = \mathord{\text{TotalH.comp}}\left(y, \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right)
\end{gathered}
$$

**Lean declaration (line 314)**

```lean
lemma TorsionCoeff.mulClass_eq_comp_etaAt (ξ : TotalH P _) ρ {b} (e : pullbackAlong ρ ξ =
  pullbackAlong b (etaClass g).toTotalH) y :
  pullbackAlong (tensorPoint ρ S) (M.mulClass ξ y) = TotalH.comp y (M.etaAt b).toTotalH
```

## `TorsionCoeff.comp_etaAt_basePt`

**Lemma**

For any parameter $y$, $\mathord{\text{TotalH.comp}}\left(\left(M := S\right), y, \mathord{\text{M.etaAt}}\left(\mathord{\text{freeAbSectionMap}}\left(\mathord{\text{projLine.basePt}}\left(g\right)\right)\right).\mathord{\text{toTotalH}}\right)$ equals $0$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{TotalH.comp}}\left(\left(M := S\right), y, \mathord{\text{M.etaAt}}\left(\mathord{\text{freeAbSectionMap}}\left(\mathord{\text{projLine.basePt}}\left(g\right)\right)\right).\mathord{\text{toTotalH}}\right) = 0
\end{gathered}
$$

**Lean declaration (line 321)**

```lean
lemma TorsionCoeff.comp_etaAt_basePt y :
  TotalH.comp (M := S) y (M.etaAt (freeAbSectionMap (projLine.basePt g))).toTotalH = 0
```

## `TorsionCoeff.cupClass`

> On the category of points of P¹ along g, the class in Ext²(M, M) of multiplication by η =
> `etaClass` at the tautological point.

**Abbreviation**

define $\mathord{\text{TorsionCoeff.cupClass}}$ as $\mathord{\text{M.onElements.etaAt}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{tautSection}}\left(\left(X := \mathord{\text{projLineAlong}}\left(g\right)\right)\right)\right)\right)$.

$$
\mathord{\text{TorsionCoeff.cupClass}} = \mathord{\text{M.onElements.etaAt}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{tautSection}}\left(\left(X := \mathord{\text{projLineAlong}}\left(g\right)\right)\right)\right)\right)
$$

**Lean declaration (line 328)**

```lean
abbrev TorsionCoeff.cupClass := M.onElements.etaAt (freeAb.map (tautSection (X := projLineAlong g)))
```

## `TorsionCoeff.lineBasis`

> The two self-Ext classes of M pulled back to the category of points of P¹: the identity in
> degree 0 and the operator η of the tautological section in degree 2.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 332)**

```lean
def TorsionCoeff.lineBasis i : H (restrictAlong (elementsProj _) M.F)
  (elementsProj (projLineAlong g) ⋙ M.F) (cond i 0 2) := i.rec M.cupClass (.mk₀ (𝟙 _))
```

## `TorsionCoeff.HasLineFormula`

> The projective line formula for M: for every S, the map (a, b) ↦ a + ηb from two copies of
> total Ext(S, M) to total Ext of the pull-backs to P¹ is bijective.

**Definition**

define $\mathord{\text{TorsionCoeff.HasLineFormula}}$ as $\forall\, S,\quad \mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{M.lineBasis}}, S\right)$.

$$
\mathord{\text{TorsionCoeff.HasLineFormula}} = \forall\, S,\quad \mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{M.lineBasis}}, S\right)
$$

**Lean declaration (line 337)**

```lean
def TorsionCoeff.HasLineFormula := ∀ S, IsLerayHirschBasis M.lineBasis S
```

## `TorsionCoeff.map_etaAt_onElements`

**Lemma**

For any parameter $X$, $b$, $\mathord{\text{TotalH.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{elementsProj}}\left(X\right)\right), \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right)$ equals $\mathord{\text{M.onElements.etaAt}}\left(\mathord{\text{elementsProj}}\left(X\right).\mathord{\text{whiskerLeft}}\left(b\right)\right).\mathord{\text{toTotalH}}$.

$$
\begin{gathered}
\forall\, X, b, \\
\mathord{\text{TotalH.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{elementsProj}}\left(X\right)\right), \mathord{\text{M.etaAt}}\left(b\right).\mathord{\text{toTotalH}}\right) = \mathord{\text{M.onElements.etaAt}}\left(\mathord{\text{elementsProj}}\left(X\right).\mathord{\text{whiskerLeft}}\left(b\right)\right).\mathord{\text{toTotalH}}
\end{gathered}
$$

**Lean declaration (line 339)**

```lean
lemma TorsionCoeff.map_etaAt_onElements X b : TotalH.map (restrictAlong (elementsProj X))
  (M.etaAt b).toTotalH = (M.onElements.etaAt ((elementsProj X).whiskerLeft b)).toTotalH
```

## Lean context

```lean
noncomputable section

open AddCommGrpCat CategoryTheory FreeAbelianGroup Ideal NeZero Polynomial TotalH TensorProduct
  Abelian

set_option backward.isDefEq.respectTransparency false

variable {C} [Category C] {A} [CommRing A] (g : C ⥤ TestOver A)

variable {ℓ} {A : Type} [CommRing A] {g : C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S' F :
  AbFunctor C}

variable (g) in

variable {C'} [Category C'] (K : TorsionCoeff g) (φ : C' ⥤ C) (M' : TorsionCoeff (φ ⋙ g)) (T :
  TotalH (φ ⋙ K.F) M'.F) [HasFlatValues F]

variable (g : C ⥤ TestOver A) {B B'} (f : B ⟶ B') (q : projLine B) (x :
  B) {A' : Type} [CommRing A']

variable {g : C ⥤ TestOver A} {Y : C ⥤ Type 1} (M : TorsionCoeff g)

variable {A : Type} [CommRing A] {g : C ⥤ TestOver A} {S : AbFunctor C} [InvertsPrime A ℓ] (M :
  TorsionCoeff g) [HasFlatValues S] {P : AbFunctor C}
```
