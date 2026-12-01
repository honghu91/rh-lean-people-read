# Mathematical notes on `IntegrationOverLine.lean`

Source file `src/Lib/PadicComparison/Duality/IntegrationOverLine.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Comparison of cohomology theories by duality: a diagonal kernel on products of P¹
> (known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).
> 
> This file: Integration along P¹, natural operations, retract argument with the diagonal kernel on
> (P¹)^d.

## `map_restrictAlong_restrictAlong`

**Lemma**

$\mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\psi\right), \mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), x\right)\right)$ equals $\mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\psi \mathbin{\text{⋙}} \varphi\right), x\right)$.

$$
\mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\psi\right), \mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), x\right)\right) = \mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\psi \mathbin{\text{⋙}} \varphi\right), x\right)
$$

**Lean declaration (line 22)**

```lean
lemma map_restrictAlong_restrictAlong : map (restrictAlong ψ) (map (restrictAlong φ) x) =
  map (restrictAlong (ψ ⋙ φ)) x
```

## `lineBasis_naturality`

**Lemma**

For any parameter $T$, $i$, parameter of type $\mathord{\text{TotalH}}\left(S, \mathord{\text{\_}}\right)$ $x$, $\mathord{\text{mapThenComp}}\left(\mathord{\text{\_}}, \mathord{\text{M'.lineBasis}}\left(i\right).\mathord{\text{toTotalH}}, \mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, x\right)\right)$ equals $\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{precomp}}\left(\varphi, \mathord{\text{\_}}\right)\right), \mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right)\right), T\right), \mathord{\text{mapThenComp}}\left(\mathord{\text{\_}}, \mathord{\text{M.lineBasis}}\left(i\right).\mathord{\text{toTotalH}}, x\right)\right)$.

$$
\begin{gathered}
\forall\, T, i,\; x : \mathord{\text{TotalH}}\left(S, \mathord{\text{\_}}\right), \\
\mathord{\text{mapThenComp}}\left(\mathord{\text{\_}}, \mathord{\text{M'.lineBasis}}\left(i\right).\mathord{\text{toTotalH}}, \mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, x\right)\right) = \mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{precomp}}\left(\varphi, \mathord{\text{\_}}\right)\right), \mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right)\right), T\right), \mathord{\text{mapThenComp}}\left(\mathord{\text{\_}}, \mathord{\text{M.lineBasis}}\left(i\right).\mathord{\text{toTotalH}}, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma lineBasis_naturality T i (x : TotalH S _) : mapThenComp _ (M'.lineBasis i).toTotalH
  (mapThenComp (restrictAlong φ) T x) = mapThenComp (restrictAlong (precomp φ
  _)) (.map (restrictAlong (elementsProj _)) T) (mapThenComp _ (M.lineBasis i).toTotalH x)
```

## `bijective_iff_of_hasUnivPoints`

**Lemma**

For any parameter $Y$, $Y'$, parameter of type $Y' \longrightarrow \varphi \mathbin{\text{⋙}} Y$ $u$, parameter of type $\mathord{\text{Comparison.of}}\left(\varphi, \beta\right).\mathord{\text{HasUnivPoints}}\left(u\right)$ $k$, $\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{M.lineBasis}}, \mathord{\text{freeAb}}\left(Y\right)\right)$ holds if and only if $\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{M'.lineBasis}}, \mathord{\text{freeAb}}\left(Y'\right)\right)$ holds.

$$
\begin{gathered}
\forall\, Y, Y',\; u : Y' \longrightarrow \varphi \mathbin{\text{⋙}} Y,\; k : \mathord{\text{Comparison.of}}\left(\varphi, \beta\right).\mathord{\text{HasUnivPoints}}\left(u\right), \\
\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{M.lineBasis}}, \mathord{\text{freeAb}}\left(Y\right)\right) \iff \mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{M'.lineBasis}}, \mathord{\text{freeAb}}\left(Y'\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma bijective_iff_of_hasUnivPoints {Y Y'} {u : Y' ⟶ φ ⋙ Y} (k : (Comparison.of φ β).HasUnivPoints
  u) : IsLerayHirschBasis M.lineBasis (freeAb Y) ↔ IsLerayHirschBasis M'.lineBasis (freeAb Y')
```

## `onElements`

**Lemma**

For any parameter of type $\mathord{\text{M.HasLineFormula}}$ $h$, parameter $X$, $\mathord{\text{M.onElements}}\left(\left(X := X\right).\mathord{\text{HasLineFormula}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{M.HasLineFormula}},\; X, \\
\mathord{\text{M.onElements}}\left(\left(X := X\right).\mathord{\text{HasLineFormula}}\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
protected lemma onElements (h : M.HasLineFormula) {X} : M.onElements (X := X).HasLineFormula
```

## `integrate`

> Integration over the projective line: given the projective line formula for M, the map
> sending a class a + ηb over the points of P¹ to b.

**Definition**

define $\mathord{\text{integrate}}$ as $\mathord{\text{applyAddHom}}\left(\mathord{\text{false}}\right).\mathord{\text{comp}}\left(\mathord{\text{LinearEquiv.ofBijective}}\left(\mathord{\text{\_}}, h\left(S\right)\right).\mathord{\text{symm.toAddMonoidHom}}\right)$ with values of type $\mathord{\text{TotalH}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{projLineAlong}}\left(g\right)\right) \mathbin{\text{⋙}} S, \mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{M.F}}\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(S, \mathord{\text{M.F}}\right)$.

$$
\mathord{\text{integrate}} = \mathord{\text{applyAddHom}}\left(\mathord{\text{false}}\right).\mathord{\text{comp}}\left(\mathord{\text{LinearEquiv.ofBijective}}\left(\mathord{\text{\_}}, h\left(S\right)\right).\mathord{\text{symm.toAddMonoidHom}}\right)
$$

**Lean declaration (line 49)**

```lean
def integrate : TotalH (elementsProj (projLineAlong g) ⋙ S) (elementsProj _ ⋙ M.F) →+ TotalH S
  M.F := (applyAddHom false).comp (LinearEquiv.ofBijective _ (h S)).symm.toAddMonoidHom
```

## `integrate_naturality`

**Lemma**

For any parameter of type $\mathord{\text{M'.HasLineFormula}}$ $k$, parameter $T$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}}$ $f$, $f'$, assuming For any parameter $w$, $\mathord{\text{lerayHirsch}}\left(\mathord{\text{M'.lineBasis}}, T, \mathord{\text{w.mapRange}}\left(f, \mathord{\text{f.map\_zero}}\right)\right)$ equals $f'\left(\mathord{\text{lerayHirsch}}\left(\mathord{\text{M.lineBasis}}, S, w\right)\right)$ (denoted by $e$), For any parameter $x$, $f\left(\mathord{\text{h.integrate}}\left(x\right)\right)$ equals $\mathord{\text{k.integrate}}\left(f'\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{M'.HasLineFormula}},\; T,\; f, f' : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}},\; e : \forall\, w,\quad \mathord{\text{lerayHirsch}}\left(\mathord{\text{M'.lineBasis}}, T, \mathord{\text{w.mapRange}}\left(f, \mathord{\text{f.map\_zero}}\right)\right) = f'\left(\mathord{\text{lerayHirsch}}\left(\mathord{\text{M.lineBasis}}, S, w\right)\right), \\
\forall\, x, \\
f\left(\mathord{\text{h.integrate}}\left(x\right)\right) = \mathord{\text{k.integrate}}\left(f'\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma integrate_naturality (k : M'.HasLineFormula) {T} {f f' : _ →+ _} (e : ∀ w,
  lerayHirsch M'.lineBasis T (w.mapRange f f.map_zero) = f' (lerayHirsch M.lineBasis S w)) : ∀ x,
  f (h.integrate x) = k.integrate (f' x)
```

## `integrate_mul_cupClass`

**Lemma**

For any parameter $y$, $\xi$, $\mathord{\text{h.integrate}}\left(\left(S := S\right), \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, y\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, 2, \mathord{\text{M.cupClass}}\right) + \mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), \xi\right)\right)\right)$ equals $y$.

$$
\begin{gathered}
\forall\, y, \xi, \\
\mathord{\text{h.integrate}}\left(\left(S := S\right), \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, y\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, 2, \mathord{\text{M.cupClass}}\right) + \mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), \xi\right)\right)\right) = y
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma integrate_mul_cupClass y ξ :
  h.integrate (S := S) (comp (.map _ y) (.of _ 2 M.cupClass + .map (restrictAlong _) ξ)) = y
```

## `ComparedTheory`

> A theory along g with morphisms b_i to its coefficient from the locally constant ℤ/ℓ-valued
> functions, such that it and `Theory.locallyConstant` satisfy the projective line formula.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 66)**

```lean
structure ComparedTheory (g : C ⥤ TestOver A) extends Theory g where
  I : Type
  b : I → H (restrictAlong g Theory.locallyConstant.F) F 0
  line_formula : toTorsionCoeff.HasLineFormula
  line_formula_const : Theory.locallyConstant (A := A).HasLineFormula
```

## `LineStage`

> A functor g from some category to tests over A, a theory along g satisfying the projective
> line formula, and d compatible points of P¹ over the rings g(c).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 75)**

```lean
structure LineStage d where
  {C : _} [category : Category C] {g : C ⥤ TestOver A}
  Θ : Theory g
  line_formula : Θ.HasLineFormula
  points : (ringOf g ⋙ projLinePow (Fin d)).sections
```

## `NaturalOp`

> Operations with d parameters: additive maps from total Ext(N∘g, Θ) to total Ext(N'∘g, Θ),
> for every g, theory Θ with the projective line formula and section of (P¹)^d, commuting with
> comparisons along functors.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 86)**

```lean
structure NaturalOp d (N N' : AbFunctor (TestOver A)) where
  app (t : LineStage A d) : TotalH (t.g ⋙ N) _ →+ TotalH (t.g ⋙ N') t.Θ.F
  naturality : ∀ {C} [Category C] (t : LineStage A d) (φ : C ⥤ _) (Θ : Theory (φ ⋙ t.g)) l b x,
    mapThenComp (restrictAlong φ) b (app t x) =
    app ⟨Θ, l, φ.sectionsPrecomp t.points⟩ (mapThenComp _ b x)
```

## `LineStage.consTautPoint`

> The restriction of t to the category of pairs (c, x) with x ∈ P¹(g(c)), with the
> tautological point x placed before the d points of t.

**Definition**

Given parameter of type $\mathord{\text{LineStage}}\left(A, d\right)$ $t$, define $\mathord{\text{LineStage.consTautPoint}}\left(t\right)$ as $\left\langle \mathord{\text{t.Θ.onElements}}\left(\left(X := \mathord{\text{projLineAlong}}\left(\mathord{\text{\_}}\right)\right)\right), \mathord{\text{t.line\_formula.onElements}}, \left(\mathord{\text{cons}}\left(\mathord{\cdot}.2, \mathord{\text{\_}}\right)\right), \left(\mathord{\text{funext}} \mathbin{<\!|} \mathord{\text{cases}}\left(\mathord{\cdot}.2, \mathord{\text{congrFun}}\left(\mathord{\text{t.points.2}}\left(\mathord{\text{\_}}\right)\right)\right)\right) \right\rangle$ with values of type $\mathord{\text{LineStage}}\left(A, d + 1\right)$.

$$
\mathord{\text{LineStage.consTautPoint}}\left(t\right) = \left\langle \mathord{\text{t.Θ.onElements}}\left(\left(X := \mathord{\text{projLineAlong}}\left(\mathord{\text{\_}}\right)\right)\right), \mathord{\text{t.line\_formula.onElements}}, \left(\mathord{\text{cons}}\left(\mathord{\cdot}.2, \mathord{\text{\_}}\right)\right), \left(\mathord{\text{funext}} \mathbin{<\!|} \mathord{\text{cases}}\left(\mathord{\cdot}.2, \mathord{\text{congrFun}}\left(\mathord{\text{t.points.2}}\left(\mathord{\text{\_}}\right)\right)\right)\right) \right\rangle
$$

**Lean declaration (line 96)**

```lean
def LineStage.consTautPoint (t : LineStage A d) : LineStage A (d + 1) :=
  ⟨t.Θ.onElements (X := projLineAlong _), t.line_formula.onElements, (cons ·.2
  _), (funext <| cases ·.2 (congrFun (t.points.2 _)))⟩
```

## `NaturalOp.integrate`

> Integrating out the first parameter of r: pull back to the points of P¹, apply r with the
> tautological point as first parameter, and integrate over the line.

**Definition**

Given parameter of type $\mathord{\text{NaturalOp}}\left(d + 1, N, N'\right)$ $r$, define $\mathord{\text{NaturalOp.integrate}}\left(r\right)$ as $\left\langle t \mapsto \mathord{\text{t.line\_formula.integrate.comp}}\left(\mathord{\text{r.app}}\left(\mathord{\text{t.consTautPoint}}\right).\mathord{\text{comp}}\left(\mathord{\text{\_}}\right)\right), t, \mathord{\text{\_}}, K, \mathord{\text{\_}}, b, x \mapsto \mathord{\text{t.line\_formula.integrate\_naturality}}\left(\mathord{\text{\_}}, \mathord{\text{lerayHirsch\_naturality}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{lineBasis\_naturality}}\left(b\right)\right), \mathord{\text{\_}}\right).\mathord{\text{trans}}\left(\mathord{\text{congrArg}}\left(\mathord{\text{\_}}, \mathord{\text{r.naturality}}\left(\mathord{\text{t.consTautPoint}}, \mathord{\text{precomp}}\,\ldots, \mathord{\text{K.onElements}}\,\ldots\right).\mathord{\text{trans}}\left(\mathord{\text{congrArg}}\left(\mathord{\text{\_}}, \mathord{\text{congrArg}}\left(\mathord{\text{\_}}, \mathord{\text{comp\_id}}\right).\mathord{\text{symm.trans}}\left(\mathord{\text{lineBasis\_naturality}}\left(b, \mathord{\text{true}}, x\right).\mathord{\text{symm.trans}}\left(\mathord{\text{comp\_id}}\right)\right)\right)\right)\right)\right) \right\rangle$ with values of type $\mathord{\text{NaturalOp}}\left(d, N, N'\right)$.

$$
\mathord{\text{NaturalOp.integrate}}\left(r\right) = \left\langle t \mapsto \mathord{\text{t.line\_formula.integrate.comp}}\left(\mathord{\text{r.app}}\left(\mathord{\text{t.consTautPoint}}\right).\mathord{\text{comp}}\left(\mathord{\text{\_}}\right)\right), t, \mathord{\text{\_}}, K, \mathord{\text{\_}}, b, x \mapsto \mathord{\text{t.line\_formula.integrate\_naturality}}\left(\mathord{\text{\_}}, \mathord{\text{lerayHirsch\_naturality}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{lineBasis\_naturality}}\left(b\right)\right), \mathord{\text{\_}}\right).\mathord{\text{trans}}\left(\mathord{\text{congrArg}}\left(\mathord{\text{\_}}, \mathord{\text{r.naturality}}\left(\mathord{\text{t.consTautPoint}}, \mathord{\text{precomp}}\,\ldots, \mathord{\text{K.onElements}}\,\ldots\right).\mathord{\text{trans}}\left(\mathord{\text{congrArg}}\left(\mathord{\text{\_}}, \mathord{\text{congrArg}}\left(\mathord{\text{\_}}, \mathord{\text{comp\_id}}\right).\mathord{\text{symm.trans}}\left(\mathord{\text{lineBasis\_naturality}}\left(b, \mathord{\text{true}}, x\right).\mathord{\text{symm.trans}}\left(\mathord{\text{comp\_id}}\right)\right)\right)\right)\right)\right) \right\rangle
$$

**Lean declaration (line 102)**

```lean
def NaturalOp.integrate (r : NaturalOp (d + 1) N N') : NaturalOp d N N' :=
  ⟨fun t ↦ t.line_formula.integrate.comp ((r.app t.consTautPoint).comp _), fun t _ K _ b x ↦
  (t.line_formula.integrate_naturality _ (lerayHirsch_naturality _ _ (lineBasis_naturality b))
  _).trans (congrArg _ ((r.naturality t.consTautPoint (precomp ..) K.onElements ..).trans (congrArg
  _ ((congrArg _ comp_id).symm.trans ((lineBasis_naturality b true x).symm.trans comp_id)))))⟩
```

## `finite_of_exact`

> If g: I → P is a homomorphism of additive groups whose kernel is the image of a map f: K →
> I, and K and P are finite, then I is finite.

**Lemma**

For any parameter $K$, $I$, $P$, parameter of type $K \to I$ $f$, parameter of type $I \mathbin{\text{→+}} P$ $g$, parameter of type $\mathord{\text{Exact}}\left(f, g\right)$ $h$, assuming an instance of $\mathord{\text{AddGroup}}\left(I\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(P\right)$ is available and an instance of $\mathord{\text{Finite}}\left(K\right)$ is available and an instance of $\mathord{\text{Finite}}\left(P\right)$ is available, $\mathord{\text{Finite}}\left(I\right)$ holds.

$$
\begin{gathered}
\forall\, K, I, P,\; \left[\mathord{\text{AddGroup}}\left(I\right)\right],\; \left[\mathord{\text{AddGroup}}\left(P\right)\right],\; f : K \to I,\; g : I \mathbin{\text{→+}} P,\; h : \mathord{\text{Exact}}\left(f, g\right),\; \left[\mathord{\text{Finite}}\left(K\right)\right],\; \left[\mathord{\text{Finite}}\left(P\right)\right], \\
\mathord{\text{Finite}}\left(I\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma finite_of_exact {K I P} [AddGroup I] [AddGroup P] {f : K → I} {g : I →+ P} (h :
  Exact f g) [Finite K] [Finite P] : Finite I
```

## `IsGood`

> For N on tests over A: total Ext(N, L) is finite, L the locally constant ℤ/ℓ-valued
> functions, and the b_i identify ⊕_i Ext(N, L) with total Ext(N∘g, F), F the coefficient of
> D.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 121)**

```lean
def IsGood N := IsLerayHirschBasis D.b N ∧ Finite (TotalH N (locConstAlong (𝟭 _)))
```

## `isClosedClass_isGood`

**Lemma**

$\mathord{\text{IsClosedClass}}\left(\mathord{\text{D.IsGood}}\right)$ holds.

$$
\mathord{\text{IsClosedClass}}\left(\mathord{\text{D.IsGood}}\right)
$$

**Lean declaration (line 123)**

```lean
lemma isClosedClass_isGood : IsClosedClass D.IsGood
```

## `isGood_of_shortExact`

**Lemma**

For any parameter $X$, parameter of type $\mathord{\text{ShortComplex.ShortExact}}\left(X\right)$ $h$, if $\mathord{\text{D.IsGood}}\left(\mathord{\text{X.X₂}}\right)$ holds and $\mathord{\text{D.IsGood}}\left(\mathord{\text{X.X₃}}\right)$ holds, then $\mathord{\text{D.IsGood}}\left(\mathord{\text{X.X₁}}\right)$ holds.

$$
\begin{gathered}
\forall\, X,\; h : \mathord{\text{ShortComplex.ShortExact}}\left(X\right), \\
\mathord{\text{D.IsGood}}\left(\mathord{\text{X.X₂}}\right)\;\Longrightarrow \\
\mathord{\text{D.IsGood}}\left(\mathord{\text{X.X₃}}\right)\;\Longrightarrow \\
\mathord{\text{D.IsGood}}\left(\mathord{\text{X.X₁}}\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma isGood_of_shortExact {X} (h : ShortComplex.ShortExact X) : D.IsGood X.X₂ → D.IsGood X.X₃ →
  D.IsGood X.X₁
```

## `isGood_iff_of_isCohomEquiv`

**Lemma**

For any parameter of type $N \longrightarrow N'$ $\alpha$, parameter of type $\forall\, C,\;\left[\mathord{\text{Category}}\left(C\right)\right],\;F,\;g : C \mathbin{\text{⥤}} \mathord{\text{\_}},\quad \mathord{\text{HasZariskiDescent}}\left(\mathord{\text{ringOf}}\left(g\right), F\right) \Longrightarrow \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{g.whiskerLeft}}\left(\alpha\right)\right)$ $h$, $\mathord{\text{D.IsGood}}\left(N\right)$ holds if and only if $\mathord{\text{D.IsGood}}\left(N'\right)$ holds.

$$
\begin{gathered}
\forall\, \alpha : N \longrightarrow N',\; h : \forall\, C,\;\left[\mathord{\text{Category}}\left(C\right)\right],\;F,\;g : C \mathbin{\text{⥤}} \mathord{\text{\_}},\quad \mathord{\text{HasZariskiDescent}}\left(\mathord{\text{ringOf}}\left(g\right), F\right) \Longrightarrow \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{g.whiskerLeft}}\left(\alpha\right)\right), \\
\mathord{\text{D.IsGood}}\left(N\right) \iff \mathord{\text{D.IsGood}}\left(N'\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma isGood_iff_of_isCohomEquiv (α : N ⟶ N') (h : ∀ {C} [Category C] {F} (g : C ⥤ _),
  HasZariskiDescent (ringOf g) F → IsCohomEquiv F
  (g.whiskerLeft α)) : D.IsGood N ↔ D.IsGood N'
```

## `isGood_of_retract`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 140)**

```lean
lemma isGood_of_retract [HasFlatValues N] (r : ι → NaturalOp 0 _ N') (ρ : ι → NaturalOp 0 _ N) (h :
  ∀ t x, ∑ i, (ρ i).app t ((r i).app t x) =
  pullbackAlong (t.g.whiskerLeft (abCoker.π (ℓ • 𝟙 N))) x) (k : D.IsGood N') : D.IsGood N :=
  let o : LineStage A 0 := ⟨_, D.line_formula_const, nofun, fun _ ↦ funext nofun⟩
  have t {N M} (r : NaturalOp 0 N M) :=
    lerayHirsch_naturality _ (r.app o) (r.naturality o g _ D.line_formula <| D.b · |>.toTotalH)
  have s : Surjective _ := D.comp_abCoker_surjective (N :=
    g ⋙ N).forall.2 (h ⟨_, D.line_formula, g.sectionsPrecomp o.points⟩ ·
    ▸ (LinearMap.range _).sum_mem fun i _ ↦ (k.1.2 _).imp' _ (t _ · |>.trans <| congrArg _ ·))
  ⟨⟨.of_ker _ ((mapRange_surjective _ _ o.Θ.comp_abCoker_surjective).forall.2 fun w z ↦
    (s.exists.1 (((exact_triangle (shortExact_nsmul_abCoker.2.map_of_exact _) _).2.2 _).1
    ((lerayHirsch_mapRange_comp _ map_homClass _).symm.trans z))).elim fun u e ↦ by
  ext1
  erw [← h o, ← congr(∑ i, (ρ i).app o ($(k.1.1 (((t (r i) _).congr (t _ _)).2 (congrArg _
    ((lerayHirsch_mapRange_comp D.b (map_extClass shortExact_nsmul_abCoker.2) u).trans e)))) _)), h]
  exact ((exact_triangle (shortExact_nsmul_abCoker (N := N).2) _).2.2 _).2 ⟨_, rfl⟩), s⟩,
    (@Pi.finite _ _ _ fun _ ↦ k.2).of_surjective (fun v ↦ ∑ i,
    (ρ i).app o (v i)) (o.Θ.comp_abCoker_surjective.forall.2 (⟨_, h o ·⟩))⟩
```

## `isGood_of_integrate_params`

> Let `ComparedTheory.IsGood` hold for N, β_i be finitely many classes from ℤ[(P¹)^m]/ℤ[sp I] to
> N, and T_i natural operations with d parameters q. If Σ T_i(w)∘β_i restricts at each section q'
> to w times ∏_j (η(q_j) + η(q'_{σj})), then it holds for ℤ[(P¹)^m]/ℤ[sp I], sp =
> `IdealFamily.topPoints`.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 163)**

```lean
lemma isGood_of_integrate_params (β : ι → _) (k : D.IsGood N) (σ : _ → _) (T : ι → NaturalOp d _ N)
  (h : ∀ t q' w, pullbackAlong (I.atSection q') (∑ i, mapThenComp (restrictAlong t.g)
  ((T i).app t w) (β i)) = pullbackAlong (I.atSection _) (foldr d (fun j ↦ comp.flip (t.Θ.etaAt
  (freeAbSectionMap (projLinePow.component t.points j) + freeAbSectionMap (projLinePow.component q'
  (σ j)))).toTotalH) (pullbackAlong (t.g.whiskerLeft (abCoker.π (ℓ • 𝟙 _)))
  w))) : D.IsGood (relFreeAb I.topPoints) := by
  induction' d with d ih
  · exact D.isGood_of_retract T (fun i ↦
      ⟨_, by intros; apply mapThenComp_comp (map_restrictAlong_restrictAlong ..)⟩) (fun t x ↦
      (isBijective_relFreeAb_taut (I.topPoints.whisker t.g)).bijective_totalH.1 (((congrArg _
      ((map_sum ..).trans congr(∑ i, $((mapThenComp_comp (map_restrictAlong_restrictAlong t.g _ (β
     i))).trans (congrArg _ ((T i).naturality _ _ (.onElements _) ..)))))).congr
      (congrArg _ (mapThenComp_comp map_homClass))).2
     (h ⟨t.Θ.onElements, t.line_formula.onElements, _⟩ ⟨_, (·.2)⟩ _))) k
  refine ih (σ ·.succ) (T · |>.integrate) fun t r w ↦
    .trans ?_ (t.line_formula.integrate_mul_cupClass _
    (t.Θ.etaAt (freeAbSectionMap (projLinePow.component r (σ 0)))).toTotalH)
  erw [congr(∑ i, $(t.line_formula.integrate_naturality (φ := 𝟭 _) _
    (lerayHirsch_mapRange_comp _ rfl) _)), ← map_sum, t.line_formula.integrate_naturality (φ := 𝟭 _)
    _ (lerayHirsch_mapRange_comp _ rfl)]
  simp only [map_comp_assoc, map_restrictAlong_restrictAlong, map_homClass,
    TorsionCoeff.map_etaAt_onElements, foldr_succ, foldr_eq_finRange_foldr] at *
  conv_rhs => erw [← map_add, ← map_add, ← List.foldr_hom (TotalH.map _) (g₂ := fun _ ↦ comp.flip _)
    fun _ _ ↦ by erw [map_comp, TorsionCoeff.map_etaAt_onElements]; rfl, map_homClass_comp]
  exact congrArg _ (h t.consTautPoint ((elementsProj _).sectionsPrecomp r) _)
```

## `isGood_topPoints_of_surjective`

> Let I be a compatible family of ideals on points of (P¹)^m and U the locus where I is the unit
> ideal. If some Leray–Hirsch map from N to `I.zerosCoeff` is surjective at ℤ[(P¹)^m]/ℤ[U], then
> `ComparedTheory.IsGood` for D passes from N to ℤ[(P¹)^m]/ℤ[U].
> 
> Known result: Comparison of cohomology theories by duality: a diagonal kernel on products of P¹.

**Lemma**

For any parameter $J$, $d$, $\theta$, parameter of type $\mathord{\text{Surjective}}\left(\mathord{@}\mathord{\text{lerayHirsch}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{restrictAlong}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{\_}}, N, \mathord{\text{I.zerosCoeff}}\left(\mathord{\text{locConstAlong}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right)\right)\right), J, d, \theta, \mathord{\text{relFreeAb}}\left(\mathord{\text{I.topPoints}}\right)\right)\right)$ $k$, parameter of type $\mathord{\text{D.IsGood}}\left(N\right)$ $a$, $\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{I.topPoints}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, J, d, \theta,\; k : \mathord{\text{Surjective}}\left(\mathord{@}\mathord{\text{lerayHirsch}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{restrictAlong}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{\_}}, N, \mathord{\text{I.zerosCoeff}}\left(\mathord{\text{locConstAlong}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right)\right)\right), J, d, \theta, \mathord{\text{relFreeAb}}\left(\mathord{\text{I.topPoints}}\right)\right)\right),\; a : \mathord{\text{D.IsGood}}\left(N\right), \\
\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{I.topPoints}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma isGood_topPoints_of_surjective {J d θ} (k : Surjective (@lerayHirsch _ _ _ _
  (restrictAlong (elementsProj _)) _ N (I.zerosCoeff (locConstAlong (elementsProj _))) J d θ
  (relFreeAb I.topPoints))) (a : D.IsGood N) :
  D.IsGood (relFreeAb I.topPoints)
```

## Lean context

```lean
noncomputable section

open CategoryTheory Fin TotalH Functor.Elements Finsupp

open Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C C' D} [Category C] [Category C'] [Category D] {ℓ A} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {M : TorsionCoeff g} {S F : AbFunctor C} (φ : C' ⥤ C) (ψ : D ⥤ C') (x :
  TotalH S F)

variable (h : M.HasLineFormula) {φ} {M' : TorsionCoeff (φ ⋙ g)} (β : φ ⋙ M.F ⟶ M'.F)

namespace TorsionCoeff.HasLineFormula

end TorsionCoeff.HasLineFormula

variable (A) in

attribute [instance] LineStage.category

variable {N N' : AbFunctor (TestOver A)} {d ι} [Fintype ι]

namespace ComparedTheory

variable (D : ComparedTheory g) {m} (I : IdealFamily (ringOf (testOfPoint A (projLinePow (Fin m)))))
```
