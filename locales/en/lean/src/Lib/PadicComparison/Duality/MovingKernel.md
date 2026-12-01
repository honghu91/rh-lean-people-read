# Mathematical notes on `MovingKernel.lean`

Source file `src/Lib/PadicComparison/Duality/MovingKernel.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Comparison of cohomology theories by duality: a diagonal kernel on products of P¹
> (known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).
> 
> This file: Moving a supported kernel class between points of (P^1)^d one coordinate at a time.

## `projLinePow.component`

> For a section q of (P¹)^ι along g and i in ι, its i-th component, a section of P¹ along g.

This declaration is shown in the original Lean. Unsupported term $.

**Lean declaration (line 16)**

```lean
def projLinePow.component {ι} (q : (ringOf g ⋙ projLinePow ι).sections) (i : ι) :
  (projLineAlong g).sections := ⟨_, (congr($(q.2 ·) i))⟩
```

## `topPoints`

> For a compatible family I of ideals on the elements of X, the subfunctor of X of points x in
> X(c) at which I is the unit ideal.

**Definition**

define $\mathord{\text{topPoints}}$ as $\left\langle c \mapsto \left\{ x \;\middle|\; \mathord{\text{I.I}}\left(\mathord{\text{X.elementsMk}}\left(c, x\right)\right) = \top \right\}, f, \mathord{\text{\_}} \mapsto \mathord{\text{I.topLocus.2}}\left(\left\langle f, \mathord{\text{rfl}} \right\rangle, \left(a := \left\langle  \right\rangle\right)\right) \right\rangle$ with values of type $\mathord{\text{Subfunctor}}\left(X\right)$.

$$
\mathord{\text{topPoints}} = \left\langle c \mapsto \left\{ x \;\middle|\; \mathord{\text{I.I}}\left(\mathord{\text{X.elementsMk}}\left(c, x\right)\right) = \top \right\}, f, \mathord{\text{\_}} \mapsto \mathord{\text{I.topLocus.2}}\left(\left\langle f, \mathord{\text{rfl}} \right\rangle, \left(a := \left\langle  \right\rangle\right)\right) \right\rangle
$$

**Lean declaration (line 23)**

```lean
def topPoints : Subfunctor X :=
  ⟨fun c ↦ {x | I.I (X.elementsMk c x) = ⊤}, fun f _ ↦ I.topLocus.2 ⟨f, rfl⟩ (a := ⟨⟩)⟩
```

## `atSection`

> The morphism ℤ[pt]/ℤ[O] → (ℤ[X]/ℤ[sp])∘g induced by the section q, where sp ⊂ X and O ⊂ pt
> are the loci where I and its pull-back along q are the unit ideal.

**Definition**

define $\mathord{\text{atSection}}$ as $\mathord{\text{relFreeAb.map}}\left(\left(U := \mathord{\text{I.topPoints.whisker}}\left(g\right)\right), \mathord{\text{sectionMap}}\left(q\right), \mathord{\text{le\_rfl}}\right)$ with values of type $\mathord{\text{relFreeAb}}\left(\mathord{\text{I.whisker}}\left(\mathord{\text{sectionLift}}\left(g, q\right)\right).\mathord{\text{topLocus}}\right) \longrightarrow g \mathbin{\text{⋙}} \mathord{\text{relFreeAb}}\left(\mathord{\text{I.topPoints}}\right)$.

$$
\mathord{\text{atSection}} = \mathord{\text{relFreeAb.map}}\left(\left(U := \mathord{\text{I.topPoints.whisker}}\left(g\right)\right), \mathord{\text{sectionMap}}\left(q\right), \mathord{\text{le\_rfl}}\right)
$$

**Lean declaration (line 28)**

```lean
def atSection : relFreeAb (I.whisker (sectionLift g q)).topLocus ⟶ g ⋙ relFreeAb I.topPoints :=
  relFreeAb.map (U := I.topPoints.whisker g) (sectionMap q) le_rfl
```

## `zerosEquiv`

> The isomorphism of total Ext groups into Θ given by pull-back along `IdealFamily.constToZeros`
> (constants mod ℓ to functions on the zeros of I), restricted along the section q.

**Definition**

define $\mathord{\text{zerosEquiv}}$ as $\mathord{\text{AddEquiv.ofBijective}}\left(\mathord{\text{\_}}, \mathord{\text{I.isCohomEquiv\_constToZeros}}\left(\mathord{\text{sectionLift}}\left(g, q\right), \mathord{\text{Theory.locallyConstant.onElements}}, \mathord{\text{rfl}}, \mathord{\text{Θ.zariski\_descent}}\right).\mathord{\text{bijective\_totalH}}\right)$.

$$
\mathord{\text{zerosEquiv}} = \mathord{\text{AddEquiv.ofBijective}}\left(\mathord{\text{\_}}, \mathord{\text{I.isCohomEquiv\_constToZeros}}\left(\mathord{\text{sectionLift}}\left(g, q\right), \mathord{\text{Theory.locallyConstant.onElements}}, \mathord{\text{rfl}}, \mathord{\text{Θ.zariski\_descent}}\right).\mathord{\text{bijective\_totalH}}\right)
$$

**Lean declaration (line 33)**

```lean
noncomputable def zerosEquiv := AddEquiv.ofBijective _ (I.isCohomEquiv_constToZeros
  (sectionLift g q) Theory.locallyConstant.onElements rfl Θ.zariski_descent).bijective_totalH
```

## `extendToZeros`

> Extension of a class on (ℤ[X]/ℤ[sp])/ℓ along g to a class on the zeros of I along q: pull back
> along q, then invert the bijection induced by `IdealFamily.constToZeros`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 38)**

```lean
noncomputable def extendToZeros := (I.zerosEquiv Θ q).symm.toAddMonoidHom.comp
    (pullbackAlong (abCoker.desc (I.atSection q ≫ abCoker.π _) (by simpa using
  _ ≫= shortExact_nsmul_abCoker.1) : abCoker (ℓ • 𝟙 _) ⟶ _))
```

## `exists_move_kernel`

> Let maximal ideals of each g(c) be kernels of maps g(f), and t send d sections of P¹,
> pointwise, to sections of X. Each class δ supported where I is proper at t(q) has a δ' at
> t(q') such that, after any restriction φ and in any theory Θ, δT = t(q)^*w implies δ'T =
> t(q')^*w · ∏_j (η_{q_j} + η_{q'_j}).

**Lemma**

For any parameter of type $\mathord{\text{TorsionCoeff}}\left(g\right)$ $K$, parameter of type $\left(\mathord{\text{\_}} \to \mathord{\text{projLineAlong}}\left(g\right).\mathord{\text{sections}}\right) \to \left(g \mathbin{\text{⋙}} X\right).\mathord{\text{sections}}$ $t$, assuming For any parameter $c$, $m$, if $\mathord{\text{m.IsMaximal}}$ holds, then There exists parameter $d$, $f$ such that $\mathord{\text{RingHom.ker}}\left(\mathord{\text{ringOf}}\left(g\right).\mathord{\text{map}}\left(\left(f : c \longrightarrow d\right)\right).\mathord{\text{hom}}\right)$ equals $m$ (denoted by $\mathord{\text{hQ}}$) and For any parameter $r$, $r'$, parameter $c$, if (For any parameter $j$, $r\left(j\right).1\left(c\right)$ equals $r'\left(j\right).1\left(c\right)$), then $t\left(r\right).1\left(c\right)$ equals $t\left(r'\right).1\left(c\right)$ (denoted by $h$), For any parameter $q$, $q'$, parameter of type $\mathord{\text{TotalH}}\left(\mathord{\text{\_}}, \mathord{\text{K.F}}\right)$ $\delta$, There exists parameter $\mathord{\text{δ'}}$ such that For any parameter $C'$, parameter of type $C' \mathbin{\text{⥤}} C$ $\varphi$, parameter of type $\mathord{\text{Theory}}\left(\varphi \mathbin{\text{⋙}} g\right)$ $\Theta$, parameter $T$, $w$, assuming an instance of $\mathord{\text{Category}}\left(C'\right)$ is available, if $\mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \delta\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{I.atSection}}\left(t\left(q\right)\right)\right), w\right)$, then $\mathord{\text{mapThenComp}}\left(\mathord{\text{\_}}, T, \mathord{\text{δ'}}\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{I.atSection}}\left(t\left(q'\right)\right)\right), \mathord{\text{foldr}}\left(d, j \mapsto \mathord{\text{comp.flip}}\left(\mathord{\text{Θ.etaAt}}\left(\mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{freeAbSectionMap}}\left(q\left(j\right)\right) + \mathord{\text{freeAbSectionMap}}\left(q'\left(j\right)\right)\right)\right).\mathord{\text{toTotalH}}\right), w\right)\right)$.

$$
\begin{gathered}
\forall\, K : \mathord{\text{TorsionCoeff}}\left(g\right),\; \mathord{\text{hQ}} : \forall\, c, m,\quad \mathord{\text{m.IsMaximal}} \Longrightarrow \left(\exists\, d, f,\quad \mathord{\text{RingHom.ker}}\left(\mathord{\text{ringOf}}\left(g\right).\mathord{\text{map}}\left(\left(f : c \longrightarrow d\right)\right).\mathord{\text{hom}}\right) = m\right),\; t : \left(\mathord{\text{\_}} \to \mathord{\text{projLineAlong}}\left(g\right).\mathord{\text{sections}}\right) \to \left(g \mathbin{\text{⋙}} X\right).\mathord{\text{sections}},\; h : \forall\, r, r',\;c,\quad \left(\forall\, j,\quad r\left(j\right).1\left(c\right) = r'\left(j\right).1\left(c\right)\right) \Longrightarrow t\left(r\right).1\left(c\right) = t\left(r'\right).1\left(c\right), \\
\forall\, q, q',\; \delta : \mathord{\text{TotalH}}\left(\mathord{\text{\_}}, \mathord{\text{K.F}}\right), \\
\exists\, \mathord{\text{δ'}},\quad \forall\, C',\;\left[\mathord{\text{Category}}\left(C'\right)\right],\;\varphi : C' \mathbin{\text{⥤}} C,\;\Theta : \mathord{\text{Theory}}\left(\varphi \mathbin{\text{⋙}} g\right),\;T, w,\quad \mathord{\text{mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), T, \delta\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{I.atSection}}\left(t\left(q\right)\right)\right), w\right) \Longrightarrow \mathord{\text{mapThenComp}}\left(\mathord{\text{\_}}, T, \mathord{\text{δ'}}\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{I.atSection}}\left(t\left(q'\right)\right)\right), \mathord{\text{foldr}}\left(d, j \mapsto \mathord{\text{comp.flip}}\left(\mathord{\text{Θ.etaAt}}\left(\mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{freeAbSectionMap}}\left(q\left(j\right)\right) + \mathord{\text{freeAbSectionMap}}\left(q'\left(j\right)\right)\right)\right).\mathord{\text{toTotalH}}\right), w\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma exists_move_kernel (K : TorsionCoeff g) (hQ : ∀ c m, m.IsMaximal → ∃ d f, RingHom.ker ((ringOf
  g).map (f : c ⟶ d)).hom = m) (t : (_ → (projLineAlong g).sections) → (g ⋙ X).sections) (h :
  ∀ {r r'} c, (∀ j, (r j).1 c = (r' j).1 c) → (t r).1 c = (t r').1 c) : ∀ q q' (δ : TotalH _ K.F),
  ∃ δ', ∀ C' [Category C'] (φ : C' ⥤ C) (Θ : Theory (φ ⋙ g)) T w, mapThenComp (restrictAlong φ)
  T δ = pullbackAlong (φ.whiskerLeft (I.atSection (t q))) w → mapThenComp _ T δ' =
  pullbackAlong (φ.whiskerLeft (I.atSection (t q'))) (foldr d (fun j ↦ comp.flip
  (Θ.etaAt (φ.whiskerLeft (freeAbSectionMap (q j) + freeAbSectionMap (q' j)))).toTotalH) w)
```

## Lean context

```lean
open CategoryTheory Fin TotalH

seal TorsionCoeff.mulClass

variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} {d} (Θ :
  Theory g) {X} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 _))) (q : (g ⋙ X).sections)

namespace IdealFamily
```
