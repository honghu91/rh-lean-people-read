# Mathematical notes on `LinePointClass.lean`

Source file `src/Lib/Cohomology/PointClass/LinePointClass.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Hodge–Tate image of dX/X is the units extension class mod (ker θ)². Cup product with
> the Hodge–Tate image of a point class on P¹ is injective.

## `Gm.ofCoord`

> The morphism from ℤ[𝔸¹∖0] to the multiplicative group A ↦ A^× (written additively) on
> k-algebras, sending [v] to the coordinate of v, a unit.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 20)**

```lean
noncomputable def Gm.ofCoord : freeAb (@unimodular k _ 1).toFunctor ⟶ forget₂ .. ⋙ Gm :=
  desc (fun _ v ↦ ⟨(by
  simpa [unimodular, Set.range_unique] using v.2 : IsUnit (v.1.1 0)).unit⟩) (by simp [ext]; tauto)
```

## `thickeningOver.oneSubMu`

> The morphism t ↦ 1 − μt from the additive group of T = R[1/p] to the units of B =
> W(R^♭)[1/p]/(ker θ)², on p-adic tests with ring R; μ = [ε] − 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
noncomputable def thickeningOver.oneSubMu : genericCoeff ⟶ thickeningOver ⋙ forget₂ .. ⋙ Gm :=
  ⟨fun c ↦ AddCommGrpCat.uliftFunctor.map
  (AddCommGrpCat.ofHom (MonoidHom.toAdditiveRight (.toHomUnits ⟨⟨(1 - mulMu c ·.toAdd), by simp⟩, by
    simp [mul_sub, ← mulMu_proj_mul, proj_mulMu, sub_sub]⟩))), fun _ _ _ ↦ AddCommGrpCat.ext fun _ ↦
  Gm.ext.2 ((_root_.map_sub ..).trans (congrArg₂ _ (map_one _) (map_mulMu ..))).symm⟩
```

## `thickeningOver.shortExact_oneSubMu`

**Lemma**

There exists parameter $w$ such that $\mathord{\text{ShortComplex.ShortExact}}\left(\left\langle \mathord{\text{oneSubMu}}, \mathord{\text{whiskerRight}}\left(\mathord{\text{proj}}, \mathord{\text{\_}}\right), w \right\rangle\right)$ holds.

$$
\exists\, w,\quad \mathord{\text{ShortComplex.ShortExact}}\left(\left\langle \mathord{\text{oneSubMu}}, \mathord{\text{whiskerRight}}\left(\mathord{\text{proj}}, \mathord{\text{\_}}\right), w \right\rangle\right)
$$

**Lean declaration (line 32)**

```lean
lemma thickeningOver.shortExact_oneSubMu : ∃ w,
  ShortComplex.ShortExact ⟨oneSubMu, whiskerRight proj _, w⟩
```

## `hodgeTateMap_symbolClass`

> For d = 1, λ₁[dT/T] is `restrictToPairs` of the boundary, for the pair (𝔸¹, 𝔸¹ ∖ 0), of the
> pull-back along T of the extension 0 → R[1/p] → B^× → R[1/p]^× → 0, with B =
> `thickeningOver`, first map t ↦ 1 − μt.

**Lemma**

$\mathord{\text{hodgeTateMap}}\left(1, \mathord{\text{symbolClass}}\right)$ equals $\mathord{\text{restrictToPairs}}\left(\mathord{\text{relFreeAb.shortExact}}\left(\mathord{\text{\_}}\right).2.\mathord{\text{map\_of\_exact}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right)\right).\mathord{\text{extClass.comp}}\left(\mathord{\text{H.map}}\left(\mathord{\text{\_}}, \mathord{\text{genericOver.whiskerLeft}}\left(\mathord{\text{Gm.ofCoord}}\right), 1, \mathord{\text{shortExact\_oneSubMu.2.extClass}}\right), \mathord{\text{rfl}}\right)\right)$.

$$
\mathord{\text{hodgeTateMap}}\left(1, \mathord{\text{symbolClass}}\right) = \mathord{\text{restrictToPairs}}\left(\mathord{\text{relFreeAb.shortExact}}\left(\mathord{\text{\_}}\right).2.\mathord{\text{map\_of\_exact}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right)\right).\mathord{\text{extClass.comp}}\left(\mathord{\text{H.map}}\left(\mathord{\text{\_}}, \mathord{\text{genericOver.whiskerLeft}}\left(\mathord{\text{Gm.ofCoord}}\right), 1, \mathord{\text{shortExact\_oneSubMu.2.extClass}}\right), \mathord{\text{rfl}}\right)\right)
$$

**Lean declaration (line 45)**

```lean
lemma hodgeTateMap_symbolClass : hodgeTateMap 1 symbolClass =
  restrictToPairs (((relFreeAb.shortExact _).2.map_of_exact (restrictAlong _)).extClass.comp
  (H.map _ (genericOver.whiskerLeft Gm.ofCoord) 1 shortExact_oneSubMu.2.extClass) rfl)
```

## `thickeningOver.teichmullerLift_epsTilt`

**Lemma**

For any parameter $c$, $\mathord{\text{teichmullerLift}}\left(c, \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{epsTilt}}\right)\right)$ equals $1 + \mathord{\text{mulMu}}\left(c, 1\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{teichmullerLift}}\left(c, \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{epsTilt}}\right)\right) = 1 + \mathord{\text{mulMu}}\left(c, 1\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma thickeningOver.teichmullerLift_epsTilt c : teichmullerLift c (algebraMap _ _ epsTilt) = 1 +
  mulMu c 1
```

## `projSpace.exists_hodgeTateMap_pointClass_line`

> For k embedded in Q̄_p, λ_1 of the class of [1:0] in ℙ¹ comes from a degree-2 class η on
> p-adic tests such that x ↦ x × η has zero kernel on Ext^n(N, R[1/p]) for every flat-valued
> abelian functor N and every n.

**Lemma**

There exists parameter $\eta$ such that $\mathord{\text{hodgeTateMap}}\left(1, \mathord{\text{pointClass}}\left(1, \mathord{@}\mathord{\text{affinePoint}}\left(k, \mathord{\text{\_}}, 1, \mathord{\text{\_}}, 0, 0\right)\right)\right)$ equals $\mathord{\text{restrictToPairs}}\left(\eta\right)$ and (For any parameter $N$, $n$, parameter of type $H\left(N, \mathord{\text{genericCoeff}}, n\right)$ $x$, assuming an instance of $\mathord{\text{HasFlatValues}}\left(N\right)$ is available, if $\mathord{\text{\_root\_.cup}}\left(\left(\mathord{\text{genericAlg}} \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots\right).\mathord{\text{mulPairing}}, x, \eta, \mathord{\text{add\_comm}}\left(2, n\right)\right)$ equals $0$, then $x$ equals $0$).

$$
\exists\, \eta,\quad \mathord{\text{hodgeTateMap}}\left(1, \mathord{\text{pointClass}}\left(1, \mathord{@}\mathord{\text{affinePoint}}\left(k, \mathord{\text{\_}}, 1, \mathord{\text{\_}}, 0, 0\right)\right)\right) = \mathord{\text{restrictToPairs}}\left(\eta\right) \land \left(\forall\, N, n,\;\left[\mathord{\text{HasFlatValues}}\left(N\right)\right],\;x : H\left(N, \mathord{\text{genericCoeff}}, n\right),\quad \mathord{\text{\_root\_.cup}}\left(\left(\mathord{\text{genericAlg}} \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots\right).\mathord{\text{mulPairing}}, x, \eta, \mathord{\text{add\_comm}}\left(2, n\right)\right) = 0 \Longrightarrow x = 0\right)
$$

**Lean declaration (line 75)**

```lean
lemma projSpace.exists_hodgeTateMap_pointClass_line : ∃ η, hodgeTateMap 1 (pointClass 1
  (@affinePoint k _ 1 _ 0 0)) = restrictToPairs η ∧ ∀ {N n} [HasFlatValues N] (x : H N genericCoeff
  n), _root_.cup (genericAlg ⋙ forget₂ ..).mulPairing x η (add_comm 2 n) = 0 → x = 0
```

## Lean context

```lean
open thickeningOver CategoryTheory CommAlgCat MvPolynomial NNRat TotalH PadicTest WittVector freeAb
  CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

variable {p k} [Field k] [EmbeddedInQpBar p k]
```
