# Mathematical notes on `HodgeTateMap.lean`

Source file `src/Lib/PadicComparison/HodgeTate/HodgeTateMap.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
> Lib.PadicComparison.HodgeTate.HodgeTateVectors).
> 
> This file: Hodge–Tate map in weight h: definition, naturality, scaling, multiplicativity.

## `PairH`

> For a functor N from k-algebras to abelian groups, the total cohomology of (S,M) ↦
> N(B_{S,M}) with coefficients F on the category of pairs; the target of λ_h.

**Abbreviation**

Given parameter $N$, define $\mathord{\text{PairH}}\left(N\right)$ as $\mathord{\text{TotalH}}\left(\mathord{\text{pairAlg}} \mathbin{\text{⋙}} N, \mathord{\text{scalarCoeff}}\right)$.

$$
\mathord{\text{PairH}}\left(N\right) = \mathord{\text{TotalH}}\left(\mathord{\text{pairAlg}} \mathbin{\text{⋙}} N, \mathord{\text{scalarCoeff}}\right)
$$

**Lean declaration (line 18)**

```lean
abbrev PairH N := TotalH (pairAlg ⋙ N) scalarCoeff
```

## `hodgeTateMap`

> The Hodge–Tate map λ_h: restrict a Hodge class along B_{S,M} → T ⊕ M, apply the h-th power
> of the contraction class, and project ⋀M to degree zero.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 22)**

```lean
noncomputable def hodgeTateMap (h : ℕ) : HodgeH N q →ₗ[k] PairH N :=
  ⟨⟨((Comparison.restrict toHodgeTest _).pull (Functor.whiskerRight
  toSqZero N) q · |>.toTotalH.comp (contractionPow h)), by simp⟩, by simp [← comp_smul,
  ← act_comp_contractionPow, comp_assoc_of_eq, of_comp_homClass, Comparison.pull]⟩
```

## `PairH.map`

> For α: N' → N, the k-linear pull-back from total Ext(N∘B,F) to total Ext(N'∘B,F), where B is
> (S,M) ↦ B_{S,M}.

**Definition**

define $\mathord{\text{PairH.map}}$ as $\left\langle \mathord{\text{pullbackAlong}}\left(\mathord{\text{pairAlg.whiskerLeft}}\left(\alpha\right)\right).\mathord{\text{toAddHom}}, \mathord{\text{comp\_smul}} \right\rangle$ with values of type $\mathord{\text{PairH}}\left(N\right) \mathbin{\text{→ₗ}_{k}} \mathord{\text{PairH}}\left(N'\right)$.

$$
\mathord{\text{PairH.map}} = \left\langle \mathord{\text{pullbackAlong}}\left(\mathord{\text{pairAlg.whiskerLeft}}\left(\alpha\right)\right).\mathord{\text{toAddHom}}, \mathord{\text{comp\_smul}} \right\rangle
$$

**Lean declaration (line 29)**

```lean
noncomputable def PairH.map : PairH N →ₗ[k] PairH N' :=
  ⟨(pullbackAlong (pairAlg.whiskerLeft α)).toAddHom, comp_smul⟩
```

## `restrictToPairs`

> The k-linear map from the degree-n cohomology of N(T) on p-adic tests to total Ext(N∘B,F):
> restrict along B_{S,M} → T and include as the degree-n summand.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 34)**

```lean
noncomputable def restrictToPairs : H (genericOver ⋙ N) genericCoeff n →ₗ[k] PairH N :=
  ⟨⟨Abelian.Ext.toTotalH ∘ (Comparison.restrict toTest _).pull (Functor.whiskerRight toGeneric N)
  n, by simp⟩, by simp [smul_eq_comp, of_comp_homClass, Comparison.pull]; bound⟩
```

## `restrictToPairs_map`

**Lemma**

For any parameter $x$, $\mathord{\text{restrictToPairs}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, \mathord{\text{genericOver.whiskerLeft}}\left(\alpha\right), n, x\right)\right)$ equals $\mathord{\text{.map}}\left(\alpha, \mathord{\text{restrictToPairs}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{restrictToPairs}}\left(\mathord{\text{.map}}\left(\mathord{\text{\_}}, \mathord{\text{genericOver.whiskerLeft}}\left(\alpha\right), n, x\right)\right) = \mathord{\text{.map}}\left(\alpha, \mathord{\text{restrictToPairs}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma restrictToPairs_map x : restrictToPairs (.map _ (genericOver.whiskerLeft α) n x) = .map α
  (restrictToPairs x)
```

## `hodgeTateMap_map`

> The Hodge–Tate map λ_h is natural: for α: N' → N and a Hodge class x on N, λ_h(α^* x) = α^*
> λ_h(x).

**Lemma**

$\mathord{\text{hodgeTateMap}}\left(h, \mathord{\text{.map}}\left(\alpha, x\right)\right)$ equals $\mathord{\text{.map}}\left(\alpha, \mathord{\text{hodgeTateMap}}\left(h, x\right)\right)$.

$$
\mathord{\text{hodgeTateMap}}\left(h, \mathord{\text{.map}}\left(\alpha, x\right)\right) = \mathord{\text{.map}}\left(\alpha, \mathord{\text{hodgeTateMap}}\left(h, x\right)\right)
$$

**Lean declaration (line 46)**

```lean
lemma hodgeTateMap_map : hodgeTateMap h (.map α x) = .map α (hodgeTateMap h x)
```

## `hodgeTateMap_scale`

> For t in k and a Hodge class x of any degree, the Hodge–Tate map in weight h satisfies
> λ_h(s_t x) = t^h λ_h(x), where s_t is the scaling induced by (a, m) ↦ (a, tm).

**Lemma**

For any parameter $t$, parameter of type $\mathord{\text{HodgeH}}\left(N, q\right)$ $x$, $\mathord{\text{hodgeTateMap}}\left(h, \mathord{\text{.scale}}\left(t, x\right)\right)$ equals $t^{h} \cdot \mathord{\text{hodgeTateMap}}\left(h, x\right)$.

$$
\begin{gathered}
\forall\, t,\; x : \mathord{\text{HodgeH}}\left(N, q\right), \\
\mathord{\text{hodgeTateMap}}\left(h, \mathord{\text{.scale}}\left(t, x\right)\right) = t^{h} \cdot \mathord{\text{hodgeTateMap}}\left(h, x\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma hodgeTateMap_scale t (x : HodgeH N q) : hodgeTateMap h (.scale t x) =
  t ^ h • hodgeTateMap h x
```

## `HodgeTatePair.cross`

> For y in total Ext(L,F), the k-linear map x ↦ x × y from total Ext(M,F) to total Ext(M ⊗
> L,F): external product followed by multiplication in F.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 62)**

```lean
noncomputable def HodgeTatePair.cross (y : TotalH L scalarCoeff) :
  TotalH M scalarCoeff →ₗ[k] TotalH (abTensor M L) scalarCoeff := ⟨⟨(·.cup y |>.comp (.homClass
  (toTest.whiskerLeft (PadicTest.genericAlg ⋙ forget₂ ..).mulPairing))), by simp [TotalH.cup]⟩,
  by simp [smul_eq_comp]; intros; repeat erw [← homClass_comp]
     congr 2; exact abTensor_hom_ext fun _ _ _ ↦ congrArg _ (smul_mul_assoc ..)⟩
```

## `HodgeTatePair.contractionPow_cup`

> Binomial rule: for x in Ext^a(M,Λ) and y in total Ext(L,Λ), the wedge product x × y followed
> by u_l = `contractionPow` l equals ∑_{h ≤ l} C(l,h)(−1)^{(a+h)(l−h)} (x·u_h) × (y·u_{l−h}).

**Lemma**

For any parameter $l$, parameter of type $H\left(M, \mathord{\text{\_}}, a\right)$ $x$, parameter of type $\mathord{\text{TotalH}}\left(L, \mathord{\text{\_}}\right)$ $y$, $\mathord{\text{comp}}\left(\mathord{\text{.cup}}\left(\mathord{\text{x.toTotalH}}, y\right), \mathord{\text{pullbackAlong}}\left(\mathord{\text{wedgePairing}}, \mathord{\text{contractionPow}}\left(l\right)\right)\right)$ equals $\sum_{h \in \mathord{\text{range}}\left(l + 1\right)} \mathord{\text{l.choose}}\left(h\right) \cdot \left(-1 : k\right)^{\left(a + h\right) \cdot \left(l - h\right)} \cdot \mathord{\text{cross}}\left(\mathord{\text{comp}}\left(y, \mathord{\text{contractionPow}}\left(l - h\right)\right), \mathord{\text{comp}}\left(\mathord{\text{x.toTotalH}}, \mathord{\text{contractionPow}}\left(h\right)\right)\right)$.

$$
\begin{gathered}
\forall\, l,\; x : H\left(M, \mathord{\text{\_}}, a\right),\; y : \mathord{\text{TotalH}}\left(L, \mathord{\text{\_}}\right), \\
\mathord{\text{comp}}\left(\mathord{\text{.cup}}\left(\mathord{\text{x.toTotalH}}, y\right), \mathord{\text{pullbackAlong}}\left(\mathord{\text{wedgePairing}}, \mathord{\text{contractionPow}}\left(l\right)\right)\right) = \sum_{h \in \mathord{\text{range}}\left(l + 1\right)} \mathord{\text{l.choose}}\left(h\right) \cdot \left(-1 : k\right)^{\left(a + h\right) \cdot \left(l - h\right)} \cdot \mathord{\text{cross}}\left(\mathord{\text{comp}}\left(y, \mathord{\text{contractionPow}}\left(l - h\right)\right), \mathord{\text{comp}}\left(\mathord{\text{x.toTotalH}}, \mathord{\text{contractionPow}}\left(h\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma HodgeTatePair.contractionPow_cup l (x : H M _ a) (y : TotalH L _) :
  comp (.cup x.toTotalH y) (pullbackAlong wedgePairing (contractionPow l)) = ∑ h ∈ range (l +
  1), l.choose h • (-1 : k) ^ ((a + h) * (l - h)) • cross (comp y (contractionPow (l - h)))
  (comp x.toTotalH (contractionPow h))
```

## `hodgeTateMap_cup`

> Product formula: for Hodge classes x of degree a and y, λ_l(x × y) = ∑_{h ≤ l}
> C(l,h)(−1)^{(a+h)(l−h)} λ_h(x) × λ_{l−h}(y).
> 
> Known result: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology.

**Lemma**

For any parameter $l$, $\mathord{\text{hodgeTateMap}}\left(l, \left(N := \mathord{\text{abTensor}}\left(N, N'\right)\right), \mathord{\text{\_root\_.cup}}\left(\mathord{\text{exteriorAlg.mulPairing}}, x, y, e\right)\right)$ equals $\sum_{h \in \mathord{\text{range}}\left(l + 1\right)} \left(\mathord{\text{l.choose}}\left(h\right) \cdot \left(-1 : k\right)^{\left(a + h\right) \cdot \left(l - h\right)} \cdot \mathord{\text{cross}}\left(\mathord{\text{hodgeTateMap}}\left(l - h, y\right)\right)\right)\left(\mathord{\text{hodgeTateMap}}\left(h, x\right)\right)$.

$$
\begin{gathered}
\forall\, l, \\
\mathord{\text{hodgeTateMap}}\left(l, \left(N := \mathord{\text{abTensor}}\left(N, N'\right)\right), \mathord{\text{\_root\_.cup}}\left(\mathord{\text{exteriorAlg.mulPairing}}, x, y, e\right)\right) = \sum_{h \in \mathord{\text{range}}\left(l + 1\right)} \left(\mathord{\text{l.choose}}\left(h\right) \cdot \left(-1 : k\right)^{\left(a + h\right) \cdot \left(l - h\right)} \cdot \mathord{\text{cross}}\left(\mathord{\text{hodgeTateMap}}\left(l - h, y\right)\right)\right)\left(\mathord{\text{hodgeTateMap}}\left(h, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma hodgeTateMap_cup l : hodgeTateMap l (N := abTensor N N') (_root_.cup exteriorAlg.mulPairing x
  y e) = ∑ h ∈ range (l + 1), (l.choose h • (-1 : k) ^ ((a + h) * (l - h)) • cross
  (hodgeTateMap (l - h) y)) (hodgeTateMap h x)
```

## Lean context

```lean
open AddCommGrpCat CategoryTheory HodgeTatePair Finset TotalH TensorProduct

attribute [local simp] Functor.curryObj contractionPow H.smul_eq_push H.map H.push comp_assoc
  cup_comp_homClass_left

variable {p k} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)} {q h} (α :
  N' ⟶ N) (x : HodgeH N q) {n}

variable {a b} [HasFlatValues N] {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x :
  HodgeH N a) (y : HodgeH N' b) (e : b + a = n)

set_option backward.isDefEq.respectTransparency false
```
