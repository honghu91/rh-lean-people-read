# Mathematical notes on `HodgeTatePairs.lean`

Source file `src/Lib/PadicComparison/HodgeTate/HodgeTatePairs.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
> Lib.PadicComparison.HodgeTate.HodgeTateVectors).
> 
> This file: Tests with affine spaces of lifts modulo ξ², contraction class and its powers.

## `Instance 1`

**Typeclass instance**

Given parameter of type $\mathord{\text{ModuleCat}}\left(S\right) \mathbin{\text{⥤}} \mathord{\text{ModuleCat}}\left(S\right)$ $F$, an instance of $\mathord{\text{F.Additive}}$ is available, provide an instance of $\mathord{\text{moduleCoeff}}\left(F\right).\mathord{\text{Additive}}$.

$$
\mathord{\text{moduleCoeff}}\left(F\right).\mathord{\text{Additive}}
$$

**Lean declaration (line 17)**

```lean
instance (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive
```

## `PadicTest.nearZeros`

> For submodules κ(d, f) of X indexed by maps of tests f: c → d, the submodule of y such that,
> for some a ∈ I, y ∈ κ(d, f) whenever f makes 1 − a a unit.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 22)**

```lean
def PadicTest.nearZeros [Module S X] (κ : ∀ {d}, (c ⟶ d) → Submodule S X) : Submodule S X :=
  ⟨⟨⟨{y | ∃ a ∈ I, ∀ d f, IsUnit (mapGeneric f (1 - a)) → y ∈ @κ d f}, fun ⟨a, _⟩ ⟨b, _⟩ ↦
  ⟨1 - (1 - a) * (1 - b), by simp_all [← eq_zero_iff_mem, add_mem]⟩⟩, by aesop⟩, by aesop⟩
```

## `genericTestOver`

> The functor sending a p-adic test with ring R to R[1/p], a test over Ω with algebra
> structure through Ω → ℂ_p.

**Definition**

define $\mathord{\text{genericTestOver}}$ as $\mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{genericAlg}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots, \left(\mathord{\cdot}.\mathord{\text{isTest.localization}}\right)\right)$ with values of type $\mathord{\text{PadicTest}} \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(\Omega\right)$.

$$
\mathord{\text{genericTestOver}} = \mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{genericAlg}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots, \left(\mathord{\cdot}.\mathord{\text{isTest.localization}}\right)\right)
$$

**Lean declaration (line 30)**

```lean
def genericTestOver : PadicTest ⥤ TestOver Ω :=
  ObjectProperty.lift _ (genericAlg ⋙ restrictAlg ..) (·.isTest.localization)
```

## `HodgeTatePair`

> A pair (S, M) of a p-adic test S and the free module M = T^n over T = S[1/p], given by S and
> the rank n.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 41)**

```lean
structure HodgeTatePair {p k} [Field k] [EmbeddedInQpBar p k] where (test : PadicTest) (rank : ℕ)

seal thickeningOver PadicTest.genericAlg
```

## `HodgeTatePair.GenericRing`

> For a pair (S,M), the k-algebra T = S[1/p].

**Abbreviation**

define $\mathord{\text{HodgeTatePair.GenericRing}}$ as $\mathord{\text{genericOver}}\left(\mathord{\text{X.test}}\right)$.

$$
\mathord{\text{HodgeTatePair.GenericRing}} = \mathord{\text{genericOver}}\left(\mathord{\text{X.test}}\right)
$$

**Lean declaration (line 48)**

```lean
abbrev HodgeTatePair.GenericRing := genericOver X.test
```

## `HodgeTatePair.instCategory`

**Typeclass instance**

provide an instance of $\mathord{\text{Category}}\left(\mathord{\text{HodgeTatePair}}\right)$.

$$
\mathord{\text{Category}}\left(\mathord{\text{HodgeTatePair}}\right)
$$

**Lean declaration (line 50)**

```lean
@[simps] instance HodgeTatePair.instCategory :
  Category HodgeTatePair
```

## `HodgeTatePair.toTest`

> The forgetful functor from pairs (S,M) to p-adic tests, sending (f,φ) to f.

**Definition**

define $\mathord{\text{HodgeTatePair.toTest}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{test}}, \left(\mathord{\cdot}.1\right)\right)$ with values of type $\mathord{\text{HodgeTatePair}} \mathbin{\text{⥤}} \mathord{\text{PadicTest}}$.

$$
\mathord{\text{HodgeTatePair.toTest}} = \mathord{\text{.mk}}\left(\mathord{\text{test}}, \left(\mathord{\cdot}.1\right)\right)
$$

**Lean declaration (line 59)**

```lean
def HodgeTatePair.toTest : HodgeTatePair ⥤ PadicTest := .mk test (·.1)
```

## `HodgeTatePair.toHodgeTest`

> The functor (S,M) ↦ (T,M) to the tests of Hodge cohomology, sending (f,φ) to the ring map
> induced by f and the second component of φ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 63)**

```lean
def HodgeTatePair.toHodgeTest : HodgeTatePair ⥤ HodgeTest k := by refine ⟨(⟨·.GenericRing, _⟩),
  (⟨_, .snd .. ∘ₛₗ ·.2⟩), ?_, ?_⟩ <;> intros <;> apply HodgeTest.hom_ext <;> aesop
```

## `HodgeTatePair.PairRing`

> For a pair (S,M), the k-algebra B_S ×_T (T ⊕ M), with B_S as in `thickeningOver` and T ⊕ M the
> trivial square-zero extension.

**Abbreviation**

define $\mathord{\text{HodgeTatePair.PairRing}}$ as $\mathord{\text{thickeningOver.proj}}\left(\mathord{\text{X.test}}\right).1.\mathord{\text{pullback}}\left(\mathord{\text{TrivSqZeroExt.fstHom}}\left(k, \mathord{\text{\_}}, \mathord{\text{Fin}}\left(\mathord{\text{X.rank}}\right) \to \mathord{\text{X.GenericRing}}\right)\right)$.

$$
\mathord{\text{HodgeTatePair.PairRing}} = \mathord{\text{thickeningOver.proj}}\left(\mathord{\text{X.test}}\right).1.\mathord{\text{pullback}}\left(\mathord{\text{TrivSqZeroExt.fstHom}}\left(k, \mathord{\text{\_}}, \mathord{\text{Fin}}\left(\mathord{\text{X.rank}}\right) \to \mathord{\text{X.GenericRing}}\right)\right)
$$

**Lean declaration (line 68)**

```lean
abbrev HodgeTatePair.PairRing :=
  (thickeningOver.proj X.test).1.pullback (TrivSqZeroExt.fstHom k _ (Fin X.rank → X.GenericRing))
```

## `HodgeTatePair.pairAlg`

> The functor (S,M) ↦ B_{S,M} = B_S ×_T (T ⊕ M) to k-algebras; a morphism (f,(φ₀,φ₁)) acts by
> (b,m) ↦ (f(b) + μφ₀(m), φ₁(m)).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 73)**

```lean
def HodgeTatePair.pairAlg :
  HodgeTatePair ⥤ CommAlg k := by refine ⟨(.of k ·.PairRing), @fun X _ f ↦ CommAlgCat.ofHom (by
  have e (x : X.PairRing) := x.2 ▸ thickeningOver.proj.naturality_apply f.1 x.1.1
  refine' .codRestrict (.prod { toFun (x :
    X.PairRing) := thickeningOver.map f.1 x.1.1 + thickeningOver.mulMu _ (f.2 x.1.2.snd).1, .. }
    (((toHodgeTest ⋙ sqZeroExt).map f).1.comp (.pullbackSnd ..))) _ fun x ↦ (map_add ..).trans
    ((add_eq_left.2 (proj_mulMu ..)).trans (e x)) <;> as_aux_lemma => intros; simp [*, add_mul,
    mul_add, ← mulMu_proj_mul _, proj_mulMu, TrivSqZeroExt.algebraMap_eq_inl',
    mul_comm (mulMu _ _)] <;> abel), ?_, ?_⟩ <;> intros <;> ext : 4 <;>
  (try show _ = thickeningOver.map _ (_ + _) + _) <;> simp [← map_mulMu, add_assoc] <;> rfl
```

## `HodgeTatePair.toSqZero`

> The natural projection of k-algebras B_S ×_T (T ⊕ M) → T ⊕ M.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 85)**

```lean
def HodgeTatePair.toSqZero :
  pairAlg ⟶ toHodgeTest ⋙ sqZeroExt where app _ := CommAlgCat.ofHom (.pullbackSnd ..)
```

## `HodgeTatePair.toGeneric`

> The natural map of k-algebras B_S ×_T (T ⊕ M) → T.

This declaration is shown in the original Lean. Expected ,, found :=.

**Lean declaration (line 89)**

```lean
def HodgeTatePair.toGeneric : pairAlg ⟶ toTest ⋙ genericOver := toSqZero ≫ {app _ := baseProj _}
```

## `HodgeTatePair.formCoeff`

> The functor sending a pair (S,M) to the abelian group ⋀_T M, the restriction of the
> coefficients of Hodge cohomology.

**Abbreviation**

define $\mathord{\text{HodgeTatePair.formCoeff}}$ as $\mathord{\text{toHodgeTest}} \mathbin{\text{⋙}} \mathord{\text{hodgeCoeff}}$.

$$
\mathord{\text{HodgeTatePair.formCoeff}} = \mathord{\text{toHodgeTest}} \mathbin{\text{⋙}} \mathord{\text{hodgeCoeff}}
$$

**Lean declaration (line 93)**

```lean
abbrev HodgeTatePair.formCoeff := toHodgeTest ⋙ hodgeCoeff
```

## `HodgeTatePair.scalarCoeff`

> The coefficient functor `genericCoeff` on p-adic tests, restricted to pairs along (S,M) ↦
> S.

**Abbreviation**

define $\mathord{\text{HodgeTatePair.scalarCoeff}}$ as $\mathord{\text{toTest}} \mathbin{\text{⋙}} \mathord{\text{genericCoeff}}$.

$$
\mathord{\text{HodgeTatePair.scalarCoeff}} = \mathord{\text{toTest}} \mathbin{\text{⋙}} \mathord{\text{genericCoeff}}
$$

**Lean declaration (line 97)**

```lean
abbrev HodgeTatePair.scalarCoeff := toTest ⋙ genericCoeff
```

## `HodgeTatePair.instActF`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeffAction}}\left(k, \mathord{\text{scalarCoeff}}\right)$.

$$
\mathord{\text{CoeffAction}}\left(k, \mathord{\text{scalarCoeff}}\right)
$$

**Lean declaration (line 99)**

```lean
instance HodgeTatePair.instActF : CoeffAction k scalarCoeff
```

## `HodgeTatePair.contractionCocycle`

> The cocycle from Λ = ⋀M to itself that assigns to a morphism (f,(φ₀,φ₁)) the contraction
> with φ₀.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 106)**

```lean
def HodgeTatePair.contractionCocycle : Cocycle formCoeff formCoeff :=
  ⟨(AddCommGrpCat.uliftFunctor.map <| ofHom <| contraction ·.2 |>.toAddMonoidHom), fun f
  g ↦ have h x : contraction _ x = exteriorMapSnd g.2 (contraction _ x) +
    contraction _ (exteriorMapSnd f.2 x) ∧ exteriorMapSnd (f ≫ g).2 x = exteriorMapSnd g.2
        (exteriorMapSnd f.2 x) := by induction x using left_induction <;> simp_all <;> module
  ext (congrArg _ <| h ·.1 |>.1)⟩
```

## `HodgeTatePair.contractionPow`

> For h ≥ 0, the element of total Ext(Λ,F) that is the h-th Yoneda power of the class of the
> contraction cocycle, followed by the projection ε to degree zero.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 115)**

```lean
def HodgeTatePair.contractionPow : ℕ → TotalH formCoeff scalarCoeff
  | 0 => .homClass ⟨fun X ↦ AddCommGrpCat.uliftFunctor.map (ofHom (@algebraMapInv _ _ (_ →
    X.GenericRing) ..).toAddMonoidHom), fun _ _ f ↦ ext (congr(⟨$(algebraMapInv_exteriorMap
    (toHodgeTest.map f).2 ·.1)⟩))⟩ | h + 1 => .comp contractionCocycle.cohomClass (contractionPow h)
```

## `HodgeTatePair.wedgePairing`

> The natural map Λ ⊗ Λ → Λ given by the wedge product in ⋀_T M.

**Abbreviation**

define $\mathord{\text{HodgeTatePair.wedgePairing}}$ as $\mathord{\text{toHodgeTest.whiskerLeft}}\left(\mathord{\text{exteriorAlg.mulPairing}}\right)$ with values of type $\mathord{\text{abTensor}}\left(\mathord{\text{formCoeff}}, \mathord{\text{formCoeff}}\right) \longrightarrow \mathord{\text{formCoeff}}$.

$$
\mathord{\text{HodgeTatePair.wedgePairing}} = \mathord{\text{toHodgeTest.whiskerLeft}}\left(\mathord{\text{exteriorAlg.mulPairing}}\right)
$$

**Lean declaration (line 121)**

```lean
abbrev HodgeTatePair.wedgePairing : abTensor formCoeff formCoeff ⟶ formCoeff :=
  toHodgeTest.whiskerLeft exteriorAlg.mulPairing
```

## `HodgeTatePair.act_comp_contractionPow`

**Lemma**

For any parameter $h$, $\mathord{\text{comp}}\left(\mathord{\text{.homClass}}\left(\mathord{\text{toHodgeTest.whiskerLeft}}\left(\mathord{\text{End.asHom}}\left(\mathord{\text{CoeffAction.act}}\left(t\right)\right)\right)\right), \mathord{\text{contractionPow}}\left(h\right)\right)$ equals $t \cdot \mathord{\text{contractionPow}}\left(h\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{comp}}\left(\mathord{\text{.homClass}}\left(\mathord{\text{toHodgeTest.whiskerLeft}}\left(\mathord{\text{End.asHom}}\left(\mathord{\text{CoeffAction.act}}\left(t\right)\right)\right)\right), \mathord{\text{contractionPow}}\left(h\right)\right) = t \cdot \mathord{\text{contractionPow}}\left(h\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma HodgeTatePair.act_comp_contractionPow h : comp (.homClass
  (toHodgeTest.whiskerLeft (End.asHom (CoeffAction.act t))))
  (contractionPow h) = t • contractionPow h
```

## `HodgeTatePair.scaleModule_comp_contractionPow`

**Lemma**

For any parameter $h$, $\mathord{\text{pullbackAlong}}\left(\mathord{\text{toHodgeTest.whiskerLeft}}\left(\mathord{\text{scaleModule}}\left(t, \mathord{\text{\_}}\right)\right), \mathord{\text{contractionPow}}\left(h\right)\right)$ equals $t^{h} \cdot \mathord{\text{contractionPow}}\left(h\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{pullbackAlong}}\left(\mathord{\text{toHodgeTest.whiskerLeft}}\left(\mathord{\text{scaleModule}}\left(t, \mathord{\text{\_}}\right)\right), \mathord{\text{contractionPow}}\left(h\right)\right) = t^{h} \cdot \mathord{\text{contractionPow}}\left(h\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma HodgeTatePair.scaleModule_comp_contractionPow h : pullbackAlong
  (toHodgeTest.whiskerLeft (scaleModule t _)) (contractionPow h) = t ^ h • contractionPow h
```

## Lean context

```lean
noncomputable section

section

open CategoryTheory TensorProduct Functor Ideal PadicTest MonoidalCategory Quotient Submodule ZMod

variable {p} [ThePrime p] (c : PadicTest) (I :
  Ideal c.GenericRing) {S X} [CommRing S] [AddCommMonoid X]

variable (Ω) [CommRing.{0} Ω] [Algebra Ω ℂ_[p]]

end

open AddCommGrpCat thickeningOver CategoryTheory CliffordAlgebra ExteriorAlgebra HodgeTest TotalH

set_option backward.isDefEq.respectTransparency false

variable {p k} [Field k] [EmbeddedInQpBar p k] (X : HodgeTatePair) (t : k)

attribute [local simp] Algebra.algebraMap_eq_smul_one mul_add
```
