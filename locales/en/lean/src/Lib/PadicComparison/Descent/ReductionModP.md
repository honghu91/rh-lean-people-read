# Mathematical notes on `ReductionModP.lean`

Source file `src/Lib/PadicComparison/Descent/ReductionModP.lean`

Declarations identified: 49.
Declarations shown in the original Lean: 15.

See the Lean context at the end for file-level parameters and notation.

> Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
> Lib.PadicComparison.Descent.AlmostAcyclic).
> 
> Part of: Primitive comparison theorem and period isomorphism (known result; see
> Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).
> 
> This file: p-adic tests, their tilts, Witt and completion functors, base change of coefficients.
> Locally constant functions on Spec, flatness over Bezout domains, torsion-free tensors, Witt
> vectors.

## `asModules`

> For a functor Φ to commutative S-algebras, the functor of underlying S-modules.

**Abbreviation**

Given parameter of type $C \mathbin{\text{⥤}} \mathord{\text{CommAlg}}\left(S\right)$ $\Phi$, define $\mathord{\text{asModules}}\left(\Phi\right)$ as $\Phi \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{AlgCat}}\left(S\right), \mathord{\text{ModuleCat}}\left(S\right)\right)$.

$$
\mathord{\text{asModules}}\left(\Phi\right) = \Phi \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{AlgCat}}\left(S\right), \mathord{\text{ModuleCat}}\left(S\right)\right)
$$

**Lean declaration (line 23)**

```lean
abbrev asModules (Φ : C ⥤ CommAlg S) := Φ ⋙ forget₂ .. ⋙ forget₂ (AlgCat S) (ModuleCat S)
```

## `tensorWith`

> For a module M over the S-algebra T, the functor X ↦ M ⊗_S X from S-modules to T-modules.

**Definition**

define $\mathord{\text{tensorWith}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofHom}} \mathbin{<\!|} \mathord{\text{AlgebraTensorModule.lTensor}}\left(T, M, \mathord{\cdot}.\mathord{\text{hom}}\right)\right)\right)$ with values of type $\mathord{\text{ModuleCat}}.\{\text{0}\}\left(S\right) \mathbin{\text{⥤}} \mathord{\text{ModuleCat}}\left(T\right)$.

$$
\mathord{\text{tensorWith}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofHom}} \mathbin{<\!|} \mathord{\text{AlgebraTensorModule.lTensor}}\left(T, M, \mathord{\cdot}.\mathord{\text{hom}}\right)\right)\right)
$$

**Lean declaration (line 26)**

```lean
def tensorWith : ModuleCat.{0} S ⥤ ModuleCat T := .mk _ (ofHom <|
  AlgebraTensorModule.lTensor T M ·.hom)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{tensorWith}}\left(\left(S := S\right), T, M\right).\mathord{\text{Additive}}$.

$$
\mathord{\text{tensorWith}}\left(\left(S := S\right), T, M\right).\mathord{\text{Additive}}
$$

**Lean declaration (line 29)**

```lean
instance : (tensorWith (S := S) T M).Additive
```

## `tensorWith.mk`

> For m in M and a functor Φ to S-modules, the natural map of abelian-group-valued coefficient
> functors Φ → M ⊗_S Φ sending x to m ⊗ x.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 34)**

```lean
def tensorWith.mk : moduleCoeff Φ ⟶ moduleCoeff (Φ ⋙ tensorWith T M) :=
  whiskerRight {app A := AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ A) m).toAddMonoidHom} _
```

## `baseChangeMap`

> The canonical T-linear map M ⊗_S H^n(N, Φ) → H^n(N, M ⊗_S Φ), sending m ⊗ z to the image of
> z under x ↦ m ⊗ x.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 39)**

```lean
def baseChangeMap n :
  M ⊗[S] H N (moduleCoeff Φ) n →ₗ[T] H N (moduleCoeff (Φ ⋙ tensorWith T M)) n := by
  use (liftAddHom ((pushHom ..).comp (.mk' (tensorWith.mk T · Φ) ?_)) fun (s : S) m ↦
    (congr(push N $(?_) n ·).trans (push_comp ..))).toAddHom,
    fun t x ↦ by induction x <;> simp_all; exact .symm (push_comp ..).symm
  all_goals intros; ext; apply_rules [ULift.ext, add_tmul, smul_tmul]
```

## `FP`

> N has flat base change: M ⊗_S H^n(N, Φ) → H^n(N, M ⊗_S Φ) is bijective for all n, all
> functors Φ to S-modules and all S-flat M.

**Definition**

define $\mathord{\text{FP}}$ as $\forall\, S, T, M,\;\left[\mathord{\text{CommRing}}\left(S\right)\right],\;\left[\mathord{\text{CommRing}}\left(T\right)\right],\;\left[\mathord{\text{Algebra}}\left(S, T\right)\right],\;\left[\mathord{\text{AddCommGroup}}\left(M\right)\right],\;\left[\mathord{\text{Module}}\left(S, M\right)\right],\;\left[\mathord{\text{Module}}\left(T, M\right)\right],\;\left[\mathord{\text{IsScalarTower}}\left(S, T, M\right)\right],\;\left[\mathord{\text{Module.Flat}}\left(S, M\right)\right],\;\Phi : C \mathbin{\text{⥤}} \mathord{\text{ModuleCat}}\left(S\right),\;n,\quad \Uparrow \mathord{\text{baseChangeMap}}\left(T, M, N, \Phi, n\right).\mathord{\text{Bijective}}$.

$$
\mathord{\text{FP}} = \forall\, S, T, M,\;\left[\mathord{\text{CommRing}}\left(S\right)\right],\;\left[\mathord{\text{CommRing}}\left(T\right)\right],\;\left[\mathord{\text{Algebra}}\left(S, T\right)\right],\;\left[\mathord{\text{AddCommGroup}}\left(M\right)\right],\;\left[\mathord{\text{Module}}\left(S, M\right)\right],\;\left[\mathord{\text{Module}}\left(T, M\right)\right],\;\left[\mathord{\text{IsScalarTower}}\left(S, T, M\right)\right],\;\left[\mathord{\text{Module.Flat}}\left(S, M\right)\right],\;\Phi : C \mathbin{\text{⥤}} \mathord{\text{ModuleCat}}\left(S\right),\;n,\quad \Uparrow \mathord{\text{baseChangeMap}}\left(T, M, N, \Phi, n\right).\mathord{\text{Bijective}}
$$

**Lean declaration (line 48)**

```lean
def FP := ∀ S T M [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] [Module.Flat S M] (Φ : C ⥤ ModuleCat S) n,
  (⇑(baseChangeMap T M N Φ n)).Bijective
```

## `coeffMap`

> For a natural map β: Φ → Ψ of functors to S-modules, the induced map of abelian-group-valued
> coefficient functors.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 56)**

```lean
def coeffMap {Ψ} (β : Φ ⟶ Ψ) : moduleCoeff Φ ⟶ moduleCoeff Ψ := by apply_rules [whiskerRight]
```

## `Comparison.ofModuleHom`

> The cohomological comparison datum along a functor φ: C' → C whose coefficient map comes
> from a natural transformation Φ∘φ → Φ' of module-valued functors.

**Abbreviation**

Given parameter $\mathord{\text{Φ'}}$, parameter of type $\varphi \mathbin{\text{⋙}} \Phi \longrightarrow \mathord{\text{Φ'}}$ $\beta$, define $\mathord{\text{Comparison.ofModuleHom}}\left(\mathord{\text{Φ'}}, \beta\right)$ as $\mathord{\text{of}}\left(\left(F := \mathord{\text{moduleCoeff}}\left(\Phi\right)\right), \mathord{\text{\_}}, \mathord{\text{coeffMap}}\left(\beta\right)\right)$.

$$
\mathord{\text{Comparison.ofModuleHom}}\left(\mathord{\text{Φ'}}, \beta\right) = \mathord{\text{of}}\left(\left(F := \mathord{\text{moduleCoeff}}\left(\Phi\right)\right), \mathord{\text{\_}}, \mathord{\text{coeffMap}}\left(\beta\right)\right)
$$

**Lean declaration (line 60)**

```lean
abbrev Comparison.ofModuleHom {Φ'} (β : φ ⋙ Φ ⟶ Φ') := of (F := moduleCoeff Φ) _ (coeffMap β)
```

## `Comparison.restrict`

> The cohomological comparison datum along a functor φ: C' → C from an abelian-group-valued
> functor N to N∘φ, with identity coefficient map.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 64)**

```lean
abbrev Comparison.restrict := of φ (𝟙 (φ ⋙ N))
```

## `algBaseChange`

> Base change along S → T: the functor B ↦ T ⊗_S B from commutative S-algebras to commutative
> T-algebras.

**Definition**

define $\mathord{\text{algBaseChange}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofHom}} \mathbin{<\!|} \mathord{\text{Algebra.TensorProduct.lTensor}}\left(T, \mathord{\cdot}.1\right)\right)\right)$ with values of type $\mathord{\text{CommAlg}}\left(S\right) \mathbin{\text{⥤}} \mathord{\text{CommAlg}}\left(T\right)$.

$$
\mathord{\text{algBaseChange}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofHom}} \mathbin{<\!|} \mathord{\text{Algebra.TensorProduct.lTensor}}\left(T, \mathord{\cdot}.1\right)\right)\right)
$$

**Lean declaration (line 68)**

```lean
def algBaseChange : CommAlg S ⥤ CommAlg T := .mk _ (ofHom <| Algebra.TensorProduct.lTensor T ·.1)
```

## `not_isUnit_p`

> p is not a unit in a non-zero p-complete ring

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 71)**

```lean
instance not_isUnit_p [Nontrivial S] [IsAdicComplete (span {(p : S)}) S] : Fact ¬IsUnit (p : S) :=
  ⟨zero_ne_one ∘ eq_of_forall_pow_dvd_sub _ ∘ (·.pow · |>.dvd)⟩
```

## `IsCell`

> A cell: a p-adically complete, absolutely integrally closed valuation ring T in which p is
> neither zero nor a unit.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 78)**

```lean
class IsCell extends IsDomain T, ValuationRing T, IsAdicComplete (span {(p : T)}) T, IsAIC T where
  p_ne_zero : (p : T) ≠ 0
```

## `PadicTest`

> A p-adic test: a non-empty family of cells (`IsCell`) with a ring map from O_C to
> their product.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 83)**

```lean
structure PadicTest {p} [ThePrime p] where
  Index : Type
  Cell : Index → _
  [nonempty : Nonempty Index]
  [commRing (i) : CommRing (Cell i)]
  [isCell (i) : IsCell p (Cell i)]
  structureMap : OC →+* ∀ i, Cell i
```

## `ProdRing`

> The ring S underlying a p-adic test, namely the product of its family of valuation rings.

**Abbreviation**

define $\mathord{\text{ProdRing}}$ as $\forall\, i,\quad \mathord{\text{c.Cell}}\left(i\right)$.

$$
\mathord{\text{ProdRing}} = \forall\, i,\quad \mathord{\text{c.Cell}}\left(i\right)
$$

**Lean declaration (line 98)**

```lean
abbrev ProdRing := ∀ i, c.Cell i
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{OC}}, \mathord{\text{c.ProdRing}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{OC}}, \mathord{\text{c.ProdRing}}\right)
$$

**Lean declaration (line 100)**

```lean
instance : Algebra OC c.ProdRing
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Category}}\left(\mathord{\text{PadicTest}}\right)$.

$$
\mathord{\text{Category}}\left(\mathord{\text{PadicTest}}\right)
$$

**Lean declaration (line 102)**

```lean
instance : Category PadicTest
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{Nontrivial}}\left(\mathord{\text{c.ProdRing}}\right)$.

$$
\mathord{\text{Nontrivial}}\left(\mathord{\text{c.ProdRing}}\right)
$$

**Lean declaration (line 105)**

```lean
instance : Nontrivial c.ProdRing
```

## `isAdicComplete_prodRing`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 107)**

```lean
instance isAdicComplete_prodRing : IsAdicComplete (span {(p : c.ProdRing)}) c.ProdRing := by
  refine {haus' x h := funext (c.isCell · |>.haus _ ?_), prec' f h := (Classical.skolem.1
      (c.isCell · |>.prec' (f · _) ?_)).imp ?_} <;> simp_all [↓smodEq_span_pow_iff_dvd, pi_dvd_iff]
```

## `TiltRing`

> The tilt S^♭ of the ring S of a p-adic test, the inverse limit of S/p along Frobenius.

**Abbreviation**

define $\mathord{\text{TiltRing}}$ as $\mathord{\text{PreTilt}}\left(\mathord{\text{c.ProdRing}}, p\right)$.

$$
\mathord{\text{TiltRing}} = \mathord{\text{PreTilt}}\left(\mathord{\text{c.ProdRing}}, p\right)
$$

**Lean declaration (line 112)**

```lean
abbrev TiltRing := PreTilt c.ProdRing p
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{OFlat}}, \mathord{\text{c.TiltRing}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{OFlat}}, \mathord{\text{c.TiltRing}}\right)
$$

**Lean declaration (line 114)**

```lean
instance : Algebra OFlat c.TiltRing
```

## `twist`

> For g in G_p, the endofunctor of p-adic tests that keeps the ring S and precomposes its
> structure map O_C → S with the action of g.

This declaration is shown in the original Lean. Unsupported term '.

**Lean declaration (line 118)**

```lean
def twist (g : Gp p) : PadicTest ⥤ PadicTest :=
  .mk (⟨_, _, ·.structureMap.comp (MulSemiringAction.toRingHom _ _ g)⟩) (⟨_, ·.2 ∘' _⟩)
```

## `algFunctor`

> The functor from p-adic tests to commutative O_C-algebras sending a test to its product ring
> S with its structure map.

**Definition**

define $\mathord{\text{algFunctor}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \mathord{\text{ofHom}}\right)$ with values of type $\mathord{\text{PadicTest}} \mathbin{\text{⥤}} \mathord{\text{CommAlg}}\left(\mathord{\text{OC}}\right)$.

$$
\mathord{\text{algFunctor}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \mathord{\text{ofHom}}\right)
$$

**Lean declaration (line 123)**

```lean
def algFunctor : PadicTest ⥤ CommAlg OC := .mk _ ofHom
```

## `ringFunctor`

> The functor from p-adic tests to commutative rings sending a test to its underlying product
> ring S.

**Abbreviation**

define $\mathord{\text{ringFunctor}}$ as $\mathord{\text{algFunctor}} \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{CommRingCat}}\right)$.

$$
\mathord{\text{ringFunctor}} = \mathord{\text{algFunctor}} \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{CommRingCat}}\right)
$$

**Lean declaration (line 127)**

```lean
abbrev ringFunctor := algFunctor ⋙ forget₂ _ CommRingCat
```

## `tilt`

> The functor from p-adic tests to commutative O^♭-algebras sending a test S to its tilt S^♭.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 130)**

```lean
def tilt : PadicTest ⥤ CommAlg OFlat := ⟨_, fun f ↦ ofHom ⟨_, (f.comp_algebraMap ▸ tiltMap_comp
  _ _ · |>.symm)⟩, by intro; ext; apply tiltMap_id, by intros; ext; apply tiltMap_comp⟩
```

## `algCompletion`

> The functor sending a commutative S-algebra to its p-adic completion.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 139)**

```lean
def algCompletion : CommAlg S ⥤ CommAlg S := by
  refine ⟨_, (ofHom ⟨adicMap (I := span {↑p}) ·.hom.1 (by simp), ?_⟩), ?_, ?_⟩ <;> intros <;>
    (try ext x : 2; cases x using induction_on) <;> apply ext_evalₐ <;> simp
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsCell}}\left(p, \mathord{\text{OC}}\right)$.

$$
\mathord{\text{IsCell}}\left(p, \mathord{\text{OC}}\right)
$$

**Lean declaration (line 145)**

```lean
instance : IsCell p OC
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, \mathord{\text{OFlat}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, \mathord{\text{OFlat}}\right)
$$

**Lean declaration (line 147)**

```lean
instance : Algebra Ainf OFlat
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, \mathord{\text{OC}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, \mathord{\text{OC}}\right)
$$

**Lean declaration (line 149)**

```lean
instance : Algebra Ainf OC
```

## `wittFunctor`

> For a ring S with a map to W(k), by default S = W(k), the functor sending a k-algebra b to
> its p-typical Witt vectors W(b), as an S-algebra.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 153)**

```lean
def wittFunctor {k} [CommRing k] (S := WittVector p k) [CommRing S] [Algebra S (WittVector p k)] :
  CommAlg k ⥤ CommAlg S := .mk (fun b ↦ @of _ _ _ _ ((WittVector.map b.3.2).comp
  ‹Algebra ..›.2).toAlgebra) fun f ↦ by use WittVector.map f.hom; intro; ext; apply f.1.2
```

## `periodAlg`

> For an A_inf-algebra T, the functor sending an O^♭-algebra b to the p-adic completion of T
> ⊗_{A_inf} W(b).

**Abbreviation**

define $\mathord{\text{periodAlg}}$ as $\mathord{\text{wittFunctor}}\left(\left(k := \mathord{\text{OFlat}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{algBaseChange}}\left(T\right) \mathbin{\text{⋙}} \mathord{\text{algCompletion}}\left(T, p\right)$.

$$
\mathord{\text{periodAlg}} = \mathord{\text{wittFunctor}}\left(\left(k := \mathord{\text{OFlat}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{algBaseChange}}\left(T\right) \mathbin{\text{⋙}} \mathord{\text{algCompletion}}\left(T, p\right)
$$

**Lean declaration (line 159)**

```lean
abbrev periodAlg := wittFunctor (k := OFlat) ⋙ algBaseChange T ⋙ algCompletion T p
```

## `testPoints`

> For R → O_C, the functor sending an R-scheme X to the functor S ↦ X(S) of its points over R
> in p-adic tests.

**Definition**

Given parameter of type $\mathord{\text{CommRingCat}}$ $R$, an instance of $\mathord{\text{Algebra}}\left(R, \mathord{\text{OC}}\right)$ is available, define $\mathord{\text{testPoints}}\left(R\right)$ as $\mathord{\text{algPoints}}\left(R, R\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlong}}\left(\mathord{\text{algFunctor}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots\right)$.

$$
\mathord{\text{testPoints}}\left(R\right) = \mathord{\text{algPoints}}\left(R, R\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlong}}\left(\mathord{\text{algFunctor}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots\right)
$$

**Lean declaration (line 163)**

```lean
def testPoints {R : CommRingCat} [Algebra R OC] :=
  algPoints R R ⋙ restrictAlong (algFunctor ⋙ restrictAlg ..)
```

## `exists_compatible_roots`

> If S is absolutely integrally closed, then for every unit x of S there is a homomorphism χ from
> ℚ to Sˣ with χ(1) = x, that is, a compatible system of roots of x.

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{IsAIC}}\left(S\right)$ is available, There exists parameter of type $\mathbb{Q} \mathbin{\text{→+}} \mathord{\text{Additive}}\left(\mathord{\text{Sˣ}}\right)$ $\chi$ such that $\chi\left(1\right)$ equals $x$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsAIC}}\left(S\right)\right],\; x, \\
\exists\, \chi : \mathbb{Q} \mathbin{\text{→+}} \mathord{\text{Additive}}\left(\mathord{\text{Sˣ}}\right),\quad \chi\left(1\right) = x
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma exists_compatible_roots [h : IsAIC S] x : ∃ χ : ℚ →+ Additive Sˣ, χ 1 = x
```

## `exists_ringHom_of_locallyConstant`

> For an M-algebra S there is a ring map f from the locally constant functions Spec S → M to S
> such that, for every prime q, f(x) and x(q) have the same image in the localisation S_q.

**Lemma**

There exists parameter of type $\mathord{\text{LocallyConstant}}\left(\mathord{\text{PrimeSpectrum}}\left(S\right), M\right) \mathbin{\text{→+*}} S$ $f$ such that For any parameter $x$, $q$, $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Localization.AtPrime}}\left(\mathord{\text{q.1}}\right), f\left(x\right)\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\left(q\right)\right)$.

$$
\exists\, f : \mathord{\text{LocallyConstant}}\left(\mathord{\text{PrimeSpectrum}}\left(S\right), M\right) \mathbin{\text{→+*}} S,\quad \forall\, x, q,\quad \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Localization.AtPrime}}\left(\mathord{\text{q.1}}\right), f\left(x\right)\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\left(q\right)\right)
$$

**Lean declaration (line 179)**

```lean
lemma exists_ringHom_of_locallyConstant : ∃ f : LocallyConstant (PrimeSpectrum S) M →+* S, ∀ x q,
  algebraMap _
  (Localization.AtPrime q.1) (f x) = algebraMap _ _ (x q)
```

## `locConst_comap_surjective`

> Let f: S → S' be such that for all a, b in S' some idempotent e of S has a ∣ f(e)b and b ∣
> (1 − f(e))a. Then pull-back of locally constant Λ-valued functions from Spec S to Spec S' is
> onto.

**Lemma**

For any parameter of type $\mathord{\text{IsComparableRing}}\left(f\right)$ $h$, $\mathord{\text{Surjective}}\left(\mathord{\text{comapAddMonoidHom}}\left(\left(Z := \Lambda\right), \left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_comap}}\left(f\right) \right\rangle\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsComparableRing}}\left(f\right), \\
\mathord{\text{Surjective}}\left(\mathord{\text{comapAddMonoidHom}}\left(\left(Z := \Lambda\right), \left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_comap}}\left(f\right) \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma locConst_comap_surjective (h : IsComparableRing f) : Surjective (comapAddMonoidHom (Z :=
  Λ) ⟨_, continuous_comap f⟩)
```

## `locConstAlg`

> The functor sending a commutative ring S to the 𝔽_p-algebra of locally constant functions
> Spec S → 𝔽_p, and a ring map to pullback along the induced map of spectra.

**Definition**

define $\mathord{\text{locConstAlg}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{CommAlgCat.ofHom}} \mathbin{<\!|} \mathord{\text{comapₐ}}\left(\left(Z := \mathord{\text{ZMod}}\left(p\right)\right), \mathord{\text{\_}}, \left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_comap}}\left(\mathord{\cdot}.\mathord{\text{hom}}\right) \right\rangle\right)\right)\right)$ with values of type $\mathord{\text{CommRingCat}} \mathbin{\text{⥤}} \mathord{\text{CommAlg}}\left(\mathord{\text{ZMod}}\left(p\right)\right)$.

$$
\mathord{\text{locConstAlg}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{CommAlgCat.ofHom}} \mathbin{<\!|} \mathord{\text{comapₐ}}\left(\left(Z := \mathord{\text{ZMod}}\left(p\right)\right), \mathord{\text{\_}}, \left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_comap}}\left(\mathord{\cdot}.\mathord{\text{hom}}\right) \right\rangle\right)\right)\right)
$$

**Lean declaration (line 196)**

```lean
def locConstAlg : CommRingCat ⥤ CommAlg (ZMod p) :=
  .mk _ (CommAlgCat.ofHom <| comapₐ (Z := ZMod p) _ ⟨_, continuous_comap ·.hom⟩)
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ZMod}}\left(p\right), \mathord{\text{OFlat}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{ZMod}}\left(p\right), \mathord{\text{OFlat}}\right)
$$

**Lean declaration (line 199)**

```lean
instance : Algebra (ZMod p) OFlat
```

## `perfectRing_locConstAlg`

**Typeclass instance**

Given parameter $A$, provide an instance of $\mathord{\text{PerfectRing}}\left(\mathord{\text{locConstAlg}}\left(A\right), p\right)$.

$$
\mathord{\text{PerfectRing}}\left(\mathord{\text{locConstAlg}}\left(A\right), p\right)
$$

**Lean declaration (line 203)**

```lean
instance perfectRing_locConstAlg A : PerfectRing (locConstAlg A) p
```

## `pFlat`

> The element π = ξ mod p of O^♭ = A_inf/p, the zeroth Witt coefficient of ξ.

**Definition**

define $\mathord{\text{pFlat}}$ as $\mathord{\text{constantCoeff}}\left(\mathord{\text{xi}}\right)$.

$$
\mathord{\text{pFlat}} = \mathord{\text{constantCoeff}}\left(\mathord{\text{xi}}\right)
$$

**Lean declaration (line 207)**

```lean
def pFlat := constantCoeff xi
```

## `IsPerfectTorsionFree`

> The O^♭-algebra b is perfect and π-torsion-free, where π = ξ mod p (`pFlat`).

**Definition of the proposition**

For any parameter of type $\mathord{\text{CommAlg}}\left(\mathord{\text{OFlat}}\right)$ $b$, $\mathord{\text{PerfectRing}}\left(b, p\right)$ holds and $\mathord{\text{IsSMulRegular}}\left(b, \mathord{\text{pFlat}}\right)$ holds.

$$
\begin{gathered}
\forall\, b : \mathord{\text{CommAlg}}\left(\mathord{\text{OFlat}}\right), \\
\mathord{\text{PerfectRing}}\left(b, p\right) \land \mathord{\text{IsSMulRegular}}\left(b, \mathord{\text{pFlat}}\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
abbrev IsPerfectTorsionFree (b : CommAlg OFlat) := PerfectRing b p ∧ IsSMulRegular b pFlat
```

## `IsReductionMod`

> The map f: A → B is surjective, and f(x) = 0 exactly when x is a multiple m·y.

**Definition of the proposition**

For any parameter $R$, $A$, $B$, parameter of type $R$ $m$, parameter of type $A \to B$ $f$, assuming an instance of $\mathord{\text{SMul}}\left(R, A\right)$ is available and an instance of $\mathord{\text{Zero}}\left(B\right)$ is available, $\mathord{\text{Surjective}}\left(f\right)$ holds and $\mathord{\text{Exact}}\left(\left(m \cdot \mathord{\cdot}\right), f\right)$ holds.

$$
\begin{gathered}
\forall\, R, A, B,\; \left[\mathord{\text{SMul}}\left(R, A\right)\right],\; \left[\mathord{\text{Zero}}\left(B\right)\right],\; m : R,\; f : A \to B, \\
\mathord{\text{Surjective}}\left(f\right) \land \mathord{\text{Exact}}\left(\left(m \cdot \mathord{\cdot}\right), f\right)
\end{gathered}
$$

**Lean declaration (line 213)**

```lean
def IsReductionMod {R A B} [SMul R A] [Zero B] (m : R) (f : A → B) := Surjective f ∧ Exact (m • ·) f
```

## `witt_reduction_spec`

> Let S be a perfect algebra over a domain M of characteristic p. Then the zeroth coordinate
> W(S) → S is reduction modulo p, W(S) is p-torsion-free and p-complete, and x lies in p^k W(S)
> exactly when its first k coordinates vanish.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 218)**

```lean
lemma witt_reduction_spec [IsDomain M] [CharP M p] [PerfectRing S p] : IsReductionMod p
  (@constantCoeff p S _ _) ∧ IsCompleteTorsionFree (WittVector p S) ∧ RingHom.ker (@constantCoeff p
  S ..) = span {↑p} ∧ ∀ k x, (∀ i < k, @coeff p S x i = 0) ↔ ∃ y, p ^ k • y = x := by
  by_cases! Subsingleton S <;> [have : Subsingleton (WittVector p S) := ⟨by cat_disch⟩;
    have := CharP.of_ringHom_of_ne_zero (algebraMap M S) p NeZero.out] <;> use ⟨by tauto, ?_⟩,
    ⟨.of_right_eq_zero_of_smul ?_, {}⟩ <;> simp [mem_span_p_pow_iff_le_coeff_eq_zero, mul_comm,
    Exact, ← mem_span_singleton', nontriviality, ← ker_constantCoeff]
  apply eq_zero_of_p_mul_eq_zero
```

## `pFlat_ne_zero`

**Lemma**

$\mathord{\text{pFlat}}$ does not equal $0$.

$$
\mathord{\text{pFlat}} \ne 0
$$

**Lean declaration (line 230)**

```lean
lemma pFlat_ne_zero : pFlat ≠ 0
```

## `not_isUnit_pFlat`

**Lemma**

it is not the case that $\mathord{\text{IsUnit}}\left(\mathord{\text{pFlat}}\right)$ holds.

$$
\neg \mathord{\text{IsUnit}}\left(\mathord{\text{pFlat}}\right)
$$

**Lean declaration (line 232)**

```lean
lemma not_isUnit_pFlat : ¬IsUnit pFlat
```

## `IsReductionMod.lTensor`

**Lemma**

For any parameter of type $\mathord{\text{IsReductionMod}}\left(m, f\right)$ $h$, $\mathord{\text{IsReductionMod}}\left(m, \mathord{\text{f.lTensor}}\left(L\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsReductionMod}}\left(m, f\right), \\
\mathord{\text{IsReductionMod}}\left(m, \mathord{\text{f.lTensor}}\left(L\right)\right)
\end{gathered}
$$

**Lean declaration (line 235)**

```lean
lemma IsReductionMod.lTensor (h : IsReductionMod m f) : IsReductionMod m (f.lTensor L)
```

## `IsReductionMod.bijective_rTensor`

**Lemma**

For any parameter of type $\mathord{\text{IsReductionMod}}\left(m, f\right)$ $h$, assuming For any parameter of type $L$ $y$, $m \cdot y$ equals $0$ (denoted by $z$), $\mathord{\text{Bijective}}\left(\mathord{\text{f.rTensor}}\left(L\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsReductionMod}}\left(m, f\right),\; z : \forall\, y : L,\quad m \cdot y = 0, \\
\mathord{\text{Bijective}}\left(\mathord{\text{f.rTensor}}\left(L\right)\right)
\end{gathered}
$$

**Lean declaration (line 239)**

```lean
lemma IsReductionMod.bijective_rTensor (h : IsReductionMod m f) (z : ∀ y : L, m • y = 0) : Bijective
  (f.rTensor L)
```

## `tmul_ext`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 243)**

```lean
lemma tmul_ext {P F} [AddCommGroup P] [FunLike F (M ⊗[S] L) P] [AddMonoidHomClass F ..] {f g : F}
    (h : ∀ m x, f (m ⊗ₜ x) = g (m ⊗ₜ x) := by tauto) : f = g :=
  DFunLike.ext _ _ (by induction · with simp_all)
```

## `Instance 10`

**Typeclass instance**

Given an instance of $\mathord{\text{IsDomain}}\left(S\right)$ is available, an instance of $\mathord{\text{IsBezout}}\left(S\right)$ is available, an instance of $\mathord{\text{IsTorsionFree}}\left(S, L\right)$ is available, provide an instance of $\mathord{\text{Flat}}\left(S, L\right)$.

$$
\mathord{\text{Flat}}\left(S, L\right)
$$

**Lean declaration (line 247)**

```lean
instance [IsDomain S] [IsBezout S] [IsTorsionFree S L] : Flat S L
```

## `isTorsionFree_of_dvd_pow`

**Lemma**

For any parameter of type $S$ $\pi$, parameter of type $\mathord{\text{IsSMulRegular}}\left(L, \pi\right)$ $h$, assuming an instance of $\mathord{\text{IsDomain}}\left(S\right)$ is available and For any parameter $t$, if $t$ does not equal $0$, then There exists parameter $n$ such that $t$ divides $\pi^{n}$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{IsTorsionFree}}\left(S, L\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(S\right)\right],\; \pi : S,\; h : \mathord{\text{IsSMulRegular}}\left(L, \pi\right),\; \mathord{\text{ha}} : \forall\, t,\quad t \ne 0 \Longrightarrow \left(\exists\, n,\quad t \mid \pi^{n}\right), \\
\mathord{\text{IsTorsionFree}}\left(S, L\right)
\end{gathered}
$$

**Lean declaration (line 250)**

```lean
lemma isTorsionFree_of_dvd_pow [IsDomain S] {π : S} (h : IsSMulRegular L π) (ha : ∀ {t}, t ≠ 0 →
    ∃ n, t ∣ π ^ n) : IsTorsionFree S L
```

## `isSMulRegular_tensor_of_flat_mod`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 253)**

```lean
lemma isSMulRegular_tensor_of_flat_mod {O : Type} [CommRing O] [Algebra S O] [Module O M']
  [IsScalarTower S O M'] [Flat O M']
  (hO : IsReductionMod m (Algebra.linearMap S O)) (hf : IsReductionMod m f) (hM : IsSMulRegular M m)
  (hN : IsSMulRegular L m) : IsSMulRegular (L ⊗[S] M) m := by
  simp [IsReductionMod, ← cast_smul_eq_nsmul S, IsSMulRegular] at *
  obtain ⟨q, e, t, l⟩ := Finsupp.linearCombination_id_surjective S L, @exact_subtype_ker_map,
   @lTensor_injective_of_exact_of_exact_of_rTensor_injective, @lTensor_preserves_injective_linearMap
  apply congr(⇑$(lTensor_smul_action ..)).subst (t (e _) q hf.2 hf.1 _ (l _ hM))
  simpa [← lTensor_inj_iff_rTensor_inj] using! congr(⇑$(lTensor_comp_cancelBaseChange _ O
    ..)).symm.subst ((cancelBaseChange ..).injective.comp (l _
    (t (f₁ := mul S S m) hO.2 hO.1 (e _) q (lTensor _ hN) (by simp))))
```

## Lean context

```lean
noncomputable section

open CategoryTheory Functor CommAlgCat TensorProduct Ideal AdicCompletion WittVector ModuleCat H

variable {C C'} [Category C] [Category C'] {S : Type} [CommRing S] (p) [ThePrime p] (T M : Type)
  [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower S T M]
  (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

variable {M} in

variable {Φ}

variable (S) [Algebra Ainf T]

namespace PadicTest

variable {p} (c : PadicTest)

attribute [instance] nonempty commRing isCell

end PadicTest

open PadicTest Int PrimeSpectrum Function Module LinearMap Flat Ainf AlgebraTensorModule
  LocallyConstant Nat ZMod IsSMulRegular AlgebraicGeometry.StructureSheaf

variable {p S}

variable (M S : _) {S' Λ} [CommRing M] [CommRing S] [CommRing S'] [Algebra M S] [AddCommGroup Λ] {f
  : S →+* S'} {p : _} [ThePrime p]

variable {S M M' L : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M']
  [Module S M'] [AddCommGroup L] [Module S L] (f : M →ₗ[S] M') {m : ℕ}
```
