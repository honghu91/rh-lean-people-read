# Mathematical notes on `GenericFibreTests.lean`

Source file `src/Lib/PadicComparison/HodgeTate/GenericFibreTests.lean`

Declarations identified: 37.
Declarations shown in the original Lean: 13.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
> Lib.PadicComparison.HodgeTate.HodgeTateVectors).
> 
> This file: Relative ring B_dR+/ξ² on p-adic tests as square-zero extension of the generic fibre.

## `EmbeddedInQpBar`

> The field k has characteristic zero and comes with an embedding in Q̄_p, the algebraic
> closure of ℚ_p, for the fixed prime p.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 19)**

```lean
class EmbeddedInQpBar (p : outParam ℕ) (k : outParam Type) [Field k] extends
  ThePrime p, Algebra k (PadicAlgCl p), CharZero k
```

## `algebraGenericRing`

> The structure map ℂ_p → R[1/p], defined through a choice.

**Typeclass instance**

provide an instance of $\forall\, c : \mathord{\text{PadicTest}},\quad \mathord{\text{Algebra}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{c.GenericRing}}\right)$.

$$
\forall\, c : \mathord{\text{PadicTest}},\quad \mathord{\text{Algebra}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{c.GenericRing}}\right)
$$

**Lean declaration (line 29)**

```lean
instance algebraGenericRing : ∀ c : PadicTest, Algebra ℂ_[p] c.GenericRing
```

## `structMap`

> For a p-adic test c with ring R, the structure map ℂ_p → K = R[1/p].

**Definition**

define $\mathord{\text{structMap}}$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{c.GenericRing}}\right)$.

$$
\mathord{\text{structMap}} = \mathord{\text{algebraMap}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{c.GenericRing}}\right)
$$

**Lean declaration (line 33)**

```lean
def structMap := algebraMap ℂ_[p] c.GenericRing
```

## `structMap_coe`

**Lemma**

For any parameter $x$, $\mathord{\text{c.structMap}}\left(\mathord{\text{x.1}}\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{c.structureMap}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{c.structMap}}\left(\mathord{\text{x.1}}\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{c.structureMap}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma structMap_coe x : c.structMap x.1 = algebraMap _ _
  (c.structureMap x)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{OC}}, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{c.GenericRing}}\right)$.

$$
\mathord{\text{IsScalarTower}}\left(\mathord{\text{OC}}, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{c.GenericRing}}\right)
$$

**Lean declaration (line 38)**

```lean
instance : IsScalarTower OC ℂ_[p] c.GenericRing
```

## `thetaGeneric`

> For a p-adic test with ring R, the map W(R^♭)[1/p] → R[1/p] obtained from Fontaine's map θ:
> W(R^♭) → R by inverting p.

**Definition**

define $\mathord{\text{thetaGeneric}}$ as $\mathord{\text{map}}\left(\mathord{\text{\_}}, \mathord{\text{fontaineTheta}}\left(\mathord{\text{c.ProdRing}}, p\right), \mathord{\text{powers\_le\_comap\_powers}}\left(p, \mathord{\text{\_}}\right)\right)$ with values of type $\mathord{\text{Localization.Away}}\left(\left(p : \mathord{\text{WittVector}}\left(p, \mathord{\text{c.TiltRing}}\right)\right)\right) \mathbin{\text{→+*}} \mathord{\text{c.GenericRing}}$.

$$
\mathord{\text{thetaGeneric}} = \mathord{\text{map}}\left(\mathord{\text{\_}}, \mathord{\text{fontaineTheta}}\left(\mathord{\text{c.ProdRing}}, p\right), \mathord{\text{powers\_le\_comap\_powers}}\left(p, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 42)**

```lean
def thetaGeneric : Localization.Away (p : WittVector p c.TiltRing) →+* c.GenericRing :=
  map _ (fontaineTheta c.ProdRing p) (powers_le_comap_powers p _)
```

## `thetaGeneric_algebraMap_ainf`

**Lemma**

For any parameter $a$, $\mathord{\text{c.thetaGeneric}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\right)\right)$ equals $\mathord{\text{c.structMap}}\left(\mathord{\text{theta}}\left(a\right)\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{c.thetaGeneric}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\right)\right) = \mathord{\text{c.structMap}}\left(\mathord{\text{theta}}\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma thetaGeneric_algebraMap_ainf a : c.thetaGeneric (algebraMap _ _ a) =
  c.structMap (theta a)
```

## `thetaGeneric_mu`

**Lemma**

$\mathord{\text{c.thetaGeneric}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{mu}}\right)\right)$ equals $0$.

$$
\mathord{\text{c.thetaGeneric}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{mu}}\right)\right) = 0
$$

**Lean declaration (line 48)**

```lean
lemma thetaGeneric_mu :
  c.thetaGeneric (algebraMap _ _ mu) = 0
```

## `Thickening`

> For a p-adic test with ring R, the quotient W(R^♭)[1/p]/(ker θ)², where θ: W(R^♭)[1/p] →
> R[1/p].

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 53)**

```lean
abbrev Thickening := _ ⧸ ker c.thetaGeneric ^ 2
```

## `thickeningProj`

> For a p-adic test with ring R, the ring map W(R^♭)[1/p]/(ker θ)² → R[1/p] induced by θ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 56)**

```lean
def thickeningProj := Ideal.Quotient.lift (ker c.thetaGeneric ^ 2) _ (pow_le_self (by simp))
```

## `isLocalization_generic`

**Typeclass instance**

Given parameter $S$, $S$ is a commutative ring, parameter of type $S \mathbin{\text{→+*}} \mathord{\text{c.ProdRing}}$ $f$, provide an instance of $\mathord{\text{IsLocalization}}\left(\mathord{\text{.map}}\left(f, \mathord{\text{.powers}}\left(\uparrow p\right)\right), \mathord{\text{c.GenericRing}}\right)$.

$$
\mathord{\text{IsLocalization}}\left(\mathord{\text{.map}}\left(f, \mathord{\text{.powers}}\left(\uparrow p\right)\right), \mathord{\text{c.GenericRing}}\right)
$$

**Lean declaration (line 58)**

```lean
instance isLocalization_generic {S} [CommRing S] (f : S →+* c.ProdRing) :
  IsLocalization (.map f (.powers ↑p)) c.GenericRing
```

## `thetaGeneric_spec`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 61)**

```lean
lemma thetaGeneric_spec : Surjective c.thickeningProj ∧ ker c.thetaGeneric =
  span {algebraMap _ _ xi} := ⟨(surjective_lift _).2 (map_surjective_of_surjective _ _ _
  fontaineTheta_surjective_of_isAIC), by simp [thetaGeneric, ker_map]; rfl⟩
```

## `ker_thickeningProj_sq`

> For a p-adic test with ring R, the kernel of the map π₀: W(R^♭)[1/p]/(ker θ)² → R[1/p]
> induced by θ has square zero.

**Lemma**

$\mathord{\text{ker}}\left(\mathord{\text{c.thickeningProj}}\right)^{2}$ equals $\bot$.

$$
\mathord{\text{ker}}\left(\mathord{\text{c.thickeningProj}}\right)^{2} = \bot
$$

**Lean declaration (line 67)**

```lean
lemma ker_thickeningProj_sq :
  ker c.thickeningProj ^ 2 = ⊥
```

## `existsUnique_lift_thickening`

> For a p-adic test with ring R there is a unique ℤ_p-algebra map ρ: Q̄_p → W(R^♭)[1/p]/(ker
> θ)² lifting the map Q̄_p ⊂ ℂ_p → R[1/p] along θ.

**Lemma**

There is a unique parameter of type $\mathord{\text{PadicAlgCl}}\left(p\right) \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}}$ $\rho$ such that For any parameter $z$, $\mathord{\text{c.thickeningProj}}\left(\rho\left(z\right)\right)$ equals $\mathord{\text{c.structMap}}\left(z\right)$.

$$
\exists!\, \rho : \mathord{\text{PadicAlgCl}}\left(p\right) \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}},\quad \forall\, z,\quad \mathord{\text{c.thickeningProj}}\left(\rho\left(z\right)\right) = \mathord{\text{c.structMap}}\left(z\right)
$$

**Lean declaration (line 72)**

```lean
lemma existsUnique_lift_thickening : ∃! ρ : PadicAlgCl p →ₐ[ℤ_[p]] _, ∀ z, c.thickeningProj (ρ z) =
  c.structMap z
```

## `uniqueLift`

> For a p-adic test with ring R, the unique ℤ_p-algebra map Q̄_p → W(R^♭)[1/p]/(ker θ)²
> lifting the structure map Q̄_p → R[1/p] along θ, packaged with its uniqueness.

**Definition**

define $\mathord{\text{uniqueLift}}$ as $\mathord{\text{unique\_subtype\_iff\_existsUnique}}\left(\mathord{\text{\_}}\right).2\left(\mathord{\text{c.existsUnique\_lift\_thickening}}\right).\mathord{\text{some}}$.

$$
\mathord{\text{uniqueLift}} = \mathord{\text{unique\_subtype\_iff\_existsUnique}}\left(\mathord{\text{\_}}\right).2\left(\mathord{\text{c.existsUnique\_lift\_thickening}}\right).\mathord{\text{some}}
$$

**Lean declaration (line 83)**

```lean
@[instance_reducible]
def uniqueLift := ((unique_subtype_iff_existsUnique _).2 c.existsUnique_lift_thickening).some
```

## `mapGeneric`

> For a morphism of p-adic tests with rings R, R', the induced ℂ_p-algebra map R[1/p] →
> R'[1/p].

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 89)**

```lean
def mapGeneric : c.GenericRing →ₐ[ℂ_[p]] d.GenericRing := ⟨map _ f.1 (powers_le_comap_powers p _),
  fun _ ↦ by
  simp +instances [algebraMap_toAlgebra, algebraGenericRing, IsLocalization.map_map]; congr
  exact f.comp_algebraMap⟩
```

## `mapGeneric_algebraMap`

**Lemma**

For any parameter $x$, $\mathord{\text{mapGeneric}}\left(f, \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\right)\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{f.1}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{mapGeneric}}\left(f, \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\right)\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{f.1}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma mapGeneric_algebraMap x : mapGeneric f (algebraMap _ _ x) = algebraMap _ _ (f.1 x)
```

## `mapThickening`

> For a morphism of p-adic tests, the induced ring map between the quotients W(R^♭)[1/p]/(ker
> θ)².

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 99)**

```lean
def mapThickening : c.Thickening →ₐ[Ainf] d.Thickening := quotientMapₐ _ ⟨map _ (_ :
  WittVector p c.TiltRing →+* WittVector p d.TiltRing) (powers_le_comap_powers p _),
  ((map_eq ..).trans <| congrArg _ <| ((tilt ⋙ wittFunctor).map f).1.2 ·)⟩
  (by simp [thetaGeneric_spec, span_singleton_pow, -AlgHom.coe_mk])
```

## `thickeningProj_mapThickening`

**Lemma**

For any parameter $x$, $\mathord{\text{d.thickeningProj}}\left(\mathord{\text{mapThickening}}\left(f, x\right)\right)$ equals $\mathord{\text{mapGeneric}}\left(f, \mathord{\text{c.thickeningProj}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{d.thickeningProj}}\left(\mathord{\text{mapThickening}}\left(f, x\right)\right) = \mathord{\text{mapGeneric}}\left(f, \mathord{\text{c.thickeningProj}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma thickeningProj_mapThickening : ∀ x, d.thickeningProj (mapThickening f x) =
  mapGeneric f (c.thickeningProj x)
```

## `genericAlg`

> The functor sending a p-adic test with ring R to R[1/p], as a ℂ_p-algebra.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 110)**

```lean
def genericAlg : PadicTest ⥤ CommAlg ℂ_[p] := .mk _ (ofHom <| mapGeneric ·) (fun _ ↦
  hom_ext (AlgHom.ext map_id)) (by aesop (add simp [mapGeneric, IsLocalization.map_map]))
```

## `genericTest`

> The functor from p-adic tests to test rings sending S to S[1/p].

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 114)**

```lean
def genericTest : PadicTest ⥤ TestRing := ObjectProperty.lift _ {genericAlg ⋙ forget₂ _
  CommRingCat with obj := _, map f := CommRingCat.ofHom (mapGeneric f).1} (·.isTest.localization)
```

## `genericCoeff`

> The coefficient on p-adic tests sending a test with ring R to the additive group of R[1/p].

**Abbreviation**

define $\mathord{\text{genericCoeff}}$ as $\mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\mathord{\text{genericAlg}}\right)\right)$.

$$
\mathord{\text{genericCoeff}} = \mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\mathord{\text{genericAlg}}\right)\right)
$$

**Lean declaration (line 120)**

```lean
abbrev genericCoeff := moduleCoeff (asModules genericAlg)
```

## `exists_periodAlg_iso_genericAlg`

> On p-adic tests S there is a natural isomorphism of ℂ_p-modules from ℂ_p ⊗_{O_C} (O_C
> ⊗_{A_inf} W(S^♭))^, the hat denoting p-adic completion, to S[1/p], sending a ⊗ (1 ⊗ w) to
> a·θ(w), θ being Fontaine's map.

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 125)**

```lean
lemma exists_periodAlg_iso_genericAlg : ∃ θ : asModules (tilt ⋙ periodAlg OC) ⋙ tensorWith _ _ ≅
  asModules genericAlg, ∀ c a w, θ.hom c (a ⊗ₜ .of _ _ (1 ⊗ₜ w)) = c.structMap a * algebraMap _ _
  (fontaineTheta _ p w) := let j := isoOfAppBijective (algFunctor.whiskerLeft (algCompletion.of ..))
                             (AdicCompletion.of_bijective_iff.2 ·.isAdicComplete_prodRing)
  ⟨isoWhiskerRight (isoWhiskerRight thetaIso _ ≪≫ j.symm) (asModules (𝟭 _) ⋙ tensorWith ..)
    ≪≫ NatIso.ofComponents (·.isLocalization_generic _ |> (isLocalization_iff_isPushout _ ℂ_[p]).1
    |>.symm.out.equiv.toModuleIso) fun f ↦ ModuleCat.hom_ext (tmul_ext fun _ _ ↦ by
    erw [map_smul (mapGeneric f), mapGeneric_algebraMap]; rfl), fun c a w ↦ .trans
    (congrArg (a • algebraMap c.ProdRing c.GenericRing ·) (c.thetaIso_hom_one_tmul w ▸ (congrArg _
    (adicMap_algebraMap ..)).trans (j.hom_inv_id_app_apply ..))) (c.algebraGenericRing.4 ..)⟩
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(k, \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{Algebra}}\left(k, \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 140)**

```lean
instance : Algebra k ℂ_[p]
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeffAction}}\left(k, \mathord{\text{genericCoeff}}\right)$.

$$
\mathord{\text{CoeffAction}}\left(k, \mathord{\text{genericCoeff}}\right)
$$

**Lean declaration (line 142)**

```lean
instance : CoeffAction k genericCoeff
```

## `genericOver`

> For a field k with an embedding in Q̄_p, the functor sending a p-adic test with ring R to
> R[1/p], as a k-algebra.

**Definition**

define $\mathord{\text{genericOver}}$ as $\mathord{\text{genericAlg}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(k, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{genericOver}} = \mathord{\text{genericAlg}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(k, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 146)**

```lean
def genericOver := genericAlg ⋙ restrictAlg k _
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(k, \mathord{\text{c.Thickening}}\right)$.

$$
\mathord{\text{Algebra}}\left(k, \mathord{\text{c.Thickening}}\right)
$$

**Lean declaration (line 148)**

```lean
instance : Algebra k c.Thickening
```

## `thickeningOver`

> For a field k embedded in Q̄_p, the functor sending a p-adic test with ring R to
> W(R^♭)[1/p]/(ker θ)², a k-algebra through the lift of `PadicTest.existsUnique_lift_thickening`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 152)**

```lean
def thickeningOver : PadicTest ⥤ CommAlg k := by
  refine ⟨(.of k ·.Thickening), fun {c d} f ↦ ofHom ⟨mapThickening f, fun _ ↦ congr($(d.uniqueLift.2
    ⟨.comp ((mapThickening f).restrictScalars _) _, ((thickeningProj_mapThickening f _).trans <|
    c.uniqueLift.1.1.2 · ▸ (mapGeneric f).2 _)⟩).1 _)⟩, ?_, ?_⟩ <;> intros <;> ext ⟨⟩ <;>
    congrm ⟦?_⟧ <;> simp; exacts [map_id _, .symm (IsLocalization.map_map ..)]
```

## `hasZariskiDescent_genericOver`

**Lemma**

For any parameter $C$, parameter $\Theta$, parameter $F$, parameter of type $\mathord{@}\mathord{\text{HasPartitions}}\left(C, \mathord{\text{\_}}, \Theta \mathbin{\text{⋙}} \mathord{\text{ringFunctor}}, F\right)$ $h$, assuming an instance of $\mathord{\text{Category}}\left(C\right)$ is available, $\mathord{\text{HasZariskiDescent}}\left(\Theta \mathbin{\text{⋙}} \mathord{\text{genericOver}} \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots, F\right)$ holds.

$$
\begin{gathered}
\forall\, C,\; \left[\mathord{\text{Category}}\left(C\right)\right],\; \Theta,\; F,\; h : \mathord{@}\mathord{\text{HasPartitions}}\left(C, \mathord{\text{\_}}, \Theta \mathbin{\text{⋙}} \mathord{\text{ringFunctor}}, F\right), \\
\mathord{\text{HasZariskiDescent}}\left(\Theta \mathbin{\text{⋙}} \mathord{\text{genericOver}} \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots, F\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma hasZariskiDescent_genericOver {C} [Category C] Θ {F} (h : @HasPartitions C _ (Θ ⋙ ringFunctor)
  F) : HasZariskiDescent (Θ ⋙ genericOver ⋙ forget₂ ..) F
```

## `proj`

> The natural k-algebra map W(R^♭)[1/p]/(ker θ)² → R[1/p] induced by θ, on p-adic tests.

This declaration is shown in the original Lean. Unsupported term '.

**Lean declaration (line 166)**

```lean
def proj : thickeningOver ⟶ genericOver := ⟨(CommAlg.homOfRingHom _ <| ·.uniqueLift.1.1.2 ∘'
  _), by intros; ext; apply thickeningProj_mapThickening⟩
```

## `mulMu`

> The additive map R[1/p] → W(R^♭)[1/p]/(ker θ)² sending θ(x) to the class of μx, where μ =
> [ε] − 1.

This declaration is shown in the original Lean. Expected ,, found ⟦.

**Lean declaration (line 171)**

```lean
def mulMu : genericOver c →+ thickeningOver c :=
  c.thickeningProj.toAddMonoidHom.liftOfSurjective c.thetaGeneric_spec.1 ⟨.mulLeft ⟦_⟧, fun _ h ↦
  (sq _).ge.trans_eq c.ker_thickeningProj_sq (mul_mem_mul c.thetaGeneric_mu h)⟩
```

## `mulMu_thickeningProj`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 175)**

```lean
lemma mulMu_thickeningProj b : mulMu c (c.thickeningProj b) = (algebraMap _ _ mu * b :) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
```

## `proj_mulMu`

**Lemma**

For any parameter $t$, $\mathord{\text{proj}}\left(c, \mathord{\text{mulMu}}\left(c, t\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, t, \\
\mathord{\text{proj}}\left(c, \mathord{\text{mulMu}}\left(c, t\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma proj_mulMu : ∀ t, proj c (mulMu c t) = 0
```

## `mulMu_proj_mul`

**Lemma**

For any parameter $b$, For any parameter $t$, $\mathord{\text{mulMu}}\left(c, \mathord{\text{proj}}\left(c, b\right) \cdot t\right)$ equals $b \cdot \mathord{\text{mulMu}}\left(c, t\right)$.

$$
\begin{gathered}
\forall\, b, \\
\forall\, t, \\
\mathord{\text{mulMu}}\left(c, \mathord{\text{proj}}\left(c, b\right) \cdot t\right) = b \cdot \mathord{\text{mulMu}}\left(c, t\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma mulMu_proj_mul b : ∀ t, mulMu c (proj c b * t) = b * mulMu c t
```

## `map_mulMu`

**Lemma**

For any parameter $d$, parameter of type $c \longrightarrow d$ $f$, For any parameter $t$, $\mathord{\text{thickeningOver.map}}\left(f, \mathord{\text{mulMu}}\left(c, t\right)\right)$ equals $\mathord{\text{mulMu}}\left(d, \mathord{\text{genericOver.map}}\left(f, t\right)\right)$.

$$
\begin{gathered}
\forall\, d,\; f : c \longrightarrow d, \\
\forall\, t, \\
\mathord{\text{thickeningOver.map}}\left(f, \mathord{\text{mulMu}}\left(c, t\right)\right) = \mathord{\text{mulMu}}\left(d, \mathord{\text{genericOver.map}}\left(f, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
lemma map_mulMu d (f : c ⟶ d) : ∀ t, thickeningOver.map f (mulMu c t) = mulMu d (genericOver.map f
  t)
```

## `exact_mulMu_proj`

> For a p-adic test with ring R, K = R[1/p] and B = W(R^♭)[1/p]/(ker θ)², the sequence 0 → K →
> B → K → 0 is exact, with π induced by θ and ι(θ(b)) = μb.

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{proj}}\left(c\right)\right)$ holds and ($\mathord{\text{Injective}}\left(\mathord{\text{mulMu}}\left(c\right)\right)$ holds and $\mathord{\text{Exact}}\left(\mathord{\text{mulMu}}\left(c\right), \mathord{\text{proj}}\left(c\right)\right)$ holds).

$$
\mathord{\text{Surjective}}\left(\mathord{\text{proj}}\left(c\right)\right) \land \mathord{\text{Injective}}\left(\mathord{\text{mulMu}}\left(c\right)\right) \land \mathord{\text{Exact}}\left(\mathord{\text{mulMu}}\left(c\right), \mathord{\text{proj}}\left(c\right)\right)
$$

**Lean declaration (line 191)**

```lean
lemma exact_mulMu_proj : Surjective (proj c) ∧ Injective (mulMu c) ∧ Exact (mulMu c) (proj c)
```

## `teichmullerLift`

> For a p-adic test with ring R, the multiplicative map x ↦ [x] from the tilt R^♭ to B =
> W(R^♭)[1/p]/(ker θ)², the image of the Teichmüller lift.

**Definition**

define $\mathord{\text{teichmullerLift}}$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{c.Thickening}}\right).1.\mathord{\text{comp}}\left(\mathord{@}\mathord{\text{teichmuller}}\left(p, \mathord{\text{c.TiltRing}}\,\ldots\right)\right)$ with values of type $\mathord{\text{tilt}}\left(c\right) \mathbin{\text{→*}} \mathord{\text{thickeningOver}}\left(c\right)$.

$$
\mathord{\text{teichmullerLift}} = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{c.Thickening}}\right).1.\mathord{\text{comp}}\left(\mathord{@}\mathord{\text{teichmuller}}\left(p, \mathord{\text{c.TiltRing}}\,\ldots\right)\right)
$$

**Lean declaration (line 208)**

```lean
def teichmullerLift : tilt c →* thickeningOver c :=
  (algebraMap _ c.Thickening).1.comp (@teichmuller p c.TiltRing ..)
```

## Lean context

```lean
noncomputable section

attribute [local instance 2000] Algebra.toSMul Algebra.toModule Algebra.FormallyEtale.of_isSeparable

attribute [-simp] mul_eq_zero isUnit_map_iff

open CategoryTheory Function Ideal WittVector Algebra IsLocalization RingHom PadicTest Functor
  CommAlgCat Quot FormallySmooth FormallyUnramified

section

variable {p} [ThePrime p] (c : PadicTest)

namespace PadicTest

variable {c d} (f : c ⟶ d)

end PadicTest

end

variable {p k} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

namespace thickeningOver
```
