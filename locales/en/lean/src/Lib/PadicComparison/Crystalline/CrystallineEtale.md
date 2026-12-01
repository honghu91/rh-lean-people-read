# Mathematical notes on `CrystallineEtale.lean`

Source file `src/Lib/PadicComparison/Crystalline/CrystallineEtale.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline (known
> result; see Lib.PadicComparison.Crystalline.CrystallineClasses).
> 
> This file: A_max as Frobenius-twisted A_inf-algebra; map from O_C to A_max modulo divided powers.
> Étale algebras lift along surjections; étale over perfect is perfect. Crystalline comparison is
> bijective on algebras etale over a perfectoid torus.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Flat}}\left(\mathord{\text{Amax}}, \mathord{\text{Bcris}}\right)$.

$$
\mathord{\text{Module.Flat}}\left(\mathord{\text{Amax}}, \mathord{\text{Bcris}}\right)
$$

**Lean declaration (line 19)**

```lean
instance : Module.Flat Amax Bcris
```

## `crysPeriodCoeff`

> The coefficient functor on p-torsion-free p-complete A_max-algebras sending D to B_max
> ⊗_{A_max} D.

**Abbreviation**

define $\mathord{\text{crysPeriodCoeff}}$ as $\mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{tensorWith}}\left(\mathord{\text{Bcris}}, \mathord{\text{Bcris}}\right)\right)$ with values of type $\mathord{\text{AbFunctor}}\left(\mathord{\text{CrysTest}}\left(\mathord{\text{Amax}}\right)\right)$.

$$
\mathord{\text{crysPeriodCoeff}} = \mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{tensorWith}}\left(\mathord{\text{Bcris}}, \mathord{\text{Bcris}}\right)\right)
$$

**Lean declaration (line 23)**

```lean
abbrev crysPeriodCoeff : AbFunctor (CrysTest Amax) :=
  moduleCoeff (asModules (ObjectProperty.ι _) ⋙ tensorWith Bcris Bcris)
```

## `CrysPeriodAlgebra`

> An A_inf-algebra structure on A_max satisfying `IsPeriodRingPair` for (A_max, B_max), with the
> image of μ divisible by p³ in A_max and a unit in B_max.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 28)**

```lean
class CrysPeriodAlgebra extends Algebra Ainf Amax, IsPeriodRingPair p Amax Bcris where
  p_cube_dvd_mu : p.cast ^ 3 ∣ algebraMap mu
  isUnit_mu : IsUnit (ofId _ Bcris (algebraMap mu))
```

## `ocToAmaxModPd`

> The ring map O_C → A_max/𝔡(A_max) obtained by factoring A_inf → A_max/𝔡(A_max) through
> Fontaine's surjection θ: A_inf → O_C.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 34)**

```lean
def ocToAmaxModPd [h : CrysPeriodAlgebra] : OC →+* _ ⧸ pdIdeal Amax :=
  .liftOfSurjective _ theta_surjective ⟨algebraMap .., fun _ a ↦ eq_zero_iff_mem.2
  (mem_of_dvd _ (by grw [h.dvd_xi, theta_eq_zero_iff_xi_dvd.1 a]) h.p_mem_pdIdeal)⟩
```

## `ocToAmaxModPd_untilt`

**Lemma**

For any parameter $t$, assuming an instance of $\mathord{\text{CrysPeriodAlgebra}}$ is available, $\mathord{\text{ocToAmaxModPd}}\left(\mathord{\text{t.untilt}}\right)$ equals $\mathord{\text{h.algebraMap}}\left(\mathord{\text{teichmuller}}\left(p, t\right)\right)$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{CrysPeriodAlgebra}}\right],\; t, \\
\mathord{\text{ocToAmaxModPd}}\left(\mathord{\text{t.untilt}}\right) = \mathord{\text{h.algebraMap}}\left(\mathord{\text{teichmuller}}\left(p, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma ocToAmaxModPd_untilt [h : CrysPeriodAlgebra] t : ocToAmaxModPd t.untilt =
  h.algebraMap (teichmuller p t)
```

## `exists_crysPeriodAlgebra`

> If y in O_C has p dividing y^N, there is an A_inf-algebra structure on A_max as in
> `CrysPeriodAlgebra`, compatible with ℤ_p and commuting with Frobenius and G_p, for which the
> map O_C → A_max/𝔡(A_max) (`ocToAmaxModPd`) kills y.

**Lemma**

For any parameter $N$, parameter of type $\mathord{\text{OC}}$ $y$, assuming $\uparrow p$ divides $y^{N}$ (denoted by $\mathord{\text{hy}}$), There exists parameter of type $\mathord{\text{CrysPeriodAlgebra}}$ $h$ such that $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{Ainf}}, \mathord{\text{Amax}}\right)$ holds and ((For any parameter of type $\mathord{\text{FrobGal}}$ $m$, parameter $a$, $m \cdot \mathord{\text{h.algebraMap}}\left(a\right)$ equals $\mathord{\text{h.algebraMap}}\left(m \cdot a\right)$) and $\mathord{\text{ocToAmaxModPd}}\left(y\right)$ equals $0$).

$$
\begin{gathered}
\forall\, N,\; y : \mathord{\text{OC}},\; \mathord{\text{hy}} : \uparrow p \mid y^{N}, \\
\exists\, h : \mathord{\text{CrysPeriodAlgebra}},\quad \mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{Ainf}}, \mathord{\text{Amax}}\right) \land \left(\forall\, m : \mathord{\text{FrobGal}},\;a,\quad m \cdot \mathord{\text{h.algebraMap}}\left(a\right) = \mathord{\text{h.algebraMap}}\left(m \cdot a\right)\right) \land \mathord{\text{ocToAmaxModPd}}\left(y\right) = 0
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma exists_crysPeriodAlgebra {N} {y : OC} (hy : ↑p ∣ y ^ N) : ∃ h : CrysPeriodAlgebra,
  IsScalarTower ℤ_[p] Ainf
  Amax ∧ (∀ (m : FrobGal) a, m • h.algebraMap a = h.algebraMap (m • a)) ∧ ocToAmaxModPd y = 0
```

## `exists_etale_lift`

> Étale algebras lift along surjections: if C → D is onto with kernel I and B is étale over D,
> there are an étale C-algebra T and a surjective C-algebra map T → B with kernel contained in
> IT.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 68)**

```lean
lemma exists_etale_lift B [CommRing B] [Algebra D B] [e : Etale D B] (s : Surjective
    (algebraMap C D)) : ∃ T : CommAlg C, Etale C T ∧ Nonempty (D ⊗[C] T ≃ₐ[D] B) := by
  algebraize [(algebraMap D B).comp (algebraMap C D)]
  simp [iff_isStandardSmoothOfRelativeDimension_zero] at *
  let ⟨_, _, _, _, P, d⟩ := e
  have : P.HasCoeffs C := ⟨by tauto⟩
  let Q := P.1.ofHasCoeffs C
  let e := P.tensorModelOfHasCoeffsEquiv C
  exact ⟨.of _ (Localization.Away Q.jacobian), ⟨_, _,
    _, .instSum, ⟨.comp (.localizationAway _ Q.jacobian) Q, by
      simp [algebraMap_isUnit, smul_def, -isUnit_map_iff]⟩,
    by simp_all +arith [Presentation.dimension]⟩, ⟨(tensorProductEquivTMulRight _ _ Q.jacobian
    _).trans (((atUnit _ _ _ (.of_map e (1 ⊗ₜ Q.jacobian) (@Q.jacobian_eq_jacobiMatrix_det .. ▸
    .mul (by simp) (P.aeval_jacobianOfHasCoeffs C ▸ P.2)))).symm.restrictScalars _).trans e)⟩⟩
```

## `perfectRing_of_etale`

> If C is a perfect ring with p = 0 and D is an étale C-algebra, then x ↦ x^p is bijective on
> D.

**Lemma**

assuming an instance of $\mathord{\text{Etale}}\left(C, D\right)$ is available and an instance of $\mathord{\text{PerfectRing}}\left(C, p\right)$ is available and $\left(p : C\right)$ equals $0$ (denoted by $h$), $\mathord{\text{PerfectRing}}\left(D, p\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Etale}}\left(C, D\right)\right],\; \left[k : \mathord{\text{PerfectRing}}\left(C, p\right)\right],\; h : \left(p : C\right) = 0, \\
\mathord{\text{PerfectRing}}\left(D, p\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma perfectRing_of_etale [Etale C D] [k : PerfectRing C p] (h : (p : C) = 0) : PerfectRing D p
```

## `crysThickening`

> The functor sending a p-adic test S to the p-adic completion of A_max ⊗_{A_inf} W(S^♭), a
> p-torsion-free p-complete A_max-algebra.

**Definition**

define $\mathord{\text{crysThickening}}$ as $\mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{periodAlg}}\,\ldots, \left(\mathord{\text{isCompleteTorsionFree\_completion}} \mathbin{<\!|} \mathord{\text{isSMulRegular\_tensor\_witt}}\left(\mathord{\text{h.regular}}, \mathord{\cdot}.\mathord{\text{isPerfectTorsionFree\_tilt}}\right)\right)\right)$ with values of type $\mathord{\text{PadicTest}} \mathbin{\text{⥤}} \mathord{\text{CrysTest}}\left(\mathord{\text{Amax}}\right)$.

$$
\mathord{\text{crysThickening}} = \mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{periodAlg}}\,\ldots, \left(\mathord{\text{isCompleteTorsionFree\_completion}} \mathbin{<\!|} \mathord{\text{isSMulRegular\_tensor\_witt}}\left(\mathord{\text{h.regular}}, \mathord{\cdot}.\mathord{\text{isPerfectTorsionFree\_tilt}}\right)\right)\right)
$$

**Lean declaration (line 104)**

```lean
def crysThickening : PadicTest ⥤ CrysTest Amax :=
  ObjectProperty.lift _ (_ ⋙ periodAlg ..) (isCompleteTorsionFree_completion <|
  isSMulRegular_tensor_witt h.regular ·.isPerfectTorsionFree_tilt)
```

## `toPdReduction`

> The quotient map E → E/𝔡(E), natural in the A_max-algebra E, as a map of A_inf-algebras;
> A_inf acts on E/𝔡(E) through θ and `ocToAmaxModPd`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 110)**

```lean
def toPdReduction : ι _ ⋙ restrictAlg Ainf _ ⟶ pdReduction ocToAmaxModPd ⋙ restrictAlg _ _ :=
  .mk fun E ↦ CommAlg.homOfRingHom (pdQuotientMk _)
  fun _ ↦ by erw [eq_comm, RingHom.comp_apply, RingHom.comp_apply, liftOfSurjective_comp_apply]; rfl
```

## `testToThickening`

> The natural O_C-algebra map S → D/𝔡(D), D the completion of A_max ⊗ W(S^♭), sending y to the
> class of 1 ⊗ [x] whenever x in S^♭ has zeroth component y mod p.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 116)**

```lean
@[irreducible] def testToThickening : algFunctor ⟶ crysThickening ⋙ pdReduction ocToAmaxModPd :=
  thetaIso.2 ≫ (baseChangeTranspose ..).2 (tilt.whiskerLeft (baseChangeTranspose _
  (periodAlg ..) (wittFunctor.whiskerLeft ((algBaseChange _).whiskerLeft
  (algCompletion.of ..)))) ≫ by exact crysThickening.whiskerLeft toPdReduction)
```

## `testToThickening_theta`

> Assume `CrysPeriodAlgebra`. For a p-adic test c with ring S and x in W(S^♭), `testToThickening`
> sends θ(x), θ Fontaine's map, to the class of 1 ⊗ x in D/𝔡(D), D the p-adic completion of
> A_max ⊗ W(S^♭) over A_inf.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 124)**

```lean
lemma testToThickening_theta c x : testToThickening c (fontaineTheta c.ProdRing p x) =
  Quot.mk _ (.of _ _ (1 ⊗ₜ x)) := .trans (by erw [← thetaIso_hom_one_tmul, testToThickening,
  ← NatTrans.comp_app_apply, Iso.hom_inv_id_assoc]; rfl) (one_smul OC _)
```

## `HasCrysComparison`

> For a functor P on O_C-algebras: restriction along `crysThickening` and `testToThickening`,
> from the cohomology of D ↦ P(D/𝔡(D)) with coefficients B_max ⊗ D to that of S ↦ P(S) on
> p-adic tests, is bijective in every degree.

**Definition**

define $\mathord{\text{HasCrysComparison}}$ as $\mathord{\text{Comparison.restrict}}\left(\mathord{\text{crysThickening}}, \mathord{\text{crysPeriodCoeff}}\right).\mathord{\text{IsBijectiveOn}}\left(\mathord{\text{testToThickening}}\right)$.

$$
\mathord{\text{HasCrysComparison}} = \mathord{\text{Comparison.restrict}}\left(\mathord{\text{crysThickening}}, \mathord{\text{crysPeriodCoeff}}\right).\mathord{\text{IsBijectiveOn}}\left(\mathord{\text{testToThickening}}\right)
$$

**Lean declaration (line 131)**

```lean
def HasCrysComparison :=
  (Comparison.restrict crysThickening crysPeriodCoeff).IsBijectiveOn testToThickening
```

## `hasCrysComparison_of_witt`

> Let b be a perfect π-torsion-free O^♭-algebra (π = `pFlat`) and k: T → W(b) an
> A_inf-algebra map that is bijective on p-adic completions. Then the crystalline comparison
> `HasCrysComparison` is bijective for the functor Hom_{A_inf}(T, −) on O_C-algebras.

**Lemma**

For any parameter of type $\mathord{\text{FullSubcategory}}\left(\mathord{\text{IsPerfectTorsionFree}}\right)$ $b$, parameter $T$, parameter of type $T \longrightarrow \mathord{\text{wittFunctor.obj}}\left(\mathord{\text{b.1}}\right)$ $k$, parameter of type $\mathord{\text{IsBijOnCompletion}}\left(p, \mathord{\text{k.hom.toLinearMap}}\right)$ $\mathord{\text{hk}}$, $\mathord{\text{HasCrysComparison}}\left(\mathord{\text{restrictAlg}}\left(\mathord{\text{Ainf}}, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(T\right)\right)$ holds.

$$
\begin{gathered}
\forall\, b : \mathord{\text{FullSubcategory}}\left(\mathord{\text{IsPerfectTorsionFree}}\right),\; T,\; k : T \longrightarrow \mathord{\text{wittFunctor.obj}}\left(\mathord{\text{b.1}}\right),\; \mathord{\text{hk}} : \mathord{\text{IsBijOnCompletion}}\left(p, \mathord{\text{k.hom.toLinearMap}}\right), \\
\mathord{\text{HasCrysComparison}}\left(\mathord{\text{restrictAlg}}\left(\mathord{\text{Ainf}}, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(T\right)\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma hasCrysComparison_of_witt (b : FullSubcategory IsPerfectTorsionFree) {T} (k :
  T ⟶ wittFunctor.obj b.1) (hk : IsBijOnCompletion p k.hom.toLinearMap) :
  HasCrysComparison (restrictAlg Ainf _ ⋙ reprBy T)
```

## `hasCrysComparison_of_etale`

> If G is a commutative monoid that is a module over ℚ≥0 and B is étale over the monoid
> algebra O_C[G], then the crystalline comparison is bijective (`HasCrysComparison`) for the
> functor Hom(B, −) on O_C-algebras.

**Lemma**

For any parameter $G$, parameter of type $\mathord{\text{CommAlg}}\left(\mathord{\text{\_}}\right)$ $B$, assuming an instance of $\mathord{\text{AddCommMonoid}}.\{\text{0}\}\left(G\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{Q}\right) \ge 0\left(G\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{OC}}\left[G\right], B\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{OC}}, \mathord{\text{OC}}\left[G\right], B\right)$ is available and an instance of $\mathord{\text{Etale}}\left(\mathord{\text{OC}}\left[G\right], B\right)$ is available, $\mathord{\text{HasCrysComparison}}\left(\mathord{\text{reprBy}}\left(B\right)\right)$ holds.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{AddCommMonoid}}.\{\text{0}\}\left(G\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{Q}\right) \ge 0\left(G\right)\right],\; B : \mathord{\text{CommAlg}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{Algebra}}\left(\mathord{\text{OC}}\left[G\right], B\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(\mathord{\text{OC}}, \mathord{\text{OC}}\left[G\right], B\right)\right],\; \left[\mathord{\text{Etale}}\left(\mathord{\text{OC}}\left[G\right], B\right)\right], \\
\mathord{\text{HasCrysComparison}}\left(\mathord{\text{reprBy}}\left(B\right)\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma hasCrysComparison_of_etale G [AddCommMonoid.{0} G] [Module ℚ≥0 G] (B : CommAlg _) [Algebra
  OC[G] B] [IsScalarTower OC OC[G] B] [Etale OC[G] B] : HasCrysComparison (reprBy B)
```

## Lean context

```lean
noncomputable section

section

open CategoryTheory Ideal Quotient Amax WittVector Algebra Lift

variable {p} [ThePrime p]

end

open Function Algebra RingHom NeZero TensorProduct FormallyUnramified Etale IsLocalization Away

variable {p} [ThePrime p] (C D) [CommRing.{0} C] [CommRing.{0} D] [Algebra C D]

open CategoryTheory ConcreteCategory Ideal ObjectProperty CommAlgCat ULift PadicTest

open WittVector hiding map_surjective

variable {p : _} [ThePrime p] [h : CrysPeriodAlgebra]

open AddMonoidAlgebra Algebra TensorProduct AlgebraMonoidAlgebra in
```
