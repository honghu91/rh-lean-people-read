# Mathematical notes on `GaloisRep.lean`

Source file `src/Lib/Cohomology/PointClass/GaloisRep.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
> Only non-vanishing and linear independence of the distinct point classes are proved, without duality
> or a trace map. The proof treats first P¹, then projective space by products, then a smooth
> projective variety by transfer along a finite linear projection. Source: Faltings, p-adic Hodge
> theory, JAMS 1 (1988) (compatibility with traces and cycle classes); for the transfer,
> Suslin–Voevodsky, Singular homology of abstract algebraic varieties, Invent. Math. 123 (1996),
> §§4–6.
> 
> Known result: Galois representation cut out of cohomology by a Hecke eigensystem; Eichler-Shimura.
> Here the representation is a quotient of total cohomology, not an isotypic part. No dimension or
> semisimplicity is claimed, only good reduction, annihilation by the Hecke polynomial and occurrence
> of given Hodge-Tate weights. Source: Deligne, Formes modulaires et représentations l-adiques, Sém.
> Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and cohomology of some simple Shimura
> varieties (2001), ch. VII; Wedhorn, Congruence relations on some Shimura varieties, J. reine angew.
> Math. 524 (2000).
> 
> Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
> correspondences. No trace is computed here. If a combination of pull-backs kills the Hodge–Tate
> images of the Hodge classes of weight h, then the z^h coefficients of the local terms
> det(1−zA)/det(1−A) at simple coincidences add up to zero. Source: M. F. Atiyah, R. Bott, A Lefschetz
> fixed point formula for elliptic complexes II, Ann. of Math. 88 (1968) 451-491; G. Kondyrev, A.
> Prikhodko, Holomorphic Atiyah-Bott formula for correspondences, Arnold Math. J. (2022); SGA5 III
> 6.12.
> 
> This file: Hodge–Tate images of distinct point classes on a projective variety are linearly
> independent. Half of holomorphic Lefschetz formula: killed Hodge–Tate classes force vanishing local
> term sums. Galois representation from cohomology: good reduction, Eichler–Shimura relation,
> Hodge–Tate weights.

## `linearIndepOn_hodgeTateMap_pointClass`

> Let k be an algebraically closed field mapping to Q̄_p, and Y projective over R with Y_k
> having an atlas of dimension d. Then the images under λ_d of the distinct classes cl(z), z
> in Y(k), form a k-linearly independent family.
> 
> Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.

**Lemma**

For any parameter $p$, $k$, parameter $R$, parameter $Y$, $d$, parameter of type $\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{Y.hom}}\right)$ $\mathord{\text{hE}}$, assuming $k$ is a field and an instance of $\mathord{\text{EmbeddedInQpBar}}\left(p, k\right)$ is available and an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{R.1}}, k\right)$ is available and an instance of $\mathord{\text{HasAtlas}}\left(d, \mathord{\text{algPointsOf}}\left(k, R, Y\right)\right)$ is available, $\mathord{\text{LinearIndepOn}}\left(k, \mathord{\text{hodgeTateMap}}\left(d\right), \mathord{\text{.range}}\left(\mathord{\text{pointClass}}\left(\left(X := \mathord{\text{algPointsOf}}\left(k, R, Y\right)\right), d\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, p, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{EmbeddedInQpBar}}\left(p, k\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; R,\; \left[\mathord{\text{Algebra}}\left(\mathord{\text{R.1}}, k\right)\right],\; Y, d,\; \left[\mathord{\text{hX}} : \mathord{\text{HasAtlas}}\left(d, \mathord{\text{algPointsOf}}\left(k, R, Y\right)\right)\right],\; \mathord{\text{hE}} : \mathord{\text{HasProjEmbedding}}\left(\mathord{\text{Y.hom}}\right), \\
\mathord{\text{LinearIndepOn}}\left(k, \mathord{\text{hodgeTateMap}}\left(d\right), \mathord{\text{.range}}\left(\mathord{\text{pointClass}}\left(\left(X := \mathord{\text{algPointsOf}}\left(k, R, Y\right)\right), d\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma linearIndepOn_hodgeTateMap_pointClass {p k} [Field k] [EmbeddedInQpBar p k] [IsAlgClosed k]
  {R} [Algebra R.1 k] {Y d} [hX : HasAtlas d (algPointsOf k R Y)] (hE : HasProjEmbedding Y.hom) :
  LinearIndepOn k (hodgeTateMap d) (.range (pointClass
  (X := algPointsOf k R Y) d))
```

## `ellAdicCohom.woods_hole`

> Half of the Atiyah–Bott formula. Let Y/R be proper, W/R projective, k algebraically closed,
> Y_E and W_k with atlases of dimension d. If h > d, or ∑ b_i λ_h(u_i^*x) = 0 for all x ∈
> Hdg^q(Y_E), q ≤ d, then ∑ b_i[u_i] is h-null (`IsNullFamily`).
> 
> Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
> correspondences.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 174)**

```lean
lemma ellAdicCohom.woods_hole {p A E k d h I} [CommRing A] [Field E] [CharZero E] [Algebra A E]
  [Field k] [IsAlgClosed k] [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E} {W Y :
  Over (Spec (.of R))} [IsProper Y.hom] {u} {b : I →₀ k} (hX : HasAtlas d (algPointsOf E _ Y)) (hW :
  HasAtlas d (algPointsOf k _ W)) (hE : HasProjEmbedding W.hom) (hF : h ≤ d → ∀ q ≤ d, ∀ x :
  HodgeH _ q, (b.linearCombination k fun i ↦ hodgeTateMap h (x.map
  (freeAb.map ((algPoints E _).map (u i : W ⟶ Y)))).baseChange) = 0) : IsNullFamily u b d h := by
  intro c S P hP
  obtain ⟨⟨φ, _⟩, ⟨δ, hδ⟩, ⟨_, a, _⟩, L, e⟩ := Module.exists_dual_forall_apply_eq_one
    (linearIndepOn_hodgeTateMap_pointClass hE), exists_diagonal_local_terms hX, hW.2,
    (LinearMap.pi (@leval k
    _)).dualMap_surjective_of_injective (fun _ _ ↦ funext ∘ congrFun) (Polynomial.lcoeff k h)
  let D u : algPointsOf k _ W ⟶ restrictAlg E k ⋙ algPointsOf E _ Y := (algPoints ..).map u
  let Φ t (i : b.support) : type_of% δ →+ HodgeH (freeAb (algPointsOf ..)) _ :=
    (H.map _ (freeAb.map (scaledGraph t (D (u i)) (D c))) d).comp HodgeH.baseChange
  have T := (hP · · |>.elim (IsTangentPoly.hasJacobianRatio (c := D c) hW.isChartCovered))
  choose s _ B A using fun i : b.support ↦ exists_isCoincidenceSet (D (u i)) _ (hX :=
    isSepFunctor_algPoints) (fun _ e ↦ (T ⟨i, _⟩ (by congrm _ ≫ $e.1)).2 _ rfl e) a (by tauto)
  have hδ i t : Φ t i δ = _ := (hδ _ _ _ _ _ (by tauto) (T ⟨i, ·⟩ congr($(B _ _ ·).1) |>.1 t)).2
  have e := (congr($e <| · * Polynomial.C ·))
  simp [LinearMap.pi] at e
  refine (Set.ext fun _ ↦ ULift.down_inj.trans ⟨(by simpa using A _ _ (Field.toIsField k) _ ·),
    B _ _ ∘ by simp⟩ : S = univ.sigma s) ▸ ⟨finite_toSet _, .trans (by
    simp [*, ↓finsum_mem_coe_finset, ← sum_fn, mul_sum, sum_sigma, division_def, mul_assoc,
    AddMonoidHom.pi]) ((∑ i, b i.1 • L.toAddMonoidHom.comp
    (.pi ((φ ∘ₗ hodgeTateMap d).toAddMonoidHom.comp <| Φ · i))).ker.1.closure_le.2 ?_ (kunneth δ))⟩
  intro δ ⟨q, _, _, x, _, r⟩
  have F t i : Φ t i δ = .map (freeAb.map (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)) ≫
    freeAb.prod ..) _ := (congrArg _ (((congrArg _ r).trans (HodgeH.baseChange_map ..)).trans
    (congrArg _ ((@HodgeTest.baseComparison k _ E _ _).pull_cup abTensor_hom_ext x ..)))).trans
    ((H.map_comp ..).symm.trans (cup_map (Functor.mulPairing _) x.baseChange _ _
    (HodgeTest.scaleModule t _ ≫ Functor.whiskerLeft _ (freeAbMap (D _)))
    (Functor.whiskerLeft _ (freeAbMap (D c))) freeAb.hom_ext))
  simpa [F, e, H.map_comp, hodgeTateMap_map (_ ≫ _), hodgeTateMap_cup, hodgeTateMap_scale, ← sum_fn,
    AddMonoidHom.pi,
    -LinearMap.smul_apply, -LinearMap.coe_smul, ← @eval_X_pow k, -Polynomial.eval_pow] using!
    congrArg (φ ∘ₗ PairH.map _ ∘ₗ _) ∘ (sum_attach ..).trans ∘ (hF · q (by omega) x)

seal ellAdicCohom
```

## `Model.exists_galois_rep`

> For a model of neat level over a localisation of O_E where safe primes survive, σ : ℂ ≅
> ℚ̄_ℓ, and J supported at σ|E, in weights where θ occurs, some continuous ρ : Gal(Ω/E) →
> GL_N(ℚ̄_ℓ) satisfies `SphericalClause` at each safe w, with jumps including J and the
> Hecke polynomial of σθ_w.
> 
> Known result: Galois representation cut out of cohomology by a Hecke eigensystem;
> Eichler-Shimura.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 225)**

```lean
lemma Model.exists_galois_rep {E} [Field E] [CMBase E] {a d₀} [HasQuadSubfield _ E] {𝔑 ν R}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ] [Algebra E Ω] M
    (hM : ∀ w, IsSafe 𝔑 w → M ≤ w.1.primeCompl) [_root_.IsLocalization M R] [PadicIso ℓ] (θ :
  SafePlace 𝔑 → _) J (hJ : ∀ u ∈ J, 0 ≤ u ∧ OccursInWeight a ν θ u.toNat) : ∃ ρ : PadicRep _ ℓ,
  Continuous ρ.rep ∧ ∀ w, SphericalClause ρ.rep
  OccursIn (if algebraMap E ℂ = · then J else 0) w.1.1 (heckePoly w.1.1.q a (ιℓ <| θ w ·)) := by
  rcases X.smooth, X.proper, X.projective, X.reduction,
    IsLocalization.isNoetherianRing M R inferInstance
  have := (X.covering · |>.smoothOfRelativeDimension_baseChange X.d)
  have ⟨_, _, _⟩ : IsCharted X.Z R ∧ IsCharted X.Z Ω ∧ ∀ i, IsCharted (X.W i) Ω := by
    and_intros <;> intros <;> exact ⟨(hasAtlas_algPoints X.d).exists_isCharting⟩
  choose hV V using fun n i ↦ transfer (X.covering i) ℓ n
  choose l p _ using fun w : SafePlace 𝔑 ↦
    (Eventually.all (X.eventually_translate ∅ <| heckeIsogeny_mem_GUPlus w.1 ·)).exists
  choose T hT' ht hW using fun n : Set.Iic (X.d + X.d) ↦ exists_commuting_tau_ops (hV n) (V n) p
  have e n w b := congr((baseChangeHom ℤ_[ℓ] Bcris .. ∘ₗ restrictScalarsₗ ..) $(ht n w b))
  simp [LinearMap.ext_iff, -Subtype.forall, heckeSum] at e ht
  have hT i s (g : Gal(Ω/E)) : Commute (T i s) ((galoisAction ..) g) :=
    LinearMap.ext fun x ↦ hV _ (l s.1) (by simp [ht, map_galoisAction])
  obtain ⟨N, r, F, ⟨h₃, H⟩, hr⟩ := exists_isEigenQuotient (ιℓ ∘ ↿θ) hT (continuous_galoisAction · E)
  use ⟨r⟩, hr, fun w A hA ↦ ?_
  have hR r : algebraMap (CommRingCat.of R) Ω r ∈ A :=
    A.mem_of_valuation_le_one _ ((IsLocalization.surj M r).rec
    fun x e ↦ le_of_mul_le_of_one_le_left (by simpa using! A.valuation_le_one ⟨_, congr(algebraMap
    R Ω $e ∈ A).mpr (algebraMap_ringOfIntegers_mem ..)⟩) (not_lt.1 (hM _ w.2 x.2.2 ∘ (hA _).1)))
  have hcr [PadicPlaceEmbedding E A ℓ] i := (isCrystalline_and_linearFrob_rel E hR i
    (X.m ∘ ![]) 0 1 0 (by simp [CongruenceRelation, Cancels]) nofun).1
  obtain ⟨⟨t, f, -, hp, _, hq⟩, C⟩ := w.1.1.1.exists_prime_and_absNorm_eq_pow,
    X.congruence _ w.2 _ (algebraMap _ Ω ⁻¹' A.nonunits) (hA · |>.2) (p w)
  rw [heckePoly, ← hA, ← @fact_iff t.Prime] at *; norm_cast at *
  refine ⟨⟨fun _ _ _ ↦ Units.ext (toLin'.injective (ext_on_range H.1 fun _ ↦ (h₃ ..).trans (by
    simp [*, galoisAction_eq_one_of_inertia hR _ hp]))), isCrystalline ⟨by tauto, H⟩ (hcr ·)⟩,
    fun he γ s hs u hu z ↦ ?_, fun s hs ↦ ⟨fun h ↦ ?_, @fun he _ k o ↦ ?_⟩⟩
  · simp [apply_ite] at hu
    obtain ⟨⟨h, rfl⟩, hO⟩ := (hJ u hu.2).imp_left le.dest
    let ε := ιℓ.trans s.toRingEquiv
    let : EmbeddedInQpBar ℓ ℂ := {ε.toRingHom.toAlgebra with}
    refine (exists_word_kill_of_jump_eq_zero ⟨by tauto, H⟩ (hcr ·) hs (by tauto) hT' z).rec fun c
      ⟨_, n⟩ ↦ hO _ (ε.symm ∘ c) (ε.injective (by simpa [map_list_prod])) fun b ↦
      X.isNullHecke_of_isNullFamily hN ((c.support.eventually_all.2 fun L _ ↦ .all (hW · ℂ L _
      b.2.1)).mono fun l a m ↦ woods_hole (hasAtlas_algPoints _) (hasAtlas_algPoints _)
      (X.projective l) fun hh q hq x ↦ (exists_hasHodgeTateWeight hR (fun r ↦ congr(ε
      ($(hu.1) r)).trans (by simp [ε])) X.d ε.symm ε.right_inv (x.map (freeAb.map
      ((algPoints ..).map (X.m m))))).rec fun v ⟨Θ, hv, K⟩ ↦ .trans ?_ ((sum_congr rfl fun L hL ↦
      congrArg (ε.symm (c L) • ·) (a L hL ⟨_, add_le_add hq hh⟩ (.mk' (Θ <| ·.restrictScalars _
      |>.baseChange _ v) (by simp)))).trans ?_))
    · simp [← K, HodgeH.map_comp]
    simpa [Finsupp.linearCombination, Finsupp.sum, c.support.sum_comm, smul_comm (ε.symm _)]
      using congr(cosetSum (fun g ↦ Θ (baseChange _ _ $(n ⟨_, _⟩ v hv))) b.1)
  · refine toLinAlgEquiv'.injective (ext_on_range H.1 fun ⟨i, x⟩ ↦ ?_)
    simp [↓Polynomial.C_mul', -cast_mul]
    conv_lhs => enter [2, b]; erw [mul_smul, cast_smul_eq_zsmul, ← map_pow (matrixRep r),
      h₃, ← H.2.1 _ (w, b), ← _root_.map_zsmul]
    rw [← _root_.map_sum, congrArg (F i) (hV _ (l w) ?_), map_zero]
    simpa [ht, sum_filter, sum_comm, (finrank_le _).trans_eq]
      using ellAdicCohom.congruence_relation hR (by simpa) hp (hq.rec hs) _ _ _ (C hq) x
  exact IsEigenQuotient.isKilledBy ⟨by tauto, H⟩ (w, ·) (hcr ·) o fun i y ↦
    lTensor_preserves_injective_linearMap (.restrictScalars ℤ_[ℓ] _) (hV i (l w)) (by
    simpa [← baseChange_eq_lTensor, e, sum_filter, sum_comm, (finrank_le _).trans_eq,
      ↓LinearMap.sum_apply] using! congr($((isCrystalline_and_linearFrob_rel E hR _ _ _ _ _ (C
      (o.eq_pow_of_isFrob (_root_.map_inv he.toGp _ ▸ he.isFrob_iff.2 hs))) fun _ ↦ o.pow _).2) y))
```

## Lean context

```lean
open CategoryTheory Function CommAlgCat CutsOutLocus IsUnimodCoords projSpace MvPolynomial Finset
  RingHom Fin CommAlg IsLocalization Away Field Submodule Algebra Ideal EtaleChart
  CartesianMonoidalCategory MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

open AlgebraicGeometry Polynomial Functor

set_option backward.isDefEq.respectTransparency false

open Matrix Module ellAdicCohom LinearMap Flat Filter IsEigenQuotient ModuleCat.Algebra Int

attribute [local simp] Model.cosetSum cosetFn smul_sum baseChange_comp
  ValuationSubring.valuation_eq_one_iff
```
