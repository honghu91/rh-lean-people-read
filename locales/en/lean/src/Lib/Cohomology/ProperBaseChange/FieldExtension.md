# Mathematical notes on `FieldExtension.lean`

Source file `src/Lib/Cohomology/ProperBaseChange/FieldExtension.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Proper base change; invariance under extension of algebraically closed fields (known
> result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).
> 
> This file: Cohomology invariant under algebraically closed field extension; classes detected at
> points.

## `HV.map_eq_zero_of_factors`

**Lemma**

For any parameter $\Lambda$, $X$, $Z$, $v$, $v'$, $x$, $w$, assuming $w \gg v$ equals $v'$ (denoted by $e$), if $\mathord{@}\mathord{\text{map}}\left(\Lambda, W, X, v, n, x\right)$ equals $0$, then $\mathord{@}\mathord{\text{map}}\left(\mathord{\text{\_}}, Z, \mathord{\text{\_}}, v', n, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \Lambda, X, Z, v, v', x, w,\; e : w \gg v = v', \\
\mathord{@}\mathord{\text{map}}\left(\Lambda, W, X, v, n, x\right) = 0\;\Longrightarrow \\
\mathord{@}\mathord{\text{map}}\left(\mathord{\text{\_}}, Z, \mathord{\text{\_}}, v', n, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma HV.map_eq_zero_of_factors {Λ X Z v v' x w} (e : w ≫ v = v') :
    @map Λ W X v n x = 0 → @map _ Z _ v' n x = 0
```

## `IsProperOver.injective_map_residue`

> Let W be proper over R, ℓ a prime invertible in R, A an absolutely integrally closed
> valuation ring over R with residue field k. The restriction H^n(W_A, ℤ/ℓ) → H^n(W_k, ℤ/ℓ) is
> injective.

**Lemma**

For any parameter $A$, parameter $a$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{IsAICLocal}}\left(A\right)$ is available and an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available, $\Uparrow \mathord{\text{map}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \mathord{\text{baseChangeTransition}}\left(s, \mathord{\text{ofHom}}\left(\mathord{\text{residue}}\left(A\right)\right), \left(a := a\right), \mathord{\text{rfl}}\right), n\right).\mathord{\text{Injective}}$ holds.

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{IsAICLocal}}\left(A\right)\right],\; \left[\mathord{\text{PreValuationRing}}\left(A\right)\right],\; a, \\
\Uparrow \mathord{\text{map}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \mathord{\text{baseChangeTransition}}\left(s, \mathord{\text{ofHom}}\left(\mathord{\text{residue}}\left(A\right)\right), \left(a := a\right), \mathord{\text{rfl}}\right), n\right).\mathord{\text{Injective}}
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma IsProperOver.injective_map_residue {A} [CommRing A] [IsAICLocal A] [PreValuationRing A] {a} :
  (⇑(map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom (residue A)) (a := a) rfl) n)).Injective
```

## `IsProperOver.isCohomEquiv_field_extension`

> Invariance under extension of algebraically closed fields: for W proper (`IsProperOver`)
> over R, ℓ a prime invertible in R, and S → T algebraically closed fields over R, the map W_T
> → W_S induces bijections on all cohomology groups with coefficients ℤ/ℓ.
> 
> Known result: Proper base change; invariance under extension of algebraically closed fields.

**Lemma**

For any parameter $a$, $b$, parameter of type $S \longrightarrow T$ $\varphi$, parameter of type $\mathord{\text{IsField}}\left(S\right)$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{IsField}}\left(T\right)$ $\mathord{\text{hT}}$, parameter of type $\mathord{\text{IsAIC}}\left(S\right)$ $\mathord{\text{iS}}$, parameter of type $\mathord{\text{IsAIC}}\left(T\right)$ $\mathord{\text{iT}}$, assuming $a \gg \varphi$ equals $b$ (denoted by $e$), $\mathord{\text{Components}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \mathord{\text{baseChangeTransition}}\left(s, \mathord{\text{\_}}, e\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a, b,\; \varphi : S \longrightarrow T,\; e : a \gg \varphi = b,\; \mathord{\text{hS}} : \mathord{\text{IsField}}\left(S\right),\; \mathord{\text{hT}} : \mathord{\text{IsField}}\left(T\right),\; \mathord{\text{iS}} : \mathord{\text{IsAIC}}\left(S\right),\; \mathord{\text{iT}} : \mathord{\text{IsAIC}}\left(T\right), \\
\mathord{\text{Components}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \mathord{\text{baseChangeTransition}}\left(s, \mathord{\text{\_}}, e\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma IsProperOver.isCohomEquiv_field_extension {a b} {φ : S ⟶ T} (e : a ≫ φ = b) (hS :
  IsField S) (hT : IsField T) (iS : IsAIC S) (iT : IsAIC T) :
  Components ⟨ZMod ℓ⟩ (baseChangeTransition s _ e)
```

## `IsProperOver.isOpen_zero_set_and_eq_zero`

> Let W be proper over R, ℓ invertible in R, T a test R-algebra, x ∈ H^n(W_T, ℤ/ℓ). The primes
> P of T with x zero on the fibre over κ(P) form an open set; if it is all of Spec T, then x =
> 0.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 60)**

```lean
lemma IsProperOver.isOpen_zero_set_and_eq_zero (T :
  TestRing) {a x} : let z := {P : PrimeSpectrum T.1 | map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom
    (algebraMap T.1 P.1.ResidueField)) (a := a) rfl) n x = 0}; IsOpen z ∧ (z = univ → x = 0) := by
  intro z; let q := fibreProd.snd s (reprMap a)
  have v {I b} (k : ∀ c ∈ I, _) : unitPoints q {b} ≤ unitPoints q I :=
    fun _ _ h c i ↦ isUnit_of_dvd_unit (map_dvd _ (k c i)) (h b rfl)
  have w {I b} k := map_eq_zero_of_factors (x := x) (homOfLe_ι (@v I b k))
  let J : Ideal _ :=
    ⟨⟨⟨{b | map _ (unitPoints q {b}).ι n x = 0}, @fun b c i j ↦ let ⟨e, o, _⟩ := T.2.2 b c
    have l a {d} := @v {d} ((1 - a) * d) (by simp)
    (map_eq_zero_iff _ ((mayer_vietoris_injective (l e) (l _) (.of_preimage_le
      (hasPartitions_locConstCoeff.isCohomDense_partition _ o) (by exact .mk fun _ ↦
      ↾(⟨⟨·.1.1.2.1⟩⟩)) fun _ y ↦ by apply Or.imp <;> rintro k _ rfl <;> erw [map_mul, map_sub, k]
      <;> simpa using (y.2 _ rfl)) n rfl).2 fun _ k ↦ by
      simpa [*, ← map_mul, mul_mul_mul_comm] using (k.2.1 _ rfl).mul (k.2.2 _ rfl)).1).1
      (by ext <;> apply (H.map_map ..).trans <;> [apply w _ j; apply w _ i] <;> simp [*,
      mul_add, dvd_add])⟩, hasPartitions_locConstCoeff.eq_zero_of_zero_ring
    (by simp [unitPoints]) ..⟩, fun _ _ ↦ w (by simp)⟩
  rw [← (Set.ext fun P ↦ not_subset.trans ⟨fun ⟨b, k, l⟩ ↦ map_eq_zero_of_factors (lift_ι _ (by
    rintro _ _ ⟨y, rfl⟩ _ rfl; exact (Ne.isUnit (algebraMap_residueField_eq_zero.1.mt l)).map
      y.1.2.1.1)) k, fun e ↦ ?_⟩ : (zeroLocus J)ᶜ = z)]
  simpa [HV.map, eq_top_iff_one, isClosed_zeroLocus, zeroLocus_empty_iff_eq_top] using!
    map_eq_zero_of_factors (lift_ι (𝟙 _) fun _ ↦ by simp [unitPoints])
  have ⟨_, _, _⟩ := T.2.exists_valuationSubring_atPrime P; let M := P.1.primeCompl
  exact (((h.baseChange a).isCohomContinuous.isFilteredColimit_antitoneFamily (V := unitPoints q)
    (by tauto) (fun I ↦ isRelAffine_of_zero_unit_locus (⟨∅, baseRingMap q · '' I, by simp
    [unitPoints]⟩)) (D := (monotone_image.comp Finset.coeEmb.monotone).functor) (m :=
    ⟨M, .mk fun _ ↦ ⟨⟨image_val_subset⟩⟩⟩) (· {⟨·, ·⟩} _ (by simp))).1 ∅ _
    ((map_comp _ (ι _) _).symm.trans (map_eq_zero_of_factors ((isPullback_fibreProd.of_bot (v₁₁ :=
    baseChangeTransition s (ofHom (algebraMap T.1 (Localization M))) rfl) (v₁₂ := reprMap _) rfl
    isPullback_fibreProd).lift_snd _ (ι (.preimage _ q)) ((Category.assoc ..).trans ((fromPreimage
    .. ≫ homOfLe (unitPoints_le_range_reprMap _ M)) ≫= IsIso.inv_hom_id_assoc (toRange
    (uliftCoyoneda.map _)) (ι _)))) (h.injective_map_residue u (by simpa [← map_comp]))))).elim
    fun t ⟨_, e⟩ ↦ ⟨_, w (forall_mem_image.2 fun
    _ ↦ t.dvd_prod_of_mem _) ((map_comp ..).trans e :), M.prod_mem fun c _ ↦ c.2⟩
```

## Lean context

```lean
open CategoryTheory RingHom CommRingCat Ideal HV Subfunctor IsLocalRing Algebra PrimeSpectrum Set

variable {ℓ n W} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R} (h : IsProperOver s) (u :
  IsUnit (ℓ : R))

include h u
```
