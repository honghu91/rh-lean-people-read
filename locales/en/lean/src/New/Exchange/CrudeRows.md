# Mathematical notes on `CrudeRows.lean`

Source file `src/New/Exchange/CrudeRows.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Crude rows, with integral twisted lifts and bounded conjugates. Forms of level g on the
> indefinite U(Y_0) are spanned by forms whose untwisted chain of
> lifts has all conjugates explicitly bounded, and whose twisted chains are integral at primes prime
> to the conductor after one scalar per twist that costs little height at the chosen twists.
> Rationality or integrality of theta lifts via seesaw identities and periods along U(n+1)⊃U(n) is
> known. Related work: Harris, Cohomological automorphic forms on unitary groups I, 1999; Prasanna,
> Integrality of a ratio of Petersson norms, 2006; Grobner–Harris–Lin, Factorization of periods, 2025.
> 
> This file: The main result `Data.crude_rows`. Pairings of twisted chains of all rows are multiples
> of the end period.

## `Data.exists_isTidy_integral_eq_gridPeriod`

> There are tidy data Φ ϑ of order 4m on `Data.path` 0, and g, α, a surjection r:
> `Data.gridLevelForms` m → `Data.principalForms` Y₀ free of ϑ, with i·∫Ξ·lift(rφ) =
> α·`Data.gridPeriod` Φ (ϑ, Ξ, φ) g; i = [K₀ : `Data.levelY` ϑ m], lift composes the m maps
> `Data.liftY` ϑ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 23)**

```lean
lemma Data.exists_isTidy_integral_eq_gridPeriod : ∃ Φ, (∀ ϑ, IsTidy (4 * D.m) (D.path 0) (Φ ϑ)) ∧
  ∃ g α, ∃ r : D.gridLevelForms D.m →ₗ[ℂ] _, r.range = ⊤ ∧ ∀ (ϑ : D.MFoldTwist) Ξ φ,
  stdLevelIndex (D.levelY ϑ D.m) * ∫ x, Ξ x * D.liftChainY ϑ _ (r φ)
  x ∂(spaceY ..).quotMeasure = α * gridPeriod Φ (ϑ, Ξ, φ) zero_le g := by
  obtain ⟨⟨g, S⟩, ι⟩ := D.eq_zero_of_orthogonal_gridLevelForms, D.gridLevelForms_eq_map_iotaPlus
  choose C Λ q K using D.exists_isTidy_diagonalPeriodForm_eq
  choose r H using D.exists_restrict_bordered g
  use Λ, q, g, C, r ∘ₗ (iotaPlus ..).restrict (ι.ge ⟨·, ·, rfl⟩), orthogonal_eq_bot_iff.1
    (bot_unique fun y hy ↦ Subtype.ext (Subtype.ext (S _ y.2 (ι ▸ Set.forall_mem_image.2 fun φ
    m ↦ by simpa [periodPairing] using! (H _ 1 _ (levelSpace_anti (levelY_le_chosenLevel ..)
    y.2)).symm.trans (inner_eq_zero_symm.1 (hy _ ⟨⟨φ, m⟩, rfl⟩)))))), fun ϑ Ξ φ ↦ K .. ▸ ?_
  obtain ⟨Z, Y⟩ := (H · ϑ (conjForm (isConjKernelPair_gridKernel (by simp) true).2 (iotaPlus ϑ _ 0
    Ξ)) (mem_levelSpace_formRep_iff.2 fun k a g ↦ congr(star ($(((D.iotaPlus_adjoint_weightedChain
    false ϑ D.nat_le_of_hasLogBound 0).1 one_ne_zero).1 _ _ ((LevelPlaces.ker_reductionK₀_eq _).ge
    (mem_levelOf.1 a).2)) g)))), (D.iotaPlus_adjoint_weightedChain _ ϑ .refl · |>.2 Ξ)
  simp +unfoldPartialApp [liftY, liftChainY, petersson, periodPairing, iotaPlus.eq_1 _ _ D.m,
    ← LevelPlaces.card_GL_levelModulus, -Subtype.forall] at *
  erw [Y, Z]; rfl
```

## `Data.HasRoute`

> For some d(ϑ) costing k squares, tidy data of order n on path i yield tidy data of order n +
> k on path j; if the new periods are constant multiples of T, the old are of T/d.

**Definition of the proposition**

For any parameter $i$, $j$, parameter $k$, assuming $i$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $h$) and $j$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $h'$), There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{ℂˣ}}$ $d$ such that $\mathord{\text{D.CostsSquares}}\left(k, \left(d\left(\mathord{\cdot}\right)\right)\right)$ holds and (For any parameter $n$, $\Lambda$, if (For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{IsTidy}}\left(n, \mathord{\text{D.path}}\left(i\right), \Lambda\left(\mathord{\text{ϑ}}\right)\right)$ holds), then There exists parameter $\Phi$ such that (For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{IsTidy}}\left(n + k, \mathord{\text{D.path}}\left(j\right), \Phi\left(\mathord{\text{ϑ}}\right)\right)$ holds) and (For any parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $T$, if (For any parameter $g$, There exists parameter $\beta$ such that For any parameter $x$, $\mathord{\text{gridPeriod}}\left(\Phi, x, h', g\right)$ equals $\beta \cdot T\left(x\right)$), then For any parameter $g$, There exists parameter $\beta$ such that For any parameter $x$, $\mathord{\text{gridPeriod}}\left(\Lambda, x, h, g\right)$ equals $\beta \cdot \frac{T\left(x\right)}{d\left(\mathord{\text{x.1}}\right)}$)).

$$
\begin{gathered}
\forall\, i, j,\; h : i \le \mathord{\text{D.m}},\; h' : j \le \mathord{\text{D.m}},\; k, \\
\exists\, d : \mathord{\text{\_}} \to \mathord{\text{ℂˣ}},\quad \mathord{\text{D.CostsSquares}}\left(k, \left(d\left(\mathord{\cdot}\right)\right)\right) \land \left(\forall\, n, \Lambda,\quad \left(\forall\, \mathord{\text{ϑ}},\quad \mathord{\text{IsTidy}}\left(n, \mathord{\text{D.path}}\left(i\right), \Lambda\left(\mathord{\text{ϑ}}\right)\right)\right) \Longrightarrow \left(\exists\, \Phi,\quad \left(\forall\, \mathord{\text{ϑ}},\quad \mathord{\text{IsTidy}}\left(n + k, \mathord{\text{D.path}}\left(j\right), \Phi\left(\mathord{\text{ϑ}}\right)\right)\right) \land \left(\forall\, T : \mathord{\text{\_}} \to \mathbb{C},\quad \left(\forall\, g,\quad \exists\, \beta,\quad \forall\, x,\quad \mathord{\text{gridPeriod}}\left(\Phi, x, h', g\right) = \beta \cdot T\left(x\right)\right) \Longrightarrow \left(\forall\, g,\quad \exists\, \beta,\quad \forall\, x,\quad \mathord{\text{gridPeriod}}\left(\Lambda, x, h, g\right) = \beta \cdot \frac{T\left(x\right)}{d\left(\mathord{\text{x.1}}\right)}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
def Data.HasRoute {i j} (h : i ≤ D.m) (h' : j ≤ D.m) k := ∃ d : _ → ℂˣ, D.CostsSquares k (d ·) ∧ ∀ n
  Λ, (∀ ϑ, IsTidy n (D.path i) (Λ ϑ)) → ∃ Φ, (∀ ϑ, IsTidy (n + k) (D.path j) (Φ ϑ)) ∧ ∀ T : _ → ℂ,
  (∀ g, ∃ β, ∀ x, gridPeriod Φ x h' g = β * T x) → ∀ g, ∃ β, ∀ x, gridPeriod Λ x h g =
  β * (T x / d x.1)
```

## `Data.hasRoute_succ`

> For j < m there is a `Data.HasRoute` of cost 4j + 2 from path j to path j + 1: tidy data of
> order n give tidy data of order n + 4j + 2, and if the new periods are multiples of T, the
> old are multiples of T/d.

**Lemma**

For any parameter $j$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $h$), $\mathord{\text{D.HasRoute}}\left(\left(j := j + 1\right), \mathord{\text{h.le}}, h, 4 \cdot j + 2\right)$ holds.

$$
\begin{gathered}
\forall\, j,\; h : j < \mathord{\text{D.m}}, \\
\mathord{\text{D.HasRoute}}\left(\left(j := j + 1\right), \mathord{\text{h.le}}, h, 4 \cdot j + 2\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma Data.hasRoute_succ {j} (h : j < D.m) : D.HasRoute (j := j + 1) h.le h (4 * j + 2)
```

## `Data.gridPeriod_climb`

> For j ≤ m there is a `Data.HasRoute` of cost 2j² from path 0 to path j: tidy data of order
> n give tidy data of order n + 2j², and if the new periods are multiples of T, the old are
> multiples of T/d.

**Lemma**

For any parameter $j$, assuming $j$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $h$), $\mathord{\text{D.HasRoute}}\left(\mathord{\text{zero\_le}}, h, 2 \cdot j \cdot j\right)$ holds.

$$
\begin{gathered}
\forall\, j,\; h : j \le \mathord{\text{D.m}}, \\
\mathord{\text{D.HasRoute}}\left(\mathord{\text{zero\_le}}, h, 2 \cdot j \cdot j\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma Data.gridPeriod_climb {j} (h : j ≤ D.m) : D.HasRoute zero_le h (2 * j * j)
```

## `Data.exists_mul_endPeriod_mem_embValRing`

> Some integer 0 < N ≤ exp(x⁹⁹b²) makes N·`endPeriod Λ y` integral at every p prime to N(Q), for
> tidy Λ on `Data.path` m and p-integral forms y as in `Data.FixedByEndLevels`.

**Lemma**

There exists parameter $N$ such that $N$ does not equal $\left(0 : \mathbb{N}\right)$ and ($N$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{D.x}}^{99} \cdot \mathord{\text{D.b}}^{2}\right)$ and (For any parameter $\mathord{\text{ϑ}}$, $n$, parameter of type $\mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right)$ $\Lambda$, parameter $y$, $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, if $\mathord{\text{IsTidy}}\left(n, \mathord{\text{D.path}}\left(\mathord{\text{D.m}}\right), \Lambda\right)$ holds and $\mathord{\text{FixedByEndLevels}}\left(\mathord{\text{ϑ}}, y\right)$ holds and $\mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ holds and (For any parameter $z$, $g$, $\mathord{\text{weylGauge}}\left(\mathord{\text{\_}}, \mathord{\text{endDetExp}}\left(z, 0\right), g, \mathord{\text{D.endToAlgForm}}\left(z, y\left(z\right)\right).1\left(g\right)\right)$ is less than or equal to $1$), then $N \cdot \mathord{\text{endPeriod}}\left(\Lambda, y\right)$ belongs to $\mathord{\text{embValRing}}$)).

$$
\exists\, N,\quad N \ne \left(0 : \mathbb{N}\right) \land N \le \mathord{\text{exp}}\left(\mathord{\text{D.x}}^{99} \cdot \mathord{\text{D.b}}^{2}\right) \land \left(\forall\, \mathord{\text{ϑ}}, n,\;\Lambda : \mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right),\;y, p,\;\left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\;\left[\mathord{\text{PadicPlace}}\left(p\right)\right],\quad \mathord{\text{IsTidy}}\left(n, \mathord{\text{D.path}}\left(\mathord{\text{D.m}}\right), \Lambda\right) \Longrightarrow \mathord{\text{FixedByEndLevels}}\left(\mathord{\text{ϑ}}, y\right) \Longrightarrow \mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right) \Longrightarrow \left(\forall\, z, g,\quad \mathord{\text{weylGauge}}\left(\mathord{\text{\_}}, \mathord{\text{endDetExp}}\left(z, 0\right), g, \mathord{\text{D.endToAlgForm}}\left(z, y\left(z\right)\right).1\left(g\right)\right) \le 1\right) \Longrightarrow N \cdot \mathord{\text{endPeriod}}\left(\Lambda, y\right) \in \mathord{\text{embValRing}}\right)
$$

**Lean declaration (line 120)**

```lean
lemma Data.exists_mul_endPeriod_mem_embValRing : ∃ N ≠ (0 : ℕ), N ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
  ∀ {ϑ n} {Λ : GridDatum ϑ} {y p} [Fact p.Prime] [PadicPlace p], IsTidy n (D.path D.m) Λ →
  FixedByEndLevels ϑ y → p.Coprime ϑ.levelNorm → (∀ z g, weylGauge _
  (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) → N * endPeriod Λ y ∈ embValRing
```

## `Data.endPeriod_le`

> For the trivial twist, let Λ be tidy of order 4m + 2m² on `Data.path` m, y a pair of
> forms as in `Data.FixedByEndLevels`, σ an automorphism of ℂ. If the σ-conjugate values have squared
> norms at most B, B′, then |σ(`Data.endPeriod`(Λ, y))| ≤ exp(x²⁰⁰b²)√B√B′.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 156)**

```lean
lemma Data.endPeriod_le {Λ : GridDatum 1} {y} (h :
  IsTidy (4 * D.m + 2 * D.m * D.m) (D.path D.m) Λ) (hy : FixedByEndLevels 1 y)
  (σ : ℂ ≃+* ℂ) {B : _ → ℝ} (k : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) :
  ‖σ (endPeriod Λ y)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by
  choose a b _ using boxes_endWeightData_le
  let G := (D.x ^ 99 * D.b ^ 2).exp
  have hn z j h : _ ≤ G := (D.card_stdClasses_le_exp_mul_log (K := endLevel 1 z j) (1 * _) (a z h)
    (by with_unfolding_all exact
    Modulus.principalLevel_le_levelOfSubgroup norm_mul_gProd_pow_mem_modulus)).trans
    (by simpa [G] using D.le_of_hasLogBound)
  choose _ q r using endPeriod_mem h hy (fun z j _ v ↦ √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z))
    σ.toRingHom (M := 1) (fun x z j o g h v u ↦ have k := ((D.endWeightData z).2.2.1 j).1
    ((P.norm_jet_le_of_isAdmissibleComb
      (P.isAdmissibleComb_vacuumDatum 1 (by simp [apply_ite, ite_le_one])) ..).2 1 k v).trans (by
    rcases D.hasLogUpper_of_le (a z o), D.hasLogUpper_of_le (a z o.le)
    simp_rw [Finset.sum_range, ← sum_prod_type']
    grw [pow_succ' G, mul_assoc G, le_abs_self (log (_ / _)), le_exp_log (_ * 1), ← exp_add,
      (Finset.single_le_sum (by simp) (by simp)).trans
      (k.1.sum_diagramWeight_eq_boxes.trans_le (b z o))]
    gcongr; simpa [G, card_𝔪, prod_q_chosenPlace, twist_one_spec] using D.le_of_hasLogBound))
    (by simp [sqrt_le_sqrt, k]) fun u v ↦ ((D.endBranching.2.1.choose_spec.2.2 _
    (b _ le_rfl) ..).trans (by grw [u, v])).trans_eq' (by simp [entrywise])
  let ⟨v, u, s⟩ := Set.mem_nsmul_iff_sum.1 r
  grw [← s, map_sum, norm_sum_le_of_le _ (by simpa [-univ_bool] using u), Fin.sum_const]
  simp [-Nat.card_eq_fintype_card, ← mul_assoc, mul_right_comm _ √(B false)]
  grw [hn, hn, q, ← le_exp_of_log_le]
  simpa [log_mul, G, NeZero.ne, card_𝔪, prod_q_chosenPlace, twist_one_spec] using
    D.le_of_hasLogBound
  repeat grind
```

## `Data.crude_rows`

> Some nowhere zero c(ϑ) costs 2m² squares (`Data.CostsSquares`), and the forms of level K(g) on
> Y₀ are spanned by the y with c(ϑ)/c(1)·ι_ϑ y integral above every l prime to the norms in Q(ϑ) and
> all conjugates of values of ι₁y of squared norm ≤ exp(x₁²b²).
> 
> Crude rows: integral twisted lifts and bounded conjugates.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 191)**

```lean
lemma Data.crude_rows : ∃ c : _ → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧ span ℂ {y |
    (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
  (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ y ∈ LevelPlaces.LevelForm.integralForms (l := l) ι) ∧
  ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)} = ⊤ := by
  choose Λ q g α r R J using D.exists_isTidy_integral_eq_gridPeriod; choose N n C B using
    D.exists_mul_endPeriod_mem_embValRing
  choose c hc H using D.gridPeriod_climb le_rfl; choose Φ hΦ H using H _ Λ q
  choose A L l m o using
    exists_dual_pairing_of_isHCParam D.isHCParam_Y ((D.endWeightData _).2.2.2 0 bot_le)
  choose β H using H _ (D.gridPeriod_eq_endPeriod Φ) g; use c, hc, eq_top_mono ?_ R
  simp_rw [H] at J; set β := α * β
  choose t f using show Associated β (β / β) by by_cases β = 0 <;> simp [*]
  choose a b _ using boxes_endWeightData_le
  let e := (D.gridSpace 0 ..).algFormEquiv ((D.endWeightData true).2.2.2 0 bot_le)
    (principalLevel _ D.gridLevelGen)
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
    (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).1
  have h' ϑ x v : D.endToAlgForm _ (Ξ ϑ x v) = _ := (endToAlgForm ..).4 _
  erw [r.range_eq_map, ← e.range, e.range_eq_map, ← span_isShort_eq_top (B :=
    (D.x ^ 99 * D.b ^ 2).exp) (classAut_eq_bot_of_le_chosenLevel (principalLevel_le_chosenLevel
    piGBar_dvd_gridLevelGen) (a _ zero_le)) P.cycloConductor_mem_different (by grw [b, a] <;> simp)
    (by grw [shortBasisConst, a _ zero_le]; exact le_exp_of_log_le D.le_of_hasLogBound), map_span,
    e.image_eq_preimage_symm, map_span_le]
  have E ϑ x v (φ : D.gridLevelForms _) : FixedByEndLevels ϑ (·.rec (Ξ ϑ x v) φ.1) := Bool.rec
    (h' .. ▸ levelSpace_anti (Subgroup.map_mono fun k b ↦ funext fun i ↦ by simpa using! (congrArg
    (·.1.map (modulusResidue _ (places_levelModulus.ge ⟨i, rfl⟩))) b)) (ξ ..).2)
    (levelSpace_anti (endLevel_le_principalLevel ..) (e.symm φ).2)
  have δ (η : ℤ) ϑ x v φ : v ⬝ᵥ A.map (↑) *ᵥ (((c ϑ).1 / c 1) • D.ι ϑ ((t.1 * c 1 * η * N / card
    (WeylIndex (D.Y D.m) D.columnsY)) • r φ)).1 x =
    η * (β / β * (N * endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1))) := by
    obtain ⟨p, q⟩ := J ϑ (Ξ ϑ x v) φ, ((D.iotaAtLevel ϑ (r φ)).algFormRep_eq_self_of_mem (k := ·))
    erw [← ofAlgForm_toAlgForm D.isHCParam_Y (liftChainY _ _ _),
      integral_mul_eq_classIntegral D.isHCParam_Y (D.levelY ϑ _) (isAutomorphic_algFormCoeff _) _
      (l _ _), classIntegral_eq_classSum, classSum_deltaForm fun _ ↦ .mk' (· ⬝ᵥ _) (by simp)] at p
    simpa [← f, n, field, -card_pi, mul_comm (c ϑ).1, mul_assoc] using! congr(η * N * $p)
    intros; rw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa)]; simpa using! L ..
    intro _ h g; simpa using! congr($((ξ ..).2 ⟨_, h⟩).1 g ⬝ᵥ _ *ᵥ $(q _ h).1 g)
  refine fun φ k ↦ (smul_mem_iff _ ?_).1 (subset_span ⟨fun ϑ p _ _ q ↦
    weylGauge_le_one_of_integralAbove _ fun x _ i ↦ congr($(mul_left_cancel₀ (by simp)
    (congr($(m.choose_spec _) i).symm.trans (δ ..))) ∈ embValRing).mpr (mul_mem
    (by simp [div_self_le_one]) (B (hΦ ϑ) (E ϑ x _ φ) q (Bool.rec (fun y ↦ h'
    .. ▸ (weylGauge_deltaForm_le (by simp)).trans <| by simp [IsUltrametricDist.norm_intCast_le_one,
    weylGauge_le_one_iff, *]) (by simpa using! k.1 p ·)))), fun σ x ↦ (o _).elim fun w ⟨u, v⟩ ↦
    u ▸ ?_⟩)
  simp [n, -card_pi]
  have s := D.endPeriod_le (hΦ 1) (E 1 x (σ.symm ∘ w) φ) σ (B := (ite · (D.x ^ 99 * D.b ^ 2).exp
    (weylNormSq w))) (Bool.rec (fun _ ↦ h' .. ▸ (weylNormSq_deltaForm_le (by simp) ..).trans
    (by simp [D.classAut_eq_bot_of_le_chosenLevel (levelY_le_chosenLevel ..) (a false zero_le),
    comp_def])) (k.2 σ))
  have e := congr(‖$((PolyRep.coe_weylNormSq w).trans ((v w).symm.trans (.trans
    (by simp [dotProduct, mulVec]; rfl) congr(σ $(δ _ 1 _ (σ.symm ∘ w) _)))))‖).le
  simp [abs_of_nonneg, ← mul_assoc, le_of_lt] at e s
  nth_grw 1 [hookNumber_le (by exact b false zero_le), div_self_le_one, s, C, ← mul_assoc,
    ← mul_assoc, mul_right_comm] at e
  exact (sqrt_le_iff.1 (div_sqrt ▸ div_le_of_le_mul₀ (by simp) (by positivity) e)).2.trans
    (le_exp_of_log_le (by simpa [log_mul, ← exp_half, NeZero.ne] using D.le_of_hasLogBound))
```

## Lean context

```lean
open Fintype Function Matrix MeasureTheory Real Space Submodule

variable {P : Parameters} (D : Data P)
```
