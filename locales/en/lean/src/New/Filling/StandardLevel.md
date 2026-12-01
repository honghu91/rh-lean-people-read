# Mathematical notes on `StandardLevel.lean`

Source file `src/New/Filling/StandardLevel.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).
> 
> This file: Finite place carries a level and gauges for the tower method; masses of K.

## `tailVector`

> The vector x − (ππ̄)⁻¹t z of X₀ ⊕ Az, for x in A^κ and t in A, written in the lattice basis.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 21)**

```lean
noncomputable def tailVector {A : Type} {𝔰} [CommRing A] [StarRing A] (π : Aˣ) t x :=
  (besselLatticeBasis 𝔰 π)⁻¹.1 *ᵥ (0 ⊕ᵥ ((x ⊕ᵥ fun _ ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0))
```

## `form_tailVector`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 28)**

```lean
lemma form_tailVector (hN : π * star ↑π = N) : let J :=
    (latMiddleGram 𝔰 N).splitGram; let e := tailVector π t x; star e ⬝ᵥ
      J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.1 * t * star t ∧ (J *ᵥ e) 𝔰.z = t := by
  simp [← gram_besselLatticeBasis π N hN, ← mulVec_mulVec, ← star_mulVec_dotProduct, tailVector]
  simp [besselLatticeBasis, splitGram, middleGram, entrywise]; grind [π.mul_inv, star_mul, star_one]
```

## `continuous_tailVector`

**Lemma**

$\mathord{\text{Continuous}}\left(z : A \times \left(\mathord{\text{𝔰.κ}} \to A\right) \mapsto \mathord{\text{tailVector}}\left(\pi, \mathord{\text{z.1}}, \mathord{\text{z.2}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(z : A \times \left(\mathord{\text{𝔰.κ}} \to A\right) \mapsto \mathord{\text{tailVector}}\left(\pi, \mathord{\text{z.1}}, \mathord{\text{z.2}}\right)\right)
$$

**Lean declaration (line 34)**

```lean
@[fun_prop] lemma continuous_tailVector : Continuous fun z : A × (𝔰.κ → A) ↦
  tailVector π z.1 z.2
```

## `HyperbolicBasis.eventually_mass_near_quadric_le`

> Slabs near the quadric h(e, e) = −N, N = ππ̄: for Φ ≥ 0 continuous of compact support and c
> > ∫Φ dδ_{−N}, all small measurable S have ∬_{y*y − ττ̄/N + N ∈ S} Φ(y − τz/N) dy dτ ≤
> md(π)·ν(δS)·c, ν on skew elements.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 40)**

```lean
lemma HyperbolicBasis.eventually_mass_near_quadric_le [IsHermUnit (latMiddleGram 𝔰 N).splitGram]
  (F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m) (hN : π * star ↑π = N) {Φ : _ → ℝ≥0} (hΦ :
  Continuous Φ) (cΦ : HasCompactSupport Φ) {c} (hc : ∫⁻ e, Φ e ∂F.floorQuadric 𝔰.top < c) : ∀ᶠ S in
  (𝓝 0).smallSets, MeasurableSet S → ∫⁻ τ, ∫⁻ y in {y | star y ⬝ᵥ y - ((π * star π)⁻¹ * τ * star τ -
  N) ∈ S}, Φ (tailVector π τ y) ≤ P.md π * P.skewMeasure {Γ | P.skewUnit⁻¹.1 * Γ ∈ S} * c := by
  filter_upwards [eventually_smallSets_forall.2
    (((continuous_sub_right N).const_mul skewUnit.1).tendsto' 0 _ (by simp [splitGram,
    latMiddleGram]) (eventually_comap.1 ((nhds_subtype ..).ge (((F.isDisintegration_floorVolume _
    rfl).continuousOn_lintegral hΦ cΦ).1.upperSemicontinuous _ _ hc))))] with S k mS
  grw [mul_right_comm, mul_assoc, ← measure_preimage_add_right _ (P.skewUnitMul _
    (star_mul_star π.1 π)), ← lintegral_indicator_const_le, ← lintegral_mono fun Γ ↦ ?_,
    ← (F.isDisintegration_floorVolume 𝔰.top (map_inclMatrix_eq_floorVolume (inr ∘
    inl))).lintegral_eq fun p ↦ S.indicator 1 (p.1 + N) * Φ p.2, lintegral_map,
    lintegral_eq_mul_lintegral_map ((P.map_mulVec_volume _ ((middleBaseChange 𝔰
    π).fromCols (fromRows 0 (-(π * star π)⁻¹.1 • 1))) _).trans _), lintegral_map,
    ENNReal.mul_inv_cancel_left, ← measurePreserving_sumElim.lintegral_comp, volume_eq_prod,
    lintegral_prod_symm, ← (volume_preserving_funUnique ..).symm.lintegral_comp] <;> try fun_prop
  simp (disch := measurability) only [← lintegral_indicator]
  gcongr with τ y; rw [(?_ : _ *ᵥ _ *ᵥ _ = tailVector π τ y)]
  any_goals simp +contextual [↓form_tailVector, tailVector, besselLatticeBasis, middleBaseChange,
    entrywise, apply_ite, ← mul_assoc, ENNReal.mul_inv_cancel, Set.indicator, sub_add, *]
  grind [skewUnit.mul_inv]
```

## `Level.congGroup`

> The principal congruence subgroup K(g) of the level: integral isometries congruent to 1
> modulo the unit g of F.

**Abbreviation**

define $\mathord{\text{Level.congGroup}}$ as $\mathord{\text{unitaryLevel}}\left(O, \mathord{\text{F.g}}, \mathord{\text{T.splitGram}}\right)$.

$$
\mathord{\text{Level.congGroup}} = \mathord{\text{unitaryLevel}}\left(O, \mathord{\text{F.g}}, \mathord{\text{T.splitGram}}\right)
$$

**Lean declaration (line 70)**

```lean
noncomputable abbrev Level.congGroup := unitaryLevel O F.g T.splitGram
```

## `IntegralPlace.IsLatticeLevel`

> F is the level of the lattice R^r: unimodular form, integral basis and g, box K, ball R^r,
> positions y⁻¹uy·K(g) with u in 𝖴, μH(K) = 1, θ(K) ≥ vol R^×, and an isotropic u with h(u, ·)
> the z-coordinate.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 75)**

```lean
structure IntegralPlace.IsLatticeLevel where
  integral_data : IsUnimodular R T.splitGram ∧ IsIntMatrix R F.basisMatrix ∧ F.g.1 ∈ R ∧
    star F.g.1 = F.g
  box_eq : volume P.intUnits ≤ F.θ F.boxSet ∧ F.boxSet = unitaryLevel R 1 T.splitGram ∧
    F.measureH F.boxSet = 1 ∧ F.𝔅 = intVectors P.R 𝔰.BesselIndex ∧ F.positions =
    {y⁻¹ * u * y | (y) (u ∈ T.besselU)} * F.congGroup
  exists_isotropic : ∃ u, star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧
    u (𝔰.besselFrame 𝔰.top) = 0
```

## `IntegralPlace.IsStdLevel`

> A lattice level with m+1 further hyperbolic pairs, ζ_R(m)^(ϱ+1) ≤ 1 + 2^(−ϱ−1), m < 9(ϱ+1)
> and 13(ϱ+1) ≤ |ι|, in a unimodular unitary group.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 86)**

```lean
class IntegralPlace.IsStdLevel (F : Level ι T (m + 1)) extends P.IsLatticeLevel F where
  zeta_rank : idealZeta P.R m ^ 𝔰.n ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n) ∧ m < 9 * 𝔰.n ∧ 13 * 𝔰.n ≤ card ι
  unimodular : ∃ ν : Measure T.G, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant
```

## `IntegralPlace.exists_isLatticeLevel`

> At a finite place, for self-conjugate N in R and a self-conjugate unit g of A lying in R,
> and |κ| = |ι| + 2m + 1, the form in the lattice basis has a lattice level
> `IntegralPlace.IsLatticeLevel` of modulus g.

**Lemma**

For any parameter $N$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right).\mathord{\text{splitGram}}\right)$ is available and $N$ belongs to $R$ and $\mathord{\text{star}}\left(N\right)$ equals $N$ (denoted by $\mathord{\text{hN}}$) and $\mathord{\text{g.1}}$ belongs to $R$ and $\mathord{\text{star}}\left(\mathord{\text{g.1}}\right)$ equals $g$ (denoted by $\mathord{\text{hg}}$) and $\mathord{\text{𝔰.k}}$ equals $\mathord{\text{card}}\left(\iota\right) + 2 \cdot m + 1$ (denoted by $\mathord{\text{hm}}$), There exists parameter of type $\mathord{\text{Level}}\left(\iota, \mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right), m\right)$ $F$ such that $\mathord{\text{P.IsLatticeLevel}}\left(F\right)$ holds and $\mathord{\text{F.g}}$ equals $g$.

$$
\begin{gathered}
\forall\, N,\; \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right).\mathord{\text{splitGram}}\right)\right],\; \mathord{\text{hN}} : N \in R \land \mathord{\text{star}}\left(N\right) = N,\; \mathord{\text{hg}} : \mathord{\text{g.1}} \in R \land \mathord{\text{star}}\left(\mathord{\text{g.1}}\right) = g,\; \mathord{\text{hm}} : \mathord{\text{𝔰.k}} = \mathord{\text{card}}\left(\iota\right) + 2 \cdot m + 1, \\
\exists\, F : \mathord{\text{Level}}\left(\iota, \mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right), m\right),\quad \mathord{\text{P.IsLatticeLevel}}\left(F\right) \land \mathord{\text{F.g}} = g
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma IntegralPlace.exists_isLatticeLevel {N} [IsHermUnit (latMiddleGram 𝔰 N).splitGram] (hN :
  N ∈ R ∧ star N = N) (hg : g.1 ∈ R ∧ star g.1 = g) (hm : 𝔰.k = card ι + 2 * m + 1) : ∃ F :
  Level ι (latMiddleGram 𝔰 N) m, P.IsLatticeLevel F ∧ F.g = g
```

## `gauge`

> The gauge of depth α, for a self-conjugate unit α of A lying in R: x has size j if α^j x ∈
> R, and Λ = 2/md(α).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 148)**

```lean
@[simp] noncomputable def gauge (α : Aˣ := 1) (hα : α.1 ∈ R := by simp)
    (sα : star α.1 = α := by simp [*] <;> ring) : Gauge F := by
  have l := by simpa using ENNReal.div_le_div_left (md_le_one α hα) 2
  obtain ⟨J, c, _, G, o⟩ := h.integral_data.1.isIntMatrix, le_two_of_pow_le_ofReal h.zeta_rank.1,
    h.zeta_rank, h.integral_data.2, one_le_two.trans l
  have L j : (md (α ^ j).1)⁻¹ ≤ (2 / P.md α) ^ j := by grw [← one_le_two]; simp [ENNReal.inv_pow]
  have Z {j n k} (e : j * n + 1 ≤ k) := (mul_le_mul' (c.trans l) (pow_le_pow_left' (L j) n)).trans
    ((pow_le_pow_right' o e).trans_eq' (by ring))
  refine' { ofSize j := {x | α ^ j * x ∈ R}, Λ := 2 / P.md α, .. }
  rotate_right
  simp_rw -zeta [closePairs, h.box_eq]
  rintro x hx _ ⟨_, ⟨y, u, hu, rfl⟩, k, hk, rfl⟩ v W
  have σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin (F.volumeExponent + (m + 5)) ≃ ι :=
    equivOfCardEq (by simp; lia)
  let N := (y * x⁻¹).1.1 * F.orthonormalPart
  obtain ⟨V, hV, z⟩ := valPair.exists_mul_clear_cols (v.fromRows
    (N ∘ inr ∘ inr ⊕ᵥ ((u⁻¹.1.1 - 1) * N) ∘ inl)) (.trans .inl σ.toEmbedding)
  let Y := V.1.submatrix id (σ ∘ inr)
  have w t (a : t ∈ intVectors R _) : Y *ᵥ t ∈ W := by
    have z a j := z a (σ (inr j)) (by simp)
    have r := hx.1.isIntMatrix_inv.mul (N :=
      F.orthonormalPart * Y) (by simp [mul_apply, G.1 _, Y, hV.isIntMatrix _])
    have : (u⁻¹.1.1 - 1) * N * Y = 0 := Matrix.ext (Sum.rec (z <| inr <| inr ·) fun i j ↦ by
      rw [Matrix.mul_assoc, mul_apply]
      simp [apply_inr_of_mem_besselU (inv_mem hu), -Subgroup.coe_inv, -InvMemClass.coe_inv,
        fun a ↦ show (N * Y) (eStar a) j = 0 from z (inr (inl a)) j])
    simp [N] at this
    simpa [*, W, ← smul_neg, (Matrix.ext (z <| inl ·) : v * Y = 0), -fromRows_mulVec] using!
      And.intro (r.mulVec a) (((inv_mem hk).2.mul r).neg.mulVec a)
  refine ⟨P.contentIndex 0 ∘ Yᴴ.mulVec, by fun_prop, fun u ↦ ⟨le_iInf (exists_content · |>.elim
    fun t ⟨r, a, b, f⟩ ↦ .trans_eq (ENNReal.inv_le_inv.2 (md_le_volume (u := star t) fun x k ↦
    ⟨_, w (x • star r) (by simp [k, a _]), by simp [← b, ← star_dotProduct_star, dotProduct_mulVec,
    star_vecMul, mul_comm]⟩)) (by simp [f])), le_iInf fun _ ↦ measure_mono fun c a i ↦ ?_⟩, fun j ↦
    (lintegral_contentIndex_pow_le c σ 0 _ hV ⟨rfl, card_fin _, by lia⟩).trans
    (Z (by simp; nlinarith))⟩
  have H {v w} (a : v ∈ intVectors R _) b : star v ⬝ᵥ T.splitGram *ᵥ w ∈ R :=
    sum_mem fun i _ ↦ mul_mem (isAdelic.1.1 (a i)) (J.mulVec b i)
  obtain ⟨_, ⟨a, b⟩, _, ⟨c, d⟩, e⟩ := a _ (w _ (single_mem_intVectors i))
  simpa [entrywise, mul_comm] using isAdelic.1.1
    ((e.trans (by simp [mulVec_sub, ← inverse_star_unit, G]; grind)).symm.subst
    (sub_mem (add_mem (H a d) (H b c)) (mul_mem G.2.1 (H b d))))
  exacts [(by grind [R.mul_mem · ·]), by simp_all [pow_succ'], ⟨by simp, by constructor
    <;> exact (by simpa [*] using isAdelic.1.1 ·)⟩, by simp [pow_mem hα], by simp_all
    [h.integral_data.1.isUnit_det_and_isIntMatrix_inv.2 _], (isCompact_O.preimage_smul <|
    α ^ ·), by lia, by simp [ENNReal.div_eq_top], by simp [*, G.1 _], by
    simp_all [h.box_eq, unitaryLevel, mem_intGL, -Sum.forall], by simp_all [h.box_eq], fun j u k ↦
    (L j).trans' (by simpa [mul_comm] using md_le_one (α ^ j * u) k),
    (L · |>.trans (by bound) |> (volume_setOf_mul_mem _).trans_le),
    fun σ _ j k n ↦ (quadricMeasure_cone_le c k _).trans (Z (by nlinarith))]
```

## `heisenbergMeasure_eq_floorModulus`

> For a standard level, a self-conjugate unit g in R, a < ϱ and a subgroup S of 𝒩_{<a}, the
> set S·K(g) has η_a-mass md(g)^(k + 1 + 2(ϱ − a − 1) + 1/2), the number `Level.floorModulus`.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 200)**

```lean
lemma heisenbergMeasure_eq_floorModulus (hg : g.1 ∈ R ∧ star g.1 = g) (a : Fin 𝔰.ϱ) {S} (hS : S ≤
  unipotentBelow a) : heisenbergMeasure a {y | ∃ u ∈ S,
  u * (y * 1) ∈ unitaryLevel R g T.splitGram} = F.floorModulus a g := by
  rw [heisenbergMeasure, dite_eq_left a.2, map_apply (by fun_prop)
    measurableSet_exists_mul_mem_level,
    (Set.ext fun p ↦ ?_ : _ ⁻¹' _ = Set.univ.pi (fun _ ↦ {x | g⁻¹.1 * x ∈ R}) ×ˢ _), prod_prod,
    skewMeasure_setOf_mul_mem g⁻¹ (by simp [← inverse_star_unit, *])]
  simp [volume_pi_pi, floorModulus, ↓card_succ_le_floorOf, ENNReal.inv_rpow]
  obtain ⟨w, e⟩ := MulAction.surjective g (inclMatrix A Subtype.val *ᵥ p.1)
  rw [Set.mem_prod, show p.1 ∈ _ ↔
    g⁻¹.1 • g • w ∈ intVectors R _ by simp [e, inclMatrix_val_mulVec, dite_mem, -inclMatrix]]
  refine ⟨fun ⟨u, b, k⟩ ↦ (h.gauge.mem_vecsOfSize_of_heisenbergElem (i := 0) ⟨u, hS b,
    (by simpa using! k.2 · _)⟩).elim ?_,
    (⟨1, S.one_mem, h.integral_data.1.mem_unitaryLevel hg.1 <| ·.elim ?_⟩)⟩ <;> simp +contextual
    (maxDischargeDepth := 19) [-Sum.forall, -sum_sum_type, TraceOne.heisenbergElem, eichlerMap,
    vecMulVec, Units.smul_def, ← mul_assoc, ↓← e, hg, mul_right_comm _ _ g.1, sub_eq_add_neg,
    add_mem_cancel_right, vecMul, mulVec, dotProduct, add_assoc, h.integral_data.1.isIntMatrix _]
```

## `ascConv_unitaryLevel`

**Lemma**

For any parameter $j$, assuming $\mathord{\text{g.1}}$ belongs to $R$ and $\mathord{\text{star}}\left(\mathord{\text{g.1}}\right)$ equals $g$ (denoted by $\mathord{\text{hg}}$), if $j$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$, then $\mathord{\text{ascConv}}\left(\mathord{\text{heisenbergMeasure}}, j, \mathord{\text{SetLike.coe}}\left(\mathord{\text{unitaryLevel}}\left(R, g, \mathord{\text{T.splitGram}}\right)\right)\right)$ equals $\prod_{l \in \mathord{\text{.range}}\left(j\right)} \mathord{\text{F.floorModulus}}\left(l, g\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \mathord{\text{g.1}} \in R \land \mathord{\text{star}}\left(\mathord{\text{g.1}}\right) = g,\; j, \\
j \le \mathord{\text{𝔰.ϱ}}\;\Longrightarrow \\
\mathord{\text{ascConv}}\left(\mathord{\text{heisenbergMeasure}}, j, \mathord{\text{SetLike.coe}}\left(\mathord{\text{unitaryLevel}}\left(R, g, \mathord{\text{T.splitGram}}\right)\right)\right) = \prod_{l \in \mathord{\text{.range}}\left(j\right)} \mathord{\text{F.floorModulus}}\left(l, g\right)
\end{gathered}
$$

**Lean declaration (line 218)**

```lean
lemma ascConv_unitaryLevel (hg : g.1 ∈ R ∧ star g.1 = g) j : j ≤ 𝔰.ϱ →
  ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel R g T.splitGram)) = ∏ l ∈ .range j,
  F.floorModulus l g
```

## `unfold_besselU`

This declaration is shown in the original Lean. Expected ), found ∗.

**Lean declaration (line 223)**

```lean
lemma unfold_besselU {c} {θ : Measure T.G} [SFinite θ] (hg : g.1 ∈ R ∧ star g.1 = g) :
    (ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ) {y | y * c ∈ unitaryLevel R g _} =
  (∏ l ∈ .range 𝔰.ϱ, F.floorModulus l g) * θ {y | ∃ u ∈ T.besselU, u * (y * c) ∈ unitaryLevel R g
  _} := by simp [↓ascConv_mconv_unfolding, unipotentBelow_eq_besselU, h.ascConv_unitaryLevel hg]
```

## `groupMeasure_boxSet_le`

> For a standard level F at a finite place, the group K of integral isometries has measure
> M(K) at most 1 + 2^(−(ϱ+1)).

**Lemma**

$\mathord{\text{F.groupMeasure}}\left(\mathord{\text{F.boxSet}}\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(1 + \left(2^{-1}\right)^{\mathord{\text{𝔰.n}}}\right)$.

$$
\mathord{\text{F.groupMeasure}}\left(\mathord{\text{F.boxSet}}\right) \le \mathord{\text{.ofReal}}\left(1 + \left(2^{-1}\right)^{\mathord{\text{𝔰.n}}}\right)
$$

**Lean declaration (line 230)**

```lean
lemma groupMeasure_boxSet_le : F.groupMeasure F.boxSet ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n)
```

## `le_stackMeasure_boxSet`

> For a standard level at a finite place with integers R and l + i = ϱ, the measure
> `Level.stackMeasure` l (i+2) of U(V_l) gives the group K of integral isometries mass at least
> vol(R^×)^(i+1).

**Lemma**

For any parameter $i$, $l$, assuming $l + i$ equals $\mathord{\text{𝔰.ϱ}}$ (denoted by $c$), $\mathord{\text{volume}}\left(\mathord{\text{P.intUnits}}\right)^{i + 1}$ is less than or equal to $\mathord{\text{F.stackMeasure}}\left(l, i + 2, \mathord{\text{F.boxSet}}\right)$.

$$
\begin{gathered}
\forall\, i, l,\; c : l + i = \mathord{\text{𝔰.ϱ}}, \\
\mathord{\text{volume}}\left(\mathord{\text{P.intUnits}}\right)^{i + 1} \le \mathord{\text{F.stackMeasure}}\left(l, i + 2, \mathord{\text{F.boxSet}}\right)
\end{gathered}
$$

**Lean declaration (line 240)**

```lean
lemma le_stackMeasure_boxSet i l (c : l + i = 𝔰.ϱ) : volume P.intUnits ^ (i + 1) ≤
  F.stackMeasure l (i + 2) F.boxSet
```

## `isHaarMeasure_groupMeasure`

**Typeclass instance**

provide an instance of $\mathord{\text{F.groupMeasure.IsHaarMeasure}}$.

$$
\mathord{\text{F.groupMeasure.IsHaarMeasure}}
$$

**Lean declaration (line 255)**

```lean
instance isHaarMeasure_groupMeasure : F.groupMeasure.IsHaarMeasure
```

## Lean context

```lean
open Filter Fintype Level MatMul Matrix MeasureTheory NNReal Place Pointwise SemilocalField Sum
  Topology MeasureTheory.Measure

attribute [local simp] HyperbolicBasis.floorBasis Finset.mul_sum IsIntMatrix mul_mem
  IntegralPlace.data_mem flatChart IsStarStable.star_mem Size.HasMatSize Size.vecsOfSize
  ascConv funext_iff inclMatrix intVectors ite_mem mul_add mul_assoc sub_mem sum_mem

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Fintype ι] {m : ℕ} {π : Aˣ} {N : A} [P : Place A] {t : A} {x : 𝔰.κ → A}

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in

attribute [-simp] splitGram_eq_ite_oppositeIndex

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {T :
  𝔰.Form A} [IsHermUnit T.splitGram] (F : Level ι T m)

variable {g : Aˣ} {F : Level ι T (m + 1)} [h : P.IsStdLevel F]

namespace IntegralPlace.IsStdLevel
```
