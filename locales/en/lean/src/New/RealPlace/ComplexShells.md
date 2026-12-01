# Mathematical notes on `ComplexShells.lean`

Source file `src/New/RealPlace/ComplexShells.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
> New.Filling.FillingData).
> 
> This file: Summing the local theorem over shells at C; explicit band bound for forms.

## `IsCutBessel`

> A pair (F₀, F) of a Bessel function and its cut satisfying `IsCutPair` b n, with numerical
> conditions: ρ a fixed power of b, |κ| = s + 3(ϱ+1) + 2, and lower bounds on ρ, s, |κ|, ϱ, b.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 18)**

```lean
structure IsCutBessel rep ρ s b F₀ n extends IsCutPair b n rep (·.rec F₀ F), RealPlaceSizes 𝔰 ρ s b
```

## `formConst`

> The number (vol U(k)/vol U(r))/(λ|I|)², with k, r the ranks of X₀ and the whole space, and λ
> = `RealPlaceSizes.haarRatio` the ratio of 𝖬 to the Haar measure of G₁.

**Definition**

define $\mathord{\text{formConst}}$ as $\frac{\frac{\mathord{\text{volU}}\left(\mathord{\text{𝔰.k}}\right)}{\mathord{\text{volU}}\left(\mathord{\text{𝔰.r}}\right)}}{\left(\mathord{\text{hF.haarRatio.toReal}} \cdot \mathord{\text{card}}\left(I\right)\right)^{2}}$.

$$
\mathord{\text{formConst}} = \frac{\frac{\mathord{\text{volU}}\left(\mathord{\text{𝔰.k}}\right)}{\mathord{\text{volU}}\left(\mathord{\text{𝔰.r}}\right)}}{\left(\mathord{\text{hF.haarRatio.toReal}} \cdot \mathord{\text{card}}\left(I\right)\right)^{2}}
$$

**Lean declaration (line 26)**

```lean
def formConst := volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2
```

## `isCut_complexLevel`

**Lemma**

$\mathord{\text{hF.complexLevel.IsCut}}\left(F\right)$ holds.

$$
\mathord{\text{hF.complexLevel.IsCut}}\left(F\right)
$$

**Lean declaration (line 28)**

```lean
lemma isCut_complexLevel : hF.complexLevel.IsCut F
```

## `volumeExponent_eq`

**Lemma**

$\mathord{\text{hF.complexLevel.volumeExponent}}$ equals $s$.

$$
\mathord{\text{hF.complexLevel.volumeExponent}} = s
$$

**Lean declaration (line 32)**

```lean
lemma volumeExponent_eq : hF.complexLevel.volumeExponent =
  s
```

## `exists_gauge_isHead`

> For F satisfying `IsCutBessel`, some L ≥ ρ makes p, q heads of length j for the gauge of size
> L, and L^K ≤ R^{(K+6)(2j+1)}·𝗁(p)𝗁(q), 𝗁 = `headWeight` K j, for every R ≥ ρ bounding all
> |p₁⋯p_l|, |q₁⋯q_l|, l ≤ j.

**Lemma**

For any parameter $j$, $p$, $q$, $K$, There exists parameter $L$ such that There exists an object such that $\rho$ is less than or equal to $L$ (denoted by $h$) and $\mathord{\text{hF.gauge}}\left(h\right).\mathord{\text{IsHead}}\left(j, p\right)$ holds and ($\mathord{\text{hF.gauge}}\left(h\right).\mathord{\text{IsHead}}\left(j, q\right)$ holds and (For any parameter $R$, if $R$ is greater than or equal to $\rho$ and (For any parameter $l$, if $l$ is less than or equal to $j$, then $\left\lVert \left(\prod_{a \in \mathord{\text{range}}\left(l\right)} p\left(a\right)\right).1 \right\rVert$ is less than or equal to $R$ and $\left\lVert \left(\prod_{a \in \mathord{\text{range}}\left(l\right)} q\left(a\right)\right).1 \right\rVert$ is less than or equal to $R$), then $L^{K}$ is less than or equal to $R^{\left(K + 6\right) \cdot \left(2 \cdot j + 1\right)} \cdot \left(\mathord{\text{headWeight}}\left(K, j, p\right) \cdot \mathord{\text{headWeight}}\left(K, j, q\right)\right)$)).

$$
\begin{gathered}
\forall\, j, p, q, K, \\
\exists\, L,\quad \exists\, h : \rho \le L,\quad \mathord{\text{hF.gauge}}\left(h\right).\mathord{\text{IsHead}}\left(j, p\right) \land \mathord{\text{hF.gauge}}\left(h\right).\mathord{\text{IsHead}}\left(j, q\right) \land \left(\forall\, R,\quad R \ge \rho \Longrightarrow \left(\forall\, l,\quad l \le j \Longrightarrow \left\lVert \left(\prod_{a \in \mathord{\text{range}}\left(l\right)} p\left(a\right)\right).1 \right\rVert \le R \land \left\lVert \left(\prod_{a \in \mathord{\text{range}}\left(l\right)} q\left(a\right)\right).1 \right\rVert \le R\right) \Longrightarrow L^{K} \le R^{\left(K + 6\right) \cdot \left(2 \cdot j + 1\right)} \cdot \left(\mathord{\text{headWeight}}\left(K, j, p\right) \cdot \mathord{\text{headWeight}}\left(K, j, q\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma exists_gauge_isHead j p q K : ∃ L, ∃ h : ρ ≤ L, (hF.gauge h).IsHead j p ∧ (hF.gauge h).IsHead
  j q ∧ ∀ R ≥ ρ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).1‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).1‖ ≤ R) →
  L ^ K ≤ R ^ ((K + 6) * (2 * j + 1)) * (headWeight K j p * headWeight K j q)
```

## `formConst_mul_lintegral_le`

> Let F be cut, j ≤ ϱ, p, q heads for L ≥ ρ, W Bessel, supported on points near at j, ‖W‖₂² ≤
> ε²|I|, ε ≥ 0, t ≥ 1, f ≤ `Level.formMajorant`, and f² ≤ (π^kρ^{24k}t^{−s})²`Gauge.selfNormProduct`
> if t > 1. Then `IsCutBessel.formConst`·κ_j∫ f d𝖬 ≤ ΘL^{10⁹(ϱ+1)⁴}ρ^{24k}t^{9.9·10⁶(ϱ+1)³−s}ε, with k
> = rank X₀, κ_j = `Level.headDensity`, Θ = `Shape.bandConst`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 56)**

```lean
lemma formConst_mul_lintegral_le [Nonempty I] (hW : Place.IsBessel W 1)
  (hε : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ .ofReal ε ^ 2 * card I) (ε0 : 0 ≤ ε) {hL : ρ ≤
  L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (hs : ∀ {y}, W y ≠ 0 →
  hF.complexLevel.IsNear j y) {f} (ht : 1 ≤ t) (hf : f ≤ hF.complexLevel.formMajorant j p q F W)
  (h : ∀ {x}, 1 < t → f x ^ 2 ≤ .ofReal ((π * ρ ^ 24) ^ 𝔰.k / t ^ s) ^ 2 *
  (hF.gauge hL).selfNormProduct j p q F W x) : ‖(hF.formConst : ℂ)‖ₑ * (hF.complexLevel.headDensity
  j p q * ∫⁻ x, f x ∂hF.complexLevel.groupMeasure) ≤ .ofReal (𝔰.bandConst * L ^ (10 ^ 9 * 𝔰.n ^ 4) *
  ρ ^ (24 * 𝔰.k) * t ^ (9900000 * 𝔰.n ^ 3) / t ^ s * ε) := by
  obtain ⟨⟨l, _, _⟩ : 2 ≤ L ∧ 1 ≤ ρ ∧ 1 ≤ L, c, _, ⟨_, _⟩, -, N, -⟩ := by bound [hF.ten_le],
    hF.isCut_complexLevel, one_le_two.trans two_le_pi, hF.haarRatio_spec
  let T i := t * L ^ (11 * 𝔰.n * i)
  have o i a b (h : a ≤ 11 * 𝔰.n * i * b := by lia) : L ^ a ≤ T i ^ b := by
    grw [h, pow_mul, ← one_mul (L ^ _), ht]
  have g i b := hL.trans (pow_one L ▸ o (.succ i) 1 (.succ b))
  grw [← mul_one (ENNReal.ofReal _), ← setLIntegral_univ, ← Set.iUnion_eq_univ_iff (f := fun i ↦
    (hF.gauge (g i (99 * 𝔰.ϱ + 98))).positionsOfSize).2 fun x ↦
    (pow_unbounded_of_one_lt _ (by linarith)).imp
    fun i e ↦ ⟨⟨⟩, fun _ _ ↦ (norm_apply_le_l2_opNorm ..).trans (e.le.trans ((o _ i _).trans_eq
    (pow_mul ..)))⟩, ← iUnion_disjointed, lintegral_iUnion_le, ← tsum_two_zpow_neg_add_one]
  simp [← ENNReal.tsum_mul_left, disjointed]; gcongr 1 with i; grw [lintegral_positions_le _ _ c hW
    hj hq (Θ := .ofReal ε * (hF.haarRatio * card I) ^ 2) ?_ sdiff_le (e := .ofReal
    ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / T i ^ s)) fun x m ↦ ?_]
  have := @toReal_ne_zero
  simp (disch := finiteness) [RealPlaceSizes.gauge, floorModulus, ← toReal_le_toReal,
    *, T, formConst, bandConst, volU, field,
    mul_pow, ← pow_mul, abs_of_nonneg, ENNReal.zpow_sub, ENNReal.zpow_neg]
  nth_grw 1 [tsub_le_self, l, l, hL, ← hF.mul_cube_lt_s]; ring_nf; gcongr <;> omega
  repeat grw [Level.pairingNorm, (ofReal_norm _).ge, norm_inner_le_norm]
  simp +contextual [mul_pow, lintegral_mul_const, N, hW.2, c.law, -upperMeasure, enorm_smul,
    ← ofReal_norm (wave _), hW.stronglyMeasurable.enorm.pow, c.stronglyMeasurable.enorm.pow]
  grw [hε, hF.lintegral_sq_cut_le]; ring_nf; rfl
  by_cases i = 0 ∧ 1 < t; grw [h] <;> bound
  grw [hf x, formMajorant_sq_le _ c hW hj hp ⟨⟩
    (by grw [hF.gauge.floorMassLe_one ⟨j, by lia⟩ hasFibreBound_floorQuadric ·, volume_le]) (σ :=
    volume (Metric.ball (0 : ℂ) (T i)⁻¹)) (by bound) hs fun z _ a b d ↦ ?_, hF.volumeExponent_eq]
  gcongr; simp (disch := finiteness) [RealPlaceSizes.gauge,
    ← toReal_le_toReal]; ring_nf; gcongr <;> grind [RealPlaceSizes]
  cases i; simp_all [T, ht.antisymm', ← NNReal.coe_lt_one, not_lt_of_ge]
  contrapose m
  simpa using fun _ ↦ ⟨_, le_rfl, ⟨⟩, by simpa [RealPlaceSizes.gauge, HasMatSize] using!
    ((hF.gauge (g _ 0)).hasMatSize_sub_one_of_floorValues _ hj hp hq (by
    simpa [RealPlaceSizes.gauge] using fun _ _ ↦
      (o _ _ 1).trans') ((c.2 (by aesop)).imp fun u ⟨h, j⟩ ↦ ⟨h, (c.2 (by aesop)).imp fun v ⟨k, l⟩ ↦
    ⟨k, j, l, by simpa using (hasMatSize_box _ l).sub (hasMatSize_box _ j)⟩⟩)
    b d fun a h ↦ (Set.not_subset.1 (m ⟨a, h, measure_mono ·⟩)).elim fun c ⟨d, r⟩ ↦ ⟨.mk0 c
    (r <| by simp [·]; bound), d, by simp [RealPlaceSizes.gauge] at r ⊢; grw [← r, inv_inv]⟩)⟩
```

## `lintegral_formMajorant_ne_top`

> If F satisfies `IsCutBessel`, j ≤ ϱ and p, q are sequences in ℂ^×, the majorant 𝓘_j⁺
> (`Level.formMajorant`, both functions equal to F) has finite integral over G₁ for the measure 𝖬
> of the level.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 106)**

```lean
lemma lintegral_formMajorant_ne_top [Nonempty I] : ∫⁻ x, hF.complexLevel.formMajorant j p q F F x
  ∂hF.complexLevel.groupMeasure ≠ ∞ := (hF.exists_gauge_isHead j p q 0).elim fun _ ⟨_, a, b, _⟩ z ↦
  (z ▸ hF.formConst_mul_lintegral_le hj hF.isCut_complexLevel.1 (by simp [hF.lintegral_sq_cut_le])
  zero_le_one a b hF.isCut_complexLevel.isNear_of_ne_zero le_rfl le_rfl (by simp)).not_gt
  (by simp [headDensity, formConst, prod_eq_zero_iff, toReal_ne_zero, ne_of_gt, haarRatio_spec])
```

## `norm_floorForm_le`

> For a cut F, j ≤ ϱ, |ω| ≤ 1: if `Level.formModulus`² ≤ (π/|y|)^{2(k−1)}·`Gauge.selfNormProduct`
> at all positions in every gauge with head p, then |`IsCutBessel.formConst`·𝓘_j(p, q; ω)| ≤ Θ
> b^{2000n⁹} ℓ_{k−n⁷}(1/|y|) 𝗁(p)𝗁(q), with ℓ = `dampedPower`, 𝗁 = `headWeight` n⁶ j, n = ϱ+1.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 115)**

```lean
lemma norm_floorForm_le [Nonempty I]
    (y : ℂˣ) {ω} (hω : ∀ x, ‖ω x‖ ≤ 1) (h : ∀ Γ : Gauge hF.complexLevel,
  Γ.IsHead j p → ∀ {x}, hF.complexLevel.formModulus j p q F x ω ^ 2 ≤
  (complexPlace.c / complexPlace.md y) ^ card {i // i ≠ 𝔰.k₀} * Γ.selfNormProduct j p q F F x) :
  ‖hF.formConst * hF.complexLevel.floorForm j p q F ω‖ ≤ 𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) *
  dampedPower (𝔰.k - 𝔰.n ^ 7) ‖y.1‖⁻¹ * (headWeight (𝔰.n ^ 6) j p * headWeight (𝔰.n ^ 6) j q) := by
  obtain ⟨⟨_, _, hp, hq, Z⟩, c, _, _, _, ⟨_, N⟩, K, k⟩ := hF.exists_gauge_isHead j p q (𝔰.n ^ 6),
    hF.isCut_complexLevel, hF.ten_le, y.norm_pos, hF.two_le_b,
    exists_add_of_le hF.ten_pow_le_varrho, exists_add_of_le hF.pow_seven_le_k
  grw [← ofReal_le_ofReal_iff, ofReal_norm, enorm_mul, enorm_floorForm_le]
  obtain z | Z := not_or_of_imp (Z (ρ ^ (9 * 𝔰.n)) (by bound))
  have := (formMajorant_sq_le _ c c.1 hj hp (x := ·) ⟨⟩ (σ := 0) (by tauto) le_top
    c.isNear_of_ne_zero fun _ _ _ u v ↦ z.elim fun l m ↦ ⟨minors_mem_ofSize hF.gauge.hasMatSize_box
    hj u (c.isNear_of_ne_zero (by aesop)).choose_spec l m, minors_mem_ofSize hF.gauge.hasMatSize_box
    hj v (c.isNear_of_ne_zero (by aesop)).choose_spec l m⟩)
  simp_all [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero,
    (c.formModulus_le_formMajorant _).antisymm]
  let t := 1 ⊔ ρ ^ 24 * ‖y.1‖
  grw [hF.formConst_mul_lintegral_le hj c.1 (by simp [hF.lintegral_sq_cut_le]) zero_le_one hp hq
    c.isNear_of_ne_zero le_sup_left (fun _ ↦ c.formModulus_le_formMajorant hω) fun m ↦ ?_,
    (?_ : _ * _ ≤ 𝔰.n ^ 6), Z, ← (?_ : 9900000 * 𝔰.n ^ 3 + (K + 6) ≤ s), hj, dampedPower, k,
    ← (by simp [field, t] : ρ ^ 24 / t ≤ _⁻¹), ← (by simp [field, t]; bound : t⁻¹ ≤ 1 ⊓ _)]
  gcongr 1; simp [field, pow_add, div_pow, hF.rho_eq]; ring_nf
  simp [mul_assoc, ← pow_add]; gcongr
  any_goals first | clear Z; delta headWeight dampedPower bandConst volU; positivity
                  | rw [hF.k_eq, Shape.n, N] at *; lia | bound
  grw [h _ hp, hF.volumeExponent_eq.ge.trans tsub_le_self, max_eq_right (by grind)]
  gcongr 1
  simp (disch := finiteness) [← ofReal_norm, ← toReal_le_toReal, div_pow, field]
  ring_nf; repeat bound [two_le_pi]
```

## Lean context

```lean
noncomputable section

open MeasureTheory Size Fintype Real Level Shape ENNReal Finset Gauge RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] (F : C(𝔰.G₁, EuclideanSpace ℂ I))
  {p q : ℕ → ℂˣ} {ρ L t ε b : ℝ} {rep F₀ n W}

namespace IsCutBessel

variable {F} (hF : IsCutBessel F rep ρ s b F₀ n) (hj : j ≤ 𝔰.ϱ)

include hj
```
