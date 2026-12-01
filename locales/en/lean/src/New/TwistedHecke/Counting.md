# Mathematical notes on `Counting.lean`

Source file `src/New/TwistedHecke/Counting.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Dimension bounds mod p from flags and a cone volume. For the elementary divisor bound, counting
> flags against the volume of a cyclic interlacing cone shows that, mod p, forms whose exponents
> nearly obey the Frobenius inequalities in all Levi frames fill at most about one part in the Hecke
> operator's degree, and that forms its scaling makes divisible in all frames are rare. Volumes of
> interlacing regions, Frobenius amplification and counting by leading terms along flags are known.
> Related work: Forrester–Zhang, Corank-1 projections and the randomised Horn problem, 2021 (after
> Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over finite fields, Sém. Bourbaki
> 430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities, 1996.
> 
> This file: Flag count; amplification bounds dimension of conditioned forms by flags times lattice
> points. Parahoric index times dim `TwistingData.excessCond` is at most (1+κ)m^N; size conditions.
> Forms deep in all frames are rare: their mean depth is small.

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{Finite}}\left(\mathord{\text{IsLocalRing.ResidueField}}\left(W\right)\right)$ is available, parameter $\tau$, provide an instance of $\mathord{@}\mathord{\text{parahoric}}\left(k, W, \mathord{\text{\_}}, \mathord{\text{\_}}, \tau\right).\mathord{\text{FiniteIndex}}$.

$$
\mathord{@}\mathord{\text{parahoric}}\left(k, W, \mathord{\text{\_}}, \mathord{\text{\_}}, \tau\right).\mathord{\text{FiniteIndex}}
$$

**Lean declaration (line 24)**

```lean
instance [Finite (IsLocalRing.ResidueField W)] (τ) :
    (@parahoric k W _ _ τ).FiniteIndex
```

## `index_borel_le`

> For a finite field K with q elements, the index of the lower triangular subgroup in GL_k(K),
> the number of full flags, is at most ∏_{l=1}^{k} (q^l − 1)/(q − 1).

**Lemma**

assuming an instance of $\mathord{\text{Finite}}\left(K\right)$ is available, $\mathord{\text{parabolic}}\left(\left(R := K\right), \mathord{\text{OrderDual.toDual}} \circ \mathord{@}\mathord{\text{Fin.val}}\left(k\right)\right).\mathord{\text{index}}$ is less than or equal to $\prod_{l : \mathord{\text{Fin}}\left(k\right)} \frac{\left(\mathord{\text{Nat.card}}\left(K\right) : \mathbb{R}\right)^{\mathord{\text{l.1}} + 1} - 1}{\mathord{\text{Nat.card}}\left(K\right) - 1}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(K\right)\right], \\
\mathord{\text{parabolic}}\left(\left(R := K\right), \mathord{\text{OrderDual.toDual}} \circ \mathord{@}\mathord{\text{Fin.val}}\left(k\right)\right).\mathord{\text{index}} \le \prod_{l : \mathord{\text{Fin}}\left(k\right)} \frac{\left(\mathord{\text{Nat.card}}\left(K\right) : \mathbb{R}\right)^{\mathord{\text{l.1}} + 1} - 1}{\mathord{\text{Nat.card}}\left(K\right) - 1}
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma index_borel_le [Finite K] : (parabolic (R := K) (OrderDual.toDual ∘ @Fin.val k)).index ≤ ∏ l :
    Fin k, ((Nat.card K : ℝ) ^ (l.1 + 1) - 1) / (Nat.card K - 1)
```

## `TwistingData.excessCone`

> The real vectors β whose excess `TwistingData.excessWeight` i b (b+1) is, for all letters i, at
> most h if b + 1 = a and at most 0 otherwise.

This declaration is shown in the original Lean. Expected }, found ⬝.

**Lean declaration (line 43)**

```lean
def TwistingData.excessCone (h : ℝ) :=
  {β | ∀ i (b b' : Fin k), b.1 + 1 = b' → T.excessWeight i b b' ⬝ᵥ β ≤ ite (b' = a) h 0}
```

## `TwistingData.finrank_excessCond_le_volume`

> For K of characteristic p, a' = a + 1: dim `TwistingData.excessCond` n a a' 0 h ≤ [L : ℐ ∩
> L]·vol(`TwistingData.excessCone` a' (h + N(k+1)) ∩ Σ), L the block diagonal group (blocks a', k −
> a'), ℐ the lower Iwahori subgroup, Σ = `slab` of degrees in [n+k, n+k+1].

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 49)**

```lean
lemma TwistingData.finrank_excessCond_le_volume [CharP K T.p] (ha : a.1 + 1 = a') n h :
    finrank K (T.excessCond n a a' ⊥ h) ≤ (parahoric W (↑)).relIndex (levi W (twoBlock k a')) *
  volume.real (T.excessCone a' (h + N * (k + 1)) ∩ slab k fun _ ↦ n + k + 1) := by
  -- the set is convex, so its points over `m ^ (k N)` tend to its volume; take `m = q ^ t`
  refine ge_of_tendsto_of_frequently (.const_mul _ (tendsto_card_div_pow_atTop_volume _ ?B (by
    unfold excessCone slab dotProduct; measurability) (Convex.addHaar_frontier _
    (by exact fun _ ⟨X, _, A⟩
    _ ⟨Y, _, B⟩ _ _ s t e ↦ ⟨fun _ _ _ _ ↦ by simp; grw [X .., Y ..] <;> simp [↓← add_mul, *],
    by positivity, fun j ↦ by simpa [univ.mul_sum] using convex_Icc _ _ (A j) (B j) s t e⟩))))
    (frequently_atTop'.2 fun t ↦ let m := T.q ^ t; ⟨m, t.lt_pow_self (mod_cast T.one_lt_q), ?_⟩)
  apply isBounded_inter_slab
  obtain ⟨_, _, p0, R, hR, h1⟩ := T.finite_residueField, Fact.mk T.prime, CharP.cast_eq_zero K _,
    ((parahoric W (↑)).subgroupOf (levi W (twoBlock k a'))).exists_isComplement_right 1
  set Λ := @Inter.inter ..
  obtain ⟨m1, _, _⟩ := NeZero.pos m, hR.finite_right.fintype, ((ZSpan.setFinite_inter _ ?B).subset
    (inf_le_inf_left _ (ZSpan.smul _ (NeZero.ne _)).le) : Λ.Finite).fintype
  field_simp
  norm_cast
  -- `p F = ∑ F_u (x ^ m) x ^ γ u`, `γ u ≡ u` modulo `m` of degree in `[k m, (k + 1) m)`
  let γ (u : _ × ZMod N → Fin m) := equivFunOnFinite.symm fun x ↦
    u x + m * ite (x.1 = a) (k - (∑ b, (u (b, x.2)).1) / m) 0
  let p := ∑ u, .mulRight K (monomial (γ u) 1) ∘ₗ (expand m).toLinearMap ∘ₗ polyOfCoeffs ∘ₗ
    (T.excessCond n a a' ⊥ h).subtype ∘ₗ .proj u
  -- `p F` is determined by its coefficients at these exponents, one translate per flag
  convert (LinearMap.pi fun x : R × Λ ↦ lcoeff K (equivFunOnFinite.symm (⌊x.2.1 · * m⌋₊)) ∘ₗ
    (T.polyAction x.1).toLinearMap ∘ₗ p).finrank_le_finrank_of_injective (.of_ker _ fun F f0 ↦ ?_)
  iterate 2 simp [relIndex, ← hR.card_right, mul_comm]
  ext u β; by_contra
  -- a monomial of least weight among the translates
  let w (x : Fin k × _) : ℝ := ite (T.isEven x.2) x.1 (-x.1)
  have ⟨⟨x, α⟩, hα, H⟩ := (univ.sigma fun x : R ↦ (T.polyAction x (p F)).support).exists_min_image
    (weight w ·.2) ⟨⟨⟨1, h1⟩, m • exponentOf β + γ u⟩, by
    simp [p, polyOfCoeffs, coeff_sum]
    rw [Fintype.sum_eq_single u fun v n ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun e ↦ n (by
    ext x; simpa [γ, mod_eq_of_lt, -mul_ite] using congr($e x % m))]; simpa [m1.ne']⟩
  refine absurd (congrFun f0 ⟨x, (α · / m), ?_, BoxIntegral.unitPartition.mem_smul_span_iff.2
    (⟨α ·, by simp [field]⟩)⟩) (by simpa using hα); clear f0
  -- its exponent is `m δ + ε`, with `δ` in a translate of some `F_u`, `ε` of the degrees of `γ u`
  obtain ⟨u, δ, ⟨ε, ⟨⟩⟩, hu, hv⟩ := by
    simp [p, ← AlgHom.mul_apply, (algHom_ext
      (by simp [m, ↓← pow_mul, polyAction_X, sum_pow_char_pow, mul_pow, ← C_pow, letterMatrix,
      ← (by simpa [← pow_mul, p0] using T.frobenius_pow_congr (N * t))]) : Commute (T.polyAction _)
      (expand m)), (expand m).mul_apply, polyAction_polyOfCoeffs, monomial_eq, polyAction_X] at hα
    simp [coeff_sum, polyOfCoeffs, univ.sum_mul, ← sum_prod_type'] at hα
    simpa [coeff_monomial_mul', le_iff_exists_add] using exists_ne_zero_of_sum_ne_zero hα
  have he s : ∑ b, ε (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
    apply IsWeightedHomogeneous.prod _ _ _ fun j _ ↦ .pow (.sum _ _ (ite (j.2 = s) 1 0) fun b _ ↦
      (isWeightedHomogeneous_X K (if ·.2 = s then 1 else 0) (b, _)).C_mul (T.letterMatrix _ x b _))
      _ at hv
    simp [γ, weight_eq_sum, sum_prod_type, Nat.mul_sub] at hv
    grind [(by grw [Fin.is_le']; simp : ∑ b, (u (b, s)).1 ≤ k * m), mul_div_self_eq_mod_sub_self,
      mod_lt (∑ b, (u (b, s)).1) m1]
  refine ⟨fun i b b' e ↦ ?_, fun _ ↦ by positivity, fun s ↦ by simp [← univ.mul_sum, exponentOf,
    field, ← cast_sum, ← degree_eq_sum, Monomials.degree_eq, ← sum_div]; norm_cast; grind [he s]⟩
  simp_rw [dotProduct, mul_div, ← sum_div, ← nsmul_eq_mul', ← weight_eq_sum, field, mul_ite_zero]
  split
  grw [map_add, map_nsmul, (by omega : b = a), ‹b' = _›, not_lt.1 (hu <| (F u).2 _ x.1.2 δ ⟨i, ·⟩),
    weight_eq_sum, T.excessWeight_mem_Icc.2, ← univ.sum_smul, sum_prod_type_right,
    (he _).2]; simp [field]
  -- the root lemma at the other roots
  apply T.root_lemma i _ _ w 0 (fun g hg ↦ (hR.2 (⟨g, hg⟩⁻¹ * x)).elim fun b hb ↦
    Set.mem_of_eq_of_mem (by simpa using congr(T.polyAction ($hb.symm).1 (p F)))
    (aeval_sub_mem_of_gaussFiltration _ _ (mem_adicFiltration_of_nonpos <| by
    simpa using H ⟨_, ·⟩) fun y ↦ by simpa [polyAction_X, C_mul_X_eq_monomial] using
    (sum_mem fun i _ ↦ monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos (by
    unfold w; split <;> simpa [weight_single, *] using (T.p_dvd_letterMatrix_of_mem_parahoric y.2
      b.1.2 i _).mt)))).1) <;> grind [w_sq, dvd_def, twoBlock, rootVar, congr(($e : ℝ))]
```

## `TwistingData.excessWeight_dotProduct_permStep`

> For β = `permStep` ν (signs by the parity of the letter, trivial permutations), the excess
> `TwistingData.excessWeight` i a a' of β equals (1 − 1/q)·(β(u) − (ν(a,i) − ν(a',i))), where
> u = `TwistingData.rootVar` a a' i.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 120)**

```lean
lemma TwistingData.excessWeight_dotProduct_permStep i ν :
  T.excessWeight i a a' ⬝ᵥ permStep T.isEven T.P 1 ν = (1 - 1 / T.q) *
  (permStep T.isEven T.P 1 ν (T.rootVar a a' i) - (ν (a, i) - ν (a', i))) := by
  let F s := T.P ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / T.q
  rw [dotProduct, sum_prod_type_right, ← add_sub_cancel_right (∑ _, _), ← sum_add_distrib,
    ← (Equiv.subRight 1).sum_comp F, ← sum_sub_distrib, Fintype.sum_eq_single i] <;> intros <;>
    by_cases T.isEven ‹_› <;> simp [F, excessWeight, ↓one_add_val_sub_one_sub, rootVar,
    division_def, sub_mul, *] <;> field [T.prime.ne_zero]
```

## `TwistingData.exists_mem_excessCone_mem_Icc`

> For a' = a + 1 there is a vector σ in `TwistingData.excessCone` a' (−1) with all coordinates in
> [0, P^{3a'}].

**Lemma**

assuming $\mathord{\text{a.1}} + 1$ equals $a'$ (denoted by $\mathord{\text{ha}}$), There exists parameter $\sigma$ such that $\sigma$ belongs to $\mathord{\text{T.excessCone}}\left(a', -1\right)$ and $\sigma$ belongs to $\mathord{\text{Set.Icc}}\left(0, \mathord{\text{\_}} \mapsto \left(\mathord{\text{T.P}}^{3 \cdot \mathord{\text{a'.1}}} : \mathbb{R}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ha}} : \mathord{\text{a.1}} + 1 = a', \\
\exists\, \sigma,\quad \sigma \in \mathord{\text{T.excessCone}}\left(a', -1\right) \land \sigma \in \mathord{\text{Set.Icc}}\left(0, \mathord{\text{\_}} \mapsto \left(\mathord{\text{T.P}}^{3 \cdot \mathord{\text{a'.1}}} : \mathbb{R}\right)\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma TwistingData.exists_mem_excessCone_mem_Icc (ha : a.1 + 1 = a') :
    ∃ σ ∈ T.excessCone a' (-1), σ ∈ Set.Icc 0 fun _ ↦ (T.P ^ (3 * a'.1) : ℝ)
```

## `volume_sum_mem_Icc_le`

> For d ≤ D, the set of y ≥ 0 in ℝ^{n+1} with coordinate sum in [d − 1, d] has volume at most
> |D^n/n!|.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 149)**

```lean
lemma volume_sum_mem_Icc_le {n} {d D : ℝ} (hd : d ≤ D) : volume
    {y : Fin n.succ → ℝ | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Set.Icc (d - 1) d} ≤ ‖D ^ n / n !‖ₑ := by
  cases n
  grw [measure_mono, volume_pi_pi ![Set.Icc (d - 1) d]] <;> simp [Set.pi]
  grw [← (volume_preserving_piFinSuccAbove _ 0).symm.measure_preimage_equiv, volume_eq_prod,
    prod_apply_le (by measurability), ← setLIntegral_eq_of_support_subset (s := .uIcc D 0) fun x
    h ↦ (nonempty_of_measure_ne_zero h).elim _, ← setLIntegral_congr uIoc_ae_eq_interval,
    lintegral_mono ((measure_mono _).trans <| volume_sum_mem_Icc_le <| sub_le_sub_right hd ·),
    ← ofReal_integral_norm_eq_lintegral_enorm (Continuous.integrableOn_uIoc (by fun_prop))] <;> simp
    [← ofReal_norm, integral_div, abs_sub_comm D, integral_pow_abs_sub_uIoc,
    @Fin.forall_fin_succ (succ _), factorial] <;> grind [Finset.sum_nonneg, Set.mem_uIcc]
```

## `HeckeSizes`

> Size conditions, with c = 2k(k+1)dN²+2: 0 < 2r ≤ k, κ ≤ 1 ≤ y, 2ℓ = N, Nnk(ℓ+2)+n+k < P^ℓ,
> 6c+2 ≤ y, 2(N+2)k/y ≤ κ, (y+N(k+1))kP^{3r}+k+2 ≤ n/y, Nn(P^{−2r}+r²/(kP)) ≤ z.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 163)**

```lean
def HeckeSizes (P d N k n r ℓ : ℕ) (κ y z : ℝ) := 0 < r ∧ 2 * r ≤ k ∧ κ ≤ 1 ∧ 1 ≤ y ∧ ℓ + ℓ = N ∧
  N * (n * (k * (ℓ + 2))) + n + k < P ^ ℓ ∧ 6 * (2 * ((k + k ^ 2) * (d * N) * N) + 2 :) + 2 ≤
  y ∧ 2 * (N + 2) * k / y ≤ κ ∧ (y + N * (k + 1)) * k * P ^ (3 * r) + k + 2 ≤ y⁻¹ * n ∧ N * n *
  (1 / P ^ (2 * r) + r ^ 2 / (k * P)) ≤ z
```

## `TwistingData.index_mul_finrank_excessCond_le`

> Let K have characteristic p, a' = a + 1, and assume `HeckeSizes` with r = a', y = h. Then
> [GL_k(W) : 𝒫]·dim `TwistingData.excessCond` n a a' ⊥ h ≤ (1 + κ)·m^N, where 𝒫 is the parahoric of
> `twoBlock` a' and m counts degree-n monomials in k variables.
> 
> Dimension bounds mod p from flags and a cone volume.

**Lemma**

For any parameter $n$, $\mathord{\text{ℓ}}$, $h$, $\kappa$, $z$, parameter of type $\mathord{\text{HeckeSizes}}\left(\mathord{\text{T.P}}, \mathord{\text{T.o₀}}, N, k, n, a', \mathord{\text{ℓ}}, \kappa, h, z\right)$ $\mathord{\text{big}}$, assuming an instance of $\mathord{\text{CharP}}\left(K, \mathord{\text{T.p}}\right)$ is available and $\mathord{\text{a.1}} + 1$ equals $a'$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{parahoric}}\left(W, \mathord{\text{twoBlock}}\left(k, a'\right)\right).\mathord{\text{index}} \cdot \mathord{\text{finrank}}\left(K, \mathord{\text{T.excessCond}}\left(n, a, a', \bot, h\right)\right)$ is less than or equal to $\left(1 + \kappa\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Monomials}}\left(\mathord{\text{Fin}}\left(k\right), n\right)\right)^{N}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CharP}}\left(K, \mathord{\text{T.p}}\right)\right],\; \mathord{\text{ha}} : \mathord{\text{a.1}} + 1 = a',\; n, \mathord{\text{ℓ}}, h, \kappa, z,\; \mathord{\text{big}} : \mathord{\text{HeckeSizes}}\left(\mathord{\text{T.P}}, \mathord{\text{T.o₀}}, N, k, n, a', \mathord{\text{ℓ}}, \kappa, h, z\right), \\
\mathord{\text{parahoric}}\left(W, \mathord{\text{twoBlock}}\left(k, a'\right)\right).\mathord{\text{index}} \cdot \mathord{\text{finrank}}\left(K, \mathord{\text{T.excessCond}}\left(n, a, a', \bot, h\right)\right) \le \left(1 + \kappa\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Monomials}}\left(\mathord{\text{Fin}}\left(k\right), n\right)\right)^{N}
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma TwistingData.index_mul_finrank_excessCond_le [CharP K T.p] (ha : a.1 + 1 = a') {n ℓ h κ z}
  (big : HeckeSizes T.P T.o₀ N k n a' ℓ κ h z) : (parahoric W (twoBlock k a')).index * finrank K
  (T.excessCond n a a' ⊥ h) ≤ (1 + κ) * Fintype.card (Monomials (Fin k) n) ^ N
```

## `TwistingData.sum_finrank_deepForms_le`

> Let K have characteristic p and assume `HeckeSizes`. Then for every M, ∑_{d<M} dim
> V_d ≤ (1 + z)·m^N, where V_d = `TwistingData.deepForms` n r d and m is the number of monomials of
> degree n in k variables.
> 
> Dimension bounds mod p from flags and a cone volume.

**Lemma**

For any parameter $n$, $r$, $\mathord{\text{ℓ}}$, $\kappa$, $h$, $z$, parameter of type $\mathord{\text{HeckeSizes}}\left(\mathord{\text{T.P}}, \mathord{\text{T.o₀}}, N, k, n, r, \mathord{\text{ℓ}}, \kappa, h, z\right)$ $\mathord{\text{big}}$, parameter $M$, assuming an instance of $\mathord{\text{CharP}}\left(K, \mathord{\text{T.p}}\right)$ is available, $\left(\sum_{d \in \mathord{\text{range}}\left(M\right)} \mathord{\text{finrank}}\left(K, \mathord{\text{T.deepForms}}\left(k, n, r, d\right)\right) : \mathbb{R}\right)$ is less than or equal to $\left(1 + z\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Monomials}}\left(\mathord{\text{Fin}}\left(k\right), n\right)\right)^{N}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CharP}}\left(K, \mathord{\text{T.p}}\right)\right],\; n, r, \mathord{\text{ℓ}}, \kappa, h, z,\; \mathord{\text{big}} : \mathord{\text{HeckeSizes}}\left(\mathord{\text{T.P}}, \mathord{\text{T.o₀}}, N, k, n, r, \mathord{\text{ℓ}}, \kappa, h, z\right),\; M, \\
\left(\sum_{d \in \mathord{\text{range}}\left(M\right)} \mathord{\text{finrank}}\left(K, \mathord{\text{T.deepForms}}\left(k, n, r, d\right)\right) : \mathbb{R}\right) \le \left(1 + z\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Monomials}}\left(\mathord{\text{Fin}}\left(k\right), n\right)\right)^{N}
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma TwistingData.sum_finrank_deepForms_le [CharP K T.p] {n r ℓ κ h z} (big :
  HeckeSizes T.P T.o₀ N k n r ℓ κ h z) M : (∑ d ∈ range M, finrank K (T.deepForms k n r d) : ℝ) ≤
  (1 + z) * Fintype.card (Monomials (Fin k) n) ^ N
```

## Lean context

```lean
open Module Nat Subgroup Filter Finset Finsupp Fintype Matrix MeasureTheory MvPolynomial Real
  MeasureTheory.Measure

variable {N k W K} [NeZero N] [CommRing W] [IsLocalRing W] [Field K] (T :
  TwistingData N W K) {a a' : Fin k}

variable (a) in
```
