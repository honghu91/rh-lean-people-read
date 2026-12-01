# Mathematical notes on `Moments.lean`

Source file `src/New/Filling/Moments.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Second moment of the Poincaré series with constant one. For the normalised Poincaré series P on
> columns, the mean over level translates s of the squared Hilbert–Schmidt norm of P*sP is at most
> nearly (columns)²/(expected rows), bad types carry little of P, and a variance inequality turns this
> into large rank of some translate modulo any subspace of the rows. In rank one, Poisson summation on
> a product of two Kloosterman sides with a sharp diagonal term is known. Related work: Herman, Beyond
> endoscopy for the Rankin–Selberg L-function, 2011; Iwaniec–Li, The orthogonality of Hecke
> eigenvalues, 2007; Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.
> 
> Phase sums are sharply dominated by local Bessel kernels. In the unfolded second moment of the
> Poincaré series, the summed main terms are dominated by the quadratic form of a positive kernel of
> local Bessel (orbital) integrals at a finite set of primes, with a constant near 1. With the sieve
> this bounds the main term sharply. Literature: Kloosterman sums as local orbital integrals, normal
> forms for Bessel double cosets and Siegel's formula are known. Related work: Jacquet–Ye, Germs of
> Kloosterman integrals for GL(3), 1999; Y. Liu, Relative trace formulae toward Bessel and
> Fourier–Jacobi periods, 2014; Siegel, Über die analytische Theorie der quadratischen Formen, 1935.
> 
> Part of: Translates of the columns fill the rows (see New.Filling.FillingTheorem).
> 
> Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).
> 
> This file: Trace of a small central projection on the Bessel-subgroup terms is small. Sharp bound
> for the second moment over elements fixing vectors with unit minors. Moment bounds for the Poincaré
> series and spread of translates modulo any subspace.

## `re_trace_besselS_le`

> Let x be a central idempotent of ℂ[𝖦_i] with Re x(1) ≤ b⁻⁸/2. Then Re ∑_s x(s)·ν⁻¹∑_c tr
> A_S(c,s⁻¹,c) ≤ b⁻⁴D_c, where A_S sums the amplitudes of terms in the Bessel subgroup.

**Lemma**

For any parameter $\mathord{\text{𝔰}}$, parameter of type $\mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right)$ $S$, parameter $i$, $x$, parameter of type $\mathord{\text{IsCentralProj}}\left(x\right)$ $\mathord{\text{hx}}$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{S.IsAdmissible}}$ is available and $\mathord{\text{x.coeff}}\left(1\right).\mathord{\text{re}}$ is less than or equal to $\frac{\left(\mathord{\text{S.b}}^{8}\right)^{-1}}{2}$ (denoted by $b$), $\left(\sum_{s} \mathord{\text{x.coeff}}\left(s\right) \cdot \left(\sum_{y : \mathord{\text{\_}} \times \mathord{\text{\_}}} \frac{\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselS}}, \mathord{\text{y.1}}, \mathord{\text{Pi.mulSingle}}\left(i, s\right)^{-1}, \mathord{\text{y.1}}, \left(\mathord{\text{y.2}}, \mathord{\text{y.2}}\right)\right)}{\mathord{\text{S.unipCovolume}}}\right)\right).\mathord{\text{re}}$ is less than or equal to $\left(\mathord{\text{S.b}}^{4}\right)^{-1} \cdot \mathord{\text{S.columnDim}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \mathord{\text{𝔰}},\; S : \mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right),\; \left[\mathord{\text{ok}} : \mathord{\text{S.IsAdmissible}}\right],\; i, x,\; \mathord{\text{hx}} : \mathord{\text{IsCentralProj}}\left(x\right),\; b : \mathord{\text{x.coeff}}\left(1\right).\mathord{\text{re}} \le \frac{\left(\mathord{\text{S.b}}^{8}\right)^{-1}}{2}, \\
\left(\sum_{s} \mathord{\text{x.coeff}}\left(s\right) \cdot \left(\sum_{y : \mathord{\text{\_}} \times \mathord{\text{\_}}} \frac{\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselS}}, \mathord{\text{y.1}}, \mathord{\text{Pi.mulSingle}}\left(i, s\right)^{-1}, \mathord{\text{y.1}}, \left(\mathord{\text{y.2}}, \mathord{\text{y.2}}\right)\right)}{\mathord{\text{S.unipCovolume}}}\right)\right).\mathord{\text{re}} \le \left(\mathord{\text{S.b}}^{4}\right)^{-1} \cdot \mathord{\text{S.columnDim}}
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma re_trace_besselS_le [WeilData E] {𝔰} (S : Filling E 𝔰) [ok : S.IsAdmissible] {i x} (hx :
  IsCentralProj x) (b : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
  (∑ s, x.coeff s * ∑ y : _ × _, S.amplitudeSum (S.ratMiddle E).besselS y.1
  (Pi.mulSingle i s)⁻¹ y.1 (y.2, y.2) / S.unipCovolume).re ≤ (S.b ^ 4)⁻¹ * S.columnDim
```

## `energy_fixingSet_le`

> Main-term estimate: under the standing hypotheses, for every set Σ of chosen places
> above q₀, the `Filling.energy` of all terms over `Filling.fixingSet` Σ is
> at most (1 − b⁻⁴)(1 + 9b⁻⁴)·𝖽·b^{−6k|Σ|}, where k = |κ|.

**Lemma**

For any parameter $\mathord{\text{𝔰}}$, parameter of type $\mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right)$ $S$, parameter $\mathord{\text{Sg}}$, $D$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{S.IsAdmissible}}$ is available, $\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{.univ}}\right), \mathord{\text{fixingSet}}\left(\mathord{\text{Sg}}, D\right)\right)$ is less than or equal to $\left(1 - \left(\mathord{\text{S.b}}^{4}\right)^{-1}\right) \cdot \left(\left(1 + \frac{9}{\mathord{\text{S.b}}^{4}}\right) \cdot \mathord{\text{S.mainEnergy}} \cdot \left(\left(\mathord{\text{S.b}}^{6 \cdot \mathord{\text{𝔰.k}}}\right)^{-1}\right)^{\#\mathord{\text{Sg}}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \mathord{\text{𝔰}},\; S : \mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right),\; \left[\mathord{\text{S.IsAdmissible}}\right],\; \mathord{\text{Sg}}, D, \\
\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{.univ}}\right), \mathord{\text{fixingSet}}\left(\mathord{\text{Sg}}, D\right)\right) \le \left(1 - \left(\mathord{\text{S.b}}^{4}\right)^{-1}\right) \cdot \left(\left(1 + \frac{9}{\mathord{\text{S.b}}^{4}}\right) \cdot \mathord{\text{S.mainEnergy}} \cdot \left(\left(\mathord{\text{S.b}}^{6 \cdot \mathord{\text{𝔰.k}}}\right)^{-1}\right)^{\#\mathord{\text{Sg}}}\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma energy_fixingSet_le [WeilData E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible] Sg D :
  energy (S.amplitudeSum .univ) (fixingSet Sg D) ≤ (1 - (S.b ^ 4)⁻¹) *
  ((1 + 9 / S.b ^ 4) * S.mainEnergy * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg)
```

## `energy_compl_besselS_le`

> Second moment bound: under `Filling.IsAdmissible`, for i = 0, 1, the energy `Filling.energy` of
> the terms outside the Bessel subgroup S(E⁺), over the s whose i-th component is that of an element
> of the image S̄ of S, is at most b⁻¹²d₁, d₁ = |S̄|·D_c, D_c = `Filling.columnDim`.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 189)**

```lean
lemma energy_compl_besselS_le [StablyUnram E] i :
    energy (S.amplitudeSum (S.ratMiddle E).besselSᶜ) {s | ∃ t ∈ S.reducedImage besselS, s i = t i} ≤
  (S.b ^ 12)⁻¹ * S.besselEnergy := S.of_size_bounds (by
  intros; obtain _ := S.ϱ_le_k, @besselFrame_castSucc 𝔰 ⟨0, pos_of_gt S.ϱ_le⟩
  grw [energy_le_of_linkEnergy_le (by bound) (by grind [IsStable, S.isStable_besselS]) ?_ (by simp)
    (fun s h ↦ ⟨image (.map (.mk i) id) ⊤, (prod_image (by intro; grind)).ge,
    forall_mem_image.2 fun p _ ↦ ⟨⟨Pi.single (0 : Fin (𝔰.ϱ + 1)) 1, by simp⟩,
    .symm ?_⟩⟩) le_rfl le_rfl ∅ (by
    simp [S.card_chosenPlaces]; grw [← ok.mainEnergy_le, codimFactor, g_le_b_pow, ← le_levelPrime]
    simp [div_pow, field, pow_mul _ 4 2, tailScale_pow_four]; ring_nf; bound)
    (by simp [linkEnergy])]; simp
  · rintro ⟨γ, n, c, c', _, ⟨_, ⟨t, ht, rfl⟩, hs⟩, ⟨k, rfl, hk⟩, ζ, hζ, h⟩
    choose X Y e h using (h · bot_le)
    have h3 : (1⁻¹ * stdEmbFin (U.of isUnit_one (scalar Unit ζ) (by simp [mul_comm, hζ])) *
        1).1 () () = k.1.1 (𝔰.besselFrame 0) (𝔰.besselFrame 0) := by
      obtain _ := congrFun (e 0) (𝔰.besselFrame 0),
        congrFun₂ (hk ▸ frameImage_termPosition) (𝔰.besselFrame 0) 0
      simp_all [classCoord_eq_fromBlocks, mul_apply, U.of, mulVec_eq_sum, Fin.sum_univ_succ]
    have := S.eq_one_of_reduceAt_eq_one (by simp; omega) _ (mem_Kf.2 fun _ _ ↦
      h3 ▸ k.2.isIntMatrix _ _) fun w ↦ by
      ext; convert hs ▸ reduction_apply_congr 1 i w
        (mem_besselS_iff_frameImage.1 ht (𝔰.besselFrame 0) 0 bot_le)
      use congr(reduceAt _ ⟨$h3, _⟩); simp
    cases (by simpa [U.of] using congr($this.1 () ()) : ζ = 1)
    cases n (mem_besselS_iff_frameImage.2 fun j ↦
      wellFounded_lt.fix fun b ↦ by clear * - e h; grind [congrFun
      (e b) j, mulVec_apply_eq_sum, Fintype.sum_eq_single b, Matrix.one_apply, submatrix_apply])
  obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h; have := (mem_besselS_iff_frameImage.1 hk · 0)
  simp [h, ← intGL_map_reduceAboveG, Units.smul_def]; simp_all [funext_iff, mulVec_eq_sum,
    inclMatrix, -Sum.forall, ite_eq_iff', ← Submonoid.one_def, ← ZeroMemClass.zero_def])
```

## `sum_le_of_positive_type`

> Let Θ ≥ 0 on 𝖦 have positive type, sum over each Ω at most the `Filling.energy` of all
> terms over Ω, and vanish unless s
> fixes given nonzero frame vectors modulo w or w̄ for all w ∈ A (chosen places above q₀). Then
> ∑Θ ≤ (1 + 9b⁻⁴)·𝖽·b^(−6|κ||A|).
> 
> Second moment of the Poincaré series with constant one.

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 226)**

```lean
lemma sum_le_of_positive_type [WeilData E] {Θ : _ → ℝ} (h0 : ∀ s, 0 ≤ Θ s) (u : _ → V) (hu :
  ∀ a b, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) A (D : ∀ _, _) (hB : ∀ Ω, ∑ s with s ∈ Ω, Θ s ≤ energy
  (S.amplitudeSum .univ) Ω) (hA : ∀ s, Θ s ≠ 0 → ∀ w ∈ A, s ∈ S.vectorFixer (i := 0) w (D w)) :
  ∑ s, Θ s ≤ (1 + 9 / S.b ^ 4) * S.mainEnergy * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #A := by
  induction' A using WellFoundedGT.induction with A ih generalizing V Θ D
  obtain ⟨hq, q, _⟩ := S.levelPrime_le 0, S.le_levelPrime 0, S.thousand_le_b, univ.sum_nonneg' h0,
    S.ϱ_le_k; by_contra! hK
  apply hK.not_ge
    (le_of_mul_le_mul_left (.trans _ (energy_fixingSet_le A D)) (by bound [@one_lt_pow₀ ℝ]))
  grw [← hB, one_sub_mul, sub_le_comm, ← sum_sdiff_eq_sub (by simp), ← sum_filter_ne_zero]
  obtain hw | ⟨w, hw⟩ := em' (Exists (· ∉ A))
  · rw [Finset.sum_eq_zero (by simp; grind [fixingSet])]; bound
  choose! L hL using fun s (e : s ∉ S.fixingSet A D) h ↦ by simpa using (e ⟨hA s h, .inr ⟨w, ·⟩⟩)
  grw [← Finset.sum_fiberwise _ L, sum_le_card_nsmul _ _ (3 * univ.sum Θ / S.b ^ 10)
    fun l _ ↦ let F b := frameImage (cond b (S.latMiddle (ResField w.1)).splitGram 1) *
      inclMatrix (ResField w.1) (Fin.castLE l.is_le)
    (le_div_iff₀' (by bound)).2 (.trans ?_ ((card_mul_sum_det_le (.mk' (· 0 w) (by simp)) F h0 hu
    (univ.sum Θ / S.b ^ (6 * 𝔰.k)) (by bound) fun b v hv ↦ by
    grw [sum_filter, ih _ (ssubset_insert hw) _ (fun a ↦
      basisFun _ ℂ (cond b invTransposeGL 1 (a 0 w) • F b *ᵥ v) ⊗ₜ[ℂ] u a) _
      (Function.update D w ⟨b, _, (map_ne_zero_iff _ (inclMatrix_mulVecLin_injective (Fin.castLEEmb
      l.is_le) _)).2 hv⟩) (.trans (by gcongr; bound) <| hB ·), ← hK] <;> simp
      [*, apply_ite ofReal, ite_nonneg, pow_succ, field, inner, smul_smul, ← eq_inv_smul_iff]
    · exact fun s h _ ↦ ⟨by cases b <;> simp [vectorFixer] <;> (repeat erw [mul_smul]) <;>
        simpa [F, ← mul_inclMatrix, ← mulVec_mulVec, inv_smul_eq_iff] using! h.symm, by grind⟩
    tauto).trans ?_))]
  · simp [field]; grw [← le_self_pow₀, ← k_le_b, ← S.ϱ_le_k] <;> push_cast <;> nlinarith
  · gcongr <;> simp [*, sum_nonneg', subset_iff, F, transpose_splitGram, mul_inclMatrix,
      ← inclMatrix.eq_1, card_eq_nat_card, ↓card_resField_eq_levelPrime]; bound
  grw [mul_div_left_comm, div_le_one_of_le₀]; linarith
  grw [← sq_le_sq₀, mul_pow, sq_sqrt, card_eq_nat_card, card_resField_eq_levelPrime, hq, hq]
  simp [← pow_mul, ← pow_add]; repeat bound [l.2]
```

## `sum_norm_amplitudeSum_le`

> Under `Filling.IsAdmissible`, let x be a central idempotent of ℂ[𝖦_i]. The ℓ² norms of the rows
> of the block matrix (∑_t x(t)ν⁻¹A_T(c, t⁻¹, c')), T the complement of 𝖲(E⁺), sum to at most
> b⁻⁴D_c, D_c = `Filling.columnDim`.

**Lemma**

For any parameter $i$, parameter $x$, parameter of type $\mathord{\text{IsCentralProj}}\left(x\right)$ $\mathord{\text{hx}}$, assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\sum_{a : \mathord{\text{\_}} \times \mathord{\text{\_}}} \left\lVert \mathord{\text{WithLp.toLp}}\left(2, b : \mathord{\text{\_}} \times \mathord{\text{\_}} \mapsto \sum_{t} \mathord{\text{x.coeff}}\left(t\right) \cdot \frac{\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselSᶜ}}, \mathord{\text{a.1}}, \mathord{\text{Pi.mulSingle}}\left(i, t\right)^{-1}, \mathord{\text{b.1}}, \left(\mathord{\text{a.2}}, \mathord{\text{b.2}}\right)\right)}{\mathord{\text{S.unipCovolume}}}\right) \right\rVert$ is less than or equal to $\left(\mathord{\text{S.b}}^{4}\right)^{-1} \cdot \mathord{\text{S.columnDim}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; i,\; x,\; \mathord{\text{hx}} : \mathord{\text{IsCentralProj}}\left(x\right), \\
\sum_{a : \mathord{\text{\_}} \times \mathord{\text{\_}}} \left\lVert \mathord{\text{WithLp.toLp}}\left(2, b : \mathord{\text{\_}} \times \mathord{\text{\_}} \mapsto \sum_{t} \mathord{\text{x.coeff}}\left(t\right) \cdot \frac{\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselSᶜ}}, \mathord{\text{a.1}}, \mathord{\text{Pi.mulSingle}}\left(i, t\right)^{-1}, \mathord{\text{b.1}}, \left(\mathord{\text{a.2}}, \mathord{\text{b.2}}\right)\right)}{\mathord{\text{S.unipCovolume}}}\right) \right\rVert \le \left(\mathord{\text{S.b}}^{4}\right)^{-1} \cdot \mathord{\text{S.columnDim}}
\end{gathered}
$$

**Lean declaration (line 262)**

```lean
lemma sum_norm_amplitudeSum_le [StablyUnram E] i {x} (hx : IsCentralProj x) : ∑ a :
  _ × _, ‖WithLp.toLp 2 fun b : _ × _ ↦ ∑ t, x.coeff t * (S.amplitudeSum (S.ratMiddle E).besselSᶜ
  a.1 (Pi.mulSingle i t)⁻¹ b.1 (a.2, b.2) / S.unipCovolume)‖ ≤ (S.b ^ 4)⁻¹ * S.columnDim
```

## `Fits.exists_translate_finrank_comap_le`

> Filling: let ρ be unitary, ⟨ρ(s)Qe_y, Qe_x⟩ = c·(amplitude sums), c > 0, R = ρ(∏g_i) for
> central idempotents with Re(1−g_i)(1) ≤ b⁻⁸/2, rank R ≤ |𝖦|·deg·mass. Each subspace F of im
> R, of share φ, has an s with dim (Rρ(s)Q)⁻¹F ≤ ½(1 + φ + 19b⁻⁴)D_c.

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 301)**

```lean
lemma Fits.exists_translate_finrank_comap_le [WeilData E] {g c} [Module.Finite ℂ V] {ρ :
  Representation ℂ _ V} (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {Q :
  EuclideanSpace ℂ (_ × _) →ₗ[ℂ] V} (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
  ofReal c * S.amplitudeSum .univ x.1 s y.1 (x.2, y.2)) (hg : ∀ i, IsCentralProj (g i)) (hb : ∀ i,
  ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) (hc : 0 < c) (hD : finrank ℂ (ρ.asAlgebraHom
  (piTensorElem g)).range ≤ Nat.card S.GRes * S.besselDegree * mass E 𝔰.r) : IsSpread
  ((ρ.asAlgebraHom (piTensorElem g)).rangeRestrict ∘ₗ ρ · ∘ₗ Q) (19 / 2 * (S.b ^ 4)⁻¹) := by
  set R := ρ.asAlgebraHom (piTensorElem g); intro F φ; apply S.of_size_bounds; intros
  obtain ⟨⟨t, ht⟩, G, B, o⟩ := (isSquare_iff.2 (mul_pos hc S.unipCovolume_pos).le).inv,
    IsCentralProj.piTensorElem hg, S.amplitudeSum_split .univ (S.ratMiddle E).besselSᶜ,
    (hg · |>.one_sub); let P := t • Q
  have hu a b x y : ⟪ρ b (P (.single y 1)), ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum .univ x.1 (a⁻¹ * b) y.1 (x.2, y.2) / S.unipCovolume := hρ a⁻¹ .. ▸ by
    simp [← End.mul_apply, ← map_mul, P, ← mul_assoc, ← ofReal_mul, ← ht, hQ, field, hc.ne']
  have pr {z} (hz : IsCentralProj z) y : ⟪_, _⟫_ℂ = _ :=
    (hz.self_adjoint ρ 1 (innerₛₗ ℂ) hρ y _).trans congr(⟪y, $(hz.1.map ρ.asAlgebraHom) y⟫_ℂ)
  have hb' i := add_le_add (S.re_trace_besselS_le (o i) (hb i)) ((sum_norm_amplitudeSum_le i
    (o i)).trans' (sum_le_sum fun a _ ↦ (PiLp.norm_apply_le _ a).trans' (re_le_norm _)))
  refine (exists_le_of_sum_le univ_nonempty (g := fun _ ↦ S.columnDim / 2 * (1 + 9 * (S.b ^ 4)⁻¹ +
    φ)) ((sum_le_sum fun s _ ↦ finrank_sub_le_re_inner_dyadSum (stdOrthonormalBasis ..) (ρ s ∘ₗ P)
    (ρ.asAlgebraHom (1 - piTensorElem g)) (F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q)) (F.map
    R.range.subtype) (Eq.trans_le ?_ (S.sum_norm_amplitudeSum_le 0 (.one_sub ⟨.zero, by simp⟩)))
    fun _ ↦ (⟨_, F.smul_mem t ·, by simp [P, R]⟩)).trans ?_)).imp fun s h ↦ ?_
  · congr! 2; ext; rw [← basisFun_inner]
    simp [inner_sub_right, LinearMap.adjoint_inner_right, inner_single_left, hu,
      amplitudeSum_besselS_one, ite_div, add_div, B, apply_ite, S.unipCovolume_pos.ne',
      Finsupp.single_apply, MonoidAlgebra.one_def]; grind
  · grw [← re_sum, ← sum_inner, re_le_norm, norm_inner_le_norm, ← sq_le_sq₀, mul_pow,
      @norm_sq_eq_re_inner ℂ, inner_sum_sum_eq_card_mul (energy (S.amplitudeSum .univ) {·}) ?H]
    simp [@norm_sq_eq_re_inner ℂ, ↓inner_dyadSum, apply_ite, ← Submodule.coe_inner, mul_pow,
      ← show φ *
      _ = _ from div_mul_cancel_of_imp (mod_cast by bound [F.finrank_le]), orthonormal_iff_ite.1]
    grw [sum_le_of_positive_type (fun _ ↦ by unfold energy; positivity) _ ?H ∅ (fun _ ↦
      ⟨⊤, 1, by simp⟩) _ nofun, hD, ← four_mul_le_sq_add]
    simp [mainEnergy]; field_simp [mass_pos, besselDegree_pos, ne_of_gt]; any_goals positivity
    repeat norm_num [energy, sum_filter, norm_sq_eq, sum_prod_type, sum_div, hu, div_pow,
      @sum_comm S.Classes _ S.BesselCoord, @sum_comm S.GRes]
  have k := univ.sum_nonneg' fun y ↦ pr (.piTensorElem o) (P (.single y 1)) ▸ inner_self_nonneg
  simp [add_div, show piTensorElem (1 - g ·) = ∑ i,
    piTensorElem (Pi.mulSingle i (1 - g i)) - (1 - piTensorElem g) by
    ext; simp [← map_one piTensorElem, -map_one]; ring, ↓@norm_sq_eq_re_inner ℂ, ↓hρ, columnDim,
    ↓pr G.one_sub, mul_add, mul_sum, @sum_comm (_ × _), asAlgebraHom_piTensorElem_mulSingle, B, (by
    simpa using congr(ρ.asAlgebraHom $(G.2.commute (.single s 1)) ·).symm),
    asAlgebraHom_eq_sum (ρ.comp _), by simpa using (hu · 1)] at *
  linarith
```

## Lean context

```lean
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok :
  S.IsAdmissible] {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [-simp] mul_re univ_unique Fintype.card_pi
```
