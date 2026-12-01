# Mathematical notes on `AmplitudeSums.lean`

Source file `src/New/Filling/AmplitudeSums.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Second moment of the Poincaré series with constant one (see New.Filling.Moments).
> 
> Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).
> 
> This file: Blocks of the unfolded moment: convergence, cut, weight change, moves, identity term.

## `isStable_besselS`

**Lemma**

$\mathord{\text{S.IsStable}}\left(\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselS}}\right)$ holds.

$$
\mathord{\text{S.IsStable}}\left(\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselS}}\right)
$$

**Lean declaration (line 16)**

```lean
lemma isStable_besselS : S.IsStable (S.ratMiddle E).besselS
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SigmaFinite}}\left(\mathord{\text{orbitMeasure}}\left(\nu, \mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔰.G₁}}, \mathord{\text{\_}}\right)\right)\right)$.

$$
\mathord{\text{SigmaFinite}}\left(\mathord{\text{orbitMeasure}}\left(\nu, \mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔰.G₁}}, \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
instance : SigmaFinite (orbitMeasure ν (@volume 𝔰.G₁ _))
```

## `measurePreserving_pi_orbitMeasure`

**Lemma**

For any parameter $P$, assuming $P$ is a finite type, $\mathord{\text{MeasurePreserving}}\left(\left(p \mapsto \left(\mathord{\text{p.2}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right) \cdot \mathord{\text{p.1}}\right), \mathord{\text{.prod}}\left(\mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{orbitMeasure}}\left(\nu, \mathord{\text{volume}}\right)\right), \mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \nu\right)\right), \mathord{@}\mathord{\text{volume}}\left(P \to \mathord{\text{𝔰.G₁}}, \mathord{\text{\_}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; \left[\mathord{\text{Fintype}}\left(P\right)\right], \\
\mathord{\text{MeasurePreserving}}\left(\left(p \mapsto \left(\mathord{\text{p.2}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right) \cdot \mathord{\text{p.1}}\right), \mathord{\text{.prod}}\left(\mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{orbitMeasure}}\left(\nu, \mathord{\text{volume}}\right)\right), \mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \nu\right)\right), \mathord{@}\mathord{\text{volume}}\left(P \to \mathord{\text{𝔰.G₁}}, \mathord{\text{\_}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma measurePreserving_pi_orbitMeasure {P} [Fintype P] :
  MeasurePreserving (fun p ↦ (p.2 · |>.1) * p.1) (.prod (.pi fun _
  ↦ orbitMeasure ν volume) (.pi fun _ ↦ ν)) (@volume (P → 𝔰.G₁) _)
```

## `tsum_integral_apply`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 30)**

```lean
lemma tsum_integral_apply {X J I} [MeasurableSpace X] {μ : Measure X} [Countable J] [Fintype I]
    {g : J → X → EuclideanSpace ℂ I} (m : ∀ j, Measurable (g j)) (h : ∑' j, ∫⁻ x, ‖g j x‖ₑ ∂μ < ∞)
    i : (∑' j, ∫ x, g j x ∂μ) i = ∫ x, ∑' j, g j x i ∂μ := .trans ((funext fun j ↦
  eval_integral_piLp (.eval_piLp ⟨by fun_prop, (ENNReal.le_tsum j).trans_lt h⟩) i) ▸
  (EuclideanSpace.proj i).map_tsum (.of_enorm (ne_of_lt (by grw [enorm_integral_le_lintegral_enorm,
  h])))) (integral_tsum (by fun_prop) (ne_of_lt (by grw [PiLp.enorm_apply_le, h]))).symm
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{S.GRes}}\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{S.GRes}}\right)
$$

**Lean declaration (line 39)**

```lean
noncomputable instance : Fintype S.GRes
```

## `besselFn_mul_of_mem_classUnip`

**Lemma**

For any parameter $c$, parameter of type $\mathord{\text{S.classUnip}}\left(c\right)$ $u$, parameter $y$, $\mathord{\text{S.besselFn}}\left(\mathord{\text{S.ratToInf}}\left(u\right) \cdot y\right)$ equals $\mathord{\text{S.besselFn}}\left(y\right)$.

$$
\begin{gathered}
\forall\, c,\; u : \mathord{\text{S.classUnip}}\left(c\right),\; y, \\
\mathord{\text{S.besselFn}}\left(\mathord{\text{S.ratToInf}}\left(u\right) \cdot y\right) = \mathord{\text{S.besselFn}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma besselFn_mul_of_mem_classUnip {c} (u : S.classUnip c) y : S.besselFn (S.ratToInf u * y) =
  S.besselFn y
```

## `besselKernel_besselU_mul`

**Lemma**

For any parameter $u$, $u'$, parameter $\gamma$, $y$, assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $a$) and $u'$ belongs to $\mathord{\text{besselU}}$ (denoted by $a'$), $\mathord{\text{S.besselKernel}}\left(u \cdot \gamma \cdot u'^{-1}, \mathord{\text{S.ratToInf}}\left(u\right) \cdot y\right)$ equals $\left(\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u\right)\right)^{-1} \cdot \mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u'\right)\right)\right) \cdot \mathord{\text{S.besselKernel}}\left(\gamma, y\right)$.

$$
\begin{gathered}
\forall\, u, u',\; a : u \in \mathord{\text{besselU}},\; a' : u' \in \mathord{\text{besselU}},\; \gamma, y, \\
\mathord{\text{S.besselKernel}}\left(u \cdot \gamma \cdot u'^{-1}, \mathord{\text{S.ratToInf}}\left(u\right) \cdot y\right) = \left(\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u\right)\right)^{-1} \cdot \mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u'\right)\right)\right) \cdot \mathord{\text{S.besselKernel}}\left(\gamma, y\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma besselKernel_besselU_mul {u u'} (a : u ∈ besselU) (a' : u' ∈ besselU) γ y :
  S.besselKernel (u * γ * u'⁻¹) (S.ratToInf u * y) =
  ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) • S.besselKernel γ y
```

## `lintegral_classCutoff_mul_prod`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 54)**

```lean
lemma lintegral_classCutoff_mul_prod {w : _ → _} (hm : ∀ v, Measurable (w v)) (hU : ∀ v,
  besselU.FixesLeft (w v)) c : ∫⁻ y, S.classCutoff c y * ∏ v, w v (y v) =
  .ofReal S.unipCovolume * ∏ v, ∫⁻ y, w v y ∂besselQuotMeasure := by simp (disch := measurability)
  [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).lintegral_comp, lintegral_prod, Pi.mul_def,
  hU, lintegral_mul_const, lintegral_classCutoff_eq_unipCovolume, lintegral_pi_prod]
```

## `amplitudeAbs_lt_top_and_cut_le`

> Under `Filling.IsAdmissible`, for the full or cut W and γ over the terms of T over (c, s, c'):
> ∑β_c'(γ⁻¹y)∏_v‖W_v((γ⁻¹y)_v)‖ is bounded in y, and amplitudes converge absolutely. For fixed
> c, s, ∑_{c',γ}∫β_c(y)β_c'(γ⁻¹y)‖kernel − cut kernel‖dy ≤ νb^(−k³f)/2. Here β_c =
> `Filling.classCutoff` c and ν = `Filling.unipCovolume`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 64)**

```lean
lemma amplitudeAbs_lt_top_and_cut_le : let X d := T ∩ S.termsOver c s d; (∀ c',
    (∃ M : NNReal, ∀ y, ∑' γ : X c', S.classCutoff c'
    ((S.ratToInf γ)⁻¹ * y) * ∏ v, ‖(S.besselSys v).W σ (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤ M) ∧ ∑' γ :
    X c', S.amplitudeAbs c c' γ < ∞) ∧ ∑' (d) (γ : X d), ∫⁻ y, S.classCutoff c y * S.classCutoff d
    ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel γ y - S.besselKernel (σ := .cut) γ y‖ₑ ≤
    .ofReal (S.unipCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := S.of_size_bounds <| by
  intros; rename_i X; obtain ⟨⟨r, k⟩, f⟩ := S.pow_le_k.dest, S.k_le_f
  choose A m hm hU hW hA _ l using (S.besselSys · |>.tail.exists_majorant)
  let Q (z : InfinitePlace E → 𝔰.G₁) := Set.univ.pi fun v ↦ {g | InCut (z v * g) S.b}
  have R {z} : MeasurableSet (Q z) := .univ_pi (by measurability)
  choose! u a b using fun {d z g} (h : (Q z).indicator (fun _ ↦ S.classCutoff d z * 1) g ≠ 0) ↦
    exists_classUnip_mul_mem_boxedPoints d (Set.mem_of_indicator_ne_zero h · ⟨⟩)
  have n y := lintegral_mono (μ := .pi m) fun g ↦ tsum_classCutoff_box_le (V := ⊤) (y' :=
    y) Sigma.subtype_ext (fun (p : Σ d, X d) h ↦ ⟨.mul p.2.2.2 (.inv (a h).2), by simp [a h], by
    simpa using! b h, Set.indicator_le_self _ _ g⟩) (by simp)
  simp (disch := fun_prop (disch := tauto)) only [Q, pi_pi, mul_one, lintegral_const,
    lintegral_indicator_const R, lintegral_tsum, ENNReal.tsum_sigma'] at n
  have o {n} := one_le_ofReal.2 (one_le_pow₀ (n := n) ‹_›)
  grw [← hA] at n
  have e τ (y : _ → _) := prod_mono' fun v ↦ hW v τ (y v)
  simp [↓prod_mul_distrib, prod_ite] at e
  have h1 := lintegral_mono (μ := volume) fun y ↦
    mul_le_mul_right (n y) (S.classCutoff c y * ∏ v, A v (y v))
  simp (disch := fun_prop) only [← ENNReal.tsum_mul_left, lintegral_tsum, lintegral_mul_const,
    mul_mul_mul_comm _ _ (classCutoff ..), lintegral_classCutoff_mul_prod _ hU, pi_univ] at h1
  grw [mul_comm, mul_mul_mul_comm, ← prod_mul_distrib, l, prod_mul_distrib, prod_const,
    ← Nat.cast_prod, ← Fintype.card_pi] at h1
  have p γ y := have q τ := mul_le_mul' (e τ y) (e τ ((S.ratToInf γ)⁻¹ * y))
    (mul_le_iff_le_inv (one_pos.trans_le o).ne' ofReal_ne_top).1 ((add_le_add (q σ)
    (q .cut)).trans' (byCases (by
    simp_rw [mul_mul_mul_comm _ (univ.prod _), ← mul_add, ← enorm_besselKernel]
    grw [← pow_add, ← enorm_sub_le, ← le_self_pow o ·])
      (by cases σ <;> simp +contextual [besselKernel, besselFn])))
  use fun c' ↦ ?_, ?_; grw [← ENNReal.le_tsum c', ← le_mul_of_one_le_left' (one_le_pow₀ o)] at *
  simp_rw [amplitudeAbs, enorm_besselKernel]; grw [e, e, e, n, h1]
  use ⟨_, fun _ ↦ (coe_toNNReal ?_).ge⟩ <;> finiteness
  grw [p]; simp (disch := finiteness) only [mul_left_comm _ (_⁻¹ * _), ← two_mul,
    ← mul_assoc _⁻¹, lintegral_const_mul', ENNReal.tsum_mul_left]
  grw [h1]
  simp (disch := finiteness) [le_ofReal_iff_toReal_le, field, -Fintype.card_pi]
  grw [IsAdmissible.card_besselCoord_le, ‹2 ≤ S.b›]
  simp [← pow_mul, ← pow_add, ← k]
  gcongr; lia
```

## `summable_amplitude`

> Under the standing hypotheses, for any set T of rational elements, the amplitudes of the
> terms of T over (c, s, c') form a summable family.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 110)**

```lean
lemma summable_amplitude : Summable fun γ : ↥(T ∩ S.termsOver c s c') ↦ S.amplitude c c' γ :=
  .of_enorm (ne_of_lt (by grw [enorm_amplitude_le, ((amplitudeAbs_lt_top_and_cut_le ..).1 _).2]))
```

## `hasSum_amplitudeSum_change_of_weight`

> Change of weight: for stable T and measurable φ(γ,y) ≥ 0 of sum 1 on 𝖴_c(g)×𝖴_c'(g)-orbits,
> the integrals ∫φ(γ,y)W(y)⊗W(γ⁻¹y)^*dy over terms of T over (c,s,c') converge and sum to
> A_T(c,s,c'), and ∑_γ∫φ‖full kernel − cut kernel‖ ≤ νb^(−k³f)/2.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 119)**

```lean
lemma hasSum_amplitudeSum_change_of_weight c s c' (φ : _ → _ → _) (h : ∀ γ ∈ T ∩ S.termsOver c s c',
  ∀ y, ∑' u : S.classUnip c × S.classUnip c',
  φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1) (hm : ∀ γ, Measurable (φ γ) := by measurability) :
  let X := T ∩ S.termsOver c s c'; HasSum (fun γ : X ↦ ∫ y, (φ γ y).toReal • S.besselKernel γ y)
    (S.amplitudeSum T c s c') ∧ (∀ γ : X, Integrable fun y ↦ (φ γ y).toReal • S.besselKernel γ
    y) ∧ ∑' γ : X, ∫⁻ y, φ γ y * ‖S.besselKernel γ y - S.besselKernel (σ := .cut) γ y‖ₑ ≤
    .ofReal (S.unipCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  intro X; let Δ := S.classUnip c × S.classUnip c'; let : MeasurableSpace (S.G E) := ⊤
  let : MulAction Δ X := by refine' { smul u γ := ⟨_, (hT _ u.1⁻¹.2.1 _ u.2⁻¹.2.1 _).2 γ.2.1, by
    simpa using termsOver.mul (.mul u.1.2.2 γ.2.2) u.2⁻¹.2.2⟩, .. } <;> simp [HSMul.hSMul, Δ]
  let Y := InfinitePlace E → 𝔰.G₁
  let : MulAction Δ Y := .compHom _ ((S.ratToInf.domRestrict _).comp (.fst ..)); let := this.toSMul
  let K [Side] := fun ((γ : X), y) ↦ S.besselKernel γ y; let ρ := (@count X _).prod (@volume Y _)
  have p (u : Δ) : MeasurePreserving (u • ·) ρ ρ :=
    (measurePreserving_count (MulAction.toPerm u)).prod (measurePreserving_mul_left ..)
  have := MeasurableSMul₂.mk (measurable_from_prod_countable_right (p · |>.1))
  have := (((smulInvariantMeasure_tfae Δ ρ).out 7 1).1 p :)
  have k [Side] (u : Δ) p : K (u • p) =
    K p := by simp +zetaDelta [besselKernel, HSMul.hSMul, besselFn_mul_of_mem_classUnip]
  have mK [Side] : Measurable K := by fun_prop [besselKernel]
  have b : IsCutoff (@count Δ _) fun ((γ : X), y) ↦
    S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) :=
    ⟨by fun_prop, by simp +zetaDelta [HSMul.hSMul, tsum_classCutoff_eq_one]⟩
  have q {β} (h : IsCutoff _ β) : _ ∧ _ ∧ _ :=
    have w {F} hF (hi := by simp [k]) := lintegral_withDensity_eq_lintegral_mul ρ h.1 hF ▸
      ((identDistrib_orbitMeasure h hF hi).symm.trans (identDistrib_orbitMeasure b hF
      hi)).lintegral_eq.trans_le ((lintegral_withDensity_le_lintegral_mul _ b.1 F).trans
      ((lintegral_prod_le _).trans_eq (lintegral_count _)))
    have i := integrable_toReal_smul h.1 (by fun_prop)
      ((w mK.enorm).trans_lt ((amplitudeAbs_lt_top_and_cut_le ..).1 _).2)
    ⟨by simpa using
      ((h.integral_orbitMeasure k mK).trans (integral_prod _ i) ▸ hasSum_integral_measure
      i.integral_prod_left :), ae_count_iff.1 i.prod_right_ae, have d := (mK.sub (@mK .cut)).enorm
      by simpa [ρ, ↓lintegral_prod _ (h.1.mul d).aemeasurable] using (w d).trans (.trans
        (by exact ENNReal.le_tsum (f := fun d ↦ ∑' γ : ↑(T ∩ S.termsOver c s d), ∫⁻ y,
        S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        ‖S.besselKernel γ y - S.besselKernel (σ := .cut) γ y‖ₑ) c')
        (amplitudeAbs_lt_top_and_cut_le T c s).2)⟩
  exact ((q b).1.tsum_eq ▸ @q (Function.uncurry (φ ·)) ⟨measurable_from_prod_countable_right
    (hm ·), ((lintegral_count _).trans <| h _ ·.1.2 _)⟩ :)
```

## `amplitudeSum_move`

> Let T be stable, σ over (c,t,c₁) and σ' over (c',t',c₁') lie in S, with γ ∈ T iff σγσ'⁻¹ ∈
> T. If a continuous linear L takes the kernel at (γ,y) to that at (σγσ'⁻¹,σy), then A_T(c,
> tst'⁻¹, c') = L A_T(c₁,s,c₁') for the amplitude sums.

**Lemma**

For any parameter $c$, $t$, $\mathord{\text{c₁}}$, $\sigma$, $c'$, $t'$, $\mathord{\text{c₁'}}$, $\mathord{\text{σ'}}$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}}$ $L$, parameter $s$, assuming $\sigma$ belongs to $\mathord{\text{besselS}}$ (denoted by $h$) and $\sigma$ belongs to $\mathord{\text{S.termsOver}}\left(c, t, \mathord{\text{c₁}}\right)$ (denoted by $o$) and $\mathord{\text{σ'}}$ belongs to $\mathord{\text{besselS}}$ (denoted by $h'$) and $\mathord{\text{σ'}}$ belongs to $\mathord{\text{S.termsOver}}\left(c', t', \mathord{\text{c₁'}}\right)$ (denoted by $o'$) and For any parameter $\gamma$, $\gamma$ belongs to $T$ if and only if $\sigma \cdot \gamma \cdot \mathord{\text{σ'}}^{-1}$ belongs to $T$ (denoted by $e$) and For any parameter $\gamma$, $y$, $\mathord{\text{S.besselKernel}}\left(\sigma \cdot \gamma \cdot \mathord{\text{σ'}}^{-1}, \mathord{\text{S.ratToInf}}\left(\sigma\right) \cdot y\right)$ equals $L\left(\mathord{\text{S.besselKernel}}\left(\gamma, y\right)\right)$ (denoted by $\mathord{\text{hL}}$), $\mathord{\text{S.amplitudeSum}}\left(T, c, t \cdot s \cdot t'^{-1}, c'\right)$ equals $L\left(\mathord{\text{S.amplitudeSum}}\left(T, \mathord{\text{c₁}}, s, \mathord{\text{c₁'}}\right)\right)$.

$$
\begin{gathered}
\forall\, c, t, \mathord{\text{c₁}}, \sigma, c', t', \mathord{\text{c₁'}}, \mathord{\text{σ'}},\; h : \sigma \in \mathord{\text{besselS}},\; o : \sigma \in \mathord{\text{S.termsOver}}\left(c, t, \mathord{\text{c₁}}\right),\; h' : \mathord{\text{σ'}} \in \mathord{\text{besselS}},\; o' : \mathord{\text{σ'}} \in \mathord{\text{S.termsOver}}\left(c', t', \mathord{\text{c₁'}}\right),\; e : \forall\, \gamma,\quad \gamma \in T \iff \sigma \cdot \gamma \cdot \mathord{\text{σ'}}^{-1} \in T,\; L : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}},\; \mathord{\text{hL}} : \forall\, \gamma, y,\quad \mathord{\text{S.besselKernel}}\left(\sigma \cdot \gamma \cdot \mathord{\text{σ'}}^{-1}, \mathord{\text{S.ratToInf}}\left(\sigma\right) \cdot y\right) = L\left(\mathord{\text{S.besselKernel}}\left(\gamma, y\right)\right),\; s, \\
\mathord{\text{S.amplitudeSum}}\left(T, c, t \cdot s \cdot t'^{-1}, c'\right) = L\left(\mathord{\text{S.amplitudeSum}}\left(T, \mathord{\text{c₁}}, s, \mathord{\text{c₁'}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma amplitudeSum_move {c t c₁ σ c' t' c₁' σ'} (h : σ ∈ besselS) (o : σ ∈ S.termsOver c t c₁) (h' :
  σ' ∈ besselS) (o' : σ' ∈ S.termsOver c' t' c₁') (e : ∀ γ, γ ∈ T ↔ σ * γ * σ'⁻¹ ∈ T) (L : _ →L[ℂ]
  _) (hL : ∀ γ y, S.besselKernel (σ * γ * σ'⁻¹) (S.ratToInf σ * y) = L (S.besselKernel γ y)) s :
  S.amplitudeSum T c (t * s * t'⁻¹) c' = L (S.amplitudeSum T c₁ s c₁')
```

## `amplitudeSum_besselU_mul`

**Lemma**

For any parameter of type $\mathord{\text{S.latStabilizer}}$ $u$, $u'$, parameter $c$, $s$, $c'$, assuming $\mathord{\text{u.1}}$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu}}$) and $\mathord{\text{u'.1}}$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu'}}$), $\mathord{\text{S.amplitudeSum}}\left(T, c, \mathord{\text{S.reduction}}\left(u\right) \cdot s \cdot \mathord{\text{S.reduction}}\left(u'\right)^{-1}, c'\right)$ equals $\left(\mathord{\text{S.unipotentChar}}\left(u\right)^{-1} \cdot \mathord{\text{S.unipotentChar}}\left(u'\right)\right) \cdot \mathord{\text{S.amplitudeSum}}\left(T, c, s, c'\right)$.

$$
\begin{gathered}
\forall\, u, u' : \mathord{\text{S.latStabilizer}},\; \mathord{\text{hu}} : \mathord{\text{u.1}} \in \mathord{\text{besselU}},\; \mathord{\text{hu'}} : \mathord{\text{u'.1}} \in \mathord{\text{besselU}},\; c, s, c', \\
\mathord{\text{S.amplitudeSum}}\left(T, c, \mathord{\text{S.reduction}}\left(u\right) \cdot s \cdot \mathord{\text{S.reduction}}\left(u'\right)^{-1}, c'\right) = \left(\mathord{\text{S.unipotentChar}}\left(u\right)^{-1} \cdot \mathord{\text{S.unipotentChar}}\left(u'\right)\right) \cdot \mathord{\text{S.amplitudeSum}}\left(T, c, s, c'\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma amplitudeSum_besselU_mul {u u' : S.latStabilizer} (hu : u.1 ∈ besselU) (hu' :
  u'.1 ∈ besselU) c s c' : S.amplitudeSum T c (S.reduction u * s * (S.reduction u')⁻¹) c' =
  ((S.unipotentChar u)⁻¹ * S.unipotentChar u') • S.amplitudeSum T c s c'
```

## `amplitudeSum_eq_zero_of_not_agrees`

> If T is stable under 𝖴(E⁺) on both sides and s does not agree, that is the character of Ū
> differs from its conjugate by s on Ū ∩ sŪs⁻¹, then the sum of amplitudes of T over (c, s,
> c') vanishes.

**Lemma**

assuming it is not the case that $\mathord{\text{S.Agrees}}\left(s\right)$ holds (denoted by $\mathord{\text{hs}}$), $\mathord{\text{S.amplitudeSum}}\left(T, c, s, c'\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : \neg \mathord{\text{S.Agrees}}\left(s\right), \\
\mathord{\text{S.amplitudeSum}}\left(T, c, s, c'\right) = 0
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma amplitudeSum_eq_zero_of_not_agrees (hs : ¬S.Agrees s) : S.amplitudeSum T c s c' = 0
```

## `amplitudeSum_besselS_one`

> Let T be the group of rational points of the Bessel subgroup 𝖴H. The sum of the amplitudes
> of the elements of T over (c, 1, c') has (i, j) entry ν = `Filling.unipCovolume` if
> c = c' and i = j, and 0 otherwise.

**Lemma**

For any parameter $i$, $j$, $\mathord{\text{S.amplitudeSum}}\left(\left(\sigma := \mathord{\text{.full}}\right), \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselS}}, c, 1, c', \left(i, j\right)\right)$ equals $\mathord{\text{ite}}\left(c = c' \land i = j, \mathord{\text{S.unipCovolume}}, 0\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\mathord{\text{S.amplitudeSum}}\left(\left(\sigma := \mathord{\text{.full}}\right), \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{besselS}}, c, 1, c', \left(i, j\right)\right) = \mathord{\text{ite}}\left(c = c' \land i = j, \mathord{\text{S.unipCovolume}}, 0\right)
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma amplitudeSum_besselS_one i j : S.amplitudeSum (σ := .full) (S.ratMiddle E).besselS c 1 c' (i,
  j) = ite (c = c' ∧ i = j) S.unipCovolume 0
```

## Lean context

```lean
open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}

attribute [local simp] mul_assoc SMul.smul

variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]

variable [σ : Side]

variable [StablyUnram E] [S.IsAdmissible] (T c s c')

omit [Side] in

variable {T} (hT : S.IsStable T)

include hT

omit σ hT
```
