# Mathematical notes on `Packing.lean`

Source file `src/Lib/Adelic/QuotientMeasure/Packing.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of real and complex analysis (textbook or folklore).
> 
> Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
> result; see Lib.Adelic.QuotientMeasure.Unimodular).
> 
> This file: Quotient integral via weights: independence of the weight and Weil's unfolding
> formula.

## `identDistrib_orbitMeasure_of_unfold`

> Let ν on H have a cutoff on X, σ carry ρ to ν, and (z, l) ↦ σ(l)·T(z) carry m × ρ to μ, with
> m, ρ s-finite, T measurable. For measurable H-invariant F, F under `orbitMeasure` ν μ and F∘T
> under m are identically distributed.

**Lemma**

For any parameter $\nu$, $\mu$, $Z$, $L$, parameter $\rho$, parameter of type $L \to H$ $\sigma$, parameter of type $\mathord{\text{MeasurePreserving}}\left(\sigma, \rho, \nu\right)$ $s$, parameter $T$, $m$, parameter of type $\mathord{\text{MeasurePreserving}}\left(p \mapsto \sigma\left(\mathord{\text{p.2}}\right) \cdot T\left(\mathord{\text{p.1}}\right), \mathord{\text{m.prod}}\left(\rho\right), \mu\right)$ $h$, parameter of type $\mathord{\text{Measurable}}\left(F\right)$ $\mathord{\text{hF}}$, parameter of type $\mathord{\text{Measurable}}\left(T\right)$ $\mathord{\text{hT}}$, assuming an instance of $\mathord{\text{SMul}}\left(H, X\right)$ is available and an instance of $\mathord{\text{MeasurableSMul₂}}\left(H, X\right)$ is available and an instance of $\mathord{\text{MeasurableSpace}}\left(Z\right)$ is available and an instance of $\mathord{\text{MeasurableSpace}}\left(L\right)$ is available and an instance of $\mathord{\text{SFinite}}\left(\rho\right)$ is available and an instance of $\mathord{\text{HasCutoff}}\left(\nu, X\right)$ is available and an instance of $\mathord{@}\mathord{\text{SFinite}}\left(Z, \mathord{\text{\_}}, m\right)$ is available and For any parameter of type $H$ $h$, parameter $x$, $F\left(h \cdot x\right)$ equals $F\left(x\right)$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{IdentDistrib}}\left(F, F \circ T, \mathord{\text{orbitMeasure}}\left(\nu, \mu\right), m\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{SMul}}\left(H, X\right)\right],\; \left[\mathord{\text{MeasurableSMul₂}}\left(H, X\right)\right],\; \nu, \mu, Z, L,\; \left[\mathord{\text{MeasurableSpace}}\left(Z\right)\right],\; \left[\mathord{\text{MeasurableSpace}}\left(L\right)\right],\; \rho,\; \left[\mathord{\text{SFinite}}\left(\rho\right)\right],\; \left[c : \mathord{\text{HasCutoff}}\left(\nu, X\right)\right],\; \sigma : L \to H,\; s : \mathord{\text{MeasurePreserving}}\left(\sigma, \rho, \nu\right),\; T, m,\; \left[\mathord{@}\mathord{\text{SFinite}}\left(Z, \mathord{\text{\_}}, m\right)\right],\; h : \mathord{\text{MeasurePreserving}}\left(p \mapsto \sigma\left(\mathord{\text{p.2}}\right) \cdot T\left(\mathord{\text{p.1}}\right), \mathord{\text{m.prod}}\left(\rho\right), \mu\right),\; \mathord{\text{hF}} : \mathord{\text{Measurable}}\left(F\right),\; \mathord{\text{hT}} : \mathord{\text{Measurable}}\left(T\right),\; \mathord{\text{hi}} : \forall\, h : H,\;x,\quad F\left(h \cdot x\right) = F\left(x\right), \\
\mathord{\text{IdentDistrib}}\left(F, F \circ T, \mathord{\text{orbitMeasure}}\left(\nu, \mu\right), m\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
@[to_additive identDistrib_addOrbitMeasure_of_unfold] lemma identDistrib_orbitMeasure_of_unfold
  [SMul H X] [MeasurableSMul₂ H X] {ν μ Z L} [MeasurableSpace Z] [MeasurableSpace L] {ρ} [SFinite ρ]
  [c : HasCutoff ν X] {σ : L → H} (s : MeasurePreserving σ ρ ν) {T m} [@SFinite Z _ m] (h :
  MeasurePreserving (fun p ↦ σ p.2 • T p.1) (m.prod ρ) μ) (hF : Measurable F) (hT :
  Measurable T) (hi : ∀ (h : H) x, F (h • x) = F x) : IdentDistrib F (F ∘ T) (orbitMeasure ν μ) m
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasurableSMul₂}}\left(S, X\right)$.

$$
\mathord{\text{MeasurableSMul₂}}\left(S, X\right)
$$

**Lean declaration (line 34)**

```lean
@[to_additive] instance : MeasurableSMul₂ S X
```

## `measurePreserving_smul_prod`

> Let a group H act measurably on X, ν an s-finite measure on H, μ an s-finite H-invariant
> measure on X, β : X → [0,∞] measurable. Then (x,h) ↦ hx pushes (βμ) × ν forward to μ with
> density x ↦ ∫ β(h⁻¹x) dν(h).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 39)**

```lean
@[to_additive] lemma measurePreserving_smul_prod {ν : MeasureTheory.Measure H} [@SFinite H _ ν]
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β : X → ENNReal} (m : Measurable β) :
    MeasurePreserving (fun p ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
    (μ.withDensity fun x ↦ ∫⁻ h, β (h • x) ∂ν.inv) := ⟨by fun_prop,
  by ext; erw [map_apply, prod_apply_symm, withDensity_apply, lintegral_lintegral_swap,
       lintegral_map]; congr!
     rw [← (measurePreserving_smul ‹_› _).setLIntegral_comp_preimage, withDensity_apply]
     repeat measurability⟩
```

## `IsCutoff.measurePreserving`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 48)**

```lean
@[to_additive] lemma IsCutoff.measurePreserving :
    IsCutoff ν β → MeasurePreserving (fun p ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ
    | ⟨m, _⟩ => by convert measurePreserving_smul_prod m <;> simp_all
```

## `identDistrib_orbitMeasure`

> Independence of the cutoff: for H acting measurably on X, ν inversion invariant on H, μ
> H-invariant on X (both s-finite) and any cutoff β, an H-invariant measurable F has the same
> distribution under βμ as under the quotient measure `orbitMeasure`.

**Lemma**

For any parameter of type $\mathord{\text{IsCutoff}}\left(\nu, \beta\right)$ $\mathord{\text{hβ}}$, if $\mathord{\text{Measurable}}\left(F\right)$ holds and (For any parameter of type $H$ $h$, parameter $x$, $F\left(h \cdot x\right)$ equals $F\left(x\right)$), then $\mathord{\text{IdentDistrib}}\left(F, F, \mathord{\text{orbitMeasure}}\left(\nu, \mu\right), \mathord{\text{μ.withDensity}}\left(\beta\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hβ}} : \mathord{\text{IsCutoff}}\left(\nu, \beta\right), \\
\mathord{\text{Measurable}}\left(F\right)\;\Longrightarrow \\
\left(\forall\, h : H,\;x,\quad F\left(h \cdot x\right) = F\left(x\right)\right)\;\Longrightarrow \\
\mathord{\text{IdentDistrib}}\left(F, F, \mathord{\text{orbitMeasure}}\left(\nu, \mu\right), \mathord{\text{μ.withDensity}}\left(\beta\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma identDistrib_orbitMeasure (hβ : IsCutoff ν β) : Measurable F →
  (∀ (h : H) x, F (h • x) = F x) → IdentDistrib F F (orbitMeasure ν μ) (μ.withDensity β)
```

## `IsCutoff.ae_lt_top`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 59)**

```lean
lemma IsCutoff.ae_lt_top : IsCutoff ν β → ∀ᵐ x ∂μ, β x < ⊤ | h@⟨_, _⟩ => by simp (disch :=
  measurability) [← h.measurePreserving.hasLaw.ae_iff, ae_prod_iff_ae_ae, MeasureTheory.ae_lt_top]
```

## `IsCutoff.integral_orbitMeasure`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 62)**

```lean
lemma IsCutoff.integral_orbitMeasure (h : IsCutoff ν β) (i : ∀ (h : H) y, f (h • y) = f y) (m :
  Measurable f := by fun_prop) : (orbitMeasure ν μ)[f] = ∫ y, (β y).toReal • f y ∂μ :=
  (identDistrib_orbitMeasure h m
  i).integral_eq.trans (integral_withDensity_eq_integral_toReal_smul h.1 h.ae_lt_top _)
```

## `measurePreserving_orbitMeasure`

> Unfolding: let H act measurably on X with a cutoff, ν s-finite and inversion invariant on H,
> μ s-finite and H-invariant on X. Then (x, h) ↦ hx is measurable and carries βμ × ν to μ,
> where βμ is `orbitMeasure` for the chosen cutoff β.
> 
> Known result: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity.

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(p \mapsto \mathord{\text{p.2}} \cdot \mathord{\text{p.1}}, \mathord{\text{orbitMeasure}}\left(\nu, \mu\right).\mathord{\text{prod}}\left(\nu\right), \mu\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(p \mapsto \mathord{\text{p.2}} \cdot \mathord{\text{p.1}}, \mathord{\text{orbitMeasure}}\left(\nu, \mu\right).\mathord{\text{prod}}\left(\nu\right), \mu\right)
$$

**Lean declaration (line 75)**

```lean
@[to_additive measurePreserving_addOrbitMeasure] lemma measurePreserving_orbitMeasure :
  MeasurePreserving (fun p ↦ p.2 • p.1)
  ((orbitMeasure ν μ).prod ν) μ
```

## `dense_of_ae_orbitMeasure`

> Let the action of H on X have a cutoff and let the invariant measure μ be positive on
> nonempty open sets. An H-stable property that holds almost everywhere for the quotient
> measure `orbitMeasure` holds on a dense subset of X.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 82)**

```lean
lemma dense_of_ae_orbitMeasure [TopologicalSpace X] [BorelSpace X] [μ.IsOpenPosMeasure] {p : X → _}
    (i : ∀ (h : H) x, p x → p (h • x)) (e : ∀ᵐ x ∂orbitMeasure ν μ, p x) : Dense {x | p x} :=
  .of_closure
  (dense_of_ae ((measurePreserving_orbitMeasure.hasLaw.ae_iff measurableSet_closure.mem).1
  ((quasiMeasurePreserving_fst.ae e).mono (by grind [subset_closure]))))
```

## `lintegral_orbitMeasure_lintegral`

> Unfolding: let H act measurably on X preserving the s-finite μ, with ν an s-finite
> inversion-invariant measure on H admitting a cutoff. For measurable f : X → [0,∞],
> integrating x ↦ ∫_H f(hx) dν over H\X gives ∫_X f dμ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 91)**

```lean
@[to_additive lintegral_addOrbitMeasure_lintegral] lemma lintegral_orbitMeasure_lintegral {f} :
    Measurable f → ∫⁻ x, ∫⁻ h, f (h • x) ∂ν ∂orbitMeasure ν μ = ∫⁻ x, f x ∂μ :=
    (.trans (lintegral_lintegral (by fun_prop)) <| measurePreserving_orbitMeasure.lintegral_comp ·)
```

## `integral_rpow_neg_le_of_layers`

> Let u ≥ 1 be measurable, ν{u ≤ R} ≤ (K R^e)^d · V for R ≥ 1, ed < A, V finite, K ≥ 0 and A ≤
> c(A − ed). Then u^(−A) is integrable and ∫ u^(−A) dν ≤ K^d c V.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 97)**

```lean
lemma integral_rpow_neg_le_of_layers {K} (A : ℝ) {e d : ℕ} {S} {_ : MeasurableSpace S} {ν :
  Measure S} {u : S → ℝ} {V} (h : ∀ s, 1 ≤ u s) (H : ∀ R ≥ 1, ν {s | u s ≤ R} ≤ .ofReal
  ((K * R ^ e) ^ d) * V) c (hV : V ≠ ⊤) (m : Measurable u := by fun_prop) (hK : 0 ≤ K := by bound)
  (hA : e * d < A := by norm_cast; lia) (hc : A ≤ c * (A - e * d) := by norm_cast; lia) :
  Integrable (u · ^ (-A)) ν ∧ ∫ s, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal := by
  have : 0 ≤ c := by nlinarith
  suffices : lintegral .. ≤ .ofReal c * ∫⁻ _, .ofReal (1 ^ (A - e * d)) ∂(.ofReal K ^ d * V) •
    .dirac ()
  grw [Integrable, integral_eq_lintegral_of_nonneg_ae, hasFiniteIntegral_iff_ofReal, this]
  case' this => simp_rw [rpow_neg_eq_inv_rpow]
                repeat rw [lintegral_rpow_eq_lintegral_meas_le_mul]
                nth_grw 1 [hc, ENNReal.ofReal_mul, mul_assoc, setLIntegral_mono' _ fun t o ↦ ?_]
  all_goals simp [*, EventuallyLE, (h _).trans', m.aemeasurable, hA.trans_le', mul_nonneg, field,
    rpow_nonneg, (m.pow_const (-A)).aestronglyMeasurable] <;> try finiteness
  by_cases t ≤ 1 <;> simp_all [le_inv_comm₀ o.out, (h _).trans_lt', ← one_le_inv₀, mt (h _).trans]
  grw [H] <;> simp (disch := bound) [*, rpow_sub, rpow_mul, mul_pow, division_def]
  ac_nf
```

## `encard_le_of_separated`

> Packing bound: in a finite-dimensional real normed space V, if the points f(i), i in S, have
> pairwise distances at least m > 0 and norms at most R, with R ≥ 0, then S has at most (1 +
> 2R/m)^{dim V} elements.

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{Set.Pairwise}}\left(S, \left(m \le \left\lVert f\left(\mathord{\cdot}\right) - f\left(\mathord{\cdot}\right) \right\rVert\right)\right)$ $\mathord{\text{hf}}$, assuming $0$ is less than $m$ (denoted by $\mathord{\text{hm}}$) and $0$ is less than or equal to $R$ (denoted by $\mathord{\text{hR}}$) and For any parameter $i$, if $i$ belongs to $S$, then $\left\lVert f\left(i\right) \right\rVert$ is less than or equal to $R$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{S.encard}}$ is less than or equal to $\mathord{\text{ENNReal.ofReal}}\left(\left(1 + \frac{2 \cdot R}{m}\right)^{\mathord{\text{finrank}}\left(\mathbb{R}, V\right)}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hm}} : 0 < m,\; \mathord{\text{hR}} : 0 \le R,\; S,\; \mathord{\text{hf}} : \mathord{\text{Set.Pairwise}}\left(S, \left(m \le \left\lVert f\left(\mathord{\cdot}\right) - f\left(\mathord{\cdot}\right) \right\rVert\right)\right),\; \mathord{\text{hs}} : \forall\, i,\quad i \in S \Longrightarrow \left\lVert f\left(i\right) \right\rVert \le R, \\
\mathord{\text{S.encard}} \le \mathord{\text{ENNReal.ofReal}}\left(\left(1 + \frac{2 \cdot R}{m}\right)^{\mathord{\text{finrank}}\left(\mathbb{R}, V\right)}\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma encard_le_of_separated (hm : 0 < m) (hR : 0 ≤ R) {S} (hf : Set.Pairwise S (m ≤ ‖f · - f ·‖))
    (hs : ∀ i ∈ S, ‖f i‖ ≤ R) : S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V)
```

## `tsum_le_of_separated`

> Let points f_i of a real normed space of dimension d have mutual distances at least m > 0,
> with ‖f_i‖ ≤ R u_i, u_i ≥ 1, R ≥ 0. If A > d and A ≤ c(A − d), then ∑ u_i^(−A) converges and
> is ≤ (1 + 2R/m)^d c.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 130)**

```lean
lemma tsum_le_of_separated {c : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hf : Pairwise (m ≤ ‖f · - f ·‖)) {u :
    I → _} (h1 : ∀ i, 1 ≤ u i) (hu : ∀ i, ‖f i‖ ≤ R * u i) (hA : finrank ℝ V < A) (hc : A ≤ c * (A -
    finrank ℝ V)) : Summable (u · ^ (-A)) ∧ ∑' i, u i ^ (-A) ≤ (1 + 2 * R / m) ^ finrank ℝ V * c :=
    .elim (by simp [count, integral_sum_measure ‹_›, integrable_count_iff.1 · |>.of_norm]; tauto)
    (integral_rpow_neg_le_of_layers A (e := 1) (ν := @count I ⊤) (V := 1) h1 (by
    simp_intro .. [count_apply]; grw [encard_le_of_separated hm _ (by tauto) (by grw [hu]; bound)]
    gcongr; grind; bound) c nofun)
```

## `tsum_inv_pow_le_of_separated`

> Let points f_i of a real normed space of finite dimension d have norms and mutual distances
> at least m > 0. For an integer n ≥ d + 2, ∑ ‖f_i‖^(−n) converges and is at most (5/m)^n.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 141)**

```lean
lemma tsum_inv_pow_le_of_separated (hf : Pairwise (m ≤ ‖f · - f ·‖)) (h0 : ∀ i, m ≤ ‖f i‖) {n}
    (hn : finrank ℝ V + 2 ≤ n) : Summable (‖f ·‖⁻¹ ^ n) ∧ ∑' i, ‖f i‖⁻¹ ^ n ≤ (5 / m) ^ n := by
  have := tsum_le_of_separated hm hm.le hf ((one_le_inv_mul₀ hm).2 <| h0 ·) (by simp [field])
    (c := 1 + n * 2⁻¹) (A := n) (mod_cast by lia) (by rify at *; nlinarith)
  simp_all [mul_pow, tsum_mul_right, summable_mul_right_iff, ne_of_gt]
  grw [div_pow, le_div_iff₀, this.2, one_add_mul_le_pow, le_of_add_le_left hn, ← mul_pow] <;> bound
```

## Lean context

```lean
open Classical Filter MeasureTheory Metric Module ProbabilityTheory Real MeasureTheory.Measure

to_additive_name_hint Quot AddQuot

variable {H X W Y} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W] {F : X → Y} {f : X → W}

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X] {ν} [@SFinite H _ ν]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β} [IsInvInvariant ν] {S : Subgroup H}

variable {V} {I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ} (hm : 0 < m) [c : HasCutoff ν X]

include hm in
```
