# Mathematical notes on `FlatCharts.lean`

Source file `src/New/RealPlace/FlatCharts.lean`

Declarations identified: 28.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> Part of: Tower method: pairings of kernels bounded floor by floor (see
> New.RealPlace.LocalTheorem).
> 
> This file: Gauge estimates: flat charts, fibre masses, nearness, supports and weights on floors.

## `Size.mem_vecsOfSize_of_heisenbergElem`

> Let u be a unit, v in V_{a+1}. If the column e*_{a+1} of (ν·ν(v,β) − 1)/u has size i for
> some ν in 𝒩_{<a}, then v/u and (β − τh(v,v))/u have size i.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 21)**

```lean
lemma Size.mem_vecsOfSize_of_heisenbergElem {S : Size T} {u :
  Aˣ} {t} : let v := inclMatrix A (↑) *ᵥ t.1; (∃ ν ∈ T.unipotentBelow a, u⁻¹.1 • (((ν *
    heisenbergElem a t).1.1 - 1) · (eStar a)) ∈ S.vecsOfSize i) → u⁻¹.1 • v ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2 - τ * star v ⬝ᵥ T.splitGram *ᵥ v) ∈ S.ofSize i := fun ⟨ν, hν, h⟩ ↦ by
  have E n k l := congr(_ * ($(unipotentBelow_mulVec_apply hν n k l) - _) ∈ _).mp (h k)
  simp [heisenbergElem, eichlerMap, vecMulVec, inclMatrix_val_mulVec, -inclMatrix] at *; grind
```

## `Level.isNear_mul_iff`

**Lemma**

assuming $\xi$ belongs to $\mathord{\text{unitriGroup}}\left(j\right)$ (denoted by $h$), $\mathord{\text{F.IsNear}}\left(j, \xi \cdot g\right)$ holds if and only if $\mathord{\text{F.IsNear}}\left(j, g\right)$ holds.

$$
\begin{gathered}
\forall\, h : \xi \in \mathord{\text{unitriGroup}}\left(j\right), \\
\mathord{\text{F.IsNear}}\left(j, \xi \cdot g\right) \iff \mathord{\text{F.IsNear}}\left(j, g\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma Level.isNear_mul_iff (h : ξ ∈ unitriGroup j) : F.IsNear j (ξ * g) ↔ F.IsNear j g
```

## `Level.IsNear.of_floorGroup_mul`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 31)**

```lean
lemma Level.IsNear.of_floorGroup_mul (h : F.IsNear i (x * g)) (hx : x ∈ GT j) (ha : j ≤
  i := by first | rfl | lia) :
  F.IsNear j g := (isNear_mul_iff (mem_unitriGroup_of_mem_floorGroup hx)).1 (by grind [IsNear])
```

## `Level.measurableSet_isNear`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 35)**

```lean
lemma Level.measurableSet_isNear : MeasurableSet {g | F.IsNear j g} := ((isClosed_of_entries_eq_one
  (S := unitriGroup j) .rfl).mul_right_of_isCompact F.box_spec.1).measurableSet.congr
  (ext fun _ ↦ inv_surjective.exists.trans (by simp [IsNear, inv_mul_eq_iff_eq_mul]))
```

## `Level.upperMeasure_isNear_le`

> If every floor a ≤ ϱ has mass at most V, then for any l and c the measure θ_{ϱ+1} ∗ ⋯ ∗ θ_l
> gives the σ with σc in 𝖴·(box) mass at most V^{ϱ+1−l}.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 41)**

```lean
lemma Level.upperMeasure_isNear_le {V} (hV : ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1) l c :
    F.upperMeasure l {g | F.IsNear (𝔰.ϱ + 2) (g * c)} ≤ V ^ (𝔰.n - l) := by
  induction' e : _ - l with i ih generalizing l c
  cases (by lia : l = 𝔰.n ∨ 𝔰.ϱ + 2 - l = 0) <;>
    simp [*, descConv, IsNear, measureH_spec, indicator_apply_le', -Subtype.exists]
  erw [upperMeasure_eq_succ_mconv,
    mconv_apply_eq_lintegral (measurable_mul_const c measurableSet_isNear)]
  simp [-upperMeasure, FloorMassLe] at *
  grw [← setLIntegral_eq_of_support_subset, ih, setLIntegral_const, hV ⟨l, by lia⟩ _ c.2, pow_succ]
  exacts [by lia, support_subset_iff'.2 fun _ _ ↦
    mono_null (by grind [IsNear.of_floorGroup_mul]) (ae_descConv_mem ae_floorMeasure_mem)]
```

## `Level.isOpen_floorValues`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 53)**

```lean
lemma Level.isOpen_floorValues : IsOpen {((x, y), c) : _ × A | c ∈ F.floorValues a x y} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨w, _⟩ ↦ ⟨ofPred _, fun _ ↦ (⟨_, ⟨·, by grind⟩,
  update_self _ _ w⟩), by apply_rules [IsOpen.and, F.ball_spec.1.preimage] <;> fun_prop, by aesop⟩
```

## `Level.floorValues_mul`

**Lemma**

assuming $\xi$ belongs to $\mathord{\text{unitriGroup}}\left(a + 1\right)$ (denoted by $h$), $\mathord{\text{F.floorValues}}\left(a, \xi \cdot x, y\right)$ equals $\mathord{\text{F.floorValues}}\left(a, x, y\right)$.

$$
\begin{gathered}
\forall\, h : \xi \in \mathord{\text{unitriGroup}}\left(a + 1\right), \\
\mathord{\text{F.floorValues}}\left(a, \xi \cdot x, y\right) = \mathord{\text{F.floorValues}}\left(a, x, y\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Level.floorValues_mul (h : ξ ∈ unitriGroup (a + 1)) : F.floorValues a (ξ * x) y =
  F.floorValues a x y
```

## `Level.volume_floorValues_ne_zero_ne_top`

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 63)**

```lean
@[simp] lemma Level.volume_floorValues_ne_zero_ne_top : volume (F.floorValues a x y) ≠ 0 ∧
  volume (F.floorValues a x y) ≠ ∞ := ⟨(isOpen_floorValues.preimage (.prodMk_right (x,
  y))).measure_ne_zero _ ⟨0, 0, by simp [ball_spec]⟩, (((F.ball_spec.2.2.preimage_smul x⁻¹).image
  (by fun_prop)).measure_ne_top <| measure_mono_top (image_mono fun _ ↦ (subset_closure ·.1.1)) ·)⟩
```

## `Level.floorWeight_succ`

**Lemma**

$\mathord{\text{F.floorWeight}}\left(a + 1, x, y\right)$ equals $\mathord{\text{F.floorWeight}}\left(a, x, y\right) \cdot \mathord{\text{volume}}\left(\mathord{\text{F.floorValues}}\left(a, x, y\right)\right)^{\mathord{\text{F.volumeExponent}}}$.

$$
\mathord{\text{F.floorWeight}}\left(a + 1, x, y\right) = \mathord{\text{F.floorWeight}}\left(a, x, y\right) \cdot \mathord{\text{volume}}\left(\mathord{\text{F.floorValues}}\left(a, x, y\right)\right)^{\mathord{\text{F.volumeExponent}}}
$$

**Lean declaration (line 68)**

```lean
lemma Level.floorWeight_succ : F.floorWeight (a + 1) x y =
  F.floorWeight a x y * volume (F.floorValues a x y) ^ F.volumeExponent
```

## `Level.floorWeight_ne_zero_and_ne_top`

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 72)**

```lean
@[simp] lemma Level.floorWeight_ne_zero_and_ne_top : F.floorWeight j x y ≠ 0 ∧
  F.floorWeight j x y ≠ ∞ := by simp [floorWeight, prod_ne_top, prod_eq_zero_iff]
```

## `Level.floorWeight_mul_left`

**Lemma**

$\mathord{\text{F.floorWeight}}\left(j, \xi \cdot x, y\right)$ equals $\mathord{\text{F.floorWeight}}\left(j, x, y\right)$.

$$
\mathord{\text{F.floorWeight}}\left(j, \xi \cdot x, y\right) = \mathord{\text{F.floorWeight}}\left(j, x, y\right)
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma Level.floorWeight_mul_left : F.floorWeight j (ξ * x) y = F.floorWeight j x y
```

## `Level.invWeight_mul`

**Lemma**

$\mathord{\text{F.invWeight}}\left(j, x, \xi \cdot g\right)$ equals $\mathord{\text{F.invWeight}}\left(j, x, g\right)$.

$$
\mathord{\text{F.invWeight}}\left(j, x, \xi \cdot g\right) = \mathord{\text{F.invWeight}}\left(j, x, g\right)
$$

**Lean declaration (line 80)**

```lean
@[simp] lemma Level.invWeight_mul : F.invWeight j x (ξ * g) =
  F.invWeight j x g
```

## `measurable_floorWeight`

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 84)**

```lean
@[fun_prop] lemma measurable_floorWeight : Measurable ↿(F.floorWeight j) := measurable_prod _ fun _
  _ ↦ (measurable_measure_prodMk_left isOpen_floorValues.measurableSet).pow_const _
```

## `Level.measurable_invWeight`

**Lemma**

$\mathord{\text{Measurable}}\left(\mathord{\text{F.invWeight}}\left(j, x\right)\right)$ holds.

$$
\mathord{\text{Measurable}}\left(\mathord{\text{F.invWeight}}\left(j, x\right)\right)
$$

**Lean declaration (line 87)**

```lean
@[fun_prop] lemma Level.measurable_invWeight : Measurable (F.invWeight j x)
```

## `measurableSet_vecsOfSize`

**Lemma**

For any parameter $n$, assuming $n$ is a finite type, $\mathord{\text{MeasurableSet}}\left(\mathord{\text{Γ.vecsOfSize}}\left(\left(n := n\right), j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right], \\
\mathord{\text{MeasurableSet}}\left(\mathord{\text{Γ.vecsOfSize}}\left(\left(n := n\right), j\right)\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma measurableSet_vecsOfSize {n} [Fintype n] :
  MeasurableSet (Γ.vecsOfSize (n := n) j)
```

## `mem_vecsOfSize_of_floorBasis_mulVec`

**Lemma**

For any parameter $x$, assuming $\mathord{\text{F.floorBasis}}\left(b\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$ belongs to $\mathord{\text{Γ.vecsOfSize}}\left(j\right)$ (denoted by $h$), $x$ belongs to $\mathord{\text{Γ.vecsOfSize}}\left(j + 4\right)$.

$$
\begin{gathered}
\forall\, x,\; h : \mathord{\text{F.floorBasis}}\left(b\right) \cdot \mathord{\text{ᵥ}}\left(x\right) \in \mathord{\text{Γ.vecsOfSize}}\left(j\right), \\
x \in \mathord{\text{Γ.vecsOfSize}}\left(j + 4\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma mem_vecsOfSize_of_floorBasis_mulVec {x} (h : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j) :
  x ∈ Γ.vecsOfSize (j + 4)
```

## `HasFibreBound`

> In the basis of V_b, q is a product measure in (fixed, orthonormal, fibre) coordinates,
> whose fibres give points of size j+4 mass at most μ(fixed coordinates), with ∫μ ≤ M.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 103)**

```lean
def HasFibreBound (Γ : Gauge F) b q j M := ∃ (Z : Type) (_ : MeasurableSpace Z)
  (ζ : Measure Z), ∃ ρ k μ, SFinite ζ ∧ MeasurePreserving k ((volume.prod volume).prod ζ) ρ ∧ ρ.map
  (F.floorBasis b *ᵥ ·) = q ∧ (∀ r, r.1 = ((k r (inl 1), k r ∘ inr ∘ inl), k r ∘ inr ∘ inr ∘ inl))
  ∧ Measurable μ ∧ (∀ p w, ζ {z | k ((p, w), z) ∈ Γ.vecsOfSize (j + 4)} ≤ μ p) ∧ ∫⁻ p, μ p ≤ M
```

## `setLIntegral_le_of_hasFibreBound`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 108)**

```lean
lemma setLIntegral_le_of_hasFibreBound {Φ G : _ → _} : Γ.HasFibreBound b q j M →
  (∀ p, Measurable (G p) ∧ ∫⁻ w, G p w ≤ K) → (∀ x ∈ Γ.vecsOfSize (j + 4), Φ (F.floorBasis b *ᵥ x) ≤
  G (x (inl 1), x ∘ inr ∘ inl) (x ∘ inr ∘ inr ∘ inl)) → ∫⁻ x in Γ.vecsOfSize j, Φ x ∂q ≤ M * K := by
  rintro ⟨Z, _, ζ, _, k, μ, _, ⟨_, rfl⟩, rfl, _, _, hμ, hM⟩ hG _
  grw [← lintegral_indicator, lintegral_map_le _ (by fun_prop),
    lintegral_map_le _ (by fun_prop), ← hM, lintegral_prod_le,
    lintegral_prod_le, ← lintegral_mul_const]
  gcongr
  grw [mul_comm, ← (hG ‹_›).2, ← lintegral_mul_const, ← hμ _ ‹_›, ← lintegral_indicator_const_le]
  gcongr; repeat grind [indicator, mem_vecsOfSize_of_floorBasis_mulVec, zero_le,
    measurableSet_vecsOfSize]
```

## `hasFibreBound_floorQuadric_of_le`

> If the cone measure δ₀ on the hyperbolic planes of the chart of V_b gives the vectors of
> size j+5 mass at most M, then the quadric measure δ^(b) satisfies the fibre bound
> `Gauge.HasFibreBound` at size j with constant M.

**Lemma**

assuming $\mathord{\text{quadricMeasure}}\left(\mathord{\text{hyperbolicGram}}\left(\mathord{\text{FloorPairs}}\left(b, m\right), \left(0 : \mathord{\text{Matrix}}\left(\mathord{\text{Empty}}\,\ldots\right)\right)\right), 0, \mathord{\text{Γ.vecsOfSize}}\left(j + 5\right)\right)$ is less than or equal to $M$ (denoted by $e$), $\mathord{\text{Γ.HasFibreBound}}\left(b, \mathord{\text{F.floorQuadric}}\left(b\right), j, M\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{quadricMeasure}}\left(\mathord{\text{hyperbolicGram}}\left(\mathord{\text{FloorPairs}}\left(b, m\right), \left(0 : \mathord{\text{Matrix}}\left(\mathord{\text{Empty}}\,\ldots\right)\right)\right), 0, \mathord{\text{Γ.vecsOfSize}}\left(j + 5\right)\right) \le M, \\
\mathord{\text{Γ.HasFibreBound}}\left(b, \mathord{\text{F.floorQuadric}}\left(b\right), j, M\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma hasFibreBound_floorQuadric_of_le (e : quadricMeasure (hyperbolicGram (FloorPairs b m) (0 :
  Matrix Empty ..)) 0 (Γ.vecsOfSize (j + 5)) ≤ M) : Γ.HasFibreBound b (F.floorQuadric b) j M
```

## `hasFibreBound_floorQuadric`

> In a gauge, the quadric measure δ^(b) on V_b satisfies the fibre bound `Gauge.HasFibreBound`
> at size j with constant Λ^{99(ϱ+1)(j+6)}.

**Lemma**

$\mathord{\text{Γ.HasFibreBound}}\left(b, \mathord{\text{F.floorQuadric}}\left(b\right), j, \mathord{\text{Γ.Λ}}^{99 \cdot \mathord{\text{𝔰.n}} \cdot \left(j + 6\right)}\right)$ holds.

$$
\mathord{\text{Γ.HasFibreBound}}\left(b, \mathord{\text{F.floorQuadric}}\left(b\right), j, \mathord{\text{Γ.Λ}}^{99 \cdot \mathord{\text{𝔰.n}} \cdot \left(j + 6\right)}\right)
$$

**Lean declaration (line 135)**

```lean
lemma hasFibreBound_floorQuadric : Γ.HasFibreBound b (F.floorQuadric b) j (Γ.Λ ^ (99 * 𝔰.n *
  (j + 6)))
```

## `hasFibreBound_floorVolume`

> For a gauge with constant Λ, every b ≤ ϱ and every j, the volume measure of V_b satisfies
> the fibre bound `Gauge.HasFibreBound` for coordinates of size j+4, with total bound
> Λ^(99n(j+6)), n = ϱ + 1.

**Lemma**

$\mathord{\text{Γ.HasFibreBound}}\left(b, \mathord{\text{floorVolume}}\left(b\right), j, \mathord{\text{Γ.Λ}}^{99 \cdot \mathord{\text{𝔰.n}} \cdot \left(j + 6\right)}\right)$ holds.

$$
\mathord{\text{Γ.HasFibreBound}}\left(b, \mathord{\text{floorVolume}}\left(b\right), j, \mathord{\text{Γ.Λ}}^{99 \cdot \mathord{\text{𝔰.n}} \cdot \left(j + 6\right)}\right)
$$

**Lean declaration (line 141)**

```lean
lemma hasFibreBound_floorVolume : Γ.HasFibreBound b (floorVolume b) j (Γ.Λ ^ (99 * 𝔰.n *
  (j + 6)))
```

## `lintegral_heisenbergMeasure_le`

> For a unit u and measurable Ψ, suppose Φ(ν(v,β)) ≠ 0, v ∈ V_{a+1}, forces Φ(ν(v,β)) ≤ Ψ(v/u)
> and column e*_{a+1} of (ν'ν(v,β)⁻¹−1)/u of size j for some ν' ∈ 𝒩_{<a}. Then ∫Φ dη_a ≤
> fl_a(u)Λ^{j+2}∫_{size j}Ψ dv.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 153)**

```lean
lemma lintegral_heisenbergMeasure_le {Φ Ψ : _ → _} (u : Aˣ) (k : ∫⁻ x in Γ.vecsOfSize j,
  Ψ x ∂floorVolume a.succ ≤ M) (h : ∀ t, let n := heisenbergElem a t; Φ n ≠ 0 →
    (∃ ν ∈ T.unipotentBelow a, u⁻¹.1 • (((ν * n⁻¹).1.1 - 1) · (eStar a)) ∈ Γ.vecsOfSize j) ∧
  Φ n ≤ C * Ψ (u⁻¹.1 • inclMatrix A (·.1) *ᵥ t.1)) (e : F.floorModulus a u * (Γ.Λ ^ (j + 2) * M) ≤
  K := by simp [floorModulus]; ring_nf; gcongr <;> simp) (m : Measurable Ψ := by fun_prop) : ∫⁻ n,
  Φ n ∂heisenbergMeasure a ≤ C * K := by
  grw [← e, mul_rotate', mul_rotate, floorModulus, mul_mul_mul_comm, mul_assoc, heisenbergMeasure,
    dite_eq_left, ← k, ← lintegral_mul_const, setLIntegral_map, ← lintegral_indicator_le,
    lintegral_map_le, ← lintegral_mul_const', lintegral_prod_le,
    lintegral_eq_mul_lintegral_map (map_mulVec_volume _ (u.1 • 1) _), lintegral_map_le]
  gcongr; simp [↓card_succ_le_floorOf]
  choose V E using fun {t} n ↦
    mem_vecsOfSize_of_heisenbergElem (heisenbergElem_inv (T := T) ▸ (h t n).1)
  grw [← setLIntegral_eq_of_support_subset .rfl, setLIntegral_mono _ fun t n ↦ ?_,
    setLIntegral_const, skewMeasure_le_of_sub_mem u⁻¹ fun z h y k ↦ Eq.subst (by simp; ring)
    (sub_mem_ofSize (Γ.mul_mem_ofSize Γ.data_mem_ofSize.2.2 (sub_mem_ofSize (E k.1) (E h.1)))
    (mem_ofSize_mono (sub_mem_ofSize (E h.2) (E k.2))))]
  any_goals grw [(h _ n).2, mul_comm, indicator_of_mem (by simpa [mulVec_neg] using V n)]
  repeat' first | fun_prop | simp [one_le_c_and_ne_top, ↓measurableSet_vecsOfSize, smul_smul,
    mul_pow, ← pow_mul, ← rpow_mul_natCast]
  grw [volume_le]; bound
```

## `setLIntegral_orthonormalPart_le`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 175)**

```lean
lemma setLIntegral_orthonormalPart_le {φ} (h : Γ.HasFibreBound b q j M) (k : ∫⁻ w in Γ.vecsOfSize
  (j + 4), φ w ≤ K) (m : Measurable φ := by fun_prop) : ∫⁻ x in Γ.vecsOfSize j,
  φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ x) ∂q ≤ M * K := setLIntegral_le_of_hasFibreBound h
  (fun _ ↦ ⟨m.indicator measurableSet_vecsOfSize, by grw [lintegral_indicator_le, k]⟩) fun x e ↦ by
  simpa [← mulVec_mulVec, comp_def, e _, show F.orthonormalPart =
    (F.floorBasis b).toCols₂.toCols₂.toCols₁ by simp [entrywise, floorBasis]] using! congr(φ
    (($(gram_floorBasis ..) *ᵥ x) ∘ inr ∘ inr ∘ inl)).le
```

## `measurableSet_positionsOfSize`

**Lemma**

$\mathord{\text{MeasurableSet}}\left(\mathord{\text{Γ.positionsOfSize}}\right)$ holds.

$$
\mathord{\text{MeasurableSet}}\left(\mathord{\text{Γ.positionsOfSize}}\right)
$$

**Lean declaration (line 183)**

```lean
lemma measurableSet_positionsOfSize : MeasurableSet Γ.positionsOfSize
```

## `conj_mul_inv_close_to_one`

> Let g lie in the box, and let x, y be positions with (x−1)/𝑔 and (y−1)/𝑔 of size 1, 𝑔 the
> unit of the level. Then (gx(gy)⁻¹ − 1)/𝑔 has size 14.

**Lemma**

assuming $g$ belongs to $\mathord{\text{F.boxSet}}$ (denoted by $\mathord{\text{hg}}$) and $x$ belongs to $\mathord{\text{Γ.positionsOfSize}}$ (denoted by $h$) and $y$ belongs to $\mathord{\text{Γ.positionsOfSize}}$ (denoted by $k$) and $\sigma$ equals $g \cdot x \cdot \left(g \cdot y\right)^{-1}$ (denoted by $e$), $\mathord{\text{Γ.HasMatSize}}\left(14, \mathord{\text{F.g}}^{-1}.1 \cdot \left(\mathord{\text{σ.1.1}} - 1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : g \in \mathord{\text{F.boxSet}},\; h : x \in \mathord{\text{Γ.positionsOfSize}},\; k : y \in \mathord{\text{Γ.positionsOfSize}},\; e : \sigma = g \cdot x \cdot \left(g \cdot y\right)^{-1}, \\
\mathord{\text{Γ.HasMatSize}}\left(14, \mathord{\text{F.g}}^{-1}.1 \cdot \left(\mathord{\text{σ.1.1}} - 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma conj_mul_inv_close_to_one (hg : g ∈ F.boxSet) (h : x ∈ Γ.positionsOfSize) (k :
  y ∈ Γ.positionsOfSize) (e : σ = g * x * (g * y)⁻¹) : Γ.HasMatSize 14 (F.g⁻¹.1 • (σ.1.1 - 1))
```

## `orbitPoint_mem_vecsOfSize`

> In a gauge, let b ≤ ϱ, σ lie in H_b and g have entries of size i. If σg is near at b+1, then
> the vector σ⁻¹f_{b+1} has size i+6.

**Lemma**

For any parameter of type $\mathord{\text{Γ.HasMatSize}}\left(i, \mathord{\text{g.1.1}}\right)$ $\mathord{\text{hg}}$, assuming $\sigma$ belongs to $\mathord{\text{GT}}\left(b\right)$ (denoted by $\mathord{\text{hσ}}$), if $\mathord{\text{F.IsNear}}\left(b + 1, \sigma \cdot g\right)$ holds, then $\mathord{\text{orbitPoint}}\left(b, \sigma\right)$ belongs to $\mathord{\text{Γ.vecsOfSize}}\left(i + 6\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hσ}} : \sigma \in \mathord{\text{GT}}\left(b\right),\; \mathord{\text{hg}} : \mathord{\text{Γ.HasMatSize}}\left(i, \mathord{\text{g.1.1}}\right), \\
\mathord{\text{F.IsNear}}\left(b + 1, \sigma \cdot g\right)\;\Longrightarrow \\
\mathord{\text{orbitPoint}}\left(b, \sigma\right) \in \mathord{\text{Γ.vecsOfSize}}\left(i + 6\right)
\end{gathered}
$$

**Lean declaration (line 196)**

```lean
lemma orbitPoint_mem_vecsOfSize (hσ : σ ∈ GT b) (hg : Γ.HasMatSize i g.1.1) :
    F.IsNear (b + 1) (σ * g) → orbitPoint b σ ∈ Γ.vecsOfSize (i + 6)
```

## `exists_hasMatSize_of_isNear`

> In a gauge, let p be a head of length j ≤ ϱ. If g and w_p⁻¹g are near at j, some σ in H_j
> makes σg of size 60(ϱ+1)² and σw_p⁻¹g of size 99(ϱ+1)².

**Lemma**

For any parameter of type $\mathord{\text{Γ.IsHead}}\left(j, p\right)$ $\mathord{\text{hp}}$, assuming $j$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$ (denoted by $\mathord{\text{hj}}$), if $\mathord{\text{F.IsNear}}\left(j, g\right)$ holds and $\mathord{\text{F.IsNear}}\left(j, \mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot g\right)$ holds, then There exists parameter $\sigma$ such that $\sigma$ belongs to $\mathord{\text{GT}}\left(j\right)$ and ($\mathord{\text{Γ.HasMatSize}}\left(60 \cdot \mathord{\text{𝔰.n}}^{2}, \left(\sigma \cdot g\right).1.1\right)$ holds and $\mathord{\text{Γ.HasMatSize}}\left(99 \cdot \mathord{\text{𝔰.n}}^{2}, \left(\sigma \cdot \left(\mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot g\right)\right).1.1\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{hj}} : j \le \mathord{\text{𝔰.ϱ}},\; \mathord{\text{hp}} : \mathord{\text{Γ.IsHead}}\left(j, p\right), \\
\mathord{\text{F.IsNear}}\left(j, g\right)\;\Longrightarrow \\
\mathord{\text{F.IsNear}}\left(j, \mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot g\right)\;\Longrightarrow \\
\exists\, \sigma,\quad \sigma \in \mathord{\text{GT}}\left(j\right) \land \mathord{\text{Γ.HasMatSize}}\left(60 \cdot \mathord{\text{𝔰.n}}^{2}, \left(\sigma \cdot g\right).1.1\right) \land \mathord{\text{Γ.HasMatSize}}\left(99 \cdot \mathord{\text{𝔰.n}}^{2}, \left(\sigma \cdot \left(\mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot g\right)\right).1.1\right)
\end{gathered}
$$

**Lean declaration (line 203)**

```lean
lemma exists_hasMatSize_of_isNear (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) : F.IsNear j g →
  F.IsNear j ((weylElem j p)⁻¹ * g) → ∃ σ ∈ GT j, Γ.HasMatSize (60 * 𝔰.n ^ 2) (σ * g).1.1 ∧
  Γ.HasMatSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).1.1
```

## `hasMatSize_sub_one_of_floorValues`

> Let p, q be heads of length j for a gauge S, with c/g of Γ-size 1 for c of S-size 10(ϱ+1) if
> j ≠ 0. If ux, vy lie in the box (u, v ∈ 𝖴), (vy−ux)/g has Γ-size 2, w_p⁻¹x, w_q⁻¹y are near
> at j, and each 𝔤_a(x,y), a > j, holds a unit with inverse of Γ-size 1, then (x⁻¹y−1)/g has
> Γ-size 99(ϱ+1).

**Lemma**

For any parameter $q$, parameter of type $\mathord{\text{Gauge}}\left(F\right)$ $S$, parameter of type $\mathord{\text{S.IsHead}}\left(j, p\right)$ $\mathord{\text{hp}}$, parameter of type $\mathord{\text{S.IsHead}}\left(j, q\right)$ $\mathord{\text{hq}}$, assuming $j$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$ (denoted by $\mathord{\text{hj}}$) and if $j$ does not equal $0$, then For any parameter $c$, if $c$ belongs to $\mathord{\text{S.ofSize}}\left(10 \cdot \mathord{\text{𝔰.n}}\right)$, then $\mathord{\text{F.g}}^{-1} \cdot c$ belongs to $\mathord{\text{Γ.ofSize}}\left(1\right)$ (denoted by $\mathord{\text{hS}}$), if (There exists parameter $u$ such that $u$ belongs to $\mathord{\text{T.besselU}}$ and (There exists parameter $v$ such that $v$ belongs to $\mathord{\text{T.besselU}}$ and ($u \cdot x$ belongs to $\mathord{\text{F.boxSet}}$ and ($v \cdot \left(x \cdot y\right)$ belongs to $\mathord{\text{F.boxSet}}$ and $\mathord{\text{Γ.HasMatSize}}\left(2, \mathord{\text{F.g}}^{-1}.1 \cdot \left(\left(v \cdot \left(x \cdot y\right)\right).1.1 - \left(u \cdot x\right).1.1\right)\right)$ holds)))) and $\mathord{\text{F.IsNear}}\left(j, \mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot x\right)$ holds and $\mathord{\text{F.IsNear}}\left(j, \mathord{\text{weylElem}}\left(j, q\right)^{-1} \cdot \left(x \cdot y\right)\right)$ holds and (For any parameter $a$, if $j$ is less than or equal to $\mathord{\text{a.1}}$, then There exists parameter of type $\mathord{\text{Aˣ}}$ $c$ such that $\uparrow c$ belongs to $\mathord{\text{F.floorValues}}\left(a, x, y\right)$ and $\uparrow c^{-1}$ belongs to $\mathord{\text{Γ.ofSize}}\left(1\right)$), then $\mathord{\text{Γ.HasMatSize}}\left(99 \cdot \mathord{\text{𝔰.n}}, \mathord{\text{F.g}}^{-1}.1 \cdot \left(\mathord{\text{y.1.1}} - 1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, q,\; S : \mathord{\text{Gauge}}\left(F\right),\; \mathord{\text{hj}} : j \le \mathord{\text{𝔰.ϱ}},\; \mathord{\text{hp}} : \mathord{\text{S.IsHead}}\left(j, p\right),\; \mathord{\text{hq}} : \mathord{\text{S.IsHead}}\left(j, q\right),\; \mathord{\text{hS}} : j \ne 0 \to \left(\forall\, c,\quad c \in \mathord{\text{S.ofSize}}\left(10 \cdot \mathord{\text{𝔰.n}}\right) \Longrightarrow \mathord{\text{F.g}}^{-1} \cdot c \in \mathord{\text{Γ.ofSize}}\left(1\right)\right), \\
\left(\exists\, u,\quad u \in \mathord{\text{T.besselU}} \land \left(\exists\, v,\quad v \in \mathord{\text{T.besselU}} \land u \cdot x \in \mathord{\text{F.boxSet}} \land v \cdot \left(x \cdot y\right) \in \mathord{\text{F.boxSet}} \land \mathord{\text{Γ.HasMatSize}}\left(2, \mathord{\text{F.g}}^{-1}.1 \cdot \left(\left(v \cdot \left(x \cdot y\right)\right).1.1 - \left(u \cdot x\right).1.1\right)\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{F.IsNear}}\left(j, \mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot x\right)\;\Longrightarrow \\
\mathord{\text{F.IsNear}}\left(j, \mathord{\text{weylElem}}\left(j, q\right)^{-1} \cdot \left(x \cdot y\right)\right)\;\Longrightarrow \\
\left(\forall\, a,\quad j \le \mathord{\text{a.1}} \Longrightarrow \left(\exists\, c : \mathord{\text{Aˣ}},\quad \uparrow c \in \mathord{\text{F.floorValues}}\left(a, x, y\right) \land \uparrow c^{-1} \in \mathord{\text{Γ.ofSize}}\left(1\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{Γ.HasMatSize}}\left(99 \cdot \mathord{\text{𝔰.n}}, \mathord{\text{F.g}}^{-1}.1 \cdot \left(\mathord{\text{y.1.1}} - 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 215)**

```lean
lemma hasMatSize_sub_one_of_floorValues {q} (S : Gauge F) (hj : j ≤ 𝔰.ϱ) (hp : S.IsHead j p) (hq :
  S.IsHead j q) (hS : j ≠ 0 → ∀ c ∈ S.ofSize (10 * 𝔰.n), F.g⁻¹ * c ∈ Γ.ofSize 1) : (∃ u ∈ T.besselU,
  ∃ v ∈ T.besselU, u * x ∈ F.boxSet ∧ v * (x * y) ∈ F.boxSet ∧ Γ.HasMatSize 2 (F.g⁻¹.1 • ((v *
  (x * y)).1.1 - (u * x).1.1))) → F.IsNear j ((weylElem j p)⁻¹ * x) → F.IsNear j ((weylElem j q)⁻¹ *
  (x * y)) → (∀ a, j ≤ a.1 → ∃ c : Aˣ, ↑c ∈ F.floorValues a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) → Γ.HasMatSize
  (99 * 𝔰.n) (F.g⁻¹.1 • (y.1.1 - 1))
```

## Lean context

```lean
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure

attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul

variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)

include h in

include h in

namespace Gauge
```
