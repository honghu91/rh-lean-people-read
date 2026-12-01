# Mathematical notes on `ReproducingKernel.lean`

Source file `src/Lib/Adelic/CuspForms/ReproducingKernel.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> Part of: Comparison of simple trace formulas for unitary groups that differ only at real places
> (known result; see Lib.LocalGL.TraceFormula.TraceComparison).
> 
> This file: Forms reproduced by a cusp kernel decay rapidly; finite dimension at fixed level. A
> bounded Poincaré series projected term by term is a form of given level. Poincaré series of the
> idempotent kernel is a form of level K.

## `Space.exists_norm_mul_height_pow_le`

> Uniform decay: for a cusp kernel e, an open subgroup K of G_f and natural A there is R such
> that every form F of type e and level K with |F| ≤ c satisfies |F(g)|·ht(g)^A ≤ cR for all
> g.

**Lemma**

For any natural number $B$, parameter of type $\mathord{\text{IsCuspKernel}}\left(B, e\right)$ $\mathord{\text{he}}$, parameter of type $\mathord{\text{OpenSubgroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)$ $K$, parameter $A$, There exists parameter $R$ such that For any parameter $F$, $c$, if $\mathord{\text{V.IsForm}}\left(e, F\right)$ holds and $\mathord{\text{HasLevel}}\left(F, K\right)$ holds and (For any parameter $g$, $\left\lVert F\left(g\right) \right\rVert$ is less than or equal to $c$), then For any parameter $g$, $\left\lVert F\left(g\right) \right\rVert \cdot \mathord{\text{V.height}}\left(g\right)^{A}$ is less than or equal to $c \cdot R$.

$$
\begin{gathered}
\forall\, B\in \mathbb{N},\; \mathord{\text{he}} : \mathord{\text{IsCuspKernel}}\left(B, e\right),\; K : \mathord{\text{OpenSubgroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right),\; A, \\
\exists\, R,\quad \forall\, F, c,\quad \mathord{\text{V.IsForm}}\left(e, F\right) \Longrightarrow \mathord{\text{HasLevel}}\left(F, K\right) \Longrightarrow \left(\forall\, g,\quad \left\lVert F\left(g\right) \right\rVert \le c\right) \Longrightarrow \left(\forall\, g,\quad \left\lVert F\left(g\right) \right\rVert \cdot \mathord{\text{V.height}}\left(g\right)^{A} \le c \cdot R\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma Space.exists_norm_mul_height_pow_le {B : ℕ} (he : IsCuspKernel B e) (K :
  OpenSubgroup (Gf E n)) A : ∃ R, ∀ {F c}, V.IsForm e F → HasLevel F K → (∀ g, ‖F g‖ ≤ c) →
  ∀ g, ‖F g‖ * V.height g ^ A ≤ c * R
```

## `Space.IsForm.mem_rapidFunctions`

> If e is a cusp kernel on G_∞, every form F of type e for V decays rapidly: |F| times any
> power of the height is bounded.
> 
> Known result: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular
> forms.

**Lemma**

For any parameter of type $\mathord{\text{V.IsForm}}\left(e, F\right)$ $h$, $F$ belongs to $\mathord{\text{V.rapidFunctions}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{V.IsForm}}\left(e, F\right), \\
F \in \mathord{\text{V.rapidFunctions}}
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma Space.IsForm.mem_rapidFunctions (h : V.IsForm e F) : F ∈ V.rapidFunctions
```

## `Space.finite_levelSpace`

> If e is a cusp kernel on G_∞ and K is an open subgroup of G_f, the forms of type e fixed by
> K make up a finite-dimensional complex vector space.

**Lemma**

$\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(e\right), K\right)\right)$ holds.

$$
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(e\right), K\right)\right)
$$

**Lean declaration (line 54)**

```lean
lemma Space.finite_levelSpace : Module.Finite ℂ (levelSpace (V.formRep e) K)
```

## `Space.isForm_realConv`

> Let e be a cusp kernel on G_∞. If F is automorphic and x ↦ e(x)F(gx) is integrable on G_∞
> for every g, then R(e)F is a form of type e; in particular it is bounded.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 68)**

```lean
lemma Space.isForm_realConv : V.IsAutomorphic F → (∀ g, Integrable fun x ↦ e x * F (g * (x, 1))) →
    V.IsForm e (realConv e F) | ⟨c, r, K, l⟩, ht => have := finite_levelSpace he
  have m g t : MeasurableSet {x | ‖F (g * (x, 1))‖ ≤ t} := by measurability
  (by refine ((Submodule.subtype _ ∘ₗ (levelSpace (V.formRep e)
    K).subtype).range.closed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 (.congr ?_ <|
    AECover.integral_tendsto_of_countably_generated (l := .atTop) ⟨.of_forall (by aesop), m ·⟩ (ht
    _))) (.of_forall fun t ↦ exists_form_eq_realConv K ⟨c.stronglyMeasurable.indicator
    (c.norm.measurable (measurableSet_Iic (a := t))), |t|, ?_⟩ ?_ ?_ he.1)).elim (·.1.2 |> ·.subst)
    <;> simp +contextual [realConv, indicator, *, apply_ite, ← integral_indicator]; grind)
```

## `Space.exists_form_eq_tsum`

> Poincaré series: let e be a kernel on G_∞, c right invariant under an open K ⊆ G_f, and ∑_Γ
> c(γg) = ∑_i W_i(g) with countably many measurable W_i and ∑|W_i| bounded. Then ∑ R(e)W_i is
> a form of type e.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 83)**

```lean
lemma Space.exists_form_eq_tsum {s} {V : Space E n s} {e} (he : IsIdempotentKernel e) (K :
  OpenSubgroup _) {ι} [Countable ι] {W : ι → _} (hc : ∀ i, Measurable (W i)) {c} (hK : HasLevel c K)
  (hP : ∀ g, ∑' γ : V.Γ, c (↑γ * g) = ∑' i, W i g) {M} (hM : M ≠ ⊤) (h : ∀ g, ∑' i, ‖W i g‖ₑ ≤ M) :
  ∃ y : levelSpace (V.formRep e) K, y.1.1 = fun g ↦ ∑' i, realConv e (W i) g := by
  convert exists_form_eq_realConv K ⟨by fun_prop, _,
    (toReal_mono hM <| enorm_tsum_le_tsum_enorm.trans <|
    h ·)⟩ (fun γ m g ↦ by rw [← hP, ← (Equiv.mulRight ⟨γ, m⟩⁻¹).tsum_eq]; simp [hP])
    (by simp +contextual [← hP, ← mul_assoc, hK]) he
  simp [realConv, ← tsum_mul_left]; have := he.1.measurable
  rw [(hasSum_integral_of_lintegral _).tsum_eq]
  simp; grw [h, lintegral_mul_const'] <;> finiteness [he.2.2]
```

## `Space.exists_kernel_form`

> Poincaré series: for a cusp kernel e, x ∈ G and a level K (`IsLevel`), there is a
> K-fixed form k of type e on V with conj k(g) = ∑_{γ∈Γ} e((xγg)_∞)·1_K((xγg)_f) for all g ∈
> G.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 98)**

```lean
lemma Space.exists_kernel_form {s} (V : Space E n s) {e B} (he : IsCuspKernel B e) x (K : Subgroup
  (Gf E n)) [l : IsLevel K] : ∃ k : levelSpace (V.formRep e) K, ∀ g, starRingEnd ℂ (k.1 g) = ∑' γ :
  V.Γ, e (x * γ * g).1 * indicator K 1 (x * γ * g).2 := have ⟨α, H⟩ := he.exists_bump
  have s := (α.2.prod l.isCompact).preimage_smul x
  (exists_form_eq_tsum he.1 ⟨K, l.2⟩ (c := indicator _ (star α.toBoundedContinuousFunction <| x.1 *
    ·.1)) (by fun_prop (disch := exact s.measurableSet)) (fun _ k ↦ by simp [indicator, ← mul_assoc,
    K.mul_mem_cancel_right k]) (congrFun rfl) (mul_ne_top coe_ne_top
    (ProperSMul.isCompact_setOfPred_inter_nonempty s s).measure_ne_top) fun g ↦ by
    grw [← lintegral_count, ← lintegral_mul_right_eq_self, ← lintegral_indicator_const_le]
    gcongr; delta indicator; split
    grw [enorm_eq_nnnorm, ite_eq_left ⟨_, ⟨_, epsilon_spec_aux ⟨1⟩ (· • g ∈ _) ⟨_, ‹_›⟩,
      smul_smul ..⟩, ‹_›⟩, BoundedContinuousFunction.nnnorm_coe_le_nnnorm]
    simp).imp fun k h g ↦ by
    rw [h, Complex.conj_tsum]; congr with γ
    rw [← H, ← integral_mul_const, ← integral_mul_left_eq_self _ (x * γ * g).1]
    simp [realConv, indicator, mul_assoc, he.apply_inv, apply_ite, ← integral_conj]
    grind -ac [image_eq_zero_of_notMem_tsupport]
```

## Lean context

```lean
open Classical ENNReal Ideal MeasureTheory Set

attribute [local simp] NumberField.rootDiscr Space.firstMinimum_pos abs_of_nonneg cuspConst le_of_lt

variable {E : Type} {n s} [Field E] [CMType E] [Fintype n] {V : Space E n s} {e :
  GInf E s → ℂ} {F B} (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n))

include he

omit he
```
