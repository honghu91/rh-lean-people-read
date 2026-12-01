# Mathematical notes on `RealConvolution.lean`

Source file `src/Lib/Adelic/CuspForms/RealConvolution.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
> result; see Lib.Adelic.QuotientMeasure.Unimodular).
> 
> This file: Adelic unitary groups unimodular; quotient integral on definite groups equals weighted
> class sum. Right convolution at infinity: continuity, composition; discrete series kernels are cusp
> kernels.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Gf}}\left(E, n\right), \mathord{\text{\_}}\right).\mathord{\text{IsMulRightInvariant}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Gf}}\left(E, n\right), \mathord{\text{\_}}\right).\mathord{\text{IsMulRightInvariant}}
$$

**Lean declaration (line 20)**

```lean
instance : (@volume (Gf E n) _).IsMulRightInvariant
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(G\left(E, s\right), \mathord{\text{\_}}\right).\mathord{\text{IsMulRightInvariant}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(G\left(E, s\right), \mathord{\text{\_}}\right).\mathord{\text{IsMulRightInvariant}}
$$

**Lean declaration (line 23)**

```lean
instance : (@volume (G E s) _).IsMulRightInvariant
```

## `Space.integral_quotMeasure_eq_classSum`

> Let V be definite, F continuous and left Γ-invariant on G, f(g) = ∫_{G_∞} F(x, g) dx, and K
> ⊂ K₀ an open subgroup fixing f on the right. Then ∫_{Γ\G} F is [K₀ : K]⁻¹ times the class
> sum of f over Γ\G_f/K.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 29)**

```lean
lemma Space.integral_quotMeasure_eq_classSum {F f} (hi : V.Γ.FixesLeft F) (hx : ∀ g, ∫ x, F (x, g) =
  f g) K [o : IsLevel K] (H : K ≤ rightStab f) (hF : Continuous F := by fun_prop) :
  V.quotMeasure[F] = (stdLevelIndex K : W)⁻¹ * classSum V.Γf K f := by
  choose s hs s' using
    exists_transporter (u := fun γ : V.Γ ↦ γ.1.2) V.Γf (V.fact_embFin_injective.1.injOn_range
    (g := Prod.snd)).injective (range_subset_iff.2 (⟨⟨_, ·, rfl⟩, rfl⟩)) K
  have i u := (fun k ↦ k.integrableOn F (ν := volume).integrable_indicator
    k.measurableSet) (isCompact_univ.prod (o.isCompact.image_auto (u * ·)))
  erw [mul_finsum, finsum_eq_sum_of_fintype]
  convert! integral_finsetSum (μ := V.quotMeasure) _ fun (c : Quotient _ _) _ ↦
    (measurePreserving_orbitMeasure.fubini
    (i c.out)).1.integral_prod_left.smul ((s c.out c.out).card⁻¹ : ℝ) with g d
  simp [← indicator_comp_right (Subtype.val · * g), out_eq', s', smul_def, hi, real_def,
    ← mul_assoc, apply_ite, Function.comp_def, Finset.measurableSet, preimage, -mem_classAut,
    ← (hs · · · |>.trans (and_iff_right (‹V.Γ›.2.choose_spec ▸ ⟨_, rfl⟩)))]
  erw [integral_smul, (measurePreserving_orbitMeasure.fubini (i _)).2, integral_prod_symm _ (i _),
    ←integral_mul_left_eq_self _ d.out, (congrArg _ (funext
    (by by_cases · ∈ K <;> simp [*]; apply H ‹_›))).trans (integral_indicator_const _
    o.2.measurableSet)]
  simp [*, Algebra.smul_def, real_def,
    inter_eq_left.2 o.1 ▸ measure_inter_eq_inv_relIndex isCompact_Kf o.2]; ring
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsMulCommutative}}\left(\mathord{\text{Gf}}\left(E, \mathord{\text{Unit}}\right)\right)$.

$$
\mathord{\text{IsMulCommutative}}\left(\mathord{\text{Gf}}\left(E, \mathord{\text{Unit}}\right)\right)
$$

**Lean declaration (line 51)**

```lean
instance : IsMulCommutative (Gf E Unit)
```

## `measureReal_pos_of_isLevel`

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)$ $K$, assuming an instance of $\mathord{\text{IsLevel}}\left(K\right)$ is available, $0$ is less than $\mathord{\text{volume.real}}\left(\mathord{\text{SetLike.coe}}\left(K\right)\right)$.

$$
\begin{gathered}
\forall\, K : \mathord{\text{Subgroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right),\; \left[o : \mathord{\text{IsLevel}}\left(K\right)\right], \\
0 < \mathord{\text{volume.real}}\left(\mathord{\text{SetLike.coe}}\left(K\right)\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma measureReal_pos_of_isLevel (K : Subgroup (Gf E n)) [o : IsLevel K] : 0 < volume.real
  (SetLike.coe K)
```

## `bumpProduct`

> For smooth compactly supported functions α_w on U(diag s), one per infinite place w, the
> compactly supported continuous function x ↦ ∏_w α_w(x_w⁻¹) on G_∞.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 65)**

```lean
noncomputable def bumpProduct (α : _ → Bumps s) := (⟨⟨fun x ↦ ∏ w, (α w).1.1 (x w)⁻¹, by fun_prop⟩,
  .intro (isCompact_univ_pi (α · |>.2.inv)) (by grind [prod_eq_zero_iff,
  image_eq_zero_of_notMem_tsupport, Set.mem_inv])⟩ : C_c(GInf E s, ℂ))
```

## `le_prod_opNorm`

**Lemma**

For any parameter of type $\mathord{\text{GInf}}\left(E, s\right)$ $g$, assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $1$ is less than or equal to $\prod_{w} \left\lVert g\left(w\right).1.1 \right\rVert$ and (For any parameter $w$, $\left\lVert g\left(w\right).1.1 \right\rVert$ is less than or equal to $\prod_{w} \left\lVert g\left(w\right).1.1 \right\rVert$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; g : \mathord{\text{GInf}}\left(E, s\right), \\
1 \le \prod_{w} \left\lVert g\left(w\right).1.1 \right\rVert \land \left(\forall\, w,\quad \left\lVert g\left(w\right).1.1 \right\rVert \le \prod_{w} \left\lVert g\left(w\right).1.1 \right\rVert\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma le_prod_opNorm [Nonempty n] (g : GInf E s) : 1 ≤ ∏ w, ‖(g w).1.1‖ ∧ ∀ w, ‖(g w).1.1‖ ≤
    ∏ w, ‖(g w).1.1‖
```

## `IsCuspKernel`

> A cusp kernel of order B on G_∞: a kernel e with ‖x‖^j e(x) integrable for j ≤ B+1, ‖x‖^B
> e(x) bounded (‖x‖ = ∏‖x_w‖), and α ∗ e = e for some continuous compactly supported α.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 74)**

```lean
structure IsCuspKernel B (e : GInf E s → ℂ) extends IsIdempotentKernel e where
  integrable_moment : Integrable fun x ↦ ‖e x‖ * (∏ w, ‖(x w).1.1‖) ^ (B + 1)
  exists_bump : ∃ α : C_c(_, ℂ), ∀ y, ∫ x, α x * e (x⁻¹ * y) = e y
  decay : ∃ C, ∀ x, ‖e x‖ * (∏ w, ‖(x w).1.1‖) ^ B ≤ C
```

## `isCuspKernel_typeKernel`

> For n nonempty, if every l_w = 2λ_w is a Harish-Chandra parameter whose entries λ_i, λ_j of
> different signs s are at least 500|n|³ + B apart, then the product kernel `typeKernel` l s is a
> cusp kernel of order B.

**Lemma**

For any parameter $l$, $B$, parameter of type $\forall\, w,\quad \mathord{\text{toHCParam}}\left(s, l\left(w\right)\right).\mathord{\text{HasLargeGap}}\left(B\right)$ $h$, assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $\mathord{\text{IsCuspKernel}}\left(B, \mathord{\text{typeKernel}}\left(\left(E := E\right), l, s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; l, B,\; h : \forall\, w,\quad \mathord{\text{toHCParam}}\left(s, l\left(w\right)\right).\mathord{\text{HasLargeGap}}\left(B\right), \\
\mathord{\text{IsCuspKernel}}\left(B, \mathord{\text{typeKernel}}\left(\left(E := E\right), l, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma isCuspKernel_typeKernel [Nonempty n] {l B} (h : ∀ w, (toHCParam s (l w)).HasLargeGap B) :
  IsCuspKernel B (typeKernel (E := E) l s)
```

## `Space.formRep_apply`

**Lemma**

For any parameter $k$, $y$, $g$, $\mathord{\text{V.formRep}}\left(\alpha, k, y, g\right)$ equals $y\left(g \cdot \left(1, k\right)\right)$.

$$
\begin{gathered}
\forall\, k, y, g, \\
\mathord{\text{V.formRep}}\left(\alpha, k, y, g\right) = y\left(g \cdot \left(1, k\right)\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
@[simp] lemma Space.formRep_apply k y g : V.formRep α k y g = y (g * (1, k))
```

## `Space.mem_levelSpace_formRep_iff`

**Lemma**

For any parameter $J$, $y$, $y$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(\alpha\right), J\right)$ if and only if $\mathord{\text{HasLevel}}\left(y, J\right)$ holds.

$$
\begin{gathered}
\forall\, J, y, \\
y \in \mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(\alpha\right), J\right) \iff \mathord{\text{HasLevel}}\left(y, J\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma Space.mem_levelSpace_formRep_iff {J y} : y ∈ levelSpace (V.formRep α) J ↔ HasLevel y J
```

## `eventually_norm_realConv_sub_le`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 103)**

```lean
lemma eventually_norm_realConv_sub_le {ε} (p : 0 < ε) : ∀ᶠ z in nhds 1, ∀ {F} C,
  IsBoundedMeasurable F → HasLevel F K → ∀ g, (∀ x, α (z.1⁻¹ * x) ≠ α x → ‖F (g * (x, 1))‖ ≤
  C) → ‖realConv α F (g * z) - realConv α F g‖ ≤ ε * ‖C‖ := by
  filter_upwards [prod_mem_nhds ((Lp.instContinuousSMulDomMulAct.1.comp
    (f := (.mk ·⁻¹, o.toL1)) (by fun_prop)).continuousAt (eventually_norm_sub_lt _ p))
    K.mem_nhds_one] with ⟨u, a⟩ ⟨e, ha⟩ F C m l (g, k) b
  have d := (o.comp_mul_left u⁻¹).sub (o.comp_mul_left 1⁻¹)
  grw [← e.trans_eq' (L1.norm_of_fun_eq_integral_norm d), ← C.le_norm_self]
  simpa [sub_mul, integral_sub, ← integral_mul_left_eq_self (α · * _) u⁻¹, *, m.integrable_mul_comp
    _ (g * ·, k), o.comp_mul_left, by simpa using l a ha] using norm_integral_le_of_norm_le
    (d.norm.mul_const C) (.of_forall (by_cases (by simp_all) <| norm_mul_le_of_le le_rfl ∘ b ·))
```

## `integral_mul_realConv`

> Fubini for right convolution: for c, k integrable, j measurable and F bounded measurable on
> G, ∫ c(z) R(k)F(j z) dν(z) = ∫_{G_∞} k(x) ∫ c(z) F(j(z)x) dν(z) dx, with ν s-finite.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 119)**

```lean
lemma integral_mul_realConv {Z} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {c} (i : Integrable
  c ν) j (h : Measurable j := by fun_prop) : ∫ z, c z * realConv α F (j z) ∂ν = ∫ x, α x * ∫ z, c z
  * F (j z * (x, 1)) ∂ν := by simp_rw [realConv, ← integral_const_mul, ← mul_assoc, mul_comm (α _)]
                              exact integral_integral_swap (b.integrable_mul_comp (i.mul_prod o) _)
```

## `realConv_realConv`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 124)**

```lean
lemma realConv_realConv {p} (hp : Integrable p) a : realConv α (realConv p F <| · * (a, 1)) =
  realConv (fun y ↦ ∫ x, α x * p ((x * a)⁻¹ * y)) F := by ext; simpa using
  (_root_.integral_conv (· * a) o hp (b.comp (_ * ·, _))).2
```

## `Space.petersson_realConv_right`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 128)**

```lean
lemma Space.petersson_realConv_right {F'} (c : IsBoundedMeasurable F') :
  V.petersson F' (realConv α F) = ∫ x, α x * V.petersson F' (F <| · * (x, 1)) :=
  integral_mul_realConv b o (c.memLp_top.star.integrable le_top) _
```

## `Space.isAutomorphic_realConv`

> If F on G is measurable, bounded, left Γ-invariant and right invariant under an open
> subgroup of G_f, and α is integrable on G_∞, then R(α)F is automorphic (continuous,
> Γ-invariant, with a level) and bounded.

**Lemma**

$\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{realConv}}\left(\alpha, F\right)\right)$ holds and $\mathord{\text{IsBoundedMeasurable}}\left(\mathord{\text{realConv}}\left(\alpha, F\right)\right)$ holds.

$$
\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{realConv}}\left(\alpha, F\right)\right) \land \mathord{\text{IsBoundedMeasurable}}\left(\mathord{\text{realConv}}\left(\alpha, F\right)\right)
$$

**Lean declaration (line 137)**

```lean
lemma Space.isAutomorphic_realConv : V.IsAutomorphic (realConv α F) ∧
  IsBoundedMeasurable (realConv α F)
```

## `Space.exists_form_eq_realConv`

> Let e be a kernel on G_∞ (`IsIdempotentKernel`), K open in G_f, and F bounded, measurable, left
> Γ-invariant and right K-invariant. Then R(e)F is a form of type e fixed by K.

**Lemma**

For any parameter of type $\mathord{\text{IsIdempotentKernel}}\left(\alpha\right)$ $k$, There exists parameter of type $\mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(\alpha\right), \mathord{\text{K.1}}\right)$ $y$ such that $\mathord{\text{y.1.1}}$ equals $\mathord{\text{realConv}}\left(\alpha, F\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{IsIdempotentKernel}}\left(\alpha\right), \\
\exists\, y : \mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(\alpha\right), \mathord{\text{K.1}}\right),\quad \mathord{\text{y.1.1}} = \mathord{\text{realConv}}\left(\alpha, F\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma Space.exists_form_eq_realConv (k : IsIdempotentKernel α) : ∃ y : levelSpace (V.formRep α) K.1,
  y.1.1 = realConv α F
```

## Lean context

```lean
open MeasureTheory Measure Set DoubleCoset Subgroup HasFiniteType ProbabilityTheory

attribute [-simp] MonoidHom.coe_range

variable {E n} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ} {W} [RCLike W] {V : Space E n 1}

open Finset Matrix.Norms.L2Operator CompactlySupported Asymptotics

attribute [local simp] realConv mul_assoc Prod.mul_def typeKernel U.one_le_norm

variable {E n : _} [Field E] [CMType E] [Fintype n] {s : _} {V : Space E n s} {F : _ → ℂ} {α :
  GInf E s → ℂ}

attribute [local simp ←] prod_mul_distrib integral_fintype_prod_volume_eq_prod Finset.prod_pow

variable (K : OpenSubgroup _) (b : IsBoundedMeasurable F) (r : V.Γ.FixesLeft F) (l :
  HasLevel F K) (o : Integrable α)

include o

include b

include r l

omit o
```
