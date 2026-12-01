# Mathematical notes on `Defs.lean`

Source file `src/Lib/Adelic/Reduction/Defs.lean`

Declarations identified: 28.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Known result: reduction theory, namely Mahler-Godement compactness, finite covolume and adelic
> Minkowski theorems. Only unitary groups over CM fields are treated, by counting reduced bases, and
> Weil's convergence criterion is given only when twice the number of vectors is below the rank.
> Minkowski's second theorem and the class number come with crude explicit bounds. Source: A. Borel,
> Some finiteness properties of adele groups over number fields, Publ. IHES 16 (1963), pp. 5–30,
> 4.5-5.8; A. Weil, Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113
> (1965), pp. 1–87, Prop. 8; Bombieri-Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
> 
> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
> result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Haar measure on the adelic unitary group and on its automorphic quotient. Finite covolume
> of unitary groups and Weil's convergence criterion for 2t < n. Automorphic functions, forms of a
> type, Petersson product, theta kernels, right convolution at infinity.

> `GInf` and `G` carry product measures (`volume`): compact-dual measure at the infinite places,
> and the Haar measure on `Gf` that gives `Kf` mass one.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(G\left(E, s\right), \mathord{\text{\_}}\right).\mathord{\text{IsHaarMeasure}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(G\left(E, s\right), \mathord{\text{\_}}\right).\mathord{\text{IsHaarMeasure}}
$$

**Lean declaration (line 33)**

```lean
instance : (@volume (G E s) _).IsHaarMeasure
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{SFinite}}\left(G\left(E, s\right), \mathord{\text{\_}}, \mathord{\text{volume}}\right)$.

$$
\mathord{@}\mathord{\text{SFinite}}\left(G\left(E, s\right), \mathord{\text{\_}}, \mathord{\text{volume}}\right)
$$

**Lean declaration (line 35)**

```lean
instance : @SFinite (G E s) _ volume
```

## `Space.quotMeasure`

> The measure on G that computes integrals over the quotient Γ\G for the space V: Haar measure
> weighted by a chosen cutoff for counting measure on Γ.

**Abbreviation**

Given parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, define $\mathord{\text{Space.quotMeasure}}\left(V\right)$ as $\mathord{\text{V.Γ.qms}}$.

$$
\mathord{\text{Space.quotMeasure}}\left(V\right) = \mathord{\text{V.Γ.qms}}
$$

**Lean declaration (line 40)**

```lean
abbrev Space.quotMeasure (V : Space E n s) := V.Γ.qms
```

## `encard_hermitian_le`

> For a compact set B of adelic n × n matrices there is a finite C such that, for all integers
> x_i, at most C·2^{f∑_{i,j} max(x_i+x_j,0)} hermitian T over E lie in B after scaling T_ij by
> 2^{−(x_i+x_j)} at infinity; f counts infinite places.

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 48)**

```lean
lemma encard_hermitian_le [Field E'] [CMType E'] [Fintype n'] {B} (hB : IsCompact B) : ∃ C ≠ ∞,
  ∀ x : n' → ℤ, {T | Tᴴ = T ∧ (of fun i j ↦ ↑(twoAtInfinity E' ^ (-(x i + x j))) * toAdele (T i j :
  E')) ∈ B}.encard ≤ C * .ofReal ((2 ^ numInfPlaces E') ^ ∑ i, ∑ j, (x i + x j).toNat) :=
  exists_isUnit_sub_star.elim fun θ h ↦ ((rpow_left_surjective two_ne_zero).exists.1
  (encard_le_of_dyadic_box ((hB.add (hB.smul (toAdele (θ : E')))).image_auto
  vec (by fun_prop [vec])))).imp fun C ↦ .imp (by simp) fun k x ↦ by
  grw [← ENNReal.pow_le_pow_left_iff two_ne_zero, sq, ← ENat.toENNReal_mul, ← encard_prod, k
    (x · + x ·).uncurry (fun (S, T) ↦ (S + θ • T).vec) (fun (T, U) a (S, R) c e ↦ by
    have := congr(star $e)
    simp [← ext_iff, ↓funext_iff] at *
    grind) fun T a ↦ ⟨_, add_mem_add a.1.2 (smul_mem_smul_set a.2.2), by ext1 ⟨⟩; simp; ring⟩]
  simp [mul_pow, sum_prod_type, ← pow_mul]
```

## `ideleAbs_det_x`

**Lemma**

For any parameter $s$, parameter of type $\mathord{\text{Space}}\left(n', E', s\right)$ $V$, assuming $n'$ is a field and an instance of $\mathord{\text{CMType}}\left(n'\right)$ is available and $E'$ is a finite type, $\mathord{\text{ideleAbs}}\left(\mathord{\text{V.x.det}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(n'\right)\right],\; \left[\mathord{\text{CMType}}\left(n'\right)\right],\; \left[\mathord{\text{Fintype}}\left(E'\right)\right],\; s,\; V : \mathord{\text{Space}}\left(n', E', s\right), \\
\mathord{\text{ideleAbs}}\left(\mathord{\text{V.x.det}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma ideleAbs_det_x [Field n'] [CMType n'] [Fintype E'] {s} (V : Space n' E' s) : ideleAbs
  V.x.det = 1
```

## `lintegral_encard_ne_top`

> For V = (J, x), a compact set Ω of adelic n×t matrices and 2t < n (or n = 0), the number of
> rational n×t matrices ξ with (xgx⁻¹)⁻¹ξ ∈ Ω has finite integral in g over Γ\G for
> `Space.quotMeasure`.
> 
> Known result: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
> theorems.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 73)**

```lean
lemma lintegral_encard_ne_top {t} [Fintype t] {Ω} (hΩ : IsCompact Ω) (z : Nonempty n → 2 * card t <
    card n) : ∫⁻ g, {ξ : Matrix n t E | (V.toRatCoords g).1⁻¹.1 * ξ.map toAdele ∈ Ω}.encard
  ∂V.quotMeasure ≠ ⊤ := ne_of_lt ((exists_isCompact_profileBases E n).rec fun M ⟨c, hM, h₀⟩ ↦ by
  have hN := (hM.mul
    (isCompact_setOf_le_ideleAbs_det isCompact_closedBall_prod_integral.matrix one_pos)).union hM
  choose S hS s using exists_compact_gram_entry hN isCompact_singleton
  obtain ⟨⟨d, hd⟩, ⟨C, _, k⟩, ⟨C₁, _, h₁⟩, b⟩ := exists_eq_zero_of_zpow_mul_mem hS,
    encard_hermitian_le (n' := n) hS.matrix,
    encard_le_of_dyadic_box ((hM.prod hΩ).image_auto fun (a, b) (j, i) ↦ (a.2 * V.x.2 * b) i j),
    G.isClosedEmbedding_mat.isCompact_preimage ((hN.mul hN.inv).image_auto (·.1))
  let K := 9 * (2 * c - card n * d + |d|).toNat
  choose! A r a hr using (@id <| ∃ g, ∃ Z ∈ profileBases _ · (V.move g).x, star Z.1 * V.J * Z = ·)
  have m {β ω : _ → _} (p : Σ x, Elem (β x)) := (@measurable_const ℝ≥0∞ _ (borel _) _ (ω
    p.1)).indicator (measurable_const_mul (A p.1 p.2.1)⁻¹ b.measurableSet)
  grw [lintegral_mono fun g ↦ ?_, lintegral_orbitMeasure_lintegral
    (.tsum (L := .unconditional _) m), lintegral_tsum (m · |>.aemeasurable),
    lintegral_indicator_const_le]
  simp [ENNReal.tsum_sigma'] at b ⊢
  grw [k, (mul_assoc ..).le, mul_div_le, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    @tsum_prod_le_prod_tsum _ _ ℤ ((2 ^ numInfPlaces E)⁻¹ ^ ·.natAbs.div2),
    le_of_add_le_left (tsum_nat_add_neg (by simp)).ge]; swap
  choose x Y v hx using h₀ _
  have ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero ((star Y * V.isUnit_J.unit * Y).det_ne_zero
    ∘ (det_apply _).trans)
  have h i m := sub_nonneg.2 (not_lt.1 (prod_ne_zero_iff.1 (right_ne_zero_of_smul hσ) i m
    <| hd _ · (s (V.move g).3 (.inr v) ..))); have hy i := single_le_sum h (mem_univ i)
  grw [h₁ (-x ·.2) _ (vec_bijective.1.comp Y⁻¹.1.mul_right_injective_of_invertible).injOn fun ξ _ ↦
    ⟨(_, _), ⟨v, ‹_›⟩, by ext1; simp [dyadicDiag, move, toRatCoords, ← Matrix.map_mul, ← map_inv]⟩,
    lintegral_count, ENNReal.tsum_comm, ← ENNReal.tsum_prod, ← tsum_comp_le_tsum_of_injective (f :=
    fun Z : profileBases _ x _ ↦ ⟨⟨x, _, IsSelfAdjoint.conjugate' V.conjTranspose_J _, s (V.move
    g).3 Z.2⟩, _, ⟨_, gram_mul_of_gram_eq (hr x _ ⟨_, _, Z.2, rfl⟩) (gram_inv_of_gram_eq rfl)⟩,
    rfl⟩) (by simp +contextual [Function.Injective, V.ratEmbed_injective.eq_iff]), funext fun Z ↦
    indicator_of_mem (by exact ⟨_, Set.mul_mem_mul (a x _ ⟨_, _, Z.2, rfl⟩)
    (inv_mem_inv.2 Z.2), by simp [move, ratEmbed, toRatCoords, G.mat, U.map]⟩) _]
  let W a j := (a - x j).toNat
  simp [σ.sum_comp, ideleAbs_det_x] at hy hx ⊢
  grw [mul_div, ← mul_assoc, mul_rotate' _ (C₁ * 2 ^ (numInfPlaces E * (card n).succ ^ 2 * K)),
    ← encard_image_le (Y.2 * ·.1 - 1 |>.vec), ← encard_mono fun u k ↦ ?_,
    ← minkowski_first (dyadicDiag fun (i, j) ↦ W (x i) j), ideleAbs_det_dyadicDiag_natCast,
    prod_pow_eq_pow_sum, ← ENNReal.inv_pow, ← division_def]
  have : ∑ i, (2 * (x i).natAbs.div2 + ∑ j, 2 * (W 0 (σ i) + (x i + x j).toNat)) ≤ ∑ i, (K + W 0 i +
    W 0 (σ i) + ∑ j, (W (x i) j + 3 * W (x i) (σ j) + K)) := by clear * - h hy hx; gcongr <;> grind
  have := sum_mono fun i ↦ mul_le_mul_left (z ⟨i⟩) (W 0 i)
  simp [← mul_sum, σ.sum_comp, ← pow_mul, ← pow_add, ← mul_add, ENNReal.le_div_iff_mul_le,
    mul_assoc, sum_prod_type] at *; gcongr 3; simp; lia
  have e p (h : x p.1 ≤ x p.2) : u p = 0 := by grind [eq_zero_of_norm_Φ, by
    simpa [dyadicDiag, ← map_inv, pi_norm_lt_iff, h, W] using k p]
  use Y * .mk'' (1 + (of u.curry)ᵀ)
    (by rw [det_eq_one_of_unitriangular (lev := x)] <;> simp +contextual [e]), .inl
    ⟨_, v, _, ⟨fun i j ↦ ?_, by simp [field]⟩, mul_inv_cancel_left ..⟩, by simp [funext_iff]
  have := (k (j, i)).imp_left (·.out.le); revert this
  by_cases i = j <;> cases le_total (x j) (x i) <;> simp [*, dyadicDiag, W, ← map_inv
    diagGL, -map_inv, mul_comm, _root_.zpow_sub, mul_assoc]
  simp [← tsum_even_add_odd (f := (_ ^ ·.div2)), one_lt_pow₀, ENNReal.tsum_add, b.measure_lt_top,
    mul_lt_top_iff, Ne.lt_top, *])
```

## `isFiniteMeasure_quotMeasure`

**Typeclass instance**

provide an instance of $\mathord{\text{IsFiniteMeasure}}\left(\mathord{\text{V.quotMeasure}}\right)$.

$$
\mathord{\text{IsFiniteMeasure}}\left(\mathord{\text{V.quotMeasure}}\right)
$$

**Lean declaration (line 129)**

```lean
instance isFiniteMeasure_quotMeasure : IsFiniteMeasure V.quotMeasure
```

## `_root_.typeKernel`

> The function x ↦ ∏_w e_{l_w}(x_w) on G_∞, the product over the infinite places of the
> functions `dsKernel` on U(diag s) with parameters l_w.

**Abbreviation**

Given parameter of type $\mathord{\text{\_}} \to n \to \mathbb{Z}$ $l$, parameter of type $n \to \mathord{\text{\_}}$ $s$, parameter of type $\mathord{\text{GInf}}\left(E, s\right)$ $x$, define $\mathord{\text{\_root\_.typeKernel}}\left(l, s, x\right)$ as $\prod_{w} \mathord{\text{dsKernel}}\left(l\left(w\right), x\left(w\right)\right)$.

$$
\mathord{\text{\_root\_.typeKernel}}\left(l, s, x\right) = \prod_{w} \mathord{\text{dsKernel}}\left(l\left(w\right), x\left(w\right)\right)
$$

**Lean declaration (line 135)**

```lean
abbrev _root_.typeKernel (l : _ → n → ℤ) (s : n → _) (x : GInf E s) := ∏ w, dsKernel (l w) (x w)
```

## `_root_.realConv`

> Right convolution over the real points: R(k)F(g) = ∫_{G_∞} k(x) F(gx) dx, for k on G_∞ and F
> on G.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 139)**

```lean
def _root_.realConv (k F : _ → ℂ) (g : G E s) := ∫ x, k x * F (g * (x, 1))
```

## `_root_.finRightRep`

> The representation of G_f on complex functions on G by right translation.

**Abbreviation**

define $\mathord{\text{\_root\_.finRightRep}}$ as $\mathord{\text{rightRegular}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{.inr}}\,\ldots\right)$ with values of type $\mathord{\text{Representation}}\left(\mathbb{C}, \mathord{\text{Gf}}\left(E, n\right), G\left(E, s\right) \to \mathbb{C}\right)$.

$$
\mathord{\text{\_root\_.finRightRep}} = \mathord{\text{rightRegular}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{.inr}}\,\ldots\right)
$$

**Lean declaration (line 143)**

```lean
abbrev _root_.finRightRep : Representation ℂ (Gf E n) (G E s → ℂ) :=
  (rightRegular ..).comp (.inr ..)
```

## `_root_.ThetaKernel`

> A theta kernel θ(ω(g,h)φ) for spaces S, T: a jointly continuous representation ω of both
> groups on X and a bounded functional θ, the kernel left invariant under rational points.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 148)**

```lean
structure _root_.ThetaKernel {n'} [Fintype.{0} n'] {t} (X) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Space E n s) (T : Space E n' t) where
  ω : G E s × G E t →* X →L[ℂ] X
  θ : X →L[ℂ] ℂ
  continuous : Continuous ↿(ω · ·)
  rat_mul {γ γ'} : γ ∈ S.Γ → γ' ∈ T.Γ → ∀ g k φ, θ (ω (γ * g, γ' * k) φ) = θ (ω (g, k) φ)
```

## `IsAutomorphic`

> F on G is automorphic: continuous, left Γ-invariant, and right invariant under some open
> subgroup of G_f.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 159)**

```lean
structure IsAutomorphic (F : G E s → ℂ) where
  continuous : Continuous F
  rat_mul : V.Γ.FixesLeft F
  exists_level : ∃ K : OpenSubgroup _, HasLevel F K
```

## `isAutomorphic_const`

**Lemma**

For any parameter $c$, $\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{\_}} \mapsto c\right)$ holds.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{\_}} \mapsto c\right)
\end{gathered}
$$

**Lean declaration (line 164)**

```lean
lemma isAutomorphic_const c : V.IsAutomorphic fun _ ↦ c
```

## `petersson`

> The Petersson product ⟨F, F'⟩ = ∫_{Γ\G} conj(F) F', taken with the measure
> `Space.quotMeasure`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 168)**

```lean
def petersson (F F' : G E s → ℂ) := ∫ g, starRingEnd ℂ (F g) * F' g ∂V.quotMeasure
```

## `IsForm`

> F is a form of type e, for a function e on G_∞: F is automorphic, bounded, and R(e)F = F if
> e is integrable.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 174)**

```lean
structure IsForm (e : GInf E s → ℂ) (F : G E s → ℂ) extends V.IsAutomorphic F where
  bounded : ∃ C, ∀ g, ‖F g‖ ≤ C
  realConv_eq : Integrable e → realConv e F = F
```

## `IsAutomorphic.map₂`

> If F and F' are automorphic functions on G for V, and f : ℂ × ℂ → ℂ is jointly continuous,
> then g ↦ f(F(g), F'(g)) is automorphic for V.

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 182)**

```lean
lemma IsAutomorphic.map₂ (h : V.IsAutomorphic F) (h' : V.IsAutomorphic F') (f : _ → _ → ℂ)
    (c : Continuous ↿f := by fun_prop) : V.IsAutomorphic fun g ↦ f (F g) (F' g) := by
  obtain ⟨⟨_, _, ⟨K⟩⟩, _, _, ⟨L⟩⟩ := h, h'
  use by fun_prop, ?_, K ⊓ L <;> aesop
```

## `IsAutomorphic.conj`

**Lemma**

For any parameter of type $\mathord{\text{V.IsAutomorphic}}\left(F\right)$ $h$, $\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{star}}\left(F\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{V.IsAutomorphic}}\left(F\right), \\
\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{star}}\left(F\right)\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma IsAutomorphic.conj (h : V.IsAutomorphic F) : V.IsAutomorphic (star F)
```

## `IsAutomorphic.comp_mul_right`

**Lemma**

For any parameter of type $\mathord{\text{V.IsAutomorphic}}\left(F\right)$ $h$, parameter $a$, $\mathord{\text{V.IsAutomorphic}}\left(\left(F \mathbin{<\!|} \mathord{\cdot} \cdot a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{V.IsAutomorphic}}\left(F\right),\; a, \\
\mathord{\text{V.IsAutomorphic}}\left(\left(F \mathbin{<\!|} \mathord{\cdot} \cdot a\right)\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma IsAutomorphic.comp_mul_right (h : V.IsAutomorphic F) a :
  V.IsAutomorphic (F <| · * a)
```

## `IsAutomorphic.eq_zero_of_petersson_self`

> The Petersson product is definite: an automorphic function F that is square integrable on
> Γ\G and has ⟨F, F⟩ = 0 vanishes everywhere.

**Lemma**

For any parameter of type $\mathord{\text{V.IsAutomorphic}}\left(F\right)$ $h$, parameter of type $\mathord{\text{MemLp}}\left(F, 2, \mathord{\text{V.quotMeasure}}\right)$ $b$, assuming $\mathord{\text{V.petersson}}\left(F, F\right)$ equals $0$ (denoted by $e$), $F$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{V.IsAutomorphic}}\left(F\right),\; b : \mathord{\text{MemLp}}\left(F, 2, \mathord{\text{V.quotMeasure}}\right),\; e : \mathord{\text{V.petersson}}\left(F, F\right) = 0, \\
F = 0
\end{gathered}
$$

**Lean declaration (line 196)**

```lean
lemma IsAutomorphic.eq_zero_of_petersson_self (h : V.IsAutomorphic F) (b :
  MemLp F 2 V.quotMeasure) (e : V.petersson F F = 0) : F = 0
```

## `IsForm.isBoundedMeasurable`

**Lemma**

For any parameter $e$, parameter of type $G\left(E, s\right) \to \mathbb{C}$ $F$, parameter of type $\mathord{\text{V.IsForm}}\left(e, F\right)$ $k$, $\mathord{\text{IsBoundedMeasurable}}\left(F\right)$ holds.

$$
\begin{gathered}
\forall\, e,\; F : G\left(E, s\right) \to \mathbb{C},\; k : \mathord{\text{V.IsForm}}\left(e, F\right), \\
\mathord{\text{IsBoundedMeasurable}}\left(F\right)
\end{gathered}
$$

**Lean declaration (line 203)**

```lean
lemma IsForm.isBoundedMeasurable {e} {F : G E s → ℂ} (k : V.IsForm e F) : IsBoundedMeasurable F
```

## `IsForm.memLp`

**Lemma**

For any parameter $e$, parameter of type $\mathord{\text{V.IsForm}}\left(e, F\right)$ $k$, $\mathord{\text{MemLp}}\left(F, 2, \mathord{\text{V.quotMeasure}}\right)$ holds.

$$
\begin{gathered}
\forall\, e,\; k : \mathord{\text{V.IsForm}}\left(e, F\right), \\
\mathord{\text{MemLp}}\left(F, 2, \mathord{\text{V.quotMeasure}}\right)
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma IsForm.memLp {e} (k : V.IsForm e F) : MemLp F 2 V.quotMeasure
```

## `IsForm.comp_mul_right`

**Lemma**

For any parameter $e$, parameter of type $\mathord{\text{V.IsForm}}\left(e, F\right)$ $k$, parameter $a$, $\mathord{\text{V.IsForm}}\left(e, \left(F \mathbin{<\!|} \mathord{\cdot} \cdot \left(1, a\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e,\; k : \mathord{\text{V.IsForm}}\left(e, F\right),\; a, \\
\mathord{\text{V.IsForm}}\left(e, \left(F \mathbin{<\!|} \mathord{\cdot} \cdot \left(1, a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma IsForm.comp_mul_right {e} (k : V.IsForm e F) a :
    V.IsForm e (F <| · * (1, a))
```

## `Form`

> The complex vector space of forms of type e for the space V, as a type; it carries the
> Petersson inner product.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 214)**

```lean
def Form := ↥(ofLinearComb {F | V'.IsForm e F} ⟨0, isAutomorphic_const .., by aesop, by simp⟩ fun _
  h _ k x y ↦ ⟨h.map₂ k.1 (x * · + y * ·), ⟨_, (by simp; grw [norm_add_le, norm_mul, norm_mul,
  h.2.choose_spec ·, k.2.choose_spec])⟩, have j F (h : V'.IsForm e F) i :=
    (And.intro (h.3 i) fun g ↦ (h.isBoundedMeasurable.integrable_mul_comp i (g * ⟨·, 1⟩)).const_mul)
  by simp_all [mul_add, integral_add, mul_left_comm]⟩) deriving AddCommGroup, Module ℂ
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{V'.Form}}\left(e\right), \mathord{\text{\_}} \mapsto G\left(E, s\right) \to \mathbb{C}\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{V'.Form}}\left(e\right), \mathord{\text{\_}} \mapsto G\left(E, s\right) \to \mathbb{C}\right)
$$

**Lean declaration (line 220)**

```lean
instance : CoeFun (V'.Form e) fun _ ↦ G E s → ℂ
```

## `peterssonCore`

**Typeclass instance**

provide an instance of $\mathord{\text{InnerProductSpace.Core}}\left(\mathbb{C}, \mathord{\text{V'.Form}}\left(e\right)\right)$.

$$
\mathord{\text{InnerProductSpace.Core}}\left(\mathbb{C}, \mathord{\text{V'.Form}}\left(e\right)\right)
$$

**Lean declaration (line 222)**

```lean
instance peterssonCore : InnerProductSpace.Core ℂ (V'.Form e)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{V'.Form}}\left(e\right)\right)$.

$$
\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{V'.Form}}\left(e\right)\right)
$$

**Lean declaration (line 227)**

```lean
instance : NormedAddCommGroup (V'.Form e)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{V'.Form}}\left(e\right)\right)$.

$$
\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{V'.Form}}\left(e\right)\right)
$$

**Lean declaration (line 229)**

```lean
instance : InnerProductSpace ℂ (V'.Form e)
```

## `formRep`

> The representation of G_f on forms of type e by right translation.

**Definition**

Given parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, parameter of type $\mathord{\text{GInf}}\left(E, s\right) \to \mathbb{C}$ $e$, define $\mathord{\text{formRep}}\left(V, e\right)$ as $\mathord{\text{finRightRep}}\,\ldots.\mathord{\text{subrepresentation}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \left(\mathord{\cdot}.\mathord{\text{comp\_mul\_right}}\left(\mathord{\text{\_}}\right)\right)\right)$ with values of type $\mathord{\text{Representation}}\left(\mathbb{C}, \mathord{\text{Gf}}\left(E, n\right), \mathord{\text{V.Form}}\left(e\right)\right)$.

$$
\mathord{\text{formRep}}\left(V, e\right) = \mathord{\text{finRightRep}}\,\ldots.\mathord{\text{subrepresentation}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \left(\mathord{\cdot}.\mathord{\text{comp\_mul\_right}}\left(\mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 232)**

```lean
def formRep (V : Space E n s) (e : GInf E s → ℂ) : Representation ℂ (Gf E n) (V.Form e) :=
  (finRightRep ..).subrepresentation _ fun _ _ ↦ (·.comp_mul_right _)
```

## Lean context

```lean
noncomputable section

open Finset ENNReal Fintype MatMul Matrix MeasureTheory Set Submodule

deriving instance MeasurableMul₂, MeasurableInv for G

attribute [-instance] instSecondCountableTopologySubtypeMem_new

variable {E : Type} {n : Type} [Field.{0} E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  {s : n → _}

variable {E n : Type} [Field.{0} E] [CMType E] [Fintype n] {s : n → _} in

variable {E' n' : Type*} {E n : Type} [Field.{0} E] [CMType E] [Fintype n] {s : n → ℤˣ}
  (V : Space E n s)

namespace Space

variable (E s) in

attribute [fun_prop] ThetaKernel.continuous

attribute [local simp] petersson realConv funext_iff mul_assoc

variable {V} {F F' : G E s → ℂ} (V' : Space E n s) (e : GInf E s → ℂ)
```
