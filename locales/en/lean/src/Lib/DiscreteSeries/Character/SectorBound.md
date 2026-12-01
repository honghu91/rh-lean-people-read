# Mathematical notes on `SectorBound.lean`

Source file `src/Lib/DiscreteSeries/Character/SectorBound.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree
> (known result; see Lib.DiscreteSeries.Character.FormalDegree).
> 
> This file: Haar measure of U(p,q) as the measure of its open orbit on flags. Weyl's dimension
> formula for U(n), as the mean square of the highest coefficient. Lower bound for products of
> principal minors of conjugated positive diagonal matrices.

## `openOrbit`

> The set of matrices gb with g in U(diag ε) and b invertible and upper triangular for the
> order o.

**Definition**

Given parameter $o$, define $\mathord{\text{openOrbit}}\left(o\right)$ as $\left\{ y \;\middle|\; \exists\, g : \mathord{\text{USign}}\left(\varepsilon\right),\quad \exists\, b,\quad \mathord{\text{IsBorelMatrix}}\left(o, b\right) \land y = \mathord{\text{g.1.1}} \cdot b \right\}$.

$$
\mathord{\text{openOrbit}}\left(o\right) = \left\{ y \;\middle|\; \exists\, g : \mathord{\text{USign}}\left(\varepsilon\right),\quad \exists\, b,\quad \mathord{\text{IsBorelMatrix}}\left(o, b\right) \land y = \mathord{\text{g.1.1}} \cdot b \right\}
$$

**Lean declaration (line 16)**

```lean
def openOrbit o := {y | ∃ g : USign ε, ∃ b, IsBorelMatrix o b ∧ y = g.1.1 * b}
```

## `IsBorelMatrix.unitary_eq_of_mul_eq`

**Lemma**

For any parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $g$, $g'$, parameter of type $\mathord{\text{IsBorelMatrix}}\left(o, b\right)$ $\mathord{\text{hb}}$, parameter of type $\mathord{\text{IsBorelMatrix}}\left(o, c\right)$ $\mathord{\text{hc}}$, if ($g \cdot b$ equals $g' \cdot c$ and (For any parameter $i$, $0$ is less than $\frac{c\left(i, i\right)}{b\left(i, i\right)}$)), then $g$ equals $g'$.

$$
\begin{gathered}
\forall\, g, g' : \mathord{\text{USign}}\left(\varepsilon\right),\; \mathord{\text{hb}} : \mathord{\text{IsBorelMatrix}}\left(o, b\right),\; \mathord{\text{hc}} : \mathord{\text{IsBorelMatrix}}\left(o, c\right), \\
g \cdot b = g' \cdot c \land \left(\forall\, i,\quad 0 < \frac{c\left(i, i\right)}{b\left(i, i\right)}\right)\;\Longrightarrow \\
g = g'
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma IsBorelMatrix.unitary_eq_of_mul_eq {g g' : USign ε} (hb : IsBorelMatrix o b) (hc :
  IsBorelMatrix o c) : g * b = g' * c ∧ (∀ i, 0 < c i i / b i i) → g = g'
```

## `abs_det_lowerLiePart`

> For o injective, b invertible and upper triangular for o with positive diagonal, J = diag ε,
> J' = diag ε': the real map y ↦ co(J·lo(bJ'·sk(y)·b⁻¹)), lo = `lowerLiePart` ε 1 o,
> co = `skewCoords`, sk = `skewOfReal`, has |det| = ∏
> b_ii^{2r_i}, r_i = #{j : o_j < o_i} − #{j : o_i < o_j}.

**Lemma**

For any parameter of type $\mathord{\text{IsBorelMatrix}}\left(o, b\right)$ $h$, parameter $\mathord{\text{ε'}}$, assuming For any parameter $i$, $0$ is less than $b\left(i, i\right)$ (denoted by $p$), $\left\lvert \left(\mathord{\text{skewCoords}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeft}}, \mathbb{R}, \mathord{\text{signMatrix}}\left(\varepsilon\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{lowerLiePart}}, \varepsilon, 1, o\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeftRight}}, \mathbb{R}, \left(b, b^{-1}\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeft}}, \mathbb{R}, \mathord{\text{signMatrix}}\left(\mathord{\text{ε'}}\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewOfReal}}\right)\right).\mathord{\text{det}} \right\rvert$ equals $\left\lVert \mathord{\text{diagChar}}\left(\mathord{\text{twoRho}}\left(o, \top\right), b\right) \right\rVert^{2}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsBorelMatrix}}\left(o, b\right),\; p : \forall\, i,\quad 0 < b\left(i, i\right),\; \mathord{\text{ε'}}, \\
\left\lvert \left(\mathord{\text{skewCoords}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeft}}, \mathbb{R}, \mathord{\text{signMatrix}}\left(\varepsilon\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{lowerLiePart}}, \varepsilon, 1, o\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeftRight}}, \mathbb{R}, \left(b, b^{-1}\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeft}}, \mathbb{R}, \mathord{\text{signMatrix}}\left(\mathord{\text{ε'}}\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewOfReal}}\right)\right).\mathord{\text{det}} \right\rvert = \left\lVert \mathord{\text{diagChar}}\left(\mathord{\text{twoRho}}\left(o, \top\right), b\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma abs_det_lowerLiePart (h : IsBorelMatrix o b) (p : ∀ i, 0 < b i i) ε' :
  |(skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o ∘ₗ mulLeftRight ℝ (b,
  b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal).det| = ‖diagChar (twoRho o ⊤) b‖ ^ 2
```

## `isOpen_openOrbit_and_lintegral_le`

> For o injective, B the o-upper-triangular group, G_ε = U(diag ε): G_ε' ∩ G_εB is open in
> G_ε'. If real f satisfies f(yb) = |b^{2ρ}|²f(y) (y invertible, b ∈ B, 2ρ = `twoRho` of o),
> then ∫ f⁺ over G_ε' ∩ G_εB is at most that over G_ε ∩ G_ε'B.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 50)**

```lean
lemma isOpen_openOrbit_and_lintegral_le ε' : IsOpen {g : USign ε' | ↑g ∈ openOrbit ε o} ∧ ∀ f,
  (∀ (y : GL n ℂ) b, IsBorelMatrix o b → f (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 * f y) → ∫⁻ g :
  USign ε', (openOrbit ε o).indicator (.ofReal ∘ f)
  g ≤ ∫⁻ g : USign ε, (openOrbit ε' o).indicator (.ofReal ∘ f) g := by
  have ⟨ψ, ⟨d, z⟩, H⟩ := exists_borel_chart 1 o (lowerLiePart ε 1 o) hasStrictFDerivAt_exp_zero
    (by simp [lowerLiePart, signMatrix]; grind)
  choose! Φ B P Q e i using (fun _ ⟨g, b, h, e⟩ ↦ let t := diagTorus ε fun i ↦ ⟨‖b i i‖ / b i i, by
    simp [Submonoid.unitSphere, h.diag_ne_zero ho]⟩; ⟨g * t⁻¹, t * b, .mul ⟨by simp [t, diagTorus],
    by simp⟩ h, by simp [t, diagTorus, h.diag_ne_zero ho], by simp [e, mul_assoc,
              h.2]⟩ : ∀ y ∈ openOrbit ε o, ∃ g : USign ε, ∃ b, IsBorelMatrix o b ∧
    (∀ i, 0 < b i i) ∧ g * b = y ∧ y * b⁻¹ = g)
  have E y h := have u := P y h; let A := ContinuousLinearMap.mulLeftRight ℝ _ (Φ y).1.1⁻¹ (B y)⁻¹
      have a : A y = 1 := (by simp_all [A, mul_assoc]); (Filter.eventually_and.1
        (((A.cont.tendsto' _ _ a).eventually (.and (.mp (by simp) H) (d.continuousAt.const_add 1
        (IsAccretive.setOf_mem_nhds (by simp [z, PosDef.one.isAccretive]))))).mono fun x ⟨⟨p, _, q⟩,
        k⟩ ↦ have r : x = (Φ y * expU ⟨_, lowerLiePart_mem_unitaryLie ..⟩).1.1 * _ :=
          (by simpa [mul_assoc, A, u.2] using congr(Φ y * $q * B y))
        (fun m ↦ And.intro m congr($((P x m).unitary_eq_of_mul_eq ho ε (p.mul u) ⟨(e x m).trans r,
          fun i ↦ by simpa [↓p.mul_apply_diag ho u, Q, h, m, lowerLiePart, lt_def, ← two_mul,
          signMatrix, mul_right_comm, ← Int.cast_mul] using
          k.diag_pos⟩).1.1)) ⟨_, _, p.mul u, r⟩)).imp_right (((a ▸ HasFDerivAt.comp 1 (by
      simpa [z] using hasFDerivAt_exp_zero) ((lowerLiePart ..).hasFDerivAt.comp _ d)).comp _
        A.hasFDerivAt).const_mul _).congr_of_eventuallyEq
  refine (fun O ↦ ⟨O, fun F hB ↦ have S := measurable_cayleyChart O.measurableSet; ?_⟩)
    (.preimage_of_continuous (isOpen_iff_mem_nhds.2 (E · · |>.1)))
  have ⟨t, h⟩ := (Haar.lintegral_chart_rotate_le (.refl ..) (.id _) (Φ :=
    (Φ <| cayleyChart (signMatrix ε') ·)) (S.inter (by measurability)) (fun _ ⟨p, u⟩ _ ⟨q, v⟩ _ ↦
    cayleyChart_injOn u v ((P _ p).inv.unitary_eq_of_mul_eq ho ε' (P _
    q).inv (by simp_all [IsBorelMatrix.inv_apply_diag ho]))) fun y ⟨p,
    q⟩ ↦ have ⟨c, j⟩ := abs_det_logDerivU_cayleyChart q; .imp_right (.trans · ((abs_mul ..).trans
      (congrArg₂ _ (abs_det_lowerLiePart ho ε (P _ p) (Q _ p) ε') j))) ?_).exists
  grw [lintegral_eq_cayleyChart, ← lintegral_mul_left_eq_self _ (circleScalar t)⁻¹, ← h,
    ← setLIntegral_indicator S]
  gcongr; exact Set.le_indicator_apply (fun p ↦ by simp_all [(openOrbit ε' o).indicator_of_mem ⟨_,
    _, (P _ p).inv, (i _ p).symm⟩, mul_left_comm, e _ p ▸ hB .., mul_assoc, ← mul_div]) (by aesop)
  have D := (E _ p).2.comp y c.hasFDerivAt
  use ⟨_, D⟩; erw [← map_mul, logDerivU, D.fderiv]; congr 2 with
  simp [conjTranspose_logDerivU c, ← congr($(i _ p)⁻¹), (P _ p).2, inv_mat]
  simp [logDerivU, ← mul_assoc, mem_U.1]
```

## `integral_haar_eq_integral_openOrbit`

> Let o be injective, F continuous on GL_n(ℂ) with F(yb) = |∏ b_ii^{r_i}|²F(y) for o-triangular b,
> r_i = #{j : o_j<o_i} − #{j : o_i<o_j}. Then F is integrable on G = U(diag ε), and ∫_G F is ∫_{U(n)}
> F minus the part outside `openOrbit ε o`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 93)**

```lean
lemma integral_haar_eq_integral_openOrbit {F : _ → ℂ} (hB : ∀ (y : GL n ℂ) b, IsBorelMatrix o b →
  F (y * b) = ‖diagChar (twoRho o ⊤)
  b‖ ^ 2 * F y) (c : Continuous (F · : GL n ℂ → ℂ)) : Integrable (F · : USign ε → ℂ) ∧ ∫ g :
  USign ε, F g = (∫ k : USign 1, F k.1.1) - ∫ k in {k : USign 1 | k.1.1 ∈ openOrbit ε o}ᶜ, F k := by
  have ⟨S, L⟩ := (isOpen_openOrbit_and_lintegral_le ho ε 1).imp_left (·.measurableSet)
  have K := integrable_of_compactSpace (X := USign 1) (ν := volume) (c.comp' continuous_subtype_val)
  have E f h := (((isOpen_openOrbit_and_lintegral_le ho ..).2 f h).antisymm (L f h)).trans
    (lintegral_indicator S _)
  simp [fun g : USign ε ↦ (exists_orthonormal_mul o ⟨_, g.1.4⟩).elim (b := ↑g ∈ openOrbit 1 o)
    (⟨⟨g * ·, by simp_all [U]⟩, _, .inv ⟨·.1, by simp⟩, by simp⟩)] at E
  refine (fun i ↦ ⟨i, (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_⟩)
    ⟨c.comp_aestronglyMeasurable (by fun_prop), by simpa [E (‖F ·‖) (by aesop), ← ofReal_norm,
    HasFiniteIntegral] using K.restrict.2⟩; simp [← φ.integral_comp_comm, φ.integrable_comp,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part, K.restrict, setIntegral_compl, *]
  erw [E (φ ∘ F), E (-φ ∘ F)] <;> simp_all [← ofReal_pow, ← real_smul]
```

## `weyl_dimension_formula`

> Weyl's dimension formula for U(n): for a parameter l = 2λ and Λ = λ−ρ, (∏_{i<n} i!) /
> ∫_{U(n)} |m_Λ(k)|² dk = ∏_{λ_j<λ_i} (λ_i−λ_j), for Haar measure of mass one.

**Lemma**

For any parameter $n$, parameter of type $\mathord{@}\mathord{\text{HCParam}}\left(n, 1\right)$ $l$, parameter $h$, parameter of type $\mathord{\text{l.HasGap}}\left(h\right)$ $\mathord{\text{hg}}$, assuming $n$ is a finite type, $\mathord{\text{l.lowestKType.kTypeNormSq}}^{-1}$ equals $\mathord{\text{weylDimensionPoly}}\left(l\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; l : \mathord{@}\mathord{\text{HCParam}}\left(n, 1\right),\; h,\; \mathord{\text{hg}} : \mathord{\text{l.HasGap}}\left(h\right), \\
\mathord{\text{l.lowestKType.kTypeNormSq}}^{-1} = \mathord{\text{weylDimensionPoly}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma weyl_dimension_formula {n} [Fintype n] {l : @HCParam n 1} {h} (hg : l.HasGap h) :
  l.lowestKType.kTypeNormSq⁻¹ = weylDimensionPoly l
```

## `twoPowDiagConj`

> The matrix u*·diag(2^{f_i})·u, for u in GL_n(ℂ) and an integer vector f.

**Abbreviation**

define $\mathord{\text{twoPowDiagConj}}$ as $\mathord{\text{u.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{diagonal}}\left(\left(\left(2 : \mathbb{C}\right)^{f\left(\mathord{\cdot}\right)}\right)\right) \cdot u$.

$$
\mathord{\text{twoPowDiagConj}} = \mathord{\text{u.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{diagonal}}\left(\left(\left(2 : \mathbb{C}\right)^{f\left(\mathord{\cdot}\right)}\right)\right) \cdot u
$$

**Lean declaration (line 137)**

```lean
@[simp] noncomputable abbrev twoPowDiagConj := u.1ᴴ * diagonal ((2 : ℂ) ^ f ·) * u
```

## `le_norm_weightMinors_twoPowDiagConj`

> Let u be unitary, l, f integer vectors, m an integer, f_a+|m| ≤ f_c whenever l_c < l_a, and
> h ≤ |l_i−l_j|, h natural. Then (|u_ij|² 2^m)^h·|m_l(D)| ≤ |m_l(u*Du)|, where D =
> diag(2^{f_a}).

**Lemma**

For any parameter $i$, $j$, $m$, assuming $\mathord{\text{uᴴ}}$ equals $\mathord{\text{u.1}}^{-1}$ (denoted by $\mathord{\text{hu}}$) and For any parameter $a$, $c$, if $l\left(c\right)$ is less than $l\left(a\right)$, then $f\left(a\right) + \left\lvert m \right\rvert$ is less than or equal to $f\left(c\right)$ (denoted by $k$) and $h$ is less than or equal to $\left\lvert l\left(i\right) - l\left(j\right) \right\rvert$ (denoted by $H$), $\left\lVert \mathord{\text{weightMinors}}\left(l, \mathord{\text{twoPowDiagConj}}\left(1, f\right)\right) \right\rVert \cdot \left(\left\lVert u\left(i, j\right) \right\rVert^{2} \cdot 2^{m}\right)^{h}$ is less than or equal to $\left\lVert \mathord{\text{weightMinors}}\left(l, \mathord{\text{twoPowDiagConj}}\left(u, f\right)\right) \right\rVert$.

$$
\begin{gathered}
\forall\, i, j, m,\; \mathord{\text{hu}} : \mathord{\text{uᴴ}} = \mathord{\text{u.1}}^{-1},\; k : \forall\, a, c,\quad l\left(c\right) < l\left(a\right) \Longrightarrow f\left(a\right) + \left\lvert m \right\rvert \le f\left(c\right),\; H : h \le \left\lvert l\left(i\right) - l\left(j\right) \right\rvert, \\
\left\lVert \mathord{\text{weightMinors}}\left(l, \mathord{\text{twoPowDiagConj}}\left(1, f\right)\right) \right\rVert \cdot \left(\left\lVert u\left(i, j\right) \right\rVert^{2} \cdot 2^{m}\right)^{h} \le \left\lVert \mathord{\text{weightMinors}}\left(l, \mathord{\text{twoPowDiagConj}}\left(u, f\right)\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma le_norm_weightMinors_twoPowDiagConj i j m (hu : uᴴ = u.1⁻¹) (k : ∀ a c, l c < l a →
  f a + |m| ≤ f c) (H : h ≤ |l i - l j|) : ‖weightMinors l (twoPowDiagConj 1 f)‖ *
  (‖u i j‖ ^ 2 * 2 ^ m) ^ h ≤ ‖weightMinors l (twoPowDiagConj u f)‖
```

## Lean context

```lean
open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n} [Fintype n] {o : n → ℤ} (ho : o.Injective) (ε : n → _) {b c}

include ho

omit ho

open Nat Orbital AddCircle HCParam

variable {n : _} [Fintype n] (h : ℕ) (u : GL n ℂ) (l f : n → ℤ)

attribute [local simp] zpow_nonneg prod_eq_zero_iff PosSemidef.conjTranspose_mul_mul_same
```
