# Mathematical notes on `ZpowSum.lean`

Source file `src/Lib/General/Analysis/ZpowSum.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
> analysis.
> 
> This file: General facts on differents, root discriminants; ramified ideals divide the different.
> One-dimensional Sobolev trace inequality, iterated at a cube corner for families.

## `differentIdeal_eq_span_of_dvd`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 15)**

```lean
lemma differentIdeal_eq_span_of_dvd K {A} [Field K] [NumberField K] [Algebra K L] [CommRing A]
  [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞
  L)] [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L} (hx :
  K[x.val] = ⊤) (f : A[X]) (hf : Polynomial.aeval x f = 0) (e : Polynomial.aeval x f.derivative =
  y) (h : span {y} ∣ differentIdeal A _) : differentIdeal A _ = span {y} ∧ A[x] = ⊤ := by
  obtain ⟨⟨⟩, C⟩ := minpoly.isIntegrallyClosed_dvd (.of_finite ..) hf,
    (conductor_mul_differentIdeal A K L x hx).dvd
  have t H := ((C.trans H).trans h).antisymm
  rw [h.antisymm] <;>
    simp_all [← conductor_eq_top_iff_adjoin_eq_top, differentIdeal_ne_bot, ← e, mul_mem_right]
```

## `ne_zero_of_differentIdeal_eq_span`

> If x generates the different of the ring of integers of a number field L over ℤ, then x ≠ 0.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 28)**

```lean
lemma ne_zero_of_differentIdeal_eq_span : differentIdeal ℤ _ = span {x} →
  x ≠ 0 := by aesop (add simp differentIdeal_ne_bot)
```

## `numInfPlaces`

> The number of infinite places of the number field K.

**Abbreviation**

define $\mathord{\text{numInfPlaces}}$ as $\mathord{\text{card}}\left(\mathord{\text{InfinitePlace}}\left(K\right)\right)$.

$$
\mathord{\text{numInfPlaces}} = \mathord{\text{card}}\left(\mathord{\text{InfinitePlace}}\left(K\right)\right)
$$

**Lean declaration (line 32)**

```lean
noncomputable abbrev numInfPlaces := card (InfinitePlace K)
```

## `finrank_eq_two_mul_card_infinitePlace`

> The degree over ℚ of a totally complex number field is twice its number of infinite places.

**Lemma**

$\mathord{\text{finrank}}\left(\mathbb{Q}, K\right)$ equals $2 \cdot \mathord{\text{numInfPlaces}}\left(K\right)$.

$$
\mathord{\text{finrank}}\left(\mathbb{Q}, K\right) = 2 \cdot \mathord{\text{numInfPlaces}}\left(K\right)
$$

**Lean declaration (line 35)**

```lean
lemma finrank_eq_two_mul_card_infinitePlace :
  finrank ℚ K = 2 * numInfPlaces K
```

## `rootDiscr_pos`

**Lemma**

$0$ is less than $\mathord{\text{rootDiscr}}\left(K\right)$.

$$
0 < \mathord{\text{rootDiscr}}\left(K\right)
$$

**Lean declaration (line 39)**

```lean
lemma rootDiscr_pos : 0 < rootDiscr K
```

## `abs_discr_eq_rootDiscr_pow`

**Lemma**

$\left(\left\lvert \mathord{\text{discr}}\left(K\right) \right\rvert : \mathbb{R}\right)$ equals $\left(\mathord{\text{rootDiscr}}\left(K\right)^{\mathord{\text{numInfPlaces}}\left(K\right)}\right)^{2}$.

$$
\left(\left\lvert \mathord{\text{discr}}\left(K\right) \right\rvert : \mathbb{R}\right) = \left(\mathord{\text{rootDiscr}}\left(K\right)^{\mathord{\text{numInfPlaces}}\left(K\right)}\right)^{2}
$$

**Lean declaration (line 41)**

```lean
lemma abs_discr_eq_rootDiscr_pow : (|discr K| : ℝ) = (rootDiscr K ^ numInfPlaces K) ^ 2
```

## `dvd_differentIdeal_of_mem_sq`

> An ideal P of the integers of a number field L whose square contains a rational prime
> divides the different of L over ℚ.

**Lemma**

For any parameter of type $\mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(L\right)\right)$ $P$, parameter $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(p\right)\right)$ is available and $\uparrow p$ belongs to $P^{2}$ (denoted by $h$), $P$ divides $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{\_}}\right)$.

$$
\begin{gathered}
\forall\, P : \mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(L\right)\right),\; p,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(p\right)\right)\right],\; h : \uparrow p \in P^{2}, \\
P \mid \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p} [Fact (Nat.Prime p)] (h : ↑p ∈ P ^ 2) :
  P ∣ differentIdeal
  ℤ _
```

## `sobolev_trace`

> One-dimensional Sobolev trace inequality: for g differentiable at every point of [0, ε], 0 <
> ε ≤ 1, with values in a real inner product space, ‖g(0)‖² ≤ (2/ε) ∫₀^ε (‖g‖² + ‖g'‖²).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 53)**

```lean
lemma sobolev_trace {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E} {b : ℝ → _} {ε}
    (hε : 0 < ε) (hε' : ε ≤ 1) (h : ∀ t ∈ Icc 0 ε, ∃ c, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t in Icc 0 ε, .ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
  choose! g' h k using h; let := HasDerivAt.continuousOn h
  grw [← setLIntegral_mono', ← addHaar_image_le_lintegral_abs_det_fderiv _ _ (h · · |>.norm_sq.mul
    ((hasDerivAt_id _).sub_const ε) |>.hasDerivWithinAt.mul_const ε⁻¹), ← intermediate_value_Icc
    hε.le (by fun_prop)] <;> simp [↓ofReal_le_ofReal_iff', ne_of_gt, abs_of_pos, field, *]
  grw [← k, abs_add_le, (abs_mul ..).le, mul_le_of_le_one_right, ← add_sq_le] <;>
    grind [abs_sq, abs_real_inner_le_norm]
```

## `sobolev_chain`

> Let measurable f_i(x, ω), i words in L, have ‖∂_d f_i‖ ≤ Λ∑_l ‖f_{li}‖ on the cube [0, ε]^D,
> 0 < ε ≤ 1, for almost all ω. If ∬‖f_i‖² ≤ K on the cube for |i| ≤ |D|, then ∫‖f_∅(0, ω)‖² ≤
> (2(1+(|L|Λ)²)/ε)^{|D|}K.

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 66)**

```lean
lemma sobolev_chain {Ω I L D} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ] [Fintype L] [Fintype
    I] [Fintype D] (f : _ → (D → ℝ) → Ω → EuclideanSpace ℂ I) (hm : ∀ i, Measurable ↿(f i)) {ε Λ K}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : ∀ᵐ ω ∂σ, ∀ i d x t, update x d t ∈ Icc 0 (fun _ ↦ ε) → ∃ c,
    HasDerivAt (update x d · |> f i <| ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖) :
    (∀ i, i.length ≤ card D → ∫⁻ x in Icc 0 fun _ ↦ ε, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) → ∫⁻ ω, ‖f [] 0
    ω‖ₑ ^ 2 ∂σ ≤ .ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  simp_rw [volume_pi, ← pi_univ_Icc, restrict_pi_pi, lintegral_eq_lmarginal_univ 0, card]
  refine' Finset.univ.induction (by simp) (fun d s e ih K h ↦ (ih (id ..) fun i _ ↦ _).trans_eq _) K
  grw [lmarginal, ← restrict_pi_pi, setLIntegral_mono' _ fun y _ ↦ (lintegral_mono_ae (hd.mono
    fun ω hd ↦ (sobolev_trace hε hε' (hd i d (updateFinset 0 _ y) · ∘ by
    simp_all [Pi.le_def, updateFinset_def]; grind)).trans_eq' (by congr; simp [e, updateFinset]))
    ).trans_eq (lintegral_lintegral_swap (by fun_prop)), restrict_pi_pi, sq_sum_le_card_mul_sum_sq]
  any_goals simp (disch := intros; with_unfolding_all first | positivity | fun_prop) [lmarginal,
    mul_pow, ↓lmarginal_insert' _ _ e, lintegral_finsetSum, ofReal_add, ofReal_sum_of_nonneg] at h ⊢
  grw [h, h] <;> grind; simp [*]; ring
```

## `nullstellensatz_exists_le_ker`

> Weak Nullstellensatz: a proper ideal J of a finitely generated algebra A over an
> algebraically closed field k lies in the kernel of some k-algebra homomorphism A → k.

**Lemma**

For any parameter $k$, $A$, parameter $J$, assuming $k$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and $A$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, A\right)$ is available and an instance of $\mathord{\text{Algebra.FiniteType}}\left(k, A\right)$ is available and $J$ does not equal $\top$ (denoted by $n$), There exists parameter of type $A \mathbin{\text{→ₐ}_{k}} k$ $o$ such that $J$ is less than or equal to $\mathord{\text{RingHom.ker}}\left(o\right)$.

$$
\begin{gathered}
\forall\, k, A,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, A\right)\right],\; \left[f : \mathord{\text{Algebra.FiniteType}}\left(k, A\right)\right],\; J,\; n : J \ne \top, \\
\exists\, o : A \mathbin{\text{→ₐ}_{k}} k,\quad J \le \mathord{\text{RingHom.ker}}\left(o\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma nullstellensatz_exists_le_ker {k A} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [f : Algebra.FiniteType k A] {J} (n : J ≠ ⊤)
    : ∃ o : A →ₐ[k] k, J ≤ RingHom.ker o
```

## `zpow_sum_of_ne_zero`

**Lemma**

For any parameter $\iota$, $K$, parameter of type $K$ $s$, parameter $t$, parameter of type $\iota \to \mathbb{Z}$ $f$, assuming $K$ is a field and $s$ does not equal $0$ (denoted by $\mathord{\text{hs}}$), $s^{\sum_{i \in t} f\left(i\right)}$ equals $\mathord{\text{t.prod}}\left(\left(s^{f\left(\mathord{\cdot}\right)}\right)\right)$.

$$
\begin{gathered}
\forall\, \iota, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; s : K,\; \mathord{\text{hs}} : s \ne 0,\; t,\; f : \iota \to \mathbb{Z}, \\
s^{\sum_{i \in t} f\left(i\right)} = \mathord{\text{t.prod}}\left(\left(s^{f\left(\mathord{\cdot}\right)}\right)\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma zpow_sum_of_ne_zero {ι K} [Field K] {s : K} (hs : s ≠ 0) t (f : ι → ℤ) :
    s ^ ∑ i ∈ t, f i = t.prod (s ^ f ·)
```

## Lean context

```lean
open Ideal Set ENNReal Fintype Function MeasureTheory Module NumberField MeasureTheory.Measure

open scoped _root_.Algebra Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

omit [IsTotallyComplex K] in
```
