# Mathematical notes on `MellinTheta.lean`

Source file `src/Lib/Analytic/DirichletTheta/MellinTheta.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Known result: the transformation formula and the Mellin transform of the theta series of a
> Dirichlet character. The transformation is proved only in absolute value, so no root number appears,
> first for any non-principal character against its finite Fourier transform and then for a primitive
> character against itself. The Mellin formula holds for any bounded coefficients to the right of 1
> and for such characters to the right of 0. Source: Davenport, Multiplicative Number Theory;
> Montgomery–Vaughan ch. 10.
> 
> This file: Gaussian theta series of a character: Poisson symmetry, Mellin transform is Gamma times
> L.

## `gaussianMonomial`

> The function g(x) = x^j e^{−πx²} of a real variable x.

**Definition**

Given parameter of type $\mathord{\text{Fin}}\left(2\right)$ $j$, parameter $x$, define $\mathord{\text{gaussianMonomial}}\left(j, x\right)$ as $x^{\mathord{\text{j.1}}} \cdot \mathord{\text{rexp}}\left(-\pi \cdot x^{2}\right)$.

$$
\mathord{\text{gaussianMonomial}}\left(j, x\right) = x^{\mathord{\text{j.1}}} \cdot \mathord{\text{rexp}}\left(-\pi \cdot x^{2}\right)
$$

**Lean declaration (line 16)**

```lean
noncomputable def gaussianMonomial (j : Fin 2) x := x ^ j.1 * rexp (-π * x ^ 2)
```

## `gaussianTheta`

> The theta series ∑_{n ≥ 1} c(n) g(nt) with coefficients c, where g(x) = x^j e^{−πx²}.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 19)**

```lean
noncomputable def gaussianTheta j (c : ℕ → ℂ) t := ∑' n : ℕ+, c n * gaussianMonomial j (n * t)
```

## `thetaTailIntegral`

> The integral ∫_r^∞ |θ(t)| dt/√t, where θ(t) = ∑_{n ≥ 1} c(n) g(nt), g(x) = x^j e^{−πx²}, is
> the theta series `gaussianTheta` j c.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 23)**

```lean
noncomputable abbrev thetaTailIntegral j c r := ∫ t in Ioi r, ‖gaussianTheta j c t‖ / √t
```

## `gaussianMellin`

> The gamma factor Γ_j(s) = ∫_0^∞ g(t) t^{s−1} dt, the Mellin transform of g(t) = t^j
> e^{−πt²}.

**Definition**

Given parameter of type $\mathord{\text{Fin}}\left(2\right)$ $j$, define $\mathord{\text{gaussianMellin}}\left(j\right)$ as $\mathord{\text{mellin}}\left(\left(\mathord{\text{gaussianMonomial}}\left(j, \mathord{\cdot}\right)\right)\right)$ with values of type $\mathbb{C} \to \mathbb{C}$.

$$
\mathord{\text{gaussianMellin}}\left(j\right) = \mathord{\text{mellin}}\left(\left(\mathord{\text{gaussianMonomial}}\left(j, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 27)**

```lean
noncomputable def gaussianMellin (j : Fin 2) : ℂ → ℂ := mellin (gaussianMonomial j ·)
```

## `mellin_differentiableOn_and_bounded`

> If f is measurable and |f(t)| ≤ D e^{−t} for t > 0, then its Mellin transform is holomorphic
> in Re s > 0 and bounded on the strip 1/2 ≤ Re s ≤ 2.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 33)**

```lean
lemma mellin_differentiableOn_and_bounded {D} {f : ℝ → ℂ} (b : ∀ {t}, 0 < t → ‖f t‖ ≤ D * rexp (-t))
    (m : AEStronglyMeasurable f := by fun_prop (disch := simp) [gaussianTheta, gaussianMonomial]) :
  DifferentiableOn ℂ (mellin f) {z | 0 < z.re} ∧ ∃ G, ∀ z, re z ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  refine (fun o p a ↦ have c s := mellinConvergent_of_isBigO_rpow_exp (s := s) one_pos a o p
    ⟨fun _ ↦ (mellin_differentiableAt_of_isBigO_rpow_exp one_pos a o p · |>.differentiableWithinAt),
    _, fun z _ ↦ norm_integral_le_of_norm_le ((c 2⁻¹ ?_).prodMk (c 2 ?_)).norm
    (ae_restrict_of_forall_mem ?_ fun t ↦ ?_)⟩) ?_ ?_ fun _ _ ↦ (volume.finiteAt_nhdsWithin
    ..).integrableAtFilter ⟨⊤, ?_⟩ ?_ <;> simp_all [Asymptotics.isBigO_iff]
  use D, 1, by grind
  iterate 2 exact ⟨_, mem_inf_of_right fun t k ↦ (b k).trans (by grw [le_abs_self D, ← k.out])⟩
  bound [le_total t 1]
```

## `norm_gaussianMonomial_le`

**Lemma**

assuming $0$ is less than or equal to $t$ (denoted by $h$), $\left\lVert \mathord{\text{gaussianMonomial}}\left(j, t\right) \right\rVert$ is less than or equal to $3 \cdot \mathord{\text{rexp}}\left(-t\right)^{2}$.

$$
\begin{gathered}
\forall\, h : 0 \le t, \\
\left\lVert \mathord{\text{gaussianMonomial}}\left(j, t\right) \right\rVert \le 3 \cdot \mathord{\text{rexp}}\left(-t\right)^{2}
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma norm_gaussianMonomial_le (h : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2
```

## `summable_and_norm_gaussianTheta_le`

> The trivial bound: for j ∈ {0, 1}, |c(n)| ≤ 1 and t > 0, the series ∑_{n ≥ 1} c(n) g(nt),
> g(x) = x^j e^{−πx²}, converges absolutely and has modulus at most 3e^{−t}/t.

This declaration is shown in the original Lean. Missing expression.

**Lean declaration (line 52)**

```lean
lemma summable_and_norm_gaussianTheta_le (hc : ∀ n, ‖c n‖ ≤ 1) (ht : 0 < t) : (Summable fun n : ℕ+ ↦
  c n * gaussianMonomial j (n * t)) ∧ ‖gaussianTheta j c t‖ ≤ 3 * rexp (-t) / t := by
  have H := hasSum_pnat_iff_hasSum_succ.2 ((hasSum_nat_add_iff' 1).2
    ((hasSum_geometric_of_abs_lt_one (by simpa : |rexp (-t) ^ 2| < 1)).mul_left 3))
  refine (fun b ↦ ⟨H.summable.of_norm_bounded b, (tsum_of_norm_bounded H b).trans ?_⟩) fun n ↦ ?_
  · grw [norm_mul, hc, norm_real, norm_gaussianMonomial_le] <;> simp [← Real.exp_nat_mul, field,
      ht.le]
  simp [t.exp_neg, field, *]; nlinarith [t.add_one_le_exp]
```

## `gaussianMellin_eq`

> For Re s > 0, Γ_j(s) = ½ π^{−(s+j)/2} Γ((s+j)/2).

**Lemma**

assuming $0$ is less than $\mathord{\text{s.re}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{gaussianMellin}}\left(j, s\right)$ equals $\frac{\mathord{\text{Gammaℝ}}\left(s + j\right)}{2}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : 0 < \mathord{\text{s.re}}, \\
\mathord{\text{gaussianMellin}}\left(j, s\right) = \frac{\mathord{\text{Gammaℝ}}\left(s + j\right)}{2}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j) / 2
```

## `mellin_gaussianTheta`

> Riemann's formula: if |c| ≤ 1 and Re s > 1, the Mellin transform at s of t ↦ ∑_{n ≥ 1} c(n)
> g(nt), g = `gaussianMonomial` j, is Γ_j(s) ∑_{n ≥ 1} c(n) n^{−s}.

**Lemma**

assuming For any parameter $n$, $\left\lVert c\left(n\right) \right\rVert$ is less than or equal to $1$ (denoted by $\mathord{\text{hc}}$) and $1$ is less than $\mathord{\text{s.re}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{mellin}}\left(\mathord{\text{gaussianTheta}}\left(j, c\right), s\right)$ equals $\mathord{\text{gaussianMellin}}\left(j, s\right) \cdot \mathord{\text{LSeries}}\left(c, s\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \forall\, n,\quad \left\lVert c\left(n\right) \right\rVert \le 1,\; \mathord{\text{hs}} : 1 < \mathord{\text{s.re}}, \\
\mathord{\text{mellin}}\left(\mathord{\text{gaussianTheta}}\left(j, c\right), s\right) = \mathord{\text{gaussianMellin}}\left(j, s\right) \cdot \mathord{\text{LSeries}}\left(c, s\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma mellin_gaussianTheta (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s
```

## `two_mul_gaussianTheta`

> If Φ on ℤ/q satisfies Φ(−x) = (−1)^j Φ(x) and Φ(0) = 0, and ∑_{n ∈ ℤ} Φ(n) g(nt) converges
> to S, g = `gaussianMonomial` j, then S = 2 ∑_{n ≥ 1} Φ(n) g(nt).

**Lemma**

For any parameter $t$, parameter of type $\mathord{\text{ZMod}}\left(q\right) \to \mathbb{C}$ $\Phi$, parameter $S$, parameter of type $\mathord{\text{HasSum}}\left(n\in \mathbb{Z} \mapsto \Phi\left(n\right) \cdot \mathord{\text{gaussianMonomial}}\left(j, n \cdot t\right), S\right)$ $H$, assuming For any parameter $x$, $\Phi\left(-x\right)$ equals $\left(-1\right)^{\mathord{\text{j.1}}} \cdot \Phi\left(x\right)$ (denoted by $h$) and $\Phi\left(0\right)$ equals $0$ (denoted by $\mathord{\text{h0}}$), $2 \cdot \mathord{\text{gaussianTheta}}\left(j, \left(\Phi\left(\mathord{\cdot}\right)\right), t\right)$ equals $S$.

$$
\begin{gathered}
\forall\, t,\; \Phi : \mathord{\text{ZMod}}\left(q\right) \to \mathbb{C},\; S,\; h : \forall\, x,\quad \Phi\left(-x\right) = \left(-1\right)^{\mathord{\text{j.1}}} \cdot \Phi\left(x\right),\; \mathord{\text{h0}} : \Phi\left(0\right) = 0,\; H : \mathord{\text{HasSum}}\left(n\in \mathbb{Z} \mapsto \Phi\left(n\right) \cdot \mathord{\text{gaussianMonomial}}\left(j, n \cdot t\right), S\right), \\
2 \cdot \mathord{\text{gaussianTheta}}\left(j, \left(\Phi\left(\mathord{\cdot}\right)\right), t\right) = S
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma two_mul_gaussianTheta t {Φ : ZMod q → ℂ} {S} (h : ∀ x, Φ (-x) = (-1) ^ j.1 * Φ x) (h0 : Φ 0 =
  0) (H : HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) S) : 2 * gaussianTheta j (Φ ·) t =
  S
```

## `poisson_summation_gaussianMonomial`

> Poisson summation for g = `gaussianMonomial` j, j ≤ 1: for real a and t > 0, ∑_{n ∈ ℤ} g((n +
> a)t) converges to some S, and ∑_{n ∈ ℤ} e^{2πian} g(n/t) converges to i^j t S.

**Lemma**

For any parameter $a$, assuming $0$ is less than $t$ (denoted by $\mathord{\text{ht}}$), There exists parameter $S$ such that $\mathord{\text{HasSum}}\left(n\in \mathbb{Z} \mapsto \mathord{\text{gaussianMonomial}}\left(j, \left(n + a\right) \cdot t\right), S\right)$ holds and $\mathord{\text{HasSum}}\left(n\in \mathbb{Z} \mapsto \mathord{\text{cexp}}\left(2 \cdot \pi \cdot I \cdot a \cdot n\right) \cdot \mathord{\text{gaussianMonomial}}\left(j, n \cdot t^{-1}\right), I^{\mathord{\text{j.1}}} \cdot t \cdot S\right)$ holds.

$$
\begin{gathered}
\forall\, a,\; \mathord{\text{ht}} : 0 < t, \\
\exists\, S,\quad \mathord{\text{HasSum}}\left(n\in \mathbb{Z} \mapsto \mathord{\text{gaussianMonomial}}\left(j, \left(n + a\right) \cdot t\right), S\right) \land \mathord{\text{HasSum}}\left(n\in \mathbb{Z} \mapsto \mathord{\text{cexp}}\left(2 \cdot \pi \cdot I \cdot a \cdot n\right) \cdot \mathord{\text{gaussianMonomial}}\left(j, n \cdot t^{-1}\right), I^{\mathord{\text{j.1}}} \cdot t \cdot S\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma poisson_summation_gaussianMonomial a (ht : 0 < t) : ∃ S,
  HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a) * t)) S ∧ HasSum (fun n : ℤ ↦ cexp
  (2 * π * I * a * n) * gaussianMonomial j (n * t⁻¹)) (I ^ j.1 * t * S)
```

## `gaussianMellin_differentiableOn_and_bdd`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 99)**

```lean
lemma gaussianMellin_differentiableOn_and_bdd : DifferentiableOn ℂ (gaussianMellin j) {z | 0 < z.re}
  ∧ ∃ G, ∀ z, re z ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := mellin_differentiableOn_and_bounded
  fun h ↦ by grw [norm_real, norm_gaussianMonomial_le, _root_.sq_le] <;> simp [h.le, exp_nonneg]
```

## `exists_pos_le_norm_gaussianMellin`

> For j ≤ 1, |Γ_j| has a positive lower bound on every compact subset of the half-plane Re s >
> 0.

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{IsCompact}}\left(K\right)$ $\mathord{\text{hK}}$, assuming For any parameter $s$, if $s$ belongs to $K$, then $0$ is less than $\mathord{\text{s.re}}$ (denoted by $h$), There exists parameter $c$ such that $c$ is greater than $0$ and (For any parameter $s$, if $s$ belongs to $K$, then $c$ is less than or equal to $\left\lVert \mathord{\text{gaussianMellin}}\left(j, s\right) \right\rVert$).

$$
\begin{gathered}
\forall\, K,\; \mathord{\text{hK}} : \mathord{\text{IsCompact}}\left(K\right),\; h : \forall\, s,\quad s \in K \Longrightarrow 0 < \mathord{\text{s.re}}, \\
\exists\, c,\quad c > 0 \land \left(\forall\, s,\quad s \in K \Longrightarrow c \le \left\lVert \mathord{\text{gaussianMellin}}\left(j, s\right) \right\rVert\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma exists_pos_le_norm_gaussianMellin {K} (hK : IsCompact K) (h : ∀ s ∈ K, 0 < s.re) :
    ∃ c > 0, ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖
```

## `gaussianTheta_poisson_summation`

> For j ≤ 1, non-principal χ mod q with χ(−1) = (−1)^j and t > 0: t |θ_χ(t)| = |θ_φ(1/(qt))|,
> where θ_c = `gaussianTheta` j c and φ(n) = q⁻¹ ∑_a χ(a) e^{2πian/q}.
> 
> Known result: Theta series of a Dirichlet character: transformation formula and Mellin transform.

This declaration is shown in the original Lean. Expected ), found ⁻.

**Lean declaration (line 118)**

```lean
lemma gaussianTheta_poisson_summation (ht : 0 < t) :
  t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (𝓕⁻ χ ·) (q * t)⁻¹‖ := by
  have e (x : ZMod q) := hp ▸ neg_one_mul x ▸ map_mul χ _ x
  choose S h h' using fun a : ZMod q ↦
    @poisson_summation_gaussianMonomial j (q * t) (a.val / q) (by simpa)
  have a := two_mul_gaussianTheta t e (χ.map_zero' (h1 ∘ χ.level_one')) ((hasSum_sum fun a _ ↦
    (Function.Injective.hasSum_iff (g := fun n : ℤ ↦ a.cast + q * n) (fun _ ↦ by simp) (by
    simp_all [intCast_eq_iff, ne_comm])).1 (((hasSum_ofReal.2 (h a)).mul_left (χ a)).congr_fun
    (by simp [← mul_assoc, add_mul]; grind))).congr_fun (Fintype.sum_pi_single' ↑· _ |>.symm))
  have b := @two_mul_gaussianTheta j _ (q * t)⁻¹ (𝓕⁻ χ) _ (fun n ↦ by
    simp_rw [invDFT_apply', ← congr($(dft_comp_neg χ) (-n)), e, dft_const_mul]; ring)
    (by simp [invDFT_apply, χ.sum_eq_zero_of_ne_one h1]) (((hasSum_sum (s := ⊤) fun a _ ↦
    (h' a).mul_left (χ a)).div_const q).congr_fun fun n ↦ by
    simp_rw [invDFT_apply, ← zsmul_eq_mul', AddChar.map_zsmul_eq_zpow, stdAddChar_apply]
    simp [toCircle_apply, ← exp_int_mul, Finset.sum_mul, -natCast_val, field]; grind)
  simp_all [mul_left_comm, ← Finset.mul_sum, ← a, abs_of_pos, field]
```

## `norm_gaussianTheta_functional_equation`

> Theta functional equation in absolute value: for j ≤ 1, primitive non-principal χ mod q with
> χ(−1) = (−1)^j and t > 0, √q t |θ(t)| = |θ(1/(qt))|, where θ = `gaussianTheta` j χ.
> 
> Known result: Theta series of a Dirichlet character: transformation formula and Mellin transform.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 139)**

```lean
lemma norm_gaussianTheta_functional_equation (hχ :
  χ.IsPrimitive) (ht : 0 < t) : √q * t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (χ ·)
  (q * t)⁻¹‖ := by rw [mul_assoc, gaussianTheta_poisson_summation, eq_comm, ← norm_star] <;>
  simp [gaussianTheta, tsum_star, invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum,
  χ.star_apply', mul_assoc, mul_left_comm, tsum_mul_left, norm_gaussSum_of_isPrimitive, *, field]
```

## `norm_gaussianTheta_char_le`

> For a non-principal character χ mod q with χ(−1) = (−1)^j, j ∈ {0, 1}, and t > 0: |∑_{n ≥ 1}
> χ(n) g(nt)| ≤ 3q·e^{1−t}, where g(x) = x^j e^{−πx²}.

**Lemma**

assuming $0$ is less than $t$ (denoted by $h$), $\left\lVert \mathord{\text{gaussianTheta}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), t\right) \right\rVert$ is less than or equal to $3 \cdot q \cdot \mathord{\text{rexp}}\left(1\right) \cdot \mathord{\text{rexp}}\left(-t\right)$.

$$
\begin{gathered}
\forall\, h : 0 < t, \\
\left\lVert \mathord{\text{gaussianTheta}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), t\right) \right\rVert \le 3 \cdot q \cdot \mathord{\text{rexp}}\left(1\right) \cdot \mathord{\text{rexp}}\left(-t\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma norm_gaussianTheta_char_le (h : 0 < t) : ‖gaussianTheta j (χ ·) t‖ ≤ 3 * q * rexp 1 * rexp
  (-t)
```

## `mellin_gaussianTheta_char`

> For j ≤ 1 and non-principal χ with χ(−1) = (−1)^j, the Mellin transform of t ↦ ∑_{n ≥ 1}
> χ(n) g(nt), g = `gaussianMonomial` j, equals Γ_j(s) L(s, χ) for Re s > 0.

**Lemma**

assuming $0$ is less than $\mathord{\text{s.re}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{mellin}}\left(\left(\mathord{\text{gaussianTheta}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right)\right)\right), s\right)$ equals $\mathord{\text{gaussianMellin}}\left(j, s\right) \cdot \mathord{\text{χ.LFunction}}\left(s\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : 0 < \mathord{\text{s.re}}, \\
\mathord{\text{mellin}}\left(\left(\mathord{\text{gaussianTheta}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right)\right)\right), s\right) = \mathord{\text{gaussianMellin}}\left(j, s\right) \cdot \mathord{\text{χ.LFunction}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma mellin_gaussianTheta_char (hs : 0 < s.re) : mellin (gaussianTheta j (χ ·)) s =
  gaussianMellin j s * χ.LFunction s
```

## `thetaTailIntegral_zero_le_two_mul`

> For j ≤ 1, primitive non-principal χ mod q with χ(−1) = (−1)^j, T > 0 and q ≤ T²: ∫_0^∞
> |θ(t)| dt/√t ≤ 2 ∫_{1/T}^∞ |θ(t)| dt/√t, where θ = `gaussianTheta` j χ.

**Lemma**

For any parameter of type $\mathord{\text{χ.IsPrimitive}}$ $\mathord{\text{hχ}}$, real number $T$, assuming $0$ is less than $T$ (denoted by $\mathord{\text{hT}}$) and $q$ is less than or equal to $T^{2}$ (denoted by $h$), $\mathord{\text{thetaTailIntegral}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), 0\right)$ is less than or equal to $2 \cdot \mathord{\text{thetaTailIntegral}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), T^{-1}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hχ}} : \mathord{\text{χ.IsPrimitive}},\; T\in \mathbb{R},\; \mathord{\text{hT}} : 0 < T,\; h : q \le T^{2}, \\
\mathord{\text{thetaTailIntegral}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), 0\right) \le 2 \cdot \mathord{\text{thetaTailIntegral}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), T^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma thetaTailIntegral_zero_le_two_mul (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 < T) (h : q ≤ T ^ 2) :
    thetaTailIntegral j (χ ·) 0 ≤ 2 * thetaTailIntegral j (χ ·) T⁻¹
```

## Lean context

```lean
open Complex Filter HurwitzZeta MeasureTheory Real Set ZMod

variable {j : Fin 2} {c : ℕ → ℂ} {q} {t : ℝ} {s : ℂ} [NeZero q] {χ : DirichletCharacter ℂ q}

omit [NeZero q] in

variable (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1)

include h1 hp
```
