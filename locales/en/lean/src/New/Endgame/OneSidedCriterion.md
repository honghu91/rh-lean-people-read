# Mathematical notes on `OneSidedCriterion.lean`

Source file `src/New/Endgame/OneSidedCriterion.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> A good second scale in every long window. If E and E' are O(e^v) and their transforms
> ∫E(v)e^((1−s)v)dv continue with no pole in Re s ≥ 1, then for large t and any X in [0, e^t] some u
> in [t, t²] has E(u) − X E'(u) ≤ e^(−t), which replaces a pointwise prime number theorem in
> progressions when the second scale of (⋆) is chosen. Localised one-sided bounds and sign changes for
> prime-sum errors are known. Related work: Pintz, On the sign changes of π(x) − li(x), 1976–78;
> Kaczorowski, On sign-changes in the remainder-term of the prime-number formula, 1984.
> 
> One-sided bound for non-split primes gives a zero-free half-plane. If β > 1/2 and, for every prime d
> of a unit class mod M forcing d ≡ 7 mod 8, the normalised error at x in the weighted count of
> primes ≡ 1 mod M not split in Q(√−d) is eventually ≤ x^(β−1), then L(s,χ) has no zero in Re s > β
> for χ mod M, and this takes (⋆) to GRH. It is known that a one-sided bound for a weighted sum over
> primes 1 mod q gives a zero-free half-plane if there are no real zeros. Related work: M. Suzuki, On
> variants of Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative
> Number Theory I, §15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905.
> 
> This file: One-sided bound gives a zero-free half-plane; small value in every long window.

## `entireL_ne_zero_of_primeError_le`

> One-sided criterion: let β > 1/2 and a be a unit mod M such that every prime d ≡ a is ≡ 7 mod 8,
> prime to M, with R_M(x) ≤ x^{β−1} for large x (`primeError`). Then `entireL` χ has no zero in Re
> s > β for any χ mod M.
> 
> One-sided bound for non-split primes gives a zero-free half-plane.

**Lemma**

For any parameter $M$, residue class modulo $M$ $a$, parameter $\beta$, parameter of type $\mathord{\text{IsUnit}}\left(a\right)$ $\mathord{\text{ha}}$, parameter $\rho$, complex-valued Dirichlet character modulo $M$ $\chi$, assuming $M$ is nonzero and $\frac{1}{2}$ is less than $\beta$ (denoted by $\mathord{\text{hβ}}$) and For any parameter of type $\mathord{\text{Primes}}$ $d$, if $d$ equals $a$, then ($\mathord{\text{d.1}} \bmod 8$ equals $7$ and $\mathord{\text{M.Coprime}}\left(d\right)$ holds) and (For any parameter $\mathord{\text{ᶠ}}$, $x$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, $\mathord{\text{primeError}}\left(d, M, x\right)$ is less than or equal to $x^{\beta - 1}$) (denoted by $h$) and $\beta$ is less than $\mathord{\text{ρ.re}}$ (denoted by $\mathord{\text{hρ}}$), $\mathord{\text{entireL}}\left(\chi, \rho\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, M,\; \left[M\ne 0\right],\; a : \mathord{\text{ZMod}}\left(M\right),\; \beta,\; \mathord{\text{hβ}} : \frac{1}{2} < \beta,\; \mathord{\text{ha}} : \mathord{\text{IsUnit}}\left(a\right),\; h : \forall\, d : \mathord{\text{Primes}},\quad d = a \Longrightarrow \left(\mathord{\text{d.1}} \bmod 8 = 7 \land \mathord{\text{M.Coprime}}\left(d\right)\right) \land \left(\forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{atTop}},\quad \mathord{\text{primeError}}\left(d, M, x\right) \le x^{\beta - 1}\right),\; \rho,\; \mathord{\text{hρ}} : \beta < \mathord{\text{ρ.re}},\; \chi : \mathord{\text{DirichletCharacter}}\left(\mathbb{C}, M\right), \\
\mathord{\text{entireL}}\left(\chi, \rho\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma entireL_ne_zero_of_primeError_le {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0
```

## `IsPolar.eventually_moment_le`

> For polar E, all R > 3 close to 3 and then all large t: |E(v)| ≤ t e^v for v ≥ 0, and for
> every k the function v^k e^{−3v} E(v) is integrable on (0, ∞) with integral of modulus ≤ k!
> t / R^k.

This declaration is shown in the original Lean. Unsupported term >.

**Lean declaration (line 41)**

```lean
lemma IsPolar.eventually_moment_le {E r} (h : IsPolar E r) : ∀ᶠ R in 𝓝[>] 3, ∀ᶠ t in atTop,
    (∀ v ≥ 0, |E v| ≤ t * v.exp) ∧ ∀ k, let F v := v ^ k * (-3 * v).exp * E v
  IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ k ! * t / R ^ k := h.elim fun m ⟨C, Φ, _, hC, e,
      A, _⟩ ↦ ((isCompact_closedBall (1 + 3) 3).exists_thickening_subset_open (isOpen_analyticAt ..)
      (A · <| by simpa using (re_le_norm _).trans ·)).elim fun ε ⟨o, D⟩ ↦ by
  filter_upwards [Ioo_mem_nhdsGT (by bound : 3 < ε + 3)] with R ⟨a, b⟩
  simp [o] at D
  -- differentiation under the integral sign
  have J k : ∀ s, 2 < re s → let F v := (-v) ^ k * E v * ((1 - s) * v).exp
    IntegrableOn F (Ioi 0) ∧ iteratedDeriv k Φ s = ∫ v in Ioi 0, F v := by
    induction' k with k ih <;> intro s hs; simp [integrableOn_laplace_of_abs_le m hC, *]
    obtain ⟨⟨ε, o, q⟩, n⟩ := exists_pos_mul_lt (sub_pos.2 hs) 2, (isOpen_re_gt _).mem_nhds hs
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le ((isOpen_re_gt _).mem_nhds
      (lt_tsub_iff_right.1 q)) (.mono n (ih · · |>.1.1)) (ih s hs).1 (by fun_prop) (.mono
      (self_mem_ae_restrict (by simp)) fun v u z j ↦ ?_) ((ih (ε + 2) (by simpa)).1.norm.div_const
      ε) (.of_forall fun v z _ ↦ ((hasDerivAt_mul_const _).cexp.const_mul _).comp_const_sub ..)
    · simpa [iteratedDeriv_succ, pow_succ, ← mul_assoc, mul_right_comm] using! this.imp id
        (·.congr_of_eventuallyEq (.mono n (ih · · |>.2)) |>.deriv)
    simp [abs_of_pos, le_div_iff₀, mul_assoc, *]
    grw [← j.out, lt_add_one (v * ε), add_one_le_exp, ← Real.exp_add]; bound
  filter_upwards [mem_atTop C, mem_atTop (tsum _)] with t c d
  use (by grw [hC · ·, c]), fun k ↦ (J k 4 (by norm_num)).rec fun i j ↦ (?_ : _ ∧ _)
  grw [← d,
    ← (summable_taylor_of_removable (1 + 3 + R) D (by simp; grind)).norm.le_tsum k (by bound)]
  norm_num [j, neg_pow (ofReal _), mul_assoc, integrable_const_mul_iff, IntegrableOn,
    mul_comm (ofReal _)] at i ⊢
  use mod_cast i.re, mod_cast by simp [field]; bound
```

## `IsPolar.exists_window_sub_mul_le`

> If E and E' are polar (`IsPolar`), then for all large t and every X in [0, e^t] there is u in
> [t, t²] with E(u) − X E'(u) ≤ e^{−t}.
> 
> A good second scale in every long window.

**Lemma**

For any parameter $E$, $r$, $E'$, $r'$, parameter of type $\mathord{\text{IsPolar}}\left(E, r\right)$ $h$, parameter of type $\mathord{\text{IsPolar}}\left(E', r'\right)$ $h'$, For any parameter $\mathord{\text{ᶠ}}$, $t$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, For any parameter $X$, if $X$ belongs to $\mathord{\text{Icc}}\left(0, \mathord{\text{t.exp}}\right)$, then There exists parameter $u$ such that $u$ belongs to $\mathord{\text{Icc}}\left(t, t^{2}\right)$ and $E\left(u\right) - X \cdot E'\left(u\right)$ is less than or equal to $\left(-t\right).\mathord{\text{exp}}$.

$$
\begin{gathered}
\forall\, E, r, E', r',\; h : \mathord{\text{IsPolar}}\left(E, r\right),\; h' : \mathord{\text{IsPolar}}\left(E', r'\right), \\
\forall\, \mathord{\text{ᶠ}}, t, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\forall\, X, \\
X \in \mathord{\text{Icc}}\left(0, \mathord{\text{t.exp}}\right)\;\Longrightarrow \\
\exists\, u,\quad u \in \mathord{\text{Icc}}\left(t, t^{2}\right) \land E\left(u\right) - X \cdot E'\left(u\right) \le \left(-t\right).\mathord{\text{exp}}
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma IsPolar.exists_window_sub_mul_le {E r E' r'} (h : IsPolar E r) (h' :
  IsPolar E' r') : ∀ᶠ t in atTop, ∀ X ∈ Icc 0
  t.exp, ∃ u ∈ Icc t (t ^ 2), E u - X * E' u ≤ (-t).exp
```

## Lean context

```lean
open Complex Filter Nat Real Set MeasureTheory Topology
```
