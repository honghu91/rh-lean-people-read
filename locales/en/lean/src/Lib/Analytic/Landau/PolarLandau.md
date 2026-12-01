# Mathematical notes on `PolarLandau.lean`

Source file `src/Lib/Analytic/Landau/PolarLandau.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Landau's lemma on Dirichlet integrals of one sign. The form here allows real
> simple poles of non-negative residue. It concludes that no pole lies right of the exponent of the
> one-sided bound. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Lemma 15.1
> (Widder, The Laplace Transform, 1941, II Thm 5b).
> 
> This file: Landau's lemma for one-sided bounds; Laplace transforms of
> powers; logarithmic derivatives of
> L-functions.

## `quadTwist_apply`

> For a Dirichlet character χ mod N, a prime d and every integer n, the character `quadTwist` χ d
> mod Nd takes at n the value χ(n)·(n/d), where (n/d) is the Legendre symbol.

**Lemma**

For any integer $n$, $\mathord{\text{quadTwist}}\left(\chi, d, n\right)$ equals $\chi\left(n\right) \cdot \mathord{\text{legendreSym}}\left(d, n\right)$.

$$
\begin{gathered}
\forall\, n\in \mathbb{Z}, \\
\mathord{\text{quadTwist}}\left(\chi, d, n\right) = \chi\left(n\right) \cdot \mathord{\text{legendreSym}}\left(d, n\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n
```

## `quadTwist_ne_one`

> For a Dirichlet character χ mod N and an odd prime d coprime to N, the twist of χ by the
> Legendre symbol (·/d), a character mod Nd, is not principal.

**Lemma**

For any parameter of type $\mathord{\text{N.Coprime}}\left(d\right)$ $h$, assuming $d$ does not equal $2$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{quadTwist}}\left(\chi, d\right)$ does not equal $1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hd}} : d \ne 2,\; h : \mathord{\text{N.Coprime}}\left(d\right), \\
\mathord{\text{quadTwist}}\left(\chi, d\right) \ne 1
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma quadTwist_ne_one (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1
```

## `IsPolar`

> E is measurable, O(e^v) on v ≥ 0; ∫₀^∞ E(v)e^{(1−s)v} dv continues from re s > 2 to a
> meromorphic Φ with (s − 1)Φ(s) analytic on re s ≥ 1 and at most simple poles, of residue r(ρ), in re
> ρ > 0. As (s − 1)Φ(s) takes the value 0 at s = 1, this allows no pole of Φ at 1.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 34)**

```lean
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) := Measurable E ∧ ∃ C Φ, Meromorphic Φ ∧ (∀ v ≥ 0, |E v| ≤ C *
  v.exp) ∧ (∀ s, 2 < re s → Φ s = ∫ v in Ioi 0, E v * ((1 - s) * v).exp) ∧ AnalyticOnNhd ℂ (fun s ↦
  (s - 1) * Φ s) {s | 1 ≤ s.re} ∧ ∀ ρ, 0 < ρ.re → (𝓝[≠] ρ).Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝 (r ρ))
```

## `integrableOn_laplace_of_abs_le`

**Lemma**

For any parameter $C$, parameter of type $\mathord{\text{Measurable}}\left(E\right)$ $m$, assuming For any parameter $v$, if $v$ is greater than or equal to $0$, then $\left\lvert E\left(v\right) \right\rvert$ is less than or equal to $C \cdot \mathord{\text{v.exp}}$ (denoted by $h$) and $2$ is less than $\mathord{\text{s.re}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{IntegrableOn}}\left(v \mapsto E\left(v\right) \cdot \left(\left(1 - s\right) \cdot v\right).\mathord{\text{exp}}, \mathord{\text{Ioi}}\left(0\right)\right)$ holds.

$$
\begin{gathered}
\forall\, C,\; m : \mathord{\text{Measurable}}\left(E\right),\; h : \forall\, v,\quad v \ge 0 \Longrightarrow \left\lvert E\left(v\right) \right\rvert \le C \cdot \mathord{\text{v.exp}},\; \mathord{\text{hs}} : 2 < \mathord{\text{s.re}}, \\
\mathord{\text{IntegrableOn}}\left(v \mapsto E\left(v\right) \cdot \left(\left(1 - s\right) \cdot v\right).\mathord{\text{exp}}, \mathord{\text{Ioi}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma integrableOn_laplace_of_abs_le {C} (m : Measurable E) (h : ∀ v ≥ 0, |E v| ≤ C * v.exp) (hs :
  2 < s.re) : IntegrableOn (fun v ↦ E v * ((1 - s) * v).exp) (Ioi 0)
```

## `laplace_pow`

> Laplace transform of a power: for complex s with re s > 0 and every natural number k, ∫₀^∞
> t^k e^{−st} dt = k!/s^{k+1}.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 47)**

```lean
lemma laplace_pow (h : (-s).re < 0) k : ∫ t : ℝ in Ioi 0, t ^ k * exp (-s * t) = k ! / s ^ (k + 1)
  := (iteratedDeriv_complexMGF (interior_maximal (@integrableOn_exp_mul_Ioi · · 0) isOpen_Iio h) _ ▸
  EqOn.iteratedDeriv_of_isOpen (@integral_exp_mul_complex_Ioi · · 0) (isOpen_re_lt 0) k h).trans (by
 simp [neg_div, iteratedDeriv_eq_iterate, zpow_sub₀ (h.ne ∘ congr rfl), neg_pow s, pow_succ, field])
```

## `analyticAt_entireL`

**Lemma**

For any parameter $s$, $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{entireL}}\left(\chi\right), s\right)$ holds.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{entireL}}\left(\chi\right), s\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
@[fun_prop] lemma analyticAt_entireL s : AnalyticAt ℂ (entireL χ) s
```

## `entireL_ne_zero`

**Lemma**

assuming $1$ is less than or equal to $\mathord{\text{s.re}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{entireL}}\left(\chi, s\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : 1 \le \mathord{\text{s.re}}, \\
\mathord{\text{entireL}}\left(\chi, s\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0
```

## `LSeriesHasSum_mul_vonMangoldt`

**Lemma**

assuming $1$ is less than $\mathord{\text{s.re}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{LSeriesHasSum}}\left(n \mapsto \chi\left(n\right) \cdot \Lambda\left(n\right), s, \frac{\mathord{\text{ite}}\left(\chi = 1, 1, 0\right)}{s - 1} - \mathord{\text{logDeriv}}\left(\mathord{\text{entireL}}\left(\chi\right), s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : 1 < \mathord{\text{s.re}}, \\
\mathord{\text{LSeriesHasSum}}\left(n \mapsto \chi\left(n\right) \cdot \Lambda\left(n\right), s, \frac{\mathord{\text{ite}}\left(\chi = 1, 1, 0\right)}{s - 1} - \mathord{\text{logDeriv}}\left(\mathord{\text{entireL}}\left(\chi\right), s\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
  LSeriesHasSum (fun n ↦ χ n * Λ n) s (ite (χ = 1) 1 0 / (s - 1) - logDeriv (entireL χ) s)
```

## `tendsto_sub_mul_logDeriv_entireL`

This declaration is shown in the original Lean. Unsupported term ≠.

**Lean declaration (line 64)**

```lean
lemma tendsto_sub_mul_logDeriv_entireL : (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
  Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s) (𝓝 (analyticOrderNatAt (entireL χ)
  s + 0)) := have ⟨g, a, b, e⟩ := (analyticAt_entireL ..).analyticOrderAt_ne_top.1 (entireL_ne_zero
    χ le_rfl congr($((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 ·) 1))
  ⟨by simp [e.eq_of_nhds, b], .congr' (mem_inf_principal.2 (by
    filter_upwards [e.deriv, e, a.continuousAt.eventually_ne b, a.eventually_analyticAt]
    cases analyticOrderNatAt (entireL χ) s <;> simp +contextual (disch := fun_prop) [logDeriv,
      field]
    grind)) (.const_add _ (.trans_eq (tendsto_inf_left (.mul (.sub_const le_rfl s)
  (a.deriv.div a b).continuousAt)) (by simp)))⟩
```

## `summable_taylor_of_removable`

> Removable singularity: if s ↦ (s − a)Ψ(s), with value 0 at a, is analytic on the disc of
> radius ε about z, a ≠ z, and a, σ lie in that disc, then the Taylor series of Ψ at z
> converges at σ.

This declaration is shown in the original Lean. Expected ), found !.

**Lean declaration (line 78)**

```lean
lemma summable_taylor_of_removable {Ψ ε} {a z : ℂ} σ (D :
  AnalyticOnNhd ℂ (fun z ↦ (z - a) * Ψ z) (ball z ε)) (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
  Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z := (hasSum_taylorSeries_on_ball
  ((differentiableOn_dslope (isOpen_ball.mem_nhds u.2.1)).2 D.differentiableOn) u.2.2
  ).summable.congr (by erw [(eqOn_dslope_sub_smul ..).iteratedDeriv_of_isOpen isOpen_ne · u.1])
```

## `IsPolar.landau`

> Landau's lemma. Let E satisfy `IsPolar` with residues r, and let β > 0. If re r(x) ≥ 0 for
> all real x > β and E(v) ≤ e^{(β−1)v} for large v, then r(ρ) = 0 whenever re ρ > β.
> 
> Known result: Landau's lemma on Dirichlet integrals of one sign.

**Lemma**

For any parameter $r$, parameter of type $\mathord{\text{IsPolar}}\left(E, r\right)$ $h$, real number $\beta$, parameter $\rho$, assuming $0$ is less than $\beta$ (denoted by $\mathord{\text{hβ}}$) and For any parameter $x$, if $\beta$ is less than $x$, then $0$ is less than or equal to $r\left(x\right).\mathord{\text{re}}$ (denoted by $\mathord{\text{hr}}$) and For any parameter $\mathord{\text{ᶠ}}$, $v$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, $E\left(v\right)$ is less than or equal to $\left(\left(\beta - 1\right) \cdot v\right).\mathord{\text{exp}}$ (denoted by $\mathord{\text{hw}}$) and $\beta$ is less than $\mathord{\text{ρ.re}}$ (denoted by $\mathord{\text{hρ}}$), $r\left(\rho\right)$ equals $0$.

$$
\begin{gathered}
\forall\, r,\; h : \mathord{\text{IsPolar}}\left(E, r\right),\; \beta\in \mathbb{R},\; \mathord{\text{hβ}} : 0 < \beta,\; \mathord{\text{hr}} : \forall\, x,\quad \beta < x \Longrightarrow 0 \le r\left(x\right).\mathord{\text{re}},\; \mathord{\text{hw}} : \forall\, \mathord{\text{ᶠ}}, v, \mathord{\text{in}}, \mathord{\text{atTop}},\quad E\left(v\right) \le \left(\left(\beta - 1\right) \cdot v\right).\mathord{\text{exp}},\; \rho,\; \mathord{\text{hρ}} : \beta < \mathord{\text{ρ.re}}, \\
r\left(\rho\right) = 0
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0
```

## Lean context

```lean
open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real Calc

variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}
```
