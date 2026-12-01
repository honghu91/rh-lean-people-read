# Mathematical notes on `HolomorphicIntegral.lean`

Source file `src/Lib/General/Analysis/HolomorphicIntegral.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of real and complex analysis (textbook or folklore).
> 
> This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
> Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip.

## `strongIntegral_eval`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 13)**

```lean
lemma strongIntegral_eval (f : C(K, ℂ)) : strongIntegral μ (evalCLM ℂ) f = ∫ k, f k ∂μ :=
  strongIntegral_apply _ _ (·.memLp μ ℂ |>.integrable le_rfl) f
```

## `IsAnalyticFamily`

> f : E → K → ℂ agrees near a with a map from E to the Banach space C(K, ℂ) that is analytic
> at a.

**Definition of the proposition**

For any parameter of type $E \to K \to \mathbb{C}$ $f$, parameter $a$, There exists parameter of type $\mathord{\text{\_}} \to C\left(\left(K, \mathbb{C}\right)\right)$ $g$ such that $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, a\right)$ holds and (For any parameter $\mathord{\text{ᶠ}}$, $x$, $\mathord{\text{in}}$, $\mathord{\text{nhds}}$, $a$, $g\left(x\right)$ equals $f\left(x\right)$).

$$
\begin{gathered}
\forall\, f : E \to K \to \mathbb{C},\; a, \\
\exists\, g : \mathord{\text{\_}} \to C\left(\left(K, \mathbb{C}\right)\right),\quad \mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, a\right) \land \left(\forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{nhds}}, a,\quad g\left(x\right) = f\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
def IsAnalyticFamily (f : E → K → ℂ) a := ∃ g : _ → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x in nhds a,
  g x = f x
```

## `IsAnalyticFamily.analyticAt_integral`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 22)**

```lean
lemma IsAnalyticFamily.analyticAt_integral : IsAnalyticFamily f p → AnalyticAt ℂ (∫ k,
  f · k ∂μ) p := fun ⟨_, a, b⟩ ↦ (((strongIntegral μ (evalCLM ℂ)).analyticAt _).comp a).congr
  (b.mono (by grind [strongIntegral_eval]))
```

## `isAnalyticFamily_of_differentiable`

> Let K be compact and R1, E finite-dimensional. If, for all x near p and all k, f is jointly
> continuous at (x, k) and f(·, k) is complex differentiable at x, then f is analytic at p as a map to
> C(K, ℂ).

**Lemma**

assuming For any parameter $\mathord{\text{ᶠ}}$, $x$, $\mathord{\text{in}}$, $\mathord{\text{nhds}}$, $p$, For any parameter $k$, $\mathord{\text{ContinuousAt}}\left(\mathord{\text{f.uncurry}}, \left(x, k\right)\right)$ holds and $\mathord{\text{DifferentiableAt}}\left(\mathbb{C}, \left(f\left(\mathord{\cdot}, k\right)\right), x\right)$ holds (denoted by $\mathord{\text{hf}}$), $\mathord{\text{IsAnalyticFamily}}\left(f, p\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{nhds}}, p,\quad \forall\, k,\quad \mathord{\text{ContinuousAt}}\left(\mathord{\text{f.uncurry}}, \left(x, k\right)\right) \land \mathord{\text{DifferentiableAt}}\left(\mathbb{C}, \left(f\left(\mathord{\cdot}, k\right)\right), x\right), \\
\mathord{\text{IsAnalyticFamily}}\left(f, p\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma isAnalyticFamily_of_differentiable (hf : ∀ᶠ x in nhds p, ∀ k, ContinuousAt f.uncurry (x, k) ∧
    DifferentiableAt ℂ (f · k) x) : IsAnalyticFamily f p
```

## `IsAnalyticFamily.of_analyticAt`

> If ι: K → F is continuous, K compact and R1, and Θ is analytic at (p, ι k) for every k,
> then x ↦ Θ(x, ι ·) is analytic at p as a map to C(K, ℂ).

**Lemma**

For any parameter of type $K \to F$ $\iota$, parameter of type $\mathord{\text{Continuous}}\left(\iota\right)$ $c$, parameter $\Theta$, parameter of type $\forall\, k,\quad \mathord{\text{AnalyticAt}}\left(\mathbb{C}, \Theta, \left(p, \iota\left(k\right)\right)\right)$ $h$, $\mathord{\text{IsAnalyticFamily}}\left(\left(\Theta\left(\left\langle \mathord{\cdot}, \iota\left(\mathord{\cdot}\right) \right\rangle\right)\right), p\right)$ holds.

$$
\begin{gathered}
\forall\, \iota : K \to F,\; c : \mathord{\text{Continuous}}\left(\iota\right),\; \Theta,\; h : \forall\, k,\quad \mathord{\text{AnalyticAt}}\left(\mathbb{C}, \Theta, \left(p, \iota\left(k\right)\right)\right), \\
\mathord{\text{IsAnalyticFamily}}\left(\left(\Theta\left(\left\langle \mathord{\cdot}, \iota\left(\mathord{\cdot}\right) \right\rangle\right)\right), p\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsAnalyticFamily.of_analyticAt {ι : K → F} (c : Continuous ι) Θ (h : ∀ k,
  AnalyticAt ℂ Θ (p, ι k)) : IsAnalyticFamily (Θ ⟨·, ι ·⟩) p
```

## `analyticAt_of_eventually_differentiable`

> A map between finite-dimensional complex normed spaces that is complex differentiable at
> every point near p is analytic at p.

**Lemma**

For any parameter of type $E \to F$ $f$, parameter of type $\forall\, \mathord{\text{ᶠ}}, z, \mathord{\text{in}}, \mathord{\text{nhds}}, p,\quad \mathord{\text{DifferentiableAt}}\left(\mathbb{C}, f, z\right)$ $h$, assuming an instance of $\mathord{\text{FiniteDimensional}}\left(\mathbb{C}, F\right)$ is available, $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, p\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{FiniteDimensional}}\left(\mathbb{C}, F\right)\right],\; f : E \to F,\; h : \forall\, \mathord{\text{ᶠ}}, z, \mathord{\text{in}}, \mathord{\text{nhds}}, p,\quad \mathord{\text{DifferentiableAt}}\left(\mathbb{C}, f, z\right), \\
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, p\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma analyticAt_of_eventually_differentiable [FiniteDimensional ℂ F] {f : E → F} (h : ∀ᶠ z in nhds
  p, DifferentiableAt ℂ f z) : AnalyticAt ℂ f p
```

## `hasFDerivAt_mvPolynomial_eval`

> A complex polynomial P in finitely many variables is differentiable at every x, with
> derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives.

**Lemma**

For any parameter $\iota$, parameter of type $\mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)$ $P$, parameter $x$, assuming $\iota$ is a finite type, $\mathord{\text{HasFDerivAt}}\left(\left(\mathord{\text{𝕜}} := \mathbb{C}\right), \left(\mathord{\text{P.eval}}\left(\mathord{\cdot}\right)\right), \sum_{i} \mathord{\text{P.pderiv}}\left(i\right).\mathord{\text{eval}}\left(x\right) \cdot \mathord{\text{.proj}}\left(i\right), x\right)$ holds.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; P : \mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right),\; x, \\
\mathord{\text{HasFDerivAt}}\left(\left(\mathord{\text{𝕜}} := \mathbb{C}\right), \left(\mathord{\text{P.eval}}\left(\mathord{\cdot}\right)\right), \sum_{i} \mathord{\text{P.pderiv}}\left(i\right).\mathord{\text{eval}}\left(x\right) \cdot \mathord{\text{.proj}}\left(i\right), x\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
@[fun_prop] lemma hasFDerivAt_mvPolynomial_eval {ι} [Fintype ι] (P : MvPolynomial ι ℂ) x :
  HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i, (P.pderiv i).eval x • .proj i) x
```

## `eq_fderiv_of_double`

> A map P between complex normed spaces that is complex differentiable at 0 and satisfies
> P(2w) = 2P(w) for all w equals its derivative at 0, so is ℂ-linear.

**Lemma**

For any parameter of type $E \to F$ $P$, parameter of type $\mathord{\text{DifferentiableAt}}\left(\mathbb{C}, P, 0\right)$ $\mathord{\text{hP}}$, parameter $w$, assuming For any parameter $w$, $P\left(w + w\right)$ equals $P\left(w\right) + P\left(w\right)$ (denoted by $h$), $P\left(w\right)$ equals $\mathord{\text{fderiv}}\left(\mathbb{C}, P, 0, w\right)$.

$$
\begin{gathered}
\forall\, P : E \to F,\; \mathord{\text{hP}} : \mathord{\text{DifferentiableAt}}\left(\mathbb{C}, P, 0\right),\; h : \forall\, w,\quad P\left(w + w\right) = P\left(w\right) + P\left(w\right),\; w, \\
P\left(w\right) = \mathord{\text{fderiv}}\left(\mathbb{C}, P, 0, w\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma eq_fderiv_of_double (P : E → F) (hP : DifferentiableAt ℂ P 0) (h : ∀ w, P (w + w) = P w +
    P w) w : P w = fderiv ℂ P 0 w
```

## `norm_sub_le_of_holomorphic_bdd`

> Schwarz lemma in Lipschitz form: if f is complex differentiable and of norm at most B on the
> open ball of radius r about c, then ‖f(z) − f(c)‖ ≤ (2B/r)·‖z − c‖ for z in that ball.

**Lemma**

For any parameter of type $E \to F$ $f$, parameter $c$, $r$, $B$, parameter $z$, assuming For any parameter $w$, if $w$ belongs to $\mathord{\text{ball}}\left(c, r\right)$, then $\mathord{\text{DifferentiableAt}}\left(\mathbb{C}, f, w\right)$ holds and $\left\lVert f\left(w\right) \right\rVert$ is less than or equal to $B$ (denoted by $h$) and $z$ belongs to $\mathord{\text{ball}}\left(c, r\right)$ (denoted by $\mathord{\text{hz}}$), $\left\lVert f\left(z\right) - f\left(c\right) \right\rVert$ is less than or equal to $\frac{B + B}{r} \cdot \left\lVert z - c \right\rVert$.

$$
\begin{gathered}
\forall\, f : E \to F,\; c, r, B,\; h : \forall\, w,\quad w \in \mathord{\text{ball}}\left(c, r\right) \Longrightarrow \mathord{\text{DifferentiableAt}}\left(\mathbb{C}, f, w\right) \land \left\lVert f\left(w\right) \right\rVert \le B,\; z,\; \mathord{\text{hz}} : z \in \mathord{\text{ball}}\left(c, r\right), \\
\left\lVert f\left(z\right) - f\left(c\right) \right\rVert \le \frac{B + B}{r} \cdot \left\lVert z - c \right\rVert
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma norm_sub_le_of_holomorphic_bdd {f : E → F} {c r B} (h : ∀ w ∈ ball c r, DifferentiableAt ℂ f
  w ∧ ‖f w‖ ≤ B) z (hz : z ∈ ball c r) : ‖f z - f c‖ ≤ (B + B) / r * ‖z - c‖
```

## `eventually_differentiableAt_integral`

> Complex differentiation under the integral sign: if each f(w, ·) is a.e. strongly measurable
> and, for w near z and all x, f(·, x) is differentiable at w with ‖f(w, x)‖ ≤ g(x), g
> integrable, then ∫ f(w, x) dμ is differentiable at z.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 95)**

```lean
lemma eventually_differentiableAt_integral {f : E → X → F} {z g} [FiniteDimensional ℂ E] (i :
  Integrable g μ) (m : ∀ w, AEStronglyMeasurable (f w) μ) (h : ∀ᶠ w in nhds z, ∀ x,
  DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) : ∀ᶠ w in nhds z, DifferentiableAt ℂ (∫ x,
  f · x ∂μ) w := h.eventually_nhds.mono fun z k ↦ have ⟨_, o, h⟩ := eventually_nhds_iff_ball.1 k
  have d := .of_forall (k.self_of_nhds · |>.1.hasFDerivAt)
  ⟨_, (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds z o) (by tauto) (by simp_all
    [i.mono']) ((((finBasis ℂ E).equivFunL.arrowCongr 1).trans (.piRing _)).isHomeomorph.isEmbedding
  |>.aestronglyMeasurable_comp_iff.1 (.of_eval fun _ ↦ memLp_zero_iff_aestronglyMeasurable.2
  (aestronglyMeasurable_of_tendsto_ae _ (by
  fun_prop) (d.mono fun _ d ↦ (d.hasLineDerivAt _).tendsto_slope_zero)) : MemLp _ 0
    _).aestronglyMeasurable
  )
  (.of_forall fun x ↦ norm_sub_le_of_holomorphic_bdd (h · · x)) (by fun_prop) d).2⟩
```

## `mellin_analytic_on_strip`

> Let N > 0 be measurable, T·N^t integrable and the integral of |T|·N^s finite. Then ∫ T·N^z dμ
> converges absolutely and is continuous for real z in [s, t], and is real-analytic on (s, t).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 111)**

```lean
lemma mellin_analytic_on_strip {T : X → ℂ} {N} {s t : ℝ} (p : ∀ a, 0 < N a) (n : Measurable N) :
    let F z a := T a * (N a ^ z : ℝ); HasFiniteIntegral (F s) μ → Integrable (F t) μ →
    (∀ z ∈ Set.Icc s t, Integrable (F z) μ) ∧ ContinuousOn (∫ a, F · a ∂μ) (Set.Icc s t) ∧
    AnalyticOnNhd ℝ (∫ a, F · a ∂μ) (Set.Ioo s t) := by
  push_cast [Real.rpow_def_of_pos, p]; intro h k
  have m := by simpa [← Complex.exp_add, mul_assoc, mul_sub] using fun z ↦
    k.1.fun_mul (n.log.complex_ofReal.mul_const (z - t)).cexp.aestronglyMeasurable
  have I := (k.prodMk ⟨m s, h⟩).norm
  exact (fun b ↦ have J z h := .of_forall (b z h · |>.2)
    ⟨(I.mono' (m _) <| J · ·), continuousOn_of_dominated (by tauto) J I (.of_forall (by fun_prop)),
    fun z h ↦ (analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral I m
      (.mono (continuous_re.tendsto _ (by simpa)) b))).restrictScalars.comp (ofRealCLM.analyticAt
      z)⟩) fun _ _ a ↦ ⟨by fun_prop, by simp_all [← Real.rpow_def_of_pos]; bound [le_total 1 (N a)]⟩
```

## Lean context

```lean
open MeasureTheory Metric ContinuousMap Module Real Finset AbstractMeasure Complex Set

variable {E F K} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {f : E → K → ℂ}
  {_ : MeasurableSpace K} [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

omit [FiniteDimensional ℂ E] in

variable [R1Space K]

set_option synthInstance.maxHeartbeats 200000 in

variable {E F : _} {X} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace
  ℂ F] [MeasurableSpace X] {μ : Measure X}
```
