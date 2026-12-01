# Mathematical notes on `LogTheta.lean`

Source file `src/Lib/CM/KroneckerLimit/LogTheta.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Known result: Kronecker's first limit formula. It is stated here with the discriminant, as a
> real limit from the right for any lattice. Rows are compared with integrals by the mean value
> theorem where the known proof shifts contours. Source: C. L. Siegel, Advanced Analytic Number Theory
> (1961), I Thm 1; for a proof of this shape, F. Chamizo, A simple evaluation of a theta value, the
> Kronecker limit formula and a formula of Ramanujan, Ramanujan J. (2022), Prop. 3.1.
> 
> Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion translates
> (known result; see Lib.CM.LocalHeight.IntegralParameter).
> 
> This file: Kronecker's first limit formula for any lattice, as a one-sided real limit. Teichmüller
> roots of unity with their norms are p-adic limits from quadratic integers. Logarithm of theta:
> second derivative, integrality of constant and of limit dilation quotients.

## `kronecker_limit`

> Kronecker's first limit formula: for a lattice of area A and discriminant Δ = g₂³ − 27g₃²,
> and k > 0, the function F(s) = (s−1)∑_{l≠0}(|l|²/kA)^{−s} on 1 < s < 2, with F(1) = πk, has
> right derivative πk(2γ − log(A/kπ²) − ⅙log|Δ|) at 1.
> 
> Known result: Kronecker's first limit formula.

**Lemma**

For any parameter $L$, $k$, assuming $0$ is less than $k$ (denoted by $\mathord{\text{hk}}$), There exists parameter $F$ such that $F\left(1\right)$ equals $\pi \cdot k$ and ($\mathord{\text{HasDerivWithinAt}}\left(F, F\left(1\right) \cdot \left(2 \cdot \mathord{\text{eulerMascheroniConstant}} - \frac{\frac{\mathord{\text{PeriodPair.area}}\left(L\right)}{k}}{\pi^{2}}.\mathord{\text{log}} - \frac{\left\lVert \mathord{\text{L.g₂}}^{3} - 27 \cdot \mathord{\text{L.g₃}}^{2} \right\rVert.\mathord{\text{log}}}{6}\right), \mathord{\text{Ioi}}\left(1\right), 1\right)$ holds and (For any parameter $s$, if $s$ belongs to $\mathord{\text{Ioo}}\left(1, 2\right)$, then $\mathord{\text{HasSum}}\left(l : \mathord{\text{L.lattice}} \mapsto \left(s - 1\right) \cdot \frac{\frac{\left\lVert \mathord{\text{l.1}} \right\rVert^{2}}{k}}{\mathord{\text{L.area}}}^{-s}, F\left(s\right)\right)$ holds)).

$$
\begin{gathered}
\forall\, L, k,\; \mathord{\text{hk}} : 0 < k, \\
\exists\, F,\quad F\left(1\right) = \pi \cdot k \land \mathord{\text{HasDerivWithinAt}}\left(F, F\left(1\right) \cdot \left(2 \cdot \mathord{\text{eulerMascheroniConstant}} - \frac{\frac{\mathord{\text{PeriodPair.area}}\left(L\right)}{k}}{\pi^{2}}.\mathord{\text{log}} - \frac{\left\lVert \mathord{\text{L.g₂}}^{3} - 27 \cdot \mathord{\text{L.g₃}}^{2} \right\rVert.\mathord{\text{log}}}{6}\right), \mathord{\text{Ioi}}\left(1\right), 1\right) \land \left(\forall\, s,\quad s \in \mathord{\text{Ioo}}\left(1, 2\right) \Longrightarrow \mathord{\text{HasSum}}\left(l : \mathord{\text{L.lattice}} \mapsto \left(s - 1\right) \cdot \frac{\frac{\left\lVert \mathord{\text{l.1}} \right\rVert^{2}}{k}}{\mathord{\text{L.area}}}^{-s}, F\left(s\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma kronecker_limit L k (hk : 0 < k) :
    ∃ F, F 1 = π * k ∧ HasDerivWithinAt F (F 1 * (2 * eulerMascheroniConstant -
    (PeriodPair.area L / k / π ^ 2).log - ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖.log / 6)) (Ioi 1) 1 ∧ ∀ s ∈ Ioo
    1 2, HasSum (fun l : L.lattice ↦ (s - 1) * (‖l.1‖ ^ 2 / k / L.area) ^ (-s)) (F s)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CharP}}\left(\mathord{\text{ResidueField}}\left(\mathord{\text{valRingCp}}\left(p\right)\right), p\right)$.

$$
\mathord{\text{CharP}}\left(\mathord{\text{ResidueField}}\left(\mathord{\text{valRingCp}}\left(p\right)\right), p\right)
$$

**Lean declaration (line 93)**

```lean
instance : CharP (ResidueField (valRingCp p)) p
```

## `map_sqrt_neg_sq`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 97)**

```lean
lemma map_sqrt_neg_sq : ιₚ (I * √d) ^ 2 = -d := by simpa using congr(ιₚ $(sqrtNegD_sq d))
```

## `normPairClosure`

> The closure in ℂ_p × ℂ_p of the set of pairs (ι(a), ι(a ā)), for a in ℤ[(1 + √−d)/2].

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 100)**

```lean
def normPairClosure := closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}
```

## `sqrt_neg_mem_quadInt`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 102)**

```lean
lemma sqrt_neg_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩
```

## `QuadField.exists_map_eq_and_map_star_eq_pow`

**Lemma**

For any parameter $k$, parameter of type $\mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right) \mathbin{\text{→+*}} k$ $\varphi$, parameter $z$, assuming $k$ is a field and an instance of $\mathord{\text{CharP}}\left(k, p\right)$ is available and $z^{\mathord{\text{primeNorm}}\left(d, p\right)}$ equals $z$ (denoted by $h$), There exists parameter $a$ such that $\varphi\left(a\right)$ equals $z$ and $\varphi\left(\mathord{\text{star}}\left(a\right)\right)$ equals $z^{p}$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{CharP}}\left(k, p\right)\right],\; \varphi : \mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right) \mathbin{\text{→+*}} k,\; z,\; h : z^{\mathord{\text{primeNorm}}\left(d, p\right)} = z, \\
\exists\, a,\quad \varphi\left(a\right) = z \land \varphi\left(\mathord{\text{star}}\left(a\right)\right) = z^{p}
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k} [Field k] [CharP k p]
  (φ : 𝓞 (QuadField d) →+* k) z (h : z ^ primeNorm d p = z) :
  ∃ a, φ a = z ∧ φ (star a) = z ^ p
```

## `mem_normPairClosure_of_pow_eq`

**Lemma**

For any parameter $\zeta$, assuming $\left\lVert \zeta \right\rVert$ equals $1$ (denoted by $N$) and $\zeta^{\mathord{\text{primeNorm}}\left(d, p\right)}$ equals $\zeta$ (denoted by $h$), $\left(\zeta, \zeta^{p + 1}\right)$ belongs to $\mathord{\text{normPairClosure}}\left(d\right)$.

$$
\begin{gathered}
\forall\, \zeta,\; N : \left\lVert \zeta \right\rVert = 1,\; h : \zeta^{\mathord{\text{primeNorm}}\left(d, p\right)} = \zeta, \\
\left(\zeta, \zeta^{p + 1}\right) \in \mathord{\text{normPairClosure}}\left(d\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma mem_normPairClosure_of_pow_eq {ζ} (N : ‖ζ‖ = 1) (h : ζ ^ primeNorm d p = ζ) :
  (ζ, ζ ^ (p + 1)) ∈ normPairClosure d
```

## `mv_constantCoeff_eq`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 134)**

```lean
@[simp] lemma mv_constantCoeff_eq (g : ℂ_[p']⟦X⟧) : MvPowerSeries.constantCoeff g =
  constantCoeff g := rfl
```

## `CMLattice.exists_log_theta`

> In ℂ_p, θ = exp(−L) with L = O(z²), L″ = L₂ + ξ and √−d·L₂ integral. For each limit (a, N)
> of pairs (ιδ, ι(δδ̄)), δ ∈ 𝓞_K, the series φ(az), exp(NL − L(az)) and (NL − L(az))′ lie in
> 𝔬[[φ]].

This declaration is shown in the original Lean. Unsupported symbol ⁄.

**Lean declaration (line 144)**

```lean
lemma CMLattice.exists_log_theta {p : ℕ} {d} [Fact p.Prime] [PrimeSevenModEight d] (C :
  CMLattice d) [PadicPlace p] : ∃ L L₂, L.constantCoeff = 0 ∧ coeff 1 L = 0 ∧ taylorVia ιₚ C.θ =
  expSubst (-L) ∧ d⁄dX (d⁄dX L) = .C L₂
  + taylorVia ιₚ C.translatedWp ∧ ‖ιₚ (.I * √d) * L₂‖ ≤ 1 ∧ ∀ x ∈ normPairClosure d, rescale x.1
  (taylorVia ιₚ C.translatedWpDeriv) ∈ C.phiSeriesRing ∧ expSubst (x.2 • L) * rescale x.1
  (taylorVia ιₚ C.θ) ∈ C.phiSeriesRing ∧ d⁄dX (x.2 • L - rescale x.1 L) ∈ C.phiSeriesRing := by
  let θ := taylorVia ιₚ C.θ
  obtain ⟨h, t, ⟨Z⟩, i, L, hL0, e⟩ := fun z h ↦ congr(deriv (deriv $(funext
    (@C.theta_add_mul_theta_sub _ z h)) ·) 0), by simpa [self_eq_neg] using deriv_comp_neg C.θ 0,
    C.isSeriesGenerator_translatedWpDeriv.exists_subst_inverse, θ.inv_mul_cancel
    (by aesop), ((⟨.mk fun n ↦ coeff n.pred · / n, by simp, PowerSeries.ext (by simp [field,
    coeff_derivative])⟩) : ∀ f : ℂ_[p]⟦X⟧, ∃ L, L.constantCoeff = 0 ∧ d⁄dX L = f)
    (-d⁄dX θ * θ⁻¹)
  simp (disch := fun_prop) [deriv_comp_const_add, deriv_comp_const_sub] at h
  ring_nf at h
  refine have hθ := by apply inv_unique i (derivative.ext ..) <;>
      simp [*, θ, -MvPowerSeries.inv_pow]; ring
    have hDD := by simp_all [sub_eq_sub_iff_add_eq_add, ← add_mul,
      -MvPowerSeries.inv_pow]; grind [by
      simpa (disch := fun_prop) using congr(map ιₚ $(C.taylorAtZero_congr h))]
    have H := forall₂_imp (fun _ _ ↦ .imp_right fun h ↦ ⟨h,
      (C.isSeriesGenerator_translatedWpDeriv.exists_mul_eq_one h (by simp [*])).elim fun _ k ↦ by
      convert mul_mem (C.deriv_mem_phiSeriesRing h) k.1; simp_all; grind⟩) (closure_minimal ?_ ?_)
    ⟨L, -ιₚ (deriv (deriv C.θ) 0), hL0, by simpa [t, hL0] using congr(coeff 1 $hθ), hθ, hDD, ?_, H⟩
  rintro _ ⟨a, k, ⟨⟩⟩
  cases exists_isIsogeny_of_mul_mem_lattice (C.5 k)
  apply (C.rescale_translatedWpDeriv_mem ‹_›).imp_right (·.elim _)
  simp_all [ne_of_gt, exp_pow_eq_rescale_exp, subst_zero_eq_C_constantCoeff]
  simp [← subst_rescale_eq_subst_smul, *, mem_range_seriesToCp, ← Pi.le_def, rescale,
    ← Prod.mk_le_mk]
  apply isClosed_le <;> fun_prop (disch := simp [*]) [PowerSeries.mk, coeff]
  have {a} k := C.deriv_mem_phiSeriesRing (H _ (subset_closure ⟨a, k, rfl⟩)).2.2
  convert (C.isSeriesGenerator_translatedWpDeriv.norm_coeff_le_one (sub_mem (this (conj_mem_quadInt
    quadGen_mem_quadInt)) (this quadGen_mem_quadInt))).1
  simp [quadGen, map_ofNat, hDD, translatedWp, rescale_eq_subst]; ring
```

## Lean context

```lean
open Complex Set ComplexConjugate Equiv Function IsLocalRing QuadField ModularForm NumberField
  PadicInt PowerSeries Real intervalIntegral Periodic WithPiTopology

variable {p : ℕ} [hp :
  Fact p.Prime] [PadicPlace p] (d) [PrimeSevenModEight d] {p' : ℕ} [Fact p'.Prime]

omit [PrimeSevenModEight d] in

omit [PadicPlace p] in

attribute [-simp] RingHom.mem_range map_smul

attribute [local simp ←] CMLattice.derivative_taylorVia subst_pow expSubst_add mul_assoc

attribute [local simp] derivative_exp derivative_subst rescale_subst
```
