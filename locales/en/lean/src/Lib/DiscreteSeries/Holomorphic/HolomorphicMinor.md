# Mathematical notes on `HolomorphicMinor.lean`

Source file `src/Lib/DiscreteSeries/Holomorphic/HolomorphicMinor.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Holomorphic discrete series: highest coefficient and reproducing property (known
> result; see Lib.DiscreteSeries.Holomorphic.HolomorphicExtension).
> 
> This file: Highest coefficient is holomorphic; circle mean and reproducing property of holomorphic
> functions.

## `holMinors_ite_sign`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 16)**

```lean
lemma holMinors_ite_sign {a b} (h : a ≤ b) (g : USign ε) : holMinors ε (if ε · = 1 then a else b)
  g = g.1.1.det ^ b / principalMinor g (ε · = 1) ^ (b - a) := by rw [holMinors,
  weightMinors_ite_eq_zpow, div_eq_div_iff, ← weightMinors_add_ite, ← weightMinors_const,
  ← weightMinors_add_ite] <;> simp <;> grind
  [neg_sum_abs_le_and_le_sum_abs (if ε · = 1 then a else b)]
```

## `holMinorsPi_one`

**Lemma**

$\mathord{\text{holMinorsPi}}\left(\varepsilon, u, 1\right)$ equals $1$.

$$
\mathord{\text{holMinorsPi}}\left(\varepsilon, u, 1\right) = 1
$$

**Lean declaration (line 22)**

```lean
@[simp] lemma holMinorsPi_one : holMinorsPi ε u 1 = 1
```

## `IsPosFirstOrder.isKDominant_shift`

**Lemma**

For any parameter $a$, $\tau$, $\mathord{\text{IsKDominant}}\left(1, o, i \mapsto \mathord{\text{cond}}\left(a, 1, 0\right) \cdot u\left(\tau, i\right) + \mathord{\text{ite}}\left(\varepsilon\left(i\right) = 1, 2 \cdot \left(\sum_{j} \left\lvert u\left(\tau, j\right) \right\rvert\right), 0\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a, \tau, \\
\mathord{\text{IsKDominant}}\left(1, o, i \mapsto \mathord{\text{cond}}\left(a, 1, 0\right) \cdot u\left(\tau, i\right) + \mathord{\text{ite}}\left(\varepsilon\left(i\right) = 1, 2 \cdot \left(\sum_{j} \left\lvert u\left(\tau, j\right) \right\rvert\right), 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma IsPosFirstOrder.isKDominant_shift a τ : IsKDominant 1 o fun i ↦ cond a 1 0 * u τ i + ite (ε
  i = 1) (2 * ∑ j, |u τ j|) 0
```

## `isHolOfWeight_holMinorsPi`

> If the order o is injective with the indices of sign +1 first, and every u^τ is K-dominant
> for o, then the product of minors m^hol_u (`holMinorsPi`) on U(diag ε)^Φ is holomorphic of weight
> u in the sense of `IsHolOfWeight`.

**Lemma**

$\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, \mathord{\text{holMinorsPi}}\left(\varepsilon, u\right)\right)$ holds.

$$
\mathord{\text{IsHolOfWeight}}\left(\varepsilon, o, u, \mathord{\text{holMinorsPi}}\left(\varepsilon, u\right)\right)
$$

**Lean declaration (line 34)**

```lean
lemma isHolOfWeight_holMinorsPi : IsHolOfWeight ε o u (holMinorsPi ε u)
```

## `IsHolOfWeight.circle_mean_holMinorsPi`

> Circle mean: let the order o be injective with sign +1 first, u K-dominant, F holomorphic of
> weight u. The mean over |s| = 1 of F(diag(s^o)h)·∏_{τ,i} s^(−o_i u^τ_i) equals
> m^hol_u(h)·F(1), for every h in U(diag ε)^Φ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 46)**

```lean
lemma IsHolOfWeight.circle_mean_holMinorsPi h : ∫ θ : UnitAddCircle, F ((fun _ ↦ diagTorus ε
  (θ.toCircle ^ o ·)) * h) * ∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹ = holMinorsPi ε u h *
  F 1 := by simp [← integral_mul_const]; convert! (hF.mul ho.1 (isHolOfWeight_weightMinors ho.1 1
  (ho.isKDominant_shift hu false))).circle_mean_weightMinors ho.1 (by
  simpa using! ho.isKDominant_shift hu true) _ 1 analyticOnNhd_const using
  2 <;> simp (maxDischargeDepth := 4) [-mul_ite, Pi.add_def, ← weightMinors_ite_eq_zpow, funext_iff]
```

## `IsHolOfWeight.integral_mul_conj_holMinorsPi`

> Reproducing formula: let the order o be injective with signs +1 first, each u_τ K-dominant,
> F holomorphic of weight u on U(diag ε)^Φ, and F·conj(m) integrable for the compact dual
> measure, m = `holMinorsPi` ε u. Then ∫ F·conj(m) = (∫ |m|²)·F(1).
> 
> Known result: Holomorphic discrete series: highest coefficient and reproducing property.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 58)**

```lean
lemma IsHolOfWeight.integral_mul_conj_holMinorsPi (hi : Integrable fun h ↦ F h * conj (holMinorsPi ε
  u h)) : ∫ h, F h * conj (holMinorsPi ε u h) = (∫ h, ‖holMinorsPi ε u h‖ ^ 2) * F 1 := by
  rw [← integral_complex_ofReal, ← integral_mul_const, integral_eq_of_circle_mean
    (map_mul_left_eq_self _ fun _ ↦ diagTorus ε fun i ↦ ·.toCircle ^ o i) hi]
  simp [← conj_mul', mul_assoc, ← hF.circle_mean_holMinorsPi, *, ← integral_const_mul, -holMinorsPi]
  congr! 2; simp (disch := simp) [← coe_inv_eq_conj, -pow_ite, mul_div_mul_comm]
```

## `IsHolOfWeight.eq_holMinorsPi_mul`

> Let the order o be injective with signs +1 first, each u_τ K-dominant, and F holomorphic of
> weight u on U(diag ε)^Φ with F(g⁻¹) = conj F(g). Then F = F(1)·`holMinorsPi` ε u.

**Lemma**

For any parameter $h$, assuming For any parameter $g$, $F\left(g^{-1}\right)$ equals $\mathord{\text{conj}}\left(F\left(g\right)\right)$ (denoted by $i$), $F\left(h\right)$ equals $\mathord{\text{holMinorsPi}}\left(\varepsilon, u, h\right) \cdot F\left(1\right)$.

$$
\begin{gathered}
\forall\, i : \forall\, g,\quad F\left(g^{-1}\right) = \mathord{\text{conj}}\left(F\left(g\right)\right),\; h, \\
F\left(h\right) = \mathord{\text{holMinorsPi}}\left(\varepsilon, u, h\right) \cdot F\left(1\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma IsHolOfWeight.eq_holMinorsPi_mul (i : ∀ g, F g⁻¹ = conj (F g)) h : F h =
  holMinorsPi ε u h * F 1
```

## Lean context

```lean
open Finset Int MeasureTheory ComplexConjugate Complex Circle

variable {n} [Fintype n] {ε o Φ F} [Fintype Φ] {u : Φ → _} (ho : @IsPosFirstOrder n ε o)
  (hu : ∀ τ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)

attribute [local simp] holMinorsPi holMinors sum_nonneg zpow_add₀ weightMinors_ite_eq_zpow
  ite_eq_iff prod_ne_zero_iff fieldEq diagTorus Measure.real

include ho hu

omit [Fintype Φ] in

include hF
```
