# Mathematical notes on `PrimeError.lean`

Source file `src/New/Endgame/PrimeError.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> The remainder `primeError` written as an exact finite prime sum. For an integer a and 0 < z ≤ a,
> the normalised error at z in the class 1 mod M equals the sum over ν ≤ a, ν ≡ 1, of
> Λ(ν)(1−χ_K(ν))(a/ν − a/z)₊, divided by a, less log z/φ(M) and a constant. This standard rewriting of
> a weighted prime sum in a residue class as an exact finite identity turns the divisibility sums
> ∑ λ(ν)(a/ν − a/z)₊ over ν ≤ a into `primeError` at a single z ≤ a. Related work: Davenport,
> Multiplicative Number Theory.
> 
> Part of: One-sided bound for non-split primes gives a zero-free half-plane (see
> New.Endgame.OneSidedCriterion).
> 
> This file: Weighted non-split prime sums; their Mellin transform has poles at zeros of
> L-functions.

## `lambdaClass`

> The weight λ(ν) = Λ(ν)(1 − (ν/d)) for ν ≡ 1 mod M, and 0 otherwise; Λ is von Mangoldt's
> function and (ν/d) the Legendre symbol.

**Definition**

Given parameter $\nu$, define $\mathord{\text{lambdaClass}}\left(\nu\right)$ as $\mathord{@}\mathord{\text{residueClass}}\left(M, 1, \nu\right) \cdot \left(1 - \mathord{\text{chiK}}\left(d, \nu\right)\right)$.

$$
\mathord{\text{lambdaClass}}\left(\nu\right) = \mathord{@}\mathord{\text{residueClass}}\left(M, 1, \nu\right) \cdot \left(1 - \mathord{\text{chiK}}\left(d, \nu\right)\right)
$$

**Lean declaration (line 25)**

```lean
def lambdaClass ν := @residueClass M 1 ν * (1 - chiK d ν)
```

## `lambdaSum`

> The sum y^{−r} ∑_{1≤ν≤y} λ(ν) ν^{r−1}, with λ = `lambdaClass`: for r = 0 it is ∑ λ(ν)/ν, for r
> = 1 it is y⁻¹ ∑ λ(ν).

This declaration is shown in the original Lean. Unsupported symbol ⌊.

**Lean declaration (line 29)**

```lean
def lambdaSum r y := (∑ k ∈ Icc 1 ⌊y⌋₊, lambdaClass d M k / k * k ^ r) / y ^ r
```

## `logDerivMean`

> The function φ(M)⁻¹(∑_ξ (L̃′/L̃(s, ξ·(·/d)) − L̃′/L̃(s, ξ)) − 1), summed over the characters
> ξ mod M, where L̃ is `entireL`.

**Definition**

Given $M$ is nonzero, parameter $s$, define $\mathord{\text{logDerivMean}}\left(s\right)$ as $\frac{\sum_{\xi} \left(\mathord{\text{logDeriv}}\left(\mathord{\text{entireL}}\left(\mathord{\text{quadTwist}}\left(\xi, d\right)\right), s\right) - \mathord{\text{logDeriv}}\left(\mathord{@}\mathord{\text{entireL}}\left(M, \mathord{\text{\_}}, \xi\right), s\right)\right) - 1}{\varphi\left(M\right)}$.

$$
\mathord{\text{logDerivMean}}\left(s\right) = \frac{\sum_{\xi} \left(\mathord{\text{logDeriv}}\left(\mathord{\text{entireL}}\left(\mathord{\text{quadTwist}}\left(\xi, d\right)\right), s\right) - \mathord{\text{logDeriv}}\left(\mathord{@}\mathord{\text{entireL}}\left(M, \mathord{\text{\_}}, \xi\right), s\right)\right) - 1}{\varphi\left(M\right)}
$$

**Lean declaration (line 33)**

```lean
def logDerivMean [NeZero M] s :=
  (∑ ξ, (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (@entireL M _ ξ) s) - 1) / φ M
```

## `primeError`

> The remainder R_M(x) = ∑_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − Re `logDerivMean`(1), where λ(ν)
> = Λ(ν)(1 − (ν/d)) for ν ≡ 1 mod M, else 0.

**Definition**

Given $M$ is nonzero, parameter $x$, define $\mathord{\text{primeError}}\left(x\right)$ as $\mathord{\text{lambdaSum}}\left(d, M, 0, x\right) - \mathord{\text{lambdaSum}}\left(d, M, 1, x\right) - \frac{\mathord{\text{x.log}}}{\varphi\left(M\right)} - \mathord{\text{logDerivMean}}\left(d, M, 1\right).\mathord{\text{re}}$.

$$
\mathord{\text{primeError}}\left(x\right) = \mathord{\text{lambdaSum}}\left(d, M, 0, x\right) - \mathord{\text{lambdaSum}}\left(d, M, 1, x\right) - \frac{\mathord{\text{x.log}}}{\varphi\left(M\right)} - \mathord{\text{logDerivMean}}\left(d, M, 1\right).\mathord{\text{re}}
$$

**Lean declaration (line 38)**

```lean
def primeError [NeZero M]
    x := lambdaSum d M 0 x - lambdaSum d M 1 x - x.log / φ M - (logDerivMean d M 1).re
```

## `lambdaClass_nonneg_and_abs_le`

**Lemma**

For any parameter $\nu$, $0$ is less than or equal to $\mathord{\text{lambdaClass}}\left(d, M, \nu\right)$ and $\left\lvert \mathord{\text{lambdaClass}}\left(d, M, \nu\right) \right\rvert$ is less than or equal to $2 \cdot \nu$.

$$
\begin{gathered}
\forall\, \nu, \\
0 \le \mathord{\text{lambdaClass}}\left(d, M, \nu\right) \land \left\lvert \mathord{\text{lambdaClass}}\left(d, M, \nu\right) \right\rvert \le 2 \cdot \nu
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma lambdaClass_nonneg_and_abs_le ν : 0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν
```

## `abs_lambdaSum_exp_le`

**Lemma**

For any parameter $r$, $v$, $\left\lvert \mathord{\text{lambdaSum}}\left(d, M, r, \mathord{\text{rexp}}\left(v\right)\right) \right\rvert$ is less than or equal to $2 \cdot \mathord{\text{rexp}}\left(v\right)$.

$$
\begin{gathered}
\forall\, r, v, \\
\left\lvert \mathord{\text{lambdaSum}}\left(d, M, r, \mathord{\text{rexp}}\left(v\right)\right) \right\rvert \le 2 \cdot \mathord{\text{rexp}}\left(v\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma abs_lambdaSum_exp_le r v : |lambdaSum d M r (rexp v)| ≤ 2 * rexp v
```

## `re_logDerivMean_one`

> For a prime d, the real part of `logDerivMean` for modulus M = 1 at s = 1 is −1 − ℓ, where ℓ =
> `chowlaSelbergConst` d = γ − Re L′/L(1, (·/d)) and γ is Euler's constant.

**Lemma**

$\mathord{\text{logDerivMean}}\left(d, 1, 1\right).\mathord{\text{re}}$ equals $-1 - \mathord{\text{chowlaSelbergConst}}\left(d\right)$.

$$
\mathord{\text{logDerivMean}}\left(d, 1, 1\right).\mathord{\text{re}} = -1 - \mathord{\text{chowlaSelbergConst}}\left(d\right)
$$

**Lean declaration (line 52)**

```lean
lemma re_logDerivMean_one : (logDerivMean d 1 1).re = -1 - chowlaSelbergConst d
```

## `primeError_eq_sum`

> For 0 < z ≤ A, `primeError d M z` in terms of the sum ∑_{ν ≤ A} λ(ν)(A/ν − A/z)⁺, where λ is
> `lambdaClass d M`.

This declaration is shown in the original Lean. Unsupported symbol ⁺.

**Lean declaration (line 60)**

```lean
lemma primeError_eq_sum (A : ℕ) {z : ℝ} (u : 0 < z) (h : z ≤ A) : primeError d M z = ∑ ν ∈ Icc 1 A,
  lambdaClass d M ν * (A / ν - A / z)⁺ / A - z.log / φ M - re (logDerivMean d M 1) := by
  have := u.trans_le h
  simp [primeError, lambdaSum, sum_div, ← sum_sub_distrib]; apply sum_congr_of_eq_on_inter <;>
    simp +contextual [le_floor_iff u.le, field] <;> rify <;> grind
```

## `isPolar_primeError`

> For d ≡ 7 mod 8 prime to M, v ↦ R_M(e^v) is polar (`IsPolar`) with residue at s equal to
> ∑_ξ (ord_s L̃(ξ) − ord_s L̃(ξ(·/d))) / (φ(M) s(1 − s)), ξ over the characters mod M, L̃ =
> `entireL`.

**Lemma**

For any parameter of type $\mathord{\text{M.Coprime}}\left(d\right)$ $h$, assuming $d \bmod 8$ equals $7$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{IsPolar}}\left(\left(\mathord{\text{primeError}}\left(d, M, \mathord{\cdot}.\mathord{\text{exp}}\right)\right), s \mapsto \frac{\frac{\sum_{\xi} \left(\mathord{\text{analyticOrderNatAt}}\left(\mathord{@}\mathord{\text{entireL}}\left(M, \mathord{\text{\_}}, \xi\right), s\right) - \mathord{\text{analyticOrderNatAt}}\left(\mathord{\text{entireL}}\left(\mathord{\text{quadTwist}}\left(\xi, d\right)\right), s\right) : \mathbb{C}\right)}{\varphi\left(M\right)}}{s \cdot \left(1 - s\right)}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hd}} : d \bmod 8 = 7,\; h : \mathord{\text{M.Coprime}}\left(d\right), \\
\mathord{\text{IsPolar}}\left(\left(\mathord{\text{primeError}}\left(d, M, \mathord{\cdot}.\mathord{\text{exp}}\right)\right), s \mapsto \frac{\frac{\sum_{\xi} \left(\mathord{\text{analyticOrderNatAt}}\left(\mathord{@}\mathord{\text{entireL}}\left(M, \mathord{\text{\_}}, \xi\right), s\right) - \mathord{\text{analyticOrderNatAt}}\left(\mathord{\text{entireL}}\left(\mathord{\text{quadTwist}}\left(\xi, d\right)\right), s\right) : \mathbb{C}\right)}{\varphi\left(M\right)}}{s \cdot \left(1 - s\right)}\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma isPolar_primeError (hd : d % 8 = 7) (h : M.Coprime d) : IsPolar (primeError d M ·.exp) fun s ↦
    (∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d))
  s : ℂ)) / φ M / (s * (1 - s))
```

## Lean context

```lean
noncomputable section

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real vonMangoldt

variable (d : ℕ) [Fact d.Prime] (M : ℕ)

variable [NeZero M] {d M}
```
