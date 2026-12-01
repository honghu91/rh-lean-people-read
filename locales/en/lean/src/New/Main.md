# Mathematical notes on `Main.lean`

Source file `src/New/Main.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> The inequality (⋆), an upper bound for weighted non-split primes. For admissible data with
> scales x and x₁, the product formula and height bounds for twisted volumes show that the normalised
> error of the weighted count of non-split primes ≡ 1 mod N₀ at x, minus that at x₁, plus a weight
> times the error over all classes at x₁, is at most x^(−1/2+O(ε)), and a good choice of x₁ gives the
> one-sided bound x^(8ε−1/2) for the error at x alone. Prime sums bounded by size against divisibility
> are known (Chebyshev-order bounds, conditional CM heights, curves over F_q). Related work: Pritsker,
> The Gelfond–Schnirelman method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel
> zeros, 2000; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973; van
> Frankenhuijsen, The Riemann hypothesis for function fields over a finite field, 2008.
> 
> No Dirichlet L-function vanishes in Re s > 1/2. For every Dirichlet character χ of any modulus,
> L(s,χ) ≠ 0 when Re s > 1/2 (with s ≠ 1 if χ is principal), so by the functional equation the
> non-trivial zeros of ζ and of all Dirichlet L-functions lie on Re s = 1/2, which is the Riemann
> hypothesis and its generalisation and the final result of the argument. Related work: Bombieri,
> Counting points on curves over finite fields, Sém. Bourbaki 430, 1973; Weil, Sur les courbes
> algébriques, 1948.
> 
> This file: The inequality (⋆) from Theorems A to C; the one-sided bound; GRH. Zeros lie on the
> critical line, given non-vanishing right of one half.

## `star_inequality`

> The main inequality for admissible data D: m·rem ≤ (log b)²·𝓑, where rem is the remainder
> `Data.remainder` and 𝓑 = f·a·(log b)³ is `Data.budget`.
> 
> The inequality (⋆): upper bound for weighted non-split primes.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, $\mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}}$ is less than or equal to $\mathord{\text{D.logB}}^{2} \cdot \mathord{\text{D.budget}}$.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right), \\
\mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} \le \mathord{\text{D.logB}}^{2} \cdot \mathord{\text{D.budget}}
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget
```

## `eventually_primeError_le_rpow`

> One-sided bound: for parameters N₀, d as in `Parameters` and 0 < ε < 1/100, the remainder
> R_{N₀}(x) (`primeError`) is at most x^{8ε − 1/2} for all large x.

**Lemma**

For any parameter of type $\mathord{\text{Parameters}}$ $P$, real number $\varepsilon$, assuming $0$ is less than $\frac{\varepsilon}{6}$ and $\varepsilon$ is less than $\frac{1}{100}$ (denoted by $h$), For any parameter $\mathord{\text{ᶠ}}$, $x$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, $\mathord{\text{primeError}}\left(\mathord{\text{P.d}}, \mathord{\text{P.N₀}}, x\right)$ is less than or equal to $x^{8 \cdot \varepsilon + 2^{-1} - 1}$.

$$
\begin{gathered}
\forall\, P : \mathord{\text{Parameters}},\; \varepsilon\in \mathbb{R},\; h : 0 < \frac{\varepsilon}{6} \land \varepsilon < \frac{1}{100}, \\
\forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\mathord{\text{primeError}}\left(\mathord{\text{P.d}}, \mathord{\text{P.N₀}}, x\right) \le x^{8 \cdot \varepsilon + 2^{-1} - 1}
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)
```

## `New.grh`

> The generalised Riemann hypothesis for Dirichlet L-functions, in half-plane form: for every
> N ≥ 1 and every Dirichlet character χ mod N, L(s, χ) ≠ 0 when Re s > 1/2, the pole s = 1 of the
> principal character excepted.
> 
> No Dirichlet L-function vanishes in Re s > 1/2.

**Lemma**

$\mathord{\text{DirichletLNonvanishingRightOfHalf}}$ holds.

$$
\mathord{\text{DirichletLNonvanishingRightOfHalf}}
$$

**Lean declaration (line 174)**

```lean
lemma New.grh : DirichletLNonvanishingRightOfHalf
```

## `New.zeros_on_line`

> Assume h: no Dirichlet L-function vanishes in Re s > 1/2 (the pole at s = 1 excepted). Then GRH
> holds: for χ of any modulus, every zero of L(s, χ) with 0 < Re s < 1 has Re s = 1/2.

**Lemma**

For any parameter of type $\mathord{\text{DirichletLNonvanishingRightOfHalf}}$ $h$, $\mathord{\text{DirichletLZerosOnLine}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{DirichletLNonvanishingRightOfHalf}}, \\
\mathord{\text{DirichletLZerosOnLine}}
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma New.zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine
```

## `New.zeta_zeros_on_line`

> Assume h: no Dirichlet L-function vanishes in Re s > 1/2 (the pole at s = 1 excepted). Then
> the Riemann hypothesis holds: every zero s ≠ 1 of ζ other than −2, −4, … has Re s = 1/2.

**Lemma**

For any parameter of type $\mathord{\text{DirichletLNonvanishingRightOfHalf}}$ $h$, $\mathord{\text{RiemannZetaZerosOnLine}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{DirichletLNonvanishingRightOfHalf}}, \\
\mathord{\text{RiemannZetaZerosOnLine}}
\end{gathered}
$$

**Lean declaration (line 200)**

```lean
lemma New.zeta_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) :
    RiemannZetaZerosOnLine
```

## Lean context

```lean
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module
```
