# Mathematical notes on `QuadraticZeta.lean`

Source file `src/Lib/CM/Genus/QuadraticZeta.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: the class number of an imaginary quadratic field of prime discriminant is odd. It
> is stated here as bijectivity of squaring on the class group, for primes congruent to 7 modulo 8.
> Source: C. F. Gauss, Disquisitiones; D. Cox, Primes of the form x²+ny² (1989), §3 and §6.
> 
> Part of: Chowla-Selberg formula in logarithmic form (known result; see
> Lib.CM.FormalGroup.FormalHeight).
> 
> This file: A complex number bounded under all 2-adic identifications is algebraic. Odd class number
> for prime discriminant; ramified prime; zeta factorisation of the quadratic field.

## `isAlgebraic_of_padic`

> If a complex number x satisfies |ι(x)|₂ ≤ c, with one bound c, for every field isomorphism ι
> from ℂ onto the algebraic closure of ℚ₂, then x is algebraic over ℚ.

**Lemma**

For any parameter $x$, $c$, assuming For any parameter $\iota$, $\left\lVert \mathord{\text{complexToCp}}\left(\left(p := 2\right), \iota, x\right) \right\rVert$ is less than or equal to $c$ (denoted by $h$), $\mathord{\text{IsAlgebraic}}\left(\mathbb{Q}, x\right)$ holds.

$$
\begin{gathered}
\forall\, x, c,\; h : \forall\, \iota,\quad \left\lVert \mathord{\text{complexToCp}}\left(\left(p := 2\right), \iota, x\right) \right\rVert \le c, \\
\mathord{\text{IsAlgebraic}}\left(\mathbb{Q}, x\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma isAlgebraic_of_padic {x c} (h : ∀ ι, ‖complexToCp (p := 2) ι x‖ ≤ c) : IsAlgebraic ℚ x
```

## `eq_d_of_span_eq_sq`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 34)**

```lean
lemma eq_d_of_span_eq_sq {p : ℕ} (_ : Fact p.Prime) C (k : span {(p : 𝓞 (QuadField d))} = C ^ 2) :
  p = d := by simpa [← k, different_eq_span_and_adjoin_c₀, Algebra.norm_natCast,
  Nat.pow_dvd_pow_iff Module.finrank_pos.ne', Fact.out, prime_dvd_prime_iff_eq]
  using map_dvd absNorm (pow_dvd_pow_of_dvd (dvd_differentIdeal_of_mem_sq (k.le (by bound))) 2)
```

## `classGroup_sq_bijective`

> For d a prime ≡ 7 mod 8, squaring is a bijection of the class group of ℚ(√−d); that is, the
> class number is odd (genus theory).
> 
> Known result: The class number of an imaginary quadratic field of prime discriminant is odd.

**Lemma**

$\left(\left(\mathord{\cdot}^{2} : \mathord{\text{ClassGroup}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right) \to \mathord{\text{\_}}\right)\right).\mathord{\text{Bijective}}$ holds.

$$
\left(\left(\mathord{\cdot}^{2} : \mathord{\text{ClassGroup}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right) \to \mathord{\text{\_}}\right)\right).\mathord{\text{Bijective}}
$$

**Lean declaration (line 43)**

```lean
lemma classGroup_sq_bijective : (· ^ 2 : ClassGroup (𝓞 (QuadField d)) → _).Bijective
```

## `eulerProd_one_eq_zeta_mul`

**Lemma**

For any parameter $s$, assuming $1$ is less than $s$ (denoted by $h$), $\mathord{\text{eulerProd}}\left(\left(K := \mathord{\text{QuadField}}\left(d\right)\right), 1, s\right)$ equals $\zeta\left(s\right) \cdot \mathord{\text{entireL}}\left(\mathord{@}\mathord{\text{quadTwist}}\left(1, 1, d, \mathord{\text{\_}}\right), s\right)$.

$$
\begin{gathered}
\forall\, s,\; h : 1 < s, \\
\mathord{\text{eulerProd}}\left(\left(K := \mathord{\text{QuadField}}\left(d\right)\right), 1, s\right) = \zeta\left(s\right) \cdot \mathord{\text{entireL}}\left(\mathord{@}\mathord{\text{quadTwist}}\left(1, 1, d, \mathord{\text{\_}}\right), s\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma eulerProd_one_eq_zeta_mul {s} (h : 1 < s) : eulerProd (K := QuadField d) 1 s =
  riemannZeta s * entireL (@quadTwist 1 1 d _) s
```

## Lean context

```lean
open NumberField Ideal ClassGroup Nat Equiv Complex CharP DirichletCharacter

namespace QuadField

variable {d} [PrimeSevenModEight d]

attribute [local simp] span_singleton_pow sqrtNegDInt_sq mul_pow
```
