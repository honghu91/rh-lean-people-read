# Mathematical notes on `QuadField.lean`

Source file `src/Lib/General/NumberTheory/QuadField.lean`

Declarations identified: 35.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Imaginary quadratic field Q(√-d): degree, CM structure, integers, different, quadratic
> character.

## `Instance 1`

**Typeclass instance**

Given parameter of type $\mathord{\text{Nat.Primes}}$ $d$, provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{d.1.Prime}}\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{d.1.Prime}}\right)
$$

**Lean declaration (line 14)**

```lean
instance (d : Nat.Primes) : Fact d.1.Prime
```

## `chiK`

> The Legendre symbol (·/d) as an integer-valued Dirichlet character modulo the prime d; for d
> ≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d).

This declaration is shown in the original Lean. Unsupported term open.

**Lean declaration (line 20)**

```lean
def chiK : DirichletCharacter ℤ d := open Calc in quadraticChar _
```

## `chiK_eq_legendreSym`

**Lemma**

For any natural number $n$, $\mathord{\text{chiK}}\left(d, n\right)$ equals $\mathord{\text{legendreSym}}\left(d, n\right)$.

$$
\begin{gathered}
\forall\, n\in \mathbb{N}, \\
\mathord{\text{chiK}}\left(d, n\right) = \mathord{\text{legendreSym}}\left(d, n\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n
```

## `quadTwist`

> For a Dirichlet character χ mod N and a prime d, the character mod Nd that is the product of
> χ and the Legendre symbol (·/d).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
def quadTwist :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ..))
```

## `entireL`

> The entire function equal to L(s, χ) if χ is not principal, and to the continuation of (s −
> 1)L(s, χ) if χ is principal.

**Definition**

define $\mathord{\text{entireL}}$ as $\mathord{\text{ite}}\left(\chi = 1, \mathord{\text{DirichletCharacter.LFunctionTrivChar₁}}\left(N\right), \mathord{\text{χ.LFunction}}\right)$.

$$
\mathord{\text{entireL}} = \mathord{\text{ite}}\left(\chi = 1, \mathord{\text{DirichletCharacter.LFunctionTrivChar₁}}\left(N\right), \mathord{\text{χ.LFunction}}\right)
$$

**Lean declaration (line 31)**

```lean
def entireL := ite (χ = 1) (DirichletCharacter.LFunctionTrivChar₁ N) χ.LFunction
```

## `chowlaSelbergConst`

> For an odd prime d, the number γ − Re L'/L(1, χ), with γ Euler's constant and χ the Legendre
> symbol modulo d.

**Definition**

define $\mathord{\text{chowlaSelbergConst}}$ as $\mathord{\text{.eulerMascheroniConstant}} - \mathord{\text{logDeriv}}\left(\mathord{\text{entireL}}\left(\mathord{@}\mathord{\text{quadTwist}}\left(1, 1, d, \mathord{\text{\_}}\right)\right), 1\right).\mathord{\text{re}}$.

$$
\mathord{\text{chowlaSelbergConst}} = \mathord{\text{.eulerMascheroniConstant}} - \mathord{\text{logDeriv}}\left(\mathord{\text{entireL}}\left(\mathord{@}\mathord{\text{quadTwist}}\left(1, 1, d, \mathord{\text{\_}}\right)\right), 1\right).\mathord{\text{re}}
$$

**Lean declaration (line 35)**

```lean
def chowlaSelbergConst := .eulerMascheroniConstant - (logDeriv (entireL (@quadTwist 1 1 d _)) 1).re
```

## `PrimeSevenModEight`

> The natural number d is a prime congruent to 7 modulo 8.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 40)**

```lean
class PrimeSevenModEight extends Fact d.Prime where mod_eight : d % 8 = 7
```

## `totient_mul_totient_le_finrank`

> If a number field M contains primitive roots of unity of coprime orders n and d, then its
> degree over ℚ is at least φ(d)φ(n).

**Lemma**

For any parameter of type $\mathord{\text{n.Coprime}}\left(d\right)$ $c$, parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(x, n\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(y, d\right)$ $\mathord{\text{hy}}$, assuming $d$ is nonzero and an instance of $\mathord{\text{NumberField}}\left(M\right)$ is available, $\mathord{\text{d.totient}} \cdot \mathord{\text{n.totient}}$ is less than or equal to $\mathord{\text{finrank}}\left(\mathbb{Q}, M\right)$.

$$
\begin{gathered}
\forall\, \left[d\ne 0\right],\; \left[\mathord{\text{NumberField}}\left(M\right)\right],\; c : \mathord{\text{n.Coprime}}\left(d\right),\; \mathord{\text{hx}} : \mathord{\text{IsPrimitiveRoot}}\left(x, n\right),\; \mathord{\text{hy}} : \mathord{\text{IsPrimitiveRoot}}\left(y, d\right), \\
\mathord{\text{d.totient}} \cdot \mathord{\text{n.totient}} \le \mathord{\text{finrank}}\left(\mathbb{Q}, M\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma totient_mul_totient_le_finrank [NeZero d] [NumberField M] (c : n.Coprime d) (hx :
  IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y d) : d.totient * n.totient ≤ finrank ℚ M
```

## `QuadField`

> The subfield K = ℚ(i√d) of ℂ.

This declaration is shown in the original Lean. Unsupported symbol ⟮.

**Lean declaration (line 52)**

```lean
def QuadField := ℚ⟮I * √d⟯
```

## `sqrtNegD`

> The generator √−d = i√d of K = ℚ(i√d).

**Definition**

define $\mathord{\text{sqrtNegD}}$ as $\mathord{\text{AdjoinSimple.gen}}\,\ldots$ with values of type $\mathord{\text{QuadField}}\left(d\right)$.

$$
\mathord{\text{sqrtNegD}} = \mathord{\text{AdjoinSimple.gen}}\,\ldots
$$

**Lean declaration (line 57)**

```lean
@[simps! coe] def sqrtNegD : QuadField d := AdjoinSimple.gen ..
```

## `sqrtNegD_sq`

**Lemma**

$\mathord{\text{sqrtNegD}}\left(d\right)^{2}$ equals $-d$.

$$
\mathord{\text{sqrtNegD}}\left(d\right)^{2} = -d
$$

**Lean declaration (line 59)**

```lean
@[local simp] lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d
```

## `isIntegral_sqrtNegD`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 61)**

```lean
lemma isIntegral_sqrtNegD : IsIntegral ℚ (I * √d) := .of_pow two_pos (by simp [isIntegral_natCast])
```

## `Instance 2`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 63)**

```lean
instance : NumberField (QuadField d) where
  to_finiteDimensional := adjoin.finiteDimensional (isIntegral_sqrtNegD d)
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, provide an instance of $\mathord{\text{Fact}}\left(d \bmod 4 = 3\right)$.

$$
\mathord{\text{Fact}}\left(d \bmod 4 = 3\right)
$$

**Lean declaration (line 66)**

```lean
instance [PrimeSevenModEight d] : Fact (d % 4 = 3)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $d\ne 0$.

$$
d\ne 0
$$

**Lean declaration (line 70)**

```lean
instance : NeZero d
```

## `minpoly_sqrtNegD`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 72)**

```lean
lemma minpoly_sqrtNegD : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * √d) :=
  minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Fact.out
  (sq_nonneg · |>.not_gt <| by simp [·])) (by simp) (by monicity!)
```

## `finrank_K`

**Lemma**

$\mathord{\text{finrank}}\left(\mathbb{Q}, \mathord{\text{QuadField}}\left(d\right)\right)$ equals $2$.

$$
\mathord{\text{finrank}}\left(\mathbb{Q}, \mathord{\text{QuadField}}\left(d\right)\right) = 2
$$

**Lean declaration (line 76)**

```lean
lemma finrank_K : finrank ℚ (QuadField d) = 2
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{IsTotallyComplex}}\left(\mathord{\text{QuadField}}\left(d\right)\right)$.

$$
\mathord{\text{IsTotallyComplex}}\left(\mathord{\text{QuadField}}\left(d\right)\right)
$$

**Lean declaration (line 79)**

```lean
instance : IsTotallyComplex (QuadField d)
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{Unique}}\left(\mathord{\text{InfinitePlace}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right)$.

$$
\mathord{\text{Unique}}\left(\mathord{\text{InfinitePlace}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right)
$$

**Lean declaration (line 82)**

```lean
instance : Unique (InfinitePlace (QuadField d))
```

## `embOfSqrt`

> For d ≡ 3 mod 4 and y with y² = −d in a field M of characteristic zero, the embedding of K =
> ℚ(i√d) into M sending i√d to y.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 87)**

```lean
def embOfSqrt (e : y ^ 2 = -d) : QuadField d →ₐ[ℚ] M :=
  (adjoin.powerBasis (isIntegral_sqrtNegD d)).lift y (by simp [minpoly_gen, ← minpoly_sqrtNegD, e])
```

## `nonempty_algHom_of_isPrimitiveRoot`

> For a prime d ≡ 3 mod 4, the field ℚ(√−d) embeds in every field M of characteristic zero
> that contains a primitive d-th root of unity (quadratic Gauss sum).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 94)**

```lean
def nonempty_algHom_of_isPrimitiveRoot [Fact d.Prime] (hx : IsPrimitiveRoot x d) : QuadField d →ₐ[ℚ]
  M := embOfSqrt d (by rw [gaussSum_sq (MulChar.ne_one_iff.2 ⟨-1, _⟩) ((quadraticChar_isQuadratic
  _).comp (castRingHom _)) (zmodChar_primitive_of_primitive_root _ hx)] <;>
  simp [quadraticCharFun, exists_sq_eq_neg_one_iff, h.1])
```

## `four_dvd_d_add_one`

**Lemma**

$4$ divides $d + 1$.

$$
4 \mid d + 1
$$

**Lean declaration (line 99)**

```lean
@[simp] lemma four_dvd_d_add_one : 4 ∣ d + 1
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{IsQuadraticExtension}}\left(\mathbb{Q}, \mathord{\text{QuadField}}\left(d\right)\right)$.

$$
\mathord{\text{IsQuadraticExtension}}\left(\mathbb{Q}, \mathord{\text{QuadField}}\left(d\right)\right)
$$

**Lean declaration (line 101)**

```lean
instance : IsQuadraticExtension ℚ (QuadField d)
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{IsCMField}}\left(\mathord{\text{QuadField}}\left(d\right)\right)$.

$$
\mathord{\text{IsCMField}}\left(\mathord{\text{QuadField}}\left(d\right)\right)
$$

**Lean declaration (line 103)**

```lean
instance : IsCMField (QuadField d)
```

## `coe_star_eq_conj`

**Lemma**

For any parameter of type $\mathord{\text{QuadField}}\left(d\right)$ $y$, $\mathord{\text{star}}\left(y\right)$ equals $\mathord{\text{starRingEnd}}\left(\mathbb{C}, y\right)$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{QuadField}}\left(d\right), \\
\mathord{\text{star}}\left(y\right) = \mathord{\text{starRingEnd}}\left(\mathbb{C}, y\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
@[simp] lemma coe_star_eq_conj (y : QuadField d) : star y = starRingEnd ℂ y
```

## `star_sqrtNegD`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{sqrtNegD}}\left(d\right)\right)$ equals $-\mathord{\text{sqrtNegD}}\left(d\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{sqrtNegD}}\left(d\right)\right) = -\mathord{\text{sqrtNegD}}\left(d\right)
$$

**Lean declaration (line 108)**

```lean
@[simp] lemma star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d
```

## `abs_norm_eq_norm_sq`

**Lemma**

For any parameter of type $\mathord{\text{QuadField}}\left(d\right)$ $x$, $\left\lvert \left(\mathord{\text{norm}}\left(\mathbb{Q}, x\right) : \mathbb{R}\right) \right\rvert$ equals $\left\lVert \mathord{\text{x.1}} \right\rVert^{2}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{QuadField}}\left(d\right), \\
\left\lvert \left(\mathord{\text{norm}}\left(\mathbb{Q}, x\right) : \mathbb{R}\right) \right\rvert = \left\lVert \mathord{\text{x.1}} \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma abs_norm_eq_norm_sq (x : QuadField d) : |(norm ℚ x : ℝ)| = ‖x.1‖ ^ 2
```

## `absNorm_span_eq_mul_star`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 113)**

```lean
lemma absNorm_span_eq_mul_star (y : 𝓞 (QuadField d)) : (span {y}).absNorm = y * star y := by
  ext; simp [← coe_norm_int, ← abs_norm_eq_norm_sq, ← cast_abs, mul_conj']
```

## `c₀`

> For d ≡ 3 mod 4, the algebraic integer (1 + √−d)/2 of K = ℚ(√−d).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 117)**

```lean
def c₀ : 𝓞 (QuadField d) := ⟨(1 + sqrtNegD d) / 2, X ^ 2 - X + (d.succ / 4).cast, by monicity!,
  by simp; grind [sqrtNegD_sq]⟩
```

## `coe_c₀`

**Lemma**

$\mathord{\text{c₀}}\left(d\right)$ equals $\frac{1 + \mathord{\text{sqrtNegD}}\left(d\right)}{2}$.

$$
\mathord{\text{c₀}}\left(d\right) = \frac{1 + \mathord{\text{sqrtNegD}}\left(d\right)}{2}
$$

**Lean declaration (line 120)**

```lean
@[simp] lemma coe_c₀ : c₀ d = (1 + sqrtNegD d) / 2
```

## `star_c₀`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{c₀}}\left(d\right)\right)$ equals $1 - \mathord{\text{c₀}}\left(d\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{c₀}}\left(d\right)\right) = 1 - \mathord{\text{c₀}}\left(d\right)
$$

**Lean declaration (line 122)**

```lean
@[simp] lemma star_c₀ : star (c₀ d) = 1 - c₀ d
```

## `c₀_mul_one_sub`

**Lemma**

$\mathord{\text{c₀}}\left(d\right) \cdot \left(1 - \mathord{\text{c₀}}\left(d\right)\right)$ equals $\uparrow \frac{d + 1}{4}$.

$$
\mathord{\text{c₀}}\left(d\right) \cdot \left(1 - \mathord{\text{c₀}}\left(d\right)\right) = \uparrow \frac{d + 1}{4}
$$

**Lean declaration (line 124)**

```lean
lemma c₀_mul_one_sub : c₀ d * (1 - c₀ d) = ↑((d + 1) / 4)
```

## `sqrtNegDInt`

> For d ≡ 3 mod 4, the element √−d = i√d of the ring of integers of K = ℚ(√−d), defined as
> 2·(1 + √−d)/2 − 1.

**Abbreviation**

define $\mathord{\text{sqrtNegDInt}}$ as $2 \cdot \mathord{\text{c₀}}\left(d\right) - 1$.

$$
\mathord{\text{sqrtNegDInt}} = 2 \cdot \mathord{\text{c₀}}\left(d\right) - 1
$$

**Lean declaration (line 128)**

```lean
abbrev sqrtNegDInt := 2 * c₀ d - 1
```

## `sqrtNegDInt_sq`

**Lemma**

$\mathord{\text{sqrtNegDInt}}\left(d\right)^{2}$ equals $-d$.

$$
\mathord{\text{sqrtNegDInt}}\left(d\right)^{2} = -d
$$

**Lean declaration (line 130)**

```lean
lemma sqrtNegDInt_sq : sqrtNegDInt d ^ 2 = -d
```

## `different_eq_span_and_adjoin_c₀`

> For a prime d ≡ 7 mod 8, K = ℚ(√−d) and c₀ = (1 + √−d)/2, the different of K over ℚ is
> generated by 2c₀ − 1, and ℤ[c₀] is the whole ring of integers of K.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 134)**

```lean
lemma different_eq_span_and_adjoin_c₀ [PrimeSevenModEight d] : differentIdeal ℤ _ =
  span {sqrtNegDInt d} ∧ ℤ[c₀ d] = ⊤ := differentIdeal_eq_span_of_dvd ℚ (((
  isSimpleOrder_of_finrank (finrank_K d)).2 _).resolve_left ((·.le (subset_adjoin rfl)).mt fun ⟨_,
  e⟩ ↦ by simpa using congr(-($e + $e).1.im))) ((d.succ / 4).cast - X * (1 - X)) (by simp [
  c₀_mul_one_sub]) (by simp [two_mul, add_sub]) (dvd_differentIdeal_of_mem_sq (p :=
  d) (by simp [span_singleton_pow, sqrtNegDInt_sq]))
```

## Lean context

```lean
noncomputable section

open NumberField Complex Polynomial InfinitePlace Module IntermediateField AddChar

variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M] {x y : M}

attribute [local simp] neg_eq_self NeZero.ne NeZero.pos mul_pow RingOfIntegers.ext_iff

attribute [local simp ←] ofReal_pow

namespace QuadField

variable [h : Fact (d % 4 = 3)]

open Subalgebra Int Algebra Ideal ZMod
```
