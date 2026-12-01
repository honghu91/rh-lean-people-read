# Mathematical notes on `AdmissibleData.lean`

Source file `src/New/Data/AdmissibleData.lean`

Declarations identified: 32.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Record of admissible data; names for ranks, weights, the prime sum, the error budget and
> the cost of one direction.

## `Parameters.c`

> The constant C + 2d + 6 + N₀ + |`chowlaSelbergConst` d| + ∑_ξ |log |P₀'(ξ)||, with C chosen from
> `Parameters.exists_isJetConjugate_generator` and ξ the roots of the cyclotomic polynomial P₀ of
> order N₀.

**Definition**

Given parameter $P$, define $\mathord{\text{Parameters.c}}\left(P\right)$ as $\mathord{\text{exists\_isJetConjugate\_generator}}\left(P\right).\mathord{\text{choose}} + \left(2 \cdot \mathord{\text{P.d}} + 6\right) + \left(\mathord{\text{P.N₀}} + \left\lvert \mathord{\text{chowlaSelbergConst}}\left(\mathord{\text{P.d}}\right) \right\rvert + \sum_{w \in \mathord{\text{primitiveRoots}}\left(\mathord{\text{P.N₀}}, \mathbb{C}\right)} \left\lvert \left\lVert \mathord{\text{Polynomial.cyclotomic}}\left(\mathord{\text{P.N₀}}, \mathbb{C}\right).\mathord{\text{derivative.eval}}\left(w\right) \right\rVert.\mathord{\text{log}} \right\rvert\right)$.

$$
\mathord{\text{Parameters.c}}\left(P\right) = \mathord{\text{exists\_isJetConjugate\_generator}}\left(P\right).\mathord{\text{choose}} + \left(2 \cdot \mathord{\text{P.d}} + 6\right) + \left(\mathord{\text{P.N₀}} + \left\lvert \mathord{\text{chowlaSelbergConst}}\left(\mathord{\text{P.d}}\right) \right\rvert + \sum_{w \in \mathord{\text{primitiveRoots}}\left(\mathord{\text{P.N₀}}, \mathbb{C}\right)} \left\lvert \left\lVert \mathord{\text{Polynomial.cyclotomic}}\left(\mathord{\text{P.N₀}}, \mathbb{C}\right).\mathord{\text{derivative.eval}}\left(w\right) \right\rVert.\mathord{\text{log}} \right\rvert\right)
$$

**Lean declaration (line 15)**

```lean
def Parameters.c P := (exists_isJetConjugate_generator P).choose + (2 * P.d + 6) +
  (P.N₀ + |chowlaSelbergConst P.d| + ∑ w ∈ primitiveRoots
  P.N₀ ℂ, |‖(Polynomial.cyclotomic P.N₀ ℂ).derivative.eval w‖.log|)
```

## `Data`

> Admissible data: scales x, x₁, b; exponent s and numbers m, r; thick places with a
> three-term condition; primes g₀ ≠ g₁ and an integer of K of norm g₀g₁; existence of primes ≡
> 1 mod M_ω² in short windows.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 22)**

```lean
structure Data (P : Parameters) where
  /-- `logX = log x`, `logB = log b`, `logX₁ = log x₁`: the sizes are chosen on the logarithmic
  scale. -/
  (logX logB logX₁ : ℝ) (s m r : ℕ) s_le : s ≤ 32 * logX
  thick : Finset _
  g : Fin 2 → ℕ
  piG : 𝓞 P.K
  scale : 1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ 1e6 * logX ≤ logX₁ ∧ 1e6 * logX₁ ≤ logB ∧
    6 * log logX₁ ≤ log logB
  m_mem : ↑m ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  r_mem : ↑r ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  m_pow : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22
  r_pow : ∃ e, r = 3 ^ (e + 1)
  thick_eq_neg_one_mod {m} (d : m ∣ P.N₁ s) : m ∣ P.N₀ * 3 ^ (.log 3 s + 5) → ∀ σ ∈ thick, P.placeClass d σ = -1
  three_term : let φ := P.placeClass P.two_pow_dvd_N₁; ∀ i j, 0 < i → i < j → j ≤ 324 * s →
         ∀ σ ∈ thick, ∀ τ ∈ thick, ∀ ρ ∈ thick, φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1
  g_prime i : (g i).Prime
  g_modEq_one i : g i ≡ 1 [MOD P.N₁ s * P.d]
  dvd_g_sub_one i : P.Mω s ^ 2 ∣ g i - 1
  g_injective : g.Injective
  g_mem i : ↑(g i) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  norm_piG : piG * star piG = g 0 * g 1
  exists_prime_window : ∀ U ∈ Icc (100 * logB) (2 ^ s), ∃ p, p.Prime ∧ p ≡ 1 [MOD P.Mω s ^ 2] ∧
    log p ∈ Icc U (U + √logB)
```

## `x`

> The scale x = exp(logX) of the data, which store its logarithm logX.

**Abbreviation**

define $x$ as $\mathord{\text{D.logX.exp}}$.

$$
x = \mathord{\text{D.logX.exp}}
$$

**Lean declaration (line 52)**

```lean
abbrev x := D.logX.exp
```

## `x₁`

> The scale x₁ = exp(logX₁) of the data, which store its logarithm logX₁.

**Abbreviation**

define $\mathord{\text{x₁}}$ as $\mathord{\text{D.logX₁.exp}}$.

$$
\mathord{\text{x₁}} = \mathord{\text{D.logX₁.exp}}
$$

**Lean declaration (line 55)**

```lean
abbrev x₁ := D.logX₁.exp
```

## `b`

> The scale b = exp(logB) of the data, which store its logarithm logB.

**Abbreviation**

define $b$ as $\mathord{\text{D.logB.exp}}$.

$$
b = \mathord{\text{D.logB.exp}}
$$

**Lean declaration (line 58)**

```lean
abbrev b := D.logB.exp
```

## `E`

> The field E = K(ζ), ζ a primitive root of unity of order N₁ = 3^c 2^s N₀, for the exponent s
> of the data.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 62)**

```lean
@[reducible] def E := P.E D.s deriving NumberField, CharZero, IsCMField
```

## `Φ`

> The set of infinite places of the field E of the data; it is a group, identified with
> (ℤ/N₁)^× and with Gal(E/K).

**Abbreviation**

define $\Phi$ as $\mathord{\text{InfinitePlace}}\left(\mathord{\text{D.E}}\right)$.

$$
\Phi = \mathord{\text{InfinitePlace}}\left(\mathord{\text{D.E}}\right)
$$

**Lean declaration (line 66)**

```lean
protected abbrev Φ := InfinitePlace D.E
```

## `N₁`

> The natural number N₁ = 3^c 2^s N₀ (`Parameters.N₁`) for the exponent s of the data.

**Abbreviation**

define $\mathord{\text{N₁}}$ as $\mathord{\text{P.N₁}}\left(\mathord{\text{D.s}}\right)$.

$$
\mathord{\text{N₁}} = \mathord{\text{P.N₁}}\left(\mathord{\text{D.s}}\right)
$$

**Lean declaration (line 69)**

```lean
abbrev N₁ := P.N₁ D.s
```

## `f`

> The number of infinite places of the field E attached to the data.

**Abbreviation**

define $f$ as $\mathord{\text{numInfPlaces}}\left(\mathord{\text{D.E}}\right)$.

$$
f = \mathord{\text{numInfPlaces}}\left(\mathord{\text{D.E}}\right)
$$

**Lean declaration (line 72)**

```lean
abbrev f := numInfPlaces D.E
```

## `cycloConductor`

> The natural number N₁d; the field E embeds in the cyclotomic field of that order.

**Abbreviation**

define $\mathord{\text{cycloConductor}}$ as $\mathord{\text{D.N₁}} \cdot \mathord{\text{P.d}}$.

$$
\mathord{\text{cycloConductor}} = \mathord{\text{D.N₁}} \cdot \mathord{\text{P.d}}
$$

**Lean declaration (line 75)**

```lean
protected abbrev cycloConductor := D.N₁ * P.d
```

## `rootDisc`

> The root discriminant of the number field E attached to the data.

**Abbreviation**

define $\mathord{\text{rootDisc}}$ as $\mathord{\text{rootDiscr}}\left(\mathord{\text{D.E}}\right)$.

$$
\mathord{\text{rootDisc}} = \mathord{\text{rootDiscr}}\left(\mathord{\text{D.E}}\right)
$$

**Lean declaration (line 78)**

```lean
abbrev rootDisc := rootDiscr D.E
```

## `k`

> The rank k = r − m + 1 formed from the numbers r and m of the data, as a natural number: (r
> + 1) − m with truncated subtraction.

**Definition**

define $k$ as $\mathord{\text{D.r}} + 1 - \mathord{\text{D.m}}$.

$$
k = \mathord{\text{D.r}} + 1 - \mathord{\text{D.m}}
$$

**Lean declaration (line 82)**

```lean
def k := D.r + 1 - D.m
```

## `t`

> The natural number t = 5r, where r is the rank in the data.

**Definition**

define $t$ as $5 \cdot \mathord{\text{D.r}}$.

$$
t = 5 \cdot \mathord{\text{D.r}}
$$

**Lean declaration (line 85)**

```lean
def t := 5 * D.r
```

## `roundUp`

> The number N₁⌈y/N₁⌉, or 0 if y ≤ 0: the least natural multiple of N₁ that is at least y.

This declaration is shown in the original Lean. Unsupported term ⌈.

**Lean declaration (line 88)**

```lean
def roundUp := D.N₁ * ⌈y / D.N₁⌉₊
```

## `h₂`

> The natural number h₂ = r⁸, with r the rank in the data; it is half of the gap between
> successive weights.

**Definition**

define $\mathord{\text{h₂}}$ as $\mathord{\text{D.r}}^{8}$.

$$
\mathord{\text{h₂}} = \mathord{\text{D.r}}^{8}
$$

**Lean declaration (line 92)**

```lean
def h₂ := D.r ^ 8
```

## `h`

> The gap h = 2h₂, twice the half-gap h₂ = r⁸ of the data.

**Definition**

define $h$ as $2 \cdot \mathord{\text{D.h₂}}$.

$$
h = 2 \cdot \mathord{\text{D.h₂}}
$$

**Lean declaration (line 95)**

```lean
def h := 2 * D.h₂
```

## `reducedHalfGap`

> The natural number h₂ − ⌊(t+1)/2⌋, with h₂ half the gap and truncated subtraction.

**Definition**

define $\mathord{\text{reducedHalfGap}}$ as $\mathord{\text{D.h₂}} - \frac{\mathord{\text{D.t}} + 1}{2}$.

$$
\mathord{\text{reducedHalfGap}} = \mathord{\text{D.h₂}} - \frac{\mathord{\text{D.t}} + 1}{2}
$$

**Lean declaration (line 98)**

```lean
def reducedHalfGap := D.h₂ - (D.t + 1) / 2
```

## `a`

> The number a: the least multiple of N₁ that is at least xb, with x and b scales of the data.

**Definition**

define $a$ as $\mathord{\text{D.roundUp}}\left(\mathord{\text{D.x}} \cdot \mathord{\text{D.b}}\right)$.

$$
a = \mathord{\text{D.roundUp}}\left(\mathord{\text{D.x}} \cdot \mathord{\text{D.b}}\right)
$$

**Lean declaration (line 101)**

```lean
def a := D.roundUp (D.x * D.b)
```

## `b₁`

> The least multiple of N₁ that is at least a/x; it is the weight w₀⁻ (`Data.w` less h₂, at j = 0)
> at thick places.

**Definition**

define $\mathord{\text{b₁}}$ as $\mathord{\text{D.roundUp}}\left(\frac{\mathord{\text{D.a}}}{\mathord{\text{D.x}}}\right)$.

$$
\mathord{\text{b₁}} = \mathord{\text{D.roundUp}}\left(\frac{\mathord{\text{D.a}}}{\mathord{\text{D.x}}}\right)
$$

**Lean declaration (line 105)**

```lean
def b₁ := D.roundUp (D.a / D.x)
```

## `b₂`

> The least multiple of N₁ that is at least a/x₁; the weight w₀⁻ (`Data.w` less h₂, at j = 0) at
> places that are not thick.

**Definition**

define $\mathord{\text{b₂}}$ as $\mathord{\text{D.roundUp}}\left(\frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}}\right)$.

$$
\mathord{\text{b₂}} = \mathord{\text{D.roundUp}}\left(\frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}}\right)
$$

**Lean declaration (line 109)**

```lean
def b₂ := D.roundUp (D.a / D.x₁)
```

## `placeOfInt`

> The infinite place of E named by the class of the integer ν modulo N₁ if ν is prime to N₁,
> and the identity place otherwise.

**Abbreviation**

define $\mathord{\text{placeOfInt}}$ as $\mathord{\text{P.placeOfInt}}\left(\mathord{\text{\_}}, j\right)$ with values of type $\mathord{\text{D.Φ}}$.

$$
\mathord{\text{placeOfInt}} = \mathord{\text{P.placeOfInt}}\left(\mathord{\text{\_}}, j\right)
$$

**Lean declaration (line 113)**

```lean
abbrev placeOfInt : D.Φ := P.placeOfInt _ j
```

## `n`

> The rank n_j = k + j(t + 1).

**Definition**

define $n$ as $\mathord{\text{D.k}} + j \cdot \left(\mathord{\text{D.t}} + 1\right)$.

$$
n = \mathord{\text{D.k}} + j \cdot \left(\mathord{\text{D.t}} + 1\right)
$$

**Lean declaration (line 116)**

```lean
def n := D.k + j * (D.t + 1)
```

## `posRank`

> The natural number k + j − 1, the number of positive basis vectors of W_j.

**Abbreviation**

define $\mathord{\text{posRank}}$ as $\mathord{\text{D.k}} + j - 1$.

$$
\mathord{\text{posRank}} = \mathord{\text{D.k}} + j - 1
$$

**Lean declaration (line 119)**

```lean
abbrev posRank := D.k + j - 1
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{D.g}}\left(j\right).\mathord{\text{Prime}}\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{D.g}}\left(j\right).\mathord{\text{Prime}}\right)
$$

**Lean declaration (line 121)**

```lean
instance : Fact (D.g j).Prime
```

## `gProd`

> The product g = g₀g₁ of the two primes of the data.

**Definition**

define $\mathord{\text{gProd}}$ as $\mathord{\text{D.g}}\left(0\right) \cdot \mathord{\text{D.g}}\left(1, \mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)$.

$$
\mathord{\text{gProd}} = \mathord{\text{D.g}}\left(0\right) \cdot \mathord{\text{D.g}}\left(1, \mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)
$$

**Lean declaration (line 124)**

```lean
def gProd := D.g 0 * D.g 1 deriving NeZero
```

## `tops`

> The tops: the infinite places of E whose class in (ℤ/N₁)^× is congruent to 1 modulo N₀.

**Definition**

define $\mathord{\text{tops}}$ as $\left\{ \tau \;\middle|\; \mathord{\text{P.placeClass}}\left(\mathord{\text{P.N₀.dvd\_mul\_right}}\left(\mathord{\text{\_}}\right), \tau\right) = 1 \right\}$ with values of type $\mathord{\text{Finset}}\left(\mathord{\text{D.Φ}}\right)$.

$$
\mathord{\text{tops}} = \left\{ \tau \;\middle|\; \mathord{\text{P.placeClass}}\left(\mathord{\text{P.N₀.dvd\_mul\_right}}\left(\mathord{\text{\_}}\right), \tau\right) = 1 \right\}
$$

**Lean declaration (line 127)**

```lean
def tops : Finset D.Φ := {τ | P.placeClass (P.N₀.dvd_mul_right _) τ = 1}
```

## `w`

> The weight w_j(σ) = w_j⁻(σ) + h₂ at the infinite place σ, with h₂ half the gap h and
> w_j⁻(σ) = b₁ + jh if σ is thick, b₂ + jh if not.

**Definition**

Given parameter of type $\mathord{\text{D.Φ}}$ $\sigma$, define $w\left(\sigma\right)$ as $\mathord{\text{ite}}\left(\sigma \in \mathord{\text{D.thick}}, \mathord{\text{D.b₁}}, \mathord{\text{D.b₂}}\right) + j \cdot \mathord{\text{D.h}} + \mathord{\text{D.h₂}}$.

$$
w\left(\sigma\right) = \mathord{\text{ite}}\left(\sigma \in \mathord{\text{D.thick}}, \mathord{\text{D.b₁}}, \mathord{\text{D.b₂}}\right) + j \cdot \mathord{\text{D.h}} + \mathord{\text{D.h₂}}
$$

**Lean declaration (line 131)**

```lean
def w (σ : D.Φ) := ite (σ ∈ D.thick) D.b₁ D.b₂ + j * D.h + D.h₂
```

## `nominalWeight`

> The real weight w(σ), equal to a/x if the infinite place σ is thick and to a/x₁ otherwise.

**Definition**

Given parameter of type $\mathord{\text{D.Φ}}$ $\sigma$, define $\mathord{\text{nominalWeight}}\left(\sigma\right)$ as $\frac{\mathord{\text{D.a}}}{\mathord{\text{ite}}\left(\sigma \in \mathord{\text{D.thick}}, \mathord{\text{D.x}}, \mathord{\text{D.x₁}}\right)}$.

$$
\mathord{\text{nominalWeight}}\left(\sigma\right) = \frac{\mathord{\text{D.a}}}{\mathord{\text{ite}}\left(\sigma \in \mathord{\text{D.thick}}, \mathord{\text{D.x}}, \mathord{\text{D.x₁}}\right)}
$$

**Lean declaration (line 134)**

```lean
def nominalWeight (σ : D.Φ) := D.a / ite (σ ∈ D.thick) D.x D.x₁
```

## `primeSum`

> For real y and a place σ, the sum over 1 ≤ ν ≤ a of Λ(ν)(1 − (ν/d))·max(y/ν − w(−ν·σ), 0), with
> w = `Data.nominalWeight`.

This declaration is shown in the original Lean. Unsupported symbol ⁺.

**Lean declaration (line 138)**

```lean
def primeSum σ := ∑ ν ∈ .Icc 1 D.a,
  lambdaClass P.d 1 ν * (y / ν - D.nominalWeight (D.placeOfInt (-ν) * σ))⁺
```

## `budget`

> The error budget f·a·(log b)³, with f the number of infinite places of E, b a scale of the
> data and a = `Data.a`.

**Abbreviation**

define $\mathord{\text{budget}}$ as $\mathord{\text{D.f}} \cdot \mathord{\text{D.a}} \cdot \mathord{\text{D.logB}}^{3}$.

$$
\mathord{\text{budget}} = \mathord{\text{D.f}} \cdot \mathord{\text{D.a}} \cdot \mathord{\text{D.logB}}^{3}
$$

**Lean declaration (line 143)**

```lean
abbrev budget := D.f * D.a * D.logB ^ 3
```

## `jetSize`

> For a natural number j, the real number log j! − j·log(Ω/g), with Ω = `Parameters.bigOmega` and
> g = g₀g₁.

**Definition**

define $\mathord{\text{jetSize}}$ as $\mathord{\text{log}}\left(\mathord{\text{Nat.factorial}}\left(j\right)\right) - j \cdot \frac{\mathord{\text{P.bigOmega}}\left(\mathord{\text{D.s}}\right)}{\mathord{\text{D.gProd}}}.\mathord{\text{log}}$.

$$
\mathord{\text{jetSize}} = \mathord{\text{log}}\left(\mathord{\text{Nat.factorial}}\left(j\right)\right) - j \cdot \frac{\mathord{\text{P.bigOmega}}\left(\mathord{\text{D.s}}\right)}{\mathord{\text{D.gProd}}}.\mathord{\text{log}}
$$

**Lean declaration (line 147)**

```lean
def jetSize := log (Nat.factorial j) - j * (P.bigOmega D.s / D.gProd).log
```

## `dirCost`

> The cost of one direction: the sum over infinite places σ of jetSize(w₀(σ)) − primeSum(w(σ), σ),
> with `Data.jetSize`, `Data.primeSum` and the nominal weight w = `Data.nominalWeight`.

**Definition**

define $\mathord{\text{dirCost}}$ as $\sum_{\sigma} \left(\mathord{\text{D.jetSize}}\left(\mathord{\text{D.w}}\left(0, \sigma\right)\right) - \mathord{\text{D.primeSum}}\left(\mathord{\text{D.nominalWeight}}\left(\sigma\right), \sigma\right)\right)$.

$$
\mathord{\text{dirCost}} = \sum_{\sigma} \left(\mathord{\text{D.jetSize}}\left(\mathord{\text{D.w}}\left(0, \sigma\right)\right) - \mathord{\text{D.primeSum}}\left(\mathord{\text{D.nominalWeight}}\left(\sigma\right), \sigma\right)\right)
$$

**Lean declaration (line 151)**

```lean
def dirCost := ∑ σ, (D.jetSize (D.w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
```

## Lean context

```lean
noncomputable section

open Set NumberField Real

namespace Data

variable {P} (D : Data P) (y : ℝ) (j)
```
