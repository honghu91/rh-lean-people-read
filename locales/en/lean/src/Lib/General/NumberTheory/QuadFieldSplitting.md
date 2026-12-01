# Mathematical notes on `QuadFieldSplitting.lean`

Source file `src/Lib/General/NumberTheory/QuadFieldSplitting.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Primes and residue degrees, Frobenius on quadratic integers, lifting the exponent at 2.
> Decomposition of rational primes in Q(√-d) by the Legendre symbol.

## `FinPlace.exists_natCast_mem`

**Lemma**

There exists parameter of type $\mathord{\text{FinPlace}}\left(F\right)$ $w$ such that $\uparrow p$ belongs to $\mathord{\text{w.1}}$.

$$
\exists\, w : \mathord{\text{FinPlace}}\left(F\right),\quad \uparrow p \in \mathord{\text{w.1}}
$$

**Lean declaration (line 15)**

```lean
lemma FinPlace.exists_natCast_mem : ∃ w : FinPlace F, ↑p ∈ w.1
```

## `FinPlace.charP_quotient`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 21)**

```lean
lemma FinPlace.charP_quotient (h : ↑p ∈ w.1) : CharP (_ ⧸ w.1) p :=
  .of_eq_zero hp.1 (eq_zero_iff_mem.2 h)
```

## `FinPlace.natCast_mem_iff_dvd`

**Lemma**

For any parameter $n$, assuming $\uparrow p$ belongs to $\mathord{\text{w.1}}$ (denoted by $h$), $\uparrow n$ belongs to $\mathord{\text{w.1}}$ if and only if $p$ divides $n$.

$$
\begin{gathered}
\forall\, h : \uparrow p \in \mathord{\text{w.1}},\; n, \\
\uparrow n \in \mathord{\text{w.1}} \iff p \mid n
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
protected lemma FinPlace.natCast_mem_iff_dvd (h : ↑p ∈ w.1) {n} :
    ↑n ∈ w.1 ↔ p ∣ n
```

## `FinPlace.exists_q_eq_pow`

> For a finite place w of a number field F above the prime p there is f with Nw = p^f, such
> that x^{pⁿ} ≡ x mod w holds for all integers x of F if and only if f divides n.

**Lemma**

assuming $\uparrow p$ belongs to $\mathord{\text{w.1}}$ (denoted by $h$), There exists parameter $f$ such that $\mathord{\text{w.q}}$ equals $p^{f}$ and (For any parameter $n$, $f$ divides $n$ if and only if (For any parameter $x$, $\mathord{\text{Ideal.Quotient.mk}}\left(\mathord{\text{w.1}}, x\right)^{p^{n}}$ equals $\mathord{\text{Ideal.Quotient.mk}}\left(\mathord{\text{\_}}, x\right)$)).

$$
\begin{gathered}
\forall\, h : \uparrow p \in \mathord{\text{w.1}}, \\
\exists\, f,\quad \mathord{\text{w.q}} = p^{f} \land \left(\forall\, n,\quad f \mid n \iff \left(\forall\, x,\quad \mathord{\text{Ideal.Quotient.mk}}\left(\mathord{\text{w.1}}, x\right)^{p^{n}} = \mathord{\text{Ideal.Quotient.mk}}\left(\mathord{\text{\_}}, x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma FinPlace.exists_q_eq_pow (h : ↑p ∈ w.1) : ∃ f, w.q = p ^ f ∧ ∀ n, f ∣ n ↔ ∀ x,
  Ideal.Quotient.mk w.1 x ^ p ^ n = Ideal.Quotient.mk _ x
```

## `QuadField.map_sqrtNegDInt_sq`

**Lemma**

$\varphi\left(\mathord{\text{sqrtNegDInt}}\left(d\right)\right)^{2}$ equals $-d$.

$$
\varphi\left(\mathord{\text{sqrtNegDInt}}\left(d\right)\right)^{2} = -d
$$

**Lean declaration (line 36)**

```lean
lemma QuadField.map_sqrtNegDInt_sq :
  φ (sqrtNegDInt d) ^ 2 = -d
```

## `QuadField.chiK_two`

> For a prime d ≡ 7 mod 8, χ_K(p) = 1 when p = 2: the Legendre symbol (2/d) is 1, that is, 2
> splits in K = ℚ(√−d).

**Lemma**

if $p$ equals $2$, then $\mathord{\text{chiK}}\left(d, p\right)$ equals $1$.

$$
\begin{gathered}
p = 2\;\Longrightarrow \\
\mathord{\text{chiK}}\left(d, p\right) = 1
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma QuadField.chiK_two : p = 2 →
  chiK d p = 1
```

## `QuadField.legendreSym_eq_pow_of_sq_eq_neg`

**Lemma**

For any parameter of type $R$ $x$, assuming $p$ does not equal $2$ (denoted by $\mathord{\text{h2}}$) and $x^{2}$ equals $-d$ (denoted by $e$), $\mathord{\text{chiK}}\left(d, p\right)$ equals $x^{p - 1}$.

$$
\begin{gathered}
\forall\, \mathord{\text{h2}} : p \ne 2,\; x : R,\; e : x^{2} = -d, \\
\mathord{\text{chiK}}\left(d, p\right) = x^{p - 1}
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma QuadField.legendreSym_eq_pow_of_sq_eq_neg (h2 : p ≠ 2) {x : R} (e : x ^ 2 = -d) : chiK d p =
  x ^ (p - 1)
```

## `QuadField.eq_map_c₀_pow_iff`

> Let d be a prime ≡ 7 mod 8, p an odd prime, φ : 𝓞_K → R a ring map to characteristic p, ε =
> (1 + √−d)/2. Then x = φ(ε)^{p^n} if and only if 2x − 1 = (p/d)^n (2φ(ε) − 1).

**Lemma**

For any parameter $n$, $x$, $x$ equals $\varphi\left(\mathord{\text{c₀}}\left(d\right)\right)^{p^{n}}$ if and only if $2 \cdot x - 1$ equals $\mathord{\text{chiK}}\left(d, p\right)^{n} \cdot \varphi\left(\mathord{\text{sqrtNegDInt}}\left(d\right)\right)$.

$$
\begin{gathered}
\forall\, n, x, \\
x = \varphi\left(\mathord{\text{c₀}}\left(d\right)\right)^{p^{n}} \iff 2 \cdot x - 1 = \mathord{\text{chiK}}\left(d, p\right)^{n} \cdot \varphi\left(\mathord{\text{sqrtNegDInt}}\left(d\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma QuadField.eq_map_c₀_pow_iff n x : x = φ (c₀ d) ^ p ^ n ↔ 2 * x - 1 =
  chiK d p ^ n * φ (sqrtNegDInt d)
```

## `primeNorm`

> The number q: p² if (p/d) = −1, and p otherwise.

**Abbreviation**

Given natural number $d$, $p$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right)$ is available, define $\mathord{\text{primeNorm}}\left(d, p\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{chiK}}\left(d, p\right) = -1, p^{2}, p\right)$.

$$
\mathord{\text{primeNorm}}\left(d, p\right) = \mathord{\text{ite}}\left(\mathord{\text{chiK}}\left(d, p\right) = -1, p^{2}, p\right)
$$

**Lean declaration (line 63)**

```lean
abbrev primeNorm (d p : ℕ) [Fact d.Prime] := ite (chiK d p = -1) (p ^ 2) p
```

## `nonsplitWeight`

> The number ρ_p: 1/(p² − 1) if (p/d) = −1, 1/(2(p − 1)) if p = d, and 1/(p − 1) otherwise.

**Definition**

Given natural number $d$, $p$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right)$ is available, define $\mathord{\text{nonsplitWeight}}\left(d, p\right)$ as $\frac{\frac{1 + \mathord{\text{chiK}}\left(d, p\right)^{2}}{2}}{\mathord{\text{primeNorm}}\left(d, p\right) - 1}$ with values of type $\mathbb{R}$.

$$
\mathord{\text{nonsplitWeight}}\left(d, p\right) = \frac{\frac{1 + \mathord{\text{chiK}}\left(d, p\right)^{2}}{2}}{\mathord{\text{primeNorm}}\left(d, p\right) - 1}
$$

**Lean declaration (line 66)**

```lean
noncomputable def nonsplitWeight (d p : ℕ) [Fact d.Prime] : ℝ :=
  (1 + chiK d p ^ 2) / 2 / (primeNorm d p - 1)
```

## `chiK_cases`

**Lemma**

For any natural number $d$, $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right)$ is available, ($p$ equals $d$ and $\mathord{\text{chiK}}\left(d, p\right)$ equals $0$) or ($p$ does not equal $d$ and ($\mathord{\text{chiK}}\left(d, p\right)$ equals $1$ or $\mathord{\text{chiK}}\left(d, p\right)$ equals $-1$)).

$$
\begin{gathered}
\forall\, d, p\in \mathbb{N},\; \left[\mathord{\text{hp}} : \mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \left[\mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right)\right], \\
p = d \land \mathord{\text{chiK}}\left(d, p\right) = 0 \lor p \ne d \land \left(\mathord{\text{chiK}}\left(d, p\right) = 1 \lor \mathord{\text{chiK}}\left(d, p\right) = -1\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma chiK_cases (d p : ℕ) [hp : Fact p.Prime] [Fact d.Prime] :
    p = d ∧ chiK d p = 0 ∨ p ≠ d ∧ (chiK d p = 1 ∨ chiK d p = -1)
```

## `two_pow_dvd_or_of_pow_eq_one`

> If q is an integer, o is a nonzero natural number and q^o ≡ 1 mod 2^(s+1), then 2^s divides
> (q − 1)o or (q + 1)o.

**Lemma**

assuming $0$ is less than $o$ (denoted by $\mathord{\text{ho}}$) and $\left(q : \mathord{\text{ZMod}}\left(2^{s + 1}\right)\right)^{o}$ equals $1$ (denoted by $h$), $2^{s}$ divides $\left(q - 1\right) \cdot o$ or $2^{s}$ divides $\left(q + 1\right) \cdot o$.

$$
\begin{gathered}
\forall\, \mathord{\text{ho}} : 0 < o,\; h : \left(q : \mathord{\text{ZMod}}\left(2^{s + 1}\right)\right)^{o} = 1, \\
2^{s} \mid \left(q - 1\right) \cdot o \lor 2^{s} \mid \left(q + 1\right) \cdot o
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma two_pow_dvd_or_of_pow_eq_one (ho : 0 < o) (h : (q : ZMod (2 ^ (s + 1))) ^ o = 1) :
    2 ^ s ∣ (q - 1) * o ∨ 2 ^ s ∣ (q + 1) * o
```

## `two_pow_le_of_pow_eq_one`

> If q is an integer with |q| > 1, o is a nonzero natural number and q^o ≡ 1 mod 2^(s+1), then
> 2^s ≤ (|q| + 1)·o.

**Lemma**

For any parameter $o$, $s$, assuming $1$ is less than $\mathord{\text{q.natAbs}}$ (denoted by $\mathord{\text{h1}}$) and $0$ is less than $o$ (denoted by $\mathord{\text{ho}}$) and $\left(q : \mathord{\text{ZMod}}\left(2^{s + 1}\right)\right)^{o}$ equals $1$ (denoted by $h$), $2^{s}$ is less than or equal to $\left(\mathord{\text{q.natAbs}} + 1\right) \cdot o$.

$$
\begin{gathered}
\forall\, \mathord{\text{h1}} : 1 < \mathord{\text{q.natAbs}},\; o, s,\; \mathord{\text{ho}} : 0 < o,\; h : \left(q : \mathord{\text{ZMod}}\left(2^{s + 1}\right)\right)^{o} = 1, \\
2^{s} \le \left(\mathord{\text{q.natAbs}} + 1\right) \cdot o
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma two_pow_le_of_pow_eq_one (h1 : 1 < q.natAbs) {o s} (ho : 0 < o) (h : (q : ZMod (2 ^ (s + 1)))
  ^ o = 1) : 2 ^ s ≤ (q.natAbs + 1) * o
```

## `QuadField.q_eq_iff_legendreSym_ne_neg_one`

> Let d be a prime ≡ 7 mod 8 and w a prime of K = ℚ(√−d) above the rational prime p. Then w
> has absolute norm p if and only if the Legendre symbol (p/d) is not −1.

**Lemma**

assuming $\uparrow p$ belongs to $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hw}}$) and an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, $\mathord{\text{w.q}}$ equals $p$ if and only if $\mathord{\text{chiK}}\left(d, p\right)$ does not equal $-1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \uparrow p \in \mathord{\text{w.1}},\; \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right], \\
\mathord{\text{w.q}} = p \iff \mathord{\text{chiK}}\left(d, p\right) \ne -1
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma QuadField.q_eq_iff_legendreSym_ne_neg_one (hw : ↑p ∈ w.1) [PrimeSevenModEight d] : w.q = p ↔
  chiK d p ≠ -1
```

## `QuadField.prime_inert_or_eq_mul`

> Let d ≡ 3 mod 4 and let w lie above the prime p in K = ℚ(√−d). For some J the primes above p
> are w and J, and either J = w, Nw = p², or Nw = NJ = p, (p) = wJ.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 108)**

```lean
lemma QuadField.prime_inert_or_eq_mul (hw : ↑p ∈ w.1) : ∃ J, (∀ u, ↑p ∈ u.1 ↔ u = w ∨ u = J) ∧
    (w = J ∧ w.q = p ^ 2 ∨ w.q = p ∧ J.q = p ∧ span {↑p} = w.1 * J.1) :=
    (dvd_span_singleton.2 hw).elim fun J _ ↦ by by_cases J = ⊤
  <;> (have := by simpa [*, ← Nat.cast_mul, sq p ▸ hp.1.mul_eq_prime_sq_iff, w.2.1]
    using absNorm_span_eq_mul_star d p) <;> [use w; use (ofPrime (irreducible_of_irreducible_absNorm
  (this.2 ▸ hp.1)).prime)] <;> generalize_proofs <;> simp_all [← dvd_span_singleton, prime, ofPrime,
  sq, Prime.dvd_mul, prime_dvd_prime_iff_eq, IsDedekindDomain.HeightOneSpectrum.ext_iff]
```

## Lean context

```lean
open Ideal FiniteField Int NumberField ZMod legendreSym Ideal.Quotient
  IsDedekindDomain.HeightOneSpectrum

variable {F} [Field F] [NumberField F] {d p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p]
  [PrimeSevenModEight d] (h2 : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (w : FinPlace F)

variable (F p) in

attribute [local instance] Quotient.field

attribute [local instance] ZMod.algebra

omit [Fact p.Prime] in

include h2 in

variable {q : ℤ} {o s d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))
```
