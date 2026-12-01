# Mathematical notes on `StickelbergerInteger.lean`

Source file `src/Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Voronoi's congruence for twisted power sums and trivial zeros of Dirichlet
> L-functions. The form here is twisted by a possibly imprimitive character and stated for power sums.
> One non-zero integer with an explicit size bound is divisible by the Stickelberger elements for all
> primes, characters ψ with ψ(−1) = −(−1)^e, and coefficient rings. Source: K. Ireland, M. Rosen, A
> Classical Introduction to Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M.
> Eberl, Kummer's congruence, Archive of Formal Proofs 2024.
> 
> This file: Twisted Voronoi congruence, trivial zeros, one bounded integer divisible by all
> Stickelberger elements.

## `Nat.ModEq.coprime_of_modEq_one`

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 15)**

```lean
lemma Nat.ModEq.coprime_of_modEq_one {a b} (h : a ≡ 1 [MOD b]) : a.Coprime b := by simpa using
  h.gcd_eq
```

## `smul_bernoulli_mem_lifts`

**Lemma**

For any parameter $n$, $\left(\left(n + 1\right)! \cdot N^{n}\right) \cdot \mathord{\text{Polynomial.bernoulli}}\left(n\right)$ belongs to $\mathord{\text{liftsRing}}\left(\mathord{\text{algebraMap}}\left(\mathbb{Z}, \mathbb{Q}\right)\right).\mathord{\text{comap}}\left(\left(C\left(\mathord{\text{N.cast}}^{-1}\right) \cdot X\right).\mathord{\text{compRingHom}}\right)$.

$$
\begin{gathered}
\forall\, n, \\
\left(\left(n + 1\right)! \cdot N^{n}\right) \cdot \mathord{\text{Polynomial.bernoulli}}\left(n\right) \in \mathord{\text{liftsRing}}\left(\mathord{\text{algebraMap}}\left(\mathbb{Z}, \mathbb{Q}\right)\right).\mathord{\text{comap}}\left(\left(C\left(\mathord{\text{N.cast}}^{-1}\right) \cdot X\right).\mathord{\text{compRingHom}}\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma smul_bernoulli_mem_lifts n : ((n + 1)! * N ^ n) • Polynomial.bernoulli n ∈
  (liftsRing (algebraMap ℤ ℚ)).comap (C N.cast⁻¹ * X).compRingHom
```

## `IsStickelbergerBound`

> Each prime l has some c ≡ 1 mod N, l ∤ c, with (c^e − 1)(c^{e+1} − 1) ∣ X; and for every c ≡
> 1 mod N and character ψ mod N into a characteristic zero domain O with (−1)^eψ(−1) = −1, one
> w in O has (c^{e+1} − 1)X ≡ 2w∑_{0≤a<Nm} ⌊ca/(Nm)⌋a^eψ(a) mod m for all m ≥ 1 prime to c.

This declaration is shown in the original Lean. Expected ), found ≡.

**Lean declaration (line 31)**

```lean
def IsStickelbergerBound X := (∀ l, Nat.Prime l → ∃ c, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) *
  (c ^ (e + 1) - 1) ∣ X) ∧ ∀ c, c ≡ 1 [MOD N] → ∀ O [CommRing.{0} O] [IsDomain O] [CharZero O] (ψ :
  DirichletCharacter O N), ψ (-1) = -(-1) ^ e → ∃ w, ∀ m [NeZero m], m.Coprime c → ↑m ∣
  (c ^ (e + 1) - 1) * X - 2 * w * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * ψ a)
```

## `LFunction_neg_nat_eq_zero_iff`

> Trivial zeros: for a complex Dirichlet character χ mod N, not necessarily primitive, and e ≥
> 1, L(χ, −e) = 0 exactly when χ(−1) = (−1)^e.
> 
> Known result: Voronoi's congruence for twisted power sums; trivial zeros of Dirichlet
> L-functions.

**Lemma**

For any complex-valued Dirichlet character modulo $N$ $\chi$, assuming $e$ does not equal $0$ (denoted by $\mathord{\text{he}}$), the Dirichlet L-value $L\left(-e, \chi\right)$ is zero if and only if $\chi\left(-1\right)$ equals $\left(-1\right)^{e}$.

$$
\begin{gathered}
\forall\, \chi : \mathord{\text{DirichletCharacter}}\left(\mathbb{C}, N\right),\; \mathord{\text{he}} : e \ne 0, \\
L\left(-e, \chi\right) = 0 \iff \chi\left(-1\right) = \left(-1\right)^{e}
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma LFunction_neg_nat_eq_zero_iff (χ : DirichletCharacter ℂ N) (he : e ≠ 0) :
    χ.LFunction (-e) = 0 ↔ χ (-1) = (-1) ^ e
```

## `voronoi_congruence`

> Voronoi's congruence, twisted by a Dirichlet character χ mod N: for f = Nm and c ≡ 1 mod N
> prime to m, (c^{e+1} − 1)∑ χ(t)t^{e+1} ≡ (e+1)c^e f ∑ ⌊ct/f⌋t^e χ(t) mod f², both sums over
> 0 ≤ t < f.
> 
> Known result: Voronoi's congruence for twisted power sums; trivial zeros of Dirichlet
> L-functions.

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 58)**

```lean
lemma voronoi_congruence {O} [CommRing O] (χ : DirichletCharacter O N) {f m c} [NeZero f] (h : f = N
  * m) (hc : m.Coprime c) (h₁ : c ≡ 1 [MOD N]) : (f : O) ^ 2 ∣ (c ^ (e + 1) - 1) * ∑ t, χ (@val f t)
  * t.val ^ (e + 1) - (e + 1) * c ^ e * f * ∑ t, ↑(c * @val f t / f) * (χ t.val * t.val ^ e) := by
  rw [sub_one_mul, mul_sum, sub_sub, dvd_sub_comm, ← Equiv.sum_comp (unitOfCoprime c (h ▸
    h₁.coprime_of_modEq_one.mul_right hc.symm)).mulLeft, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact dvd_sum fun t _ ↦ .trans ⟨_, mul_pow _ (-↑(c * t.val / f)) 2⟩
    ((sq_dvd_add_pow_sub_sub _ ↑(c * t.val) (e + 1)).trans ⟨_, by
    simp [val_mul, (c * _).mod_def, mul_div_le, h, (natCast_eq_natCast_iff ..).2 h₁]; ring⟩)
```

## `exists_isStickelbergerBound`

> For N, e ≥ 1 there is an integer 1 ≤ X ≤ 2^{(N+e+3)^6} with the property `IsStickelbergerBound`
> N e X.

**Lemma**

assuming $e$ does not equal $0$ (denoted by $\mathord{\text{he}}$), There exists parameter $X$ such that $X$ does not equal $0$ and ($X$ is less than or equal to $2^{\left(N + e + 3\right)^{6}}$ and $\mathord{\text{IsStickelbergerBound}}\left(N, e, X\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{he}} : e \ne 0, \\
\exists\, X,\quad X \ne 0 \land X \le 2^{\left(N + e + 3\right)^{6}} \land \mathord{\text{IsStickelbergerBound}}\left(N, e, X\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma exists_isStickelbergerBound (he : e ≠ 0) : ∃ X ≠ 0, X ≤ 2 ^ (N + e + 3) ^ 6 ∧
  IsStickelbergerBound N e X
```

## Lean context

```lean
open Finset DirichletCharacter Matrix Nat Polynomial Complex NeZero ZMod Real

variable (N e : ℕ) [NeZero N]

attribute [local grind =] neg_one_pow_eq_ite Even.eval_neg Odd.eval_neg

omit [NeZero N] in
```
