# Mathematical notes on `AdicRingHomExt.lean`

Source file `src/Lib/General/Algebra/AdicRingHomExt.lean`

Declarations identified: 30.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Absolutely integrally closed rings: definition and permanence; Frobenius ring map. Normed
> fields over Q_p; elementary lemmas on adic separation and completeness. Ring maps to p-adically
> separated rings agree if they agree on dense elements.

## `frobPow`

> The ring endomorphism x ↦ x^(p^f) of a commutative ring B in which the prime p is zero.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 12)**

```lean
@[simps! -fullyApplied] def frobPow {p B} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0)
    (f : ℕ) : B →+* B := .mk' (powMonoidHom (p ^ f)) (by simp [add_pow_prime_pow_eq Fact.out, *])
```

## `IsAIC`

> A is absolutely integrally closed: every monic polynomial over A of positive degree has a
> root in A.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 17)**

```lean
class IsAIC A [CommRing A] where exists_root P : Monic P → 0 < P.natDegree → ∃ x : A, P.IsRoot x
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available, provide an instance of $\mathord{\text{IsAIC}}\left(K\right)$.

$$
\mathord{\text{IsAIC}}\left(K\right)
$$

**Lean declaration (line 21)**

```lean
instance [IsAlgClosed K] : IsAIC K
```

## `isAlgClosed`

**Lemma**

For any parameter of type $\mathord{\text{IsAIC}}\left(K\right)$ $h$, $\mathord{\text{IsAlgClosed}}\left(K\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsAIC}}\left(K\right), \\
\mathord{\text{IsAlgClosed}}\left(K\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma isAlgClosed (h : IsAIC K) : IsAlgClosed K
```

## `exists_eval₂_eq_zero`

**Lemma**

For any parameter of type $B \mathbin{\text{→+*}} A$ $f$, parameter of type $\mathord{\text{Monic}}\left(P\right)$ $\mathord{\text{hP}}$, if $0$ is less than $\mathord{\text{P.natDegree}}$, then There exists parameter $x$ such that $\mathord{\text{P.eval₂}}\left(f, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, f : B \mathbin{\text{→+*}} A,\; \mathord{\text{hP}} : \mathord{\text{Monic}}\left(P\right), \\
0 < \mathord{\text{P.natDegree}}\;\Longrightarrow \\
\exists\, x,\quad \mathord{\text{P.eval₂}}\left(f, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma exists_eval₂_eq_zero (f : B →+* A) (hP : Monic P) : 0 < P.natDegree → ∃ x,
  P.eval₂ f x = 0
```

## `of_isIntegrallyClosedIn`

**Lemma**

For any parameter $A$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{IsAIC}}\left(A\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(B, A\right)$ is available and an instance of $\mathord{\text{IsIntegrallyClosedIn}}\left(B, A\right)$ is available, $\mathord{\text{IsAIC}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[h : \mathord{\text{IsAIC}}\left(A\right)\right],\; \left[\mathord{\text{Algebra}}\left(B, A\right)\right],\; \left[i : \mathord{\text{IsIntegrallyClosedIn}}\left(B, A\right)\right], \\
\mathord{\text{IsAIC}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma of_isIntegrallyClosedIn A [CommRing A] [h : IsAIC A] [Algebra B A] [i :
  IsIntegrallyClosedIn B A] : IsAIC B
```

## `exists_root_of_coeffs_subset_range`

**Lemma**

if $\uparrow \mathord{\text{P.coeffs}}$ is contained in $\mathord{\text{Set.range}}\left(f\right)$ and $\mathord{\text{P.Monic}}$ holds and $0$ is less than $\mathord{\text{P.natDegree}}$, then There exists parameter $x$ such that $\mathord{\text{P.IsRoot}}\left(x\right)$ holds.

$$
\begin{gathered}
\uparrow \mathord{\text{P.coeffs}} \subseteq \mathord{\text{Set.range}}\left(f\right)\;\Longrightarrow \\
\mathord{\text{P.Monic}}\;\Longrightarrow \\
0 < \mathord{\text{P.natDegree}}\;\Longrightarrow \\
\exists\, x,\quad \mathord{\text{P.IsRoot}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma exists_root_of_coeffs_subset_range : ↑P.coeffs ⊆ Set.range f → P.Monic → 0 < P.natDegree →
  ∃ x, P.IsRoot x
```

## `exists_pow_eq`

**Lemma**

For any parameter $n$, parameter $a$, assuming $n$ is nonzero, There exists parameter of type $A$ $x$ such that $x^{n}$ equals $a$.

$$
\begin{gathered}
\forall\, n,\; \left[q : n\ne 0\right],\; a, \\
\exists\, x : A,\quad x^{n} = a
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma exists_pow_eq n [q : NeZero n] a : ∃ x : A, x ^ n = a
```

## `exists_pow_sub_mul_eq`

> In a nonzero absolutely integrally closed ring A, for n > 1 and any c, b in A, the equation
> x^n − cx = b has a solution x in A.

**Lemma**

For any parameter $n$, parameter $c$, $b$, assuming an instance of $\mathord{\text{Nontrivial}}\left(A\right)$ is available and an instance of $\mathord{\text{Fact}}\left(1 < n\right)$ is available, There exists parameter of type $A$ $x$ such that $x^{n} - c \cdot x$ equals $b$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nontrivial}}\left(A\right)\right],\; n,\; \left[q : \mathord{\text{Fact}}\left(1 < n\right)\right],\; c, b, \\
\exists\, x : A,\quad x^{n} - c \cdot x = b
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma exists_pow_sub_mul_eq [Nontrivial A] n [q : Fact (1 < n)] c b : ∃ x : A, x ^ n - c * x = b
```

## `of_surjective`

**Lemma**

For any parameter of type $\Uparrow f.\mathord{\text{Surjective}}$ $s$, $\mathord{\text{IsAIC}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, s : \Uparrow f.\mathord{\text{Surjective}}, \\
\mathord{\text{IsAIC}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma of_surjective (s : (⇑f).Surjective) : IsAIC B
```

## `of_isLocalization`

> If every monic polynomial of positive degree over A has a root in A, the same holds for the
> localisation B of A at any submonoid S.

**Lemma**

For any parameter of type $\mathord{\text{Submonoid}}\left(A\right)$ $S$, assuming an instance of $\mathord{\text{Algebra}}\left(A, B\right)$ is available and an instance of $\mathord{\text{IsLocalization}}\left(S, B\right)$ is available, $\mathord{\text{IsAIC}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Submonoid}}\left(A\right),\; \left[\mathord{\text{Algebra}}\left(A, B\right)\right],\; \left[\mathord{\text{IsLocalization}}\left(S, B\right)\right], \\
\mathord{\text{IsAIC}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma of_isLocalization (S : Submonoid A) [Algebra A B] [IsLocalization S B] : IsAIC B
```

## `exists_root_map_eq`

> Let A be absolutely integrally closed, f: A → B a ring map to a domain, and P a monic
> polynomial over A. Every root x in B of the image of P is f(a) for some root a of P in A.

**Lemma**

For any parameter $x$, $P$, parameter of type $\mathord{\text{Monic}}\left(P\right)$ $\mathord{\text{hP}}$, if $\mathord{\text{P.eval₂}}\left(f, x\right)$ equals $0$, then There exists parameter $a$ such that $\mathord{\text{P.IsRoot}}\left(a\right)$ holds and $f\left(a\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, P,\; \mathord{\text{hP}} : \mathord{\text{Monic}}\left(P\right), \\
\mathord{\text{P.eval₂}}\left(f, x\right) = 0\;\Longrightarrow \\
\exists\, a,\quad \mathord{\text{P.IsRoot}}\left(a\right) \land f\left(a\right) = x
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma exists_root_map_eq {x P} (hP : Monic P) : P.eval₂ f x = 0 → ∃ a, P.IsRoot a ∧ f a = x
```

## `mem_range_of_isIntegralElem`

> If A is absolutely integrally closed and f: A → B is a ring map to a domain, every element
> of B integral over A lies in f(A).

**Lemma**

For any parameter $x$, if $\mathord{\text{f.IsIntegralElem}}\left(x\right)$ holds, then $x$ belongs to $\mathord{\text{f.range}}$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{f.IsIntegralElem}}\left(x\right)\;\Longrightarrow \\
x \in \mathord{\text{f.range}}
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma mem_range_of_isIntegralElem {x} : f.IsIntegralElem x → x ∈ f.range
```

## `ThePrime`

> The statement that p is prime, as a class that fixes the prime p in scope.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 75)**

```lean
class ThePrime (p : outParam ℕ) extends Fact p.Prime
```

## `PadicField`

> A normed field F that is a normed algebra over Q_p, not necessarily complete; the prime p is
> read off from F.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 79)**

```lean
class PadicField F (p : outParam ℕ) [Fact p.Prime] [NormedField F] extends NormedAlgebra ℚ_[p] F
```

## `PadicIso`

> For a prime ℓ, a choice of ring isomorphism ιℓ from ℂ to the algebraic closure of Q_ℓ.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 82)**

```lean
class PadicIso (ℓ : outParam ℕ) [Fact ℓ.Prime] where ιℓ : ℂ ≃+* PadicAlgCl ℓ
```

## `PadicPlace`

> A p-adic place of ℂ: a choice of ring homomorphism ιₚ from ℂ to C_p.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 87)**

```lean
class PadicPlace (p : outParam ℕ) [Fact p.Prime] where ιₚ : ℂ →+* ℂ_[p]
```

## `Instance 2`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 94)**

```lean
noncomputable instance : PadicField ℂ_[p] p where
```

## `Instance 3`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 96)**

```lean
noncomputable instance : PadicField (PadicAlgCl p) p where
```

## `norm_p_eq_inv`

**Lemma**

$\left\lVert \left(p : F\right) \right\rVert$ equals $\left(\uparrow p\right)^{-1}$.

$$
\left\lVert \left(p : F\right) \right\rVert = \left(\uparrow p\right)^{-1}
$$

**Lean declaration (line 98)**

```lean
lemma norm_p_eq_inv : ‖(p : F)‖ = (↑p)⁻¹
```

## `norm_p_lt_one`

**Lemma**

$\left\lVert \left(p : F\right) \right\rVert$ is less than $1$.

$$
\left\lVert \left(p : F\right) \right\rVert < 1
$$

**Lean declaration (line 100)**

```lean
lemma norm_p_lt_one : ‖(p : F)‖ < 1
```

## `Nat.Coprime.norm_natCast_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{p.Coprime}}\left(n\right)$ $h$, parameter $F$, assuming an instance of $\mathord{\text{NormedField}}\left(F\right)$ is available and an instance of $\mathord{\text{PadicField}}\left(F, p\right)$ is available, $\left\lVert \left(n : F\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{p.Coprime}}\left(n\right),\; F,\; \left[\mathord{\text{NormedField}}\left(F\right)\right],\; \left[\mathord{\text{PadicField}}\left(F, p\right)\right], \\
\left\lVert \left(n : F\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma Nat.Coprime.norm_natCast_eq_one (h : p.Coprime n) F [NormedField F] [PadicField F p] :
    ‖(n : F)‖ = 1
```

## `pow_dvd_of_map`

> Let T be a map between commutative rings R and S with T(πa) = ϖT(a) for all a, ϖ a
> non-zero-divisor, and ϖ ∣ T(a) implying π ∣ a. Then ϖ^n ∣ T(x) implies π^n ∣ x.

**Lemma**

For any parameter $\mathord{\text{ϖ}}$, parameter of type $R \to S$ $T$, assuming For any parameter $a$, $T\left(\pi \cdot a\right)$ equals $\mathord{\text{ϖ}} \cdot T\left(a\right)$ (denoted by $\mathord{\text{hT}}$) and $\mathord{\text{ϖ}}$ belongs to $\mathord{\text{nonZeroDivisors}}\left(S\right)$ (denoted by $\mathord{\text{h₀}}$) and For any parameter $a$, if $\mathord{\text{ϖ}}$ divides $T\left(a\right)$, then $\pi$ divides $a$ (denoted by $h$) and $\mathord{\text{ϖ}}^{n}$ divides $T\left(x\right)$ (denoted by $H$), $\pi^{n}$ divides $x$.

$$
\begin{gathered}
\forall\, \mathord{\text{ϖ}},\; T : R \to S,\; \mathord{\text{hT}} : \forall\, a,\quad T\left(\pi \cdot a\right) = \mathord{\text{ϖ}} \cdot T\left(a\right),\; \mathord{\text{h₀}} : \mathord{\text{ϖ}} \in \mathord{\text{nonZeroDivisors}}\left(S\right),\; h : \forall\, a,\quad \mathord{\text{ϖ}} \mid T\left(a\right) \Longrightarrow \pi \mid a,\; H : \mathord{\text{ϖ}}^{n} \mid T\left(x\right), \\
\pi^{n} \mid x
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma pow_dvd_of_map {ϖ} {T : R → S} (hT : ∀ a, T (π * a) = ϖ * T a) (h₀ : ϖ ∈ nonZeroDivisors S)
    (h : ∀ a, ϖ ∣ T a → π ∣ a) (H : ϖ ^ n ∣ T x) : π ^ n ∣ x
```

## `smodEq_span_pow_iff_dvd`

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 112)**

```lean
lemma smodEq_span_pow_iff_dvd : x ≡ y [SMOD (span {π} ^ n • ⊤ : Ideal R)] ↔ π ^ n ∣ x - y := by
  simp [SModEq.sub_mem, span_singleton_pow, mem_span_singleton]
```

## `eq_of_forall_pow_dvd_sub`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 115)**

```lean
lemma eq_of_forall_pow_dvd_sub π [IsHausdorff (span {π}) R] (h : ∀ n, π ^ n ∣ x - y) : x = y :=
  IsHausdorff.eq_iff_smodEq.2 (smodEq_span_pow_iff_dvd.2 <| h ·)
```

## `isUnit_of_dvd_sub`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 118)**

```lean
lemma isUnit_of_dvd_sub [IsAdicComplete (span {π}) R] (u : IsUnit y) (h : π ∣ x - y) : IsUnit x :=
  by simpa [sub_mul] using mem_jacobson_bot.1 (HenselianRing.jac (mem_span_singleton.2 h)) ↑u.unit⁻¹
```

## `isAdicComplete_over_base`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 122)**

```lean
lemma isAdicComplete_over_base [Algebra S R] (h : IsAdicComplete (span {(p : R)}) R) :
  IsAdicComplete (span {(p : S)}) R := (IsAdicComplete.map_algebraMap_iff ..).1 (by simpa)
```

## `shiftDiff`

> For π in R and an R-module N, the map on sequences in N sending (x_j) to (x_j − π x_{j+1}).

**Definition**

Given parameter of type $R$ $\pi$, parameter of type $\mathbb{N} \to N$ $x$, parameter $j$, define $\mathord{\text{shiftDiff}}\left(\pi, x, j\right)$ as $x\left(j\right) - \pi \cdot x\left(j + 1\right)$.

$$
\mathord{\text{shiftDiff}}\left(\pi, x, j\right) = x\left(j\right) - \pi \cdot x\left(j + 1\right)
$$

**Lean declaration (line 126)**

```lean
def shiftDiff (π : R) (x : ℕ → N) j := x j - π • x (j + 1)
```

## `isPrecomplete_of_shiftDiff_surjective`

> If the maps `shiftDiff` attached to x and to y, for the commutative ring R as a module over
> itself, are both surjective, then R is precomplete for the ideal (x,y): every (x,y)-adic
> Cauchy sequence has a limit.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 131)**

```lean
lemma isPrecomplete_of_shiftDiff_surjective (ha : (shiftDiff R x).Surjective) (hb :
  (shiftDiff R y).Surjective) : IsPrecomplete (span {x, y}) R := ⟨by
  simp_intro f hf [SModEq.sub_mem]
  choose u v e using by simpa [span_singleton_pow, ← span_insert, mem_span_pair] using fun n ↦
    sup_pow_add_le_pow_sup_pow (span_insert x _ ▸ hf (Nat.le_add_right (n + n) 2) :)
  obtain ⟨⟨U, rfl⟩, V, rfl⟩ := ha u, hb v
  peel (⟨_, Nat.rec rfl (by grind [shiftDiff, smul_eq_mul, e ·])⟩ :
    ∃ L, ∀ n, L = f (n + n) + -U n * x ^ n + -V n * y ^ n)
  aesop (add simp sub_add_eq_sub_sub, 1% [mul_mem_left, pow_mem_pow])⟩
```

## `ringHom_ext_of_approx`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 141)**

```lean
lemma ringHom_ext_of_approx {p : ℕ} {A R} [CommRing A] [CommRing R] [IsHausdorff (.span
    {(p : R)}) R] {F G : A →+* R} (h : ∀ a n, ∃ b, F b = G b ∧ p.cast ^ n ∣ a - b) : F = G := F.ext
  fun a ↦ eq_of_forall_pow_dvd_sub p (h a · |>.rec fun b ⟨_, c, _⟩ ↦ by simp_all [sub_eq_iff_eq_add,
  dvd_sub])
```

## Lean context

```lean
open IsLocalization Polynomial Ideal Padic

variable {A B K} [CommRing A] [CommRing B] [Field K] [h : IsAIC A] {f : A →+* B} {P : B[X]}

namespace IsAIC

variable [IsDomain B]

end IsAIC

variable {R} (N) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R} {p n : ℕ} [Fact p.Prime] {F}
  [NormedField F] [PadicField F p] {S} [CommRing S]

omit [Fact p.Prime] in
```
