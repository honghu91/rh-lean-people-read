# Mathematical notes on `ZeroFreeTwist.lean`

Source file `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Zero density for quadratic twists by mean values over real characters. This file
> only finds one prime in a given class whose quadratic twists have no zero up to a given height right
> of a line beyond the critical line. The proof uses a three-lines argument and a smoothed mean square
> of Jacobi symbol sums. Source: Jutila, On mean values of Dirichlet polynomials with real characters,
> Acta Arith. 27 (1975) 191-198.
> 
> This file: Some prime in a class has quadratic twists zero-free on a half-strip; three lines.

## `norm_mul_moebius_le_one`

**Lemma**

For any natural number $n$, $\left\lVert \xi\left(n\right) \cdot \mu\left(n\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, n\in \mathbb{N}, \\
\left\lVert \xi\left(n\right) \cdot \mu\left(n\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma norm_mul_moebius_le_one (n : ℕ) : ‖ξ n * μ n‖ ≤ 1
```

## `three_lines_bound_of_LFunction_eq_zero`

> Three lines: for j ≤ 1, some C gives |Γ_j(s)|² ≤ C T^(−2η) whenever χ ≠ 1 is primitive mod q
> ≤ T² of parity j, L(s, χ) = 0, 1/2 + 9η ≤ re s ≤ 1, and the integrals `thetaTailIntegral` from 1/T
> of the theta series of χ and μχ total at most T^(2η).

**Lemma**

There exists parameter $C$ such that For any real number $\eta$, $T$, parameter $q$, complex-valued Dirichlet character modulo $q$ $\chi$, parameter $s$, assuming $q$ is nonzero, if $0$ is less than $\eta$ and $\chi$ is a primitive character and $\chi$ is nonprincipal and $\chi\left(-1\right)$ equals $\left(-1\right)^{\mathord{\text{j.1}}}$ and $0$ is less than $T$ and $q$ is less than or equal to $T^{2}$ and $\mathord{\text{thetaTailIntegral}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), T^{-1}\right) + \mathord{\text{thetaTailIntegral}}\left(j, n \mapsto \chi\left(n\right) \cdot \mu\left(n\right), T^{-1}\right)$ is less than or equal to $T^{2 \cdot \eta}$ and the Dirichlet L-value $L\left(s, \chi\right)$ is zero and $\frac{1}{2} + 9 \cdot \eta$ is less than or equal to $\mathord{\text{s.re}}$ and $\mathord{\text{s.re}}$ is less than or equal to $1$, then $\left\lVert \mathord{\text{gaussianMellin}}\left(j, s\right) \right\rVert^{2}$ is less than or equal to $\frac{C}{T^{2 \cdot \eta}}$.

$$
\exists\, C,\quad \forall\, \eta, T\in \mathbb{R},\;q,\;\left[q\ne 0\right],\;\chi : \mathord{\text{DirichletCharacter}}\left(\mathbb{C}, q\right),\;s,\quad 0 < \eta \Longrightarrow \operatorname{IsPrimitive}\left(\chi\right) \Longrightarrow \chi \ne 1 \Longrightarrow \chi\left(-1\right) = \left(-1\right)^{\mathord{\text{j.1}}} \Longrightarrow 0 < T \Longrightarrow q \le T^{2} \Longrightarrow \mathord{\text{thetaTailIntegral}}\left(j, \left(\chi\left(\mathord{\cdot}\right)\right), T^{-1}\right) + \mathord{\text{thetaTailIntegral}}\left(j, n \mapsto \chi\left(n\right) \cdot \mu\left(n\right), T^{-1}\right) \le T^{2 \cdot \eta} \Longrightarrow L\left(s, \chi\right) = 0 \Longrightarrow \frac{1}{2} + 9 \cdot \eta \le \mathord{\text{s.re}} \Longrightarrow \mathord{\text{s.re}} \le 1 \Longrightarrow \left\lVert \mathord{\text{gaussianMellin}}\left(j, s\right) \right\rVert^{2} \le \frac{C}{T^{2 \cdot \eta}}
$$

**Lean declaration (line 25)**

```lean
lemma three_lines_bound_of_LFunction_eq_zero : ∃ C,
  ∀ {η T : ℝ} {q} [NeZero q] {χ : DirichletCharacter ℂ q} {s}, 0 < η → χ.IsPrimitive → χ ≠ 1 →
  χ (-1) = (-1) ^ j.1 → 0 < T → q ≤ T ^ 2 → thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j
  (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) → χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η)
```

## `norm_sum_jacobiSym_le`

> If m ≥ 1 and neither m nor 2m is a square, then |∑_{1 ≤ v ≤ X} (−v/m)| ≤ 2√m (1 + log m) for
> all X; the factor at 2 of the Jacobi symbol is the principal character.

This declaration is shown in the original Lean. Expected ), found |.

**Lean declaration (line 73)**

```lean
lemma norm_sum_jacobiSym_le {m} (hm : m ≠ 0) (h : ¬IsSquare m) (h' : ¬IsSquare (2 * m)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + .log m) := by
  choose ψ E using @induction_on_primes (fun b ↦ ∃ ψ : DirichletCharacter ℂ b, b ≠ 0 → ∀ v : ℤ,
    ψ v = J(v | b)) (by simp) ⟨1, by simp [@Subsingleton.eq_one (ZMod 1)]⟩ fun p _ hp ⟨ψ, _⟩ ↦
    mul_comm _ p ▸ ⟨@quadTwist _ ψ _ ⟨hp⟩, by simp_all [quadTwist_apply, mul_right', to_jacobiSym]⟩
  grw [← @polya_vinogradov m ⟨hm⟩ (ψ m) (fun e ↦ ?_) X]
  · obtain k | k := (ψ m).even_or_odd <;> simp [← E, hm, k.eval_neg]
  obtain ⟨a, c, rfl, ha⟩ := m.sq_mul_squarefree
  obtain ⟨_ | _ | k, rfl⟩ | ⟨p, hp, ⟨b, rfl⟩, o⟩ := a.eq_two_pow_or_exists_odd_prime_and_dvd
  exacts [h ⟨c, by ring⟩, h' ⟨2 * c, by ring⟩, by grind [squarefree_pow_iff],
    @quadTwist_ne_one b (ψ b) p ⟨hp⟩ (by grind) (by grind [Nat.squarefree_mul_iff])
    ((@changeLevel_eq_one_iff _ _ _ _ ⟨hm⟩ _ (by simp [mul_comm])).1 (MulChar.ext fun u ↦ by
    have := congr($e (u.1.cast : ℤ))
    rw [changeLevel_eq_cast_of_dvd, ← intCast_cast, quadTwist_apply]
    simp_all [to_jacobiSym, ↓E, mul_right', sq, ← Int.cast_mul]; grind [trichotomy]))]
```

## `sum_sq_gaussianTheta_jacobiSym_le`

> Mean value estimate. For j ≤ 1, η > 0, t ≥ 1/T > 0, X ≤ T² and |c| ≤ 1: ∑_{1 ≤ v ≤ X} |∑_{n
> ≥ 1} c(n) (−v/n) g(nt)|² ≤ C T² t^{−1−2η}, with g = `gaussianMonomial` j and C = C(j, η).

This declaration is shown in the original Lean. Expected ), found |.

**Lean declaration (line 91)**

```lean
lemma sum_sq_gaussianTheta_jacobiSym_le (hη : 0 < η) : ∃ C, ∀ T > (0 : ℝ), ∀ t ≥ T⁻¹,
    ∀ X : ℕ, X ≤ T ^ 2 → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → ∑ v ∈ Ioc 0 X,
    ‖gaussianTheta j (fun n ↦ c n * J(-v | n)) t‖ ^ 2 ≤ C * (T ^ 2 * t ^ (-1 - 2 * η)) := by
  have b v m : ‖(J(v | m) : ℂ)‖ ≤ 1 := mod_cast by grind [trichotomy]
  have R l (hl : 0 < l) : ∃ C > 0, ∀ x > 0, |gaussianMonomial j x| ≤ C * x ^ (-l : ℝ) :=
    ⟨3 * l ^ l, by bound, fun x hx ↦ (norm_gaussianMonomial_le hx.le).trans (by
    have := log_le_self (div_pos hx hl).le
    simp (disch := positivity) [← log_le_log_iff, le_div_iff₀] at *; linarith)⟩
  obtain ⟨⟨A, _, hA⟩, ⟨B, _, hB⟩, Z, w⟩ := R (1 / 2 + η) (by bound), R (3 / 2 + η) (by bound),
    summable_pnat_iff_summable_nat.2 (summable_nat_rpow.2 (by bound : -1 - η / 2 < _)).norm,
    (fun v ↦ v.mul_norm (v.mul_norm v)) (summable_nat_rpow.2 (by bound : 2 * -(1 / 2 + η) < _)).norm
  -- the majorant: a sum over the triples `(a, b, u)` with `k n = a b²`, `m = a u²`, and a product
  refine ((summable_sum (s := {1, 2}) fun (k : ℕ+) _ ↦ ((w.hasSum.tsum_fiberwise fun (a, b, u) ↦
    ((b * (b * a) / k).toPNat', (a * u ^ 2).toPNat')).summable.mul_left (A ^ 2 * k ^ (1 / 2 + η))
    ).norm).add ((Z.mul_norm Z).mul_left ((2 * B) ^ 2 * rexp η / η))).imp
    fun K L T hT t h X hX c hc ↦ ?_
  have ht : 0 < t := by grw [h]; bound
  -- expand the square
  refine .trans (by simpa [mul_conj'] using mod_cast le_norm_self _) ((hasSum_sum
    (s := Ioc 0 X) fun v _ ↦ (fun s ↦ s.hasSum.mul s.hasSum.star (s.norm.mul_norm s.star.norm
    ).of_norm) (@summable_and_norm_gaussianTheta_le j _ t (fun n ↦ mul_one (1 : ℝ) ▸
    norm_mul_le_of_le (hc n) (b (-v) n)) ht).1).norm_le_of_bounded (L.mul_right _) fun (n, m) ↦ ?_)
  conv_lhs => simp [mul_right_comm _ _ (ofReal _), mul_mul_mul_comm _ (Int.cast _), ← Int.cast_mul,
    ← mul_right, ← mul_sum]
  -- if `k n m` is a square, `k = 1` or `2`, the trivial bound; else Pólya–Vinogradov
  obtain ⟨k, i, r, e⟩ | k := em (∃ k ∈ ({1, 2} : Finset ℕ+), IsSquare (k * (n * m) : ℕ))
  obtain ⟨g, p, u, o, s, f, rfl⟩ := exists_coprime' (by simp : 0 < gcd (k * n) r)
  obtain ⟨a, rfl⟩ : p ∣ g := (s.pow_right 2).dvd_mul_left.1 ⟨m, Nat.mul_left_cancel o (by grind)⟩
  map_tacs [grw +useKAbstract [hc, hc, hA, hA, norm_sum_le_of_le _ fun _ _ ↦ b .., show ∑ _ ∈ _, _ ≤
    T ^ 2 by simpa, ← norm_nonneg, ← single_le_sum _ i, ← le_norm_self, ← Summable.le_tsum (by apply
    w.subtype) ⟨(a, p, u), by simp [← f, show a * u ^ 2 = m from Nat.mul_left_cancel (mul_pos o o)
    (by grind)]⟩, ← mul_rpow, ← mul_rpow, rpow_mul, show _ ^ (2 : ℝ) = (k * (n * m) : ℝ) by
    rify at e; simp; grind]; (simp at k; grw +useKAbstract [hc, hc, hB, hB,
    norm_sum_jacobiSym_le _ k.1
    k.2, show 1 + _ = (rexp 1 * (n * m)).log by simp, log_le_rpow_div (ε := η / 2), ← sum_nonneg])]
  all_goals simp (disch := positivity) [← log_le_log_iff, mul_nonneg] <;>
    linarith [T.log_inv, log_le_log (by bound) h]
```

## `sum_thetaTailIntegral_le`

> For j ≤ 1, η > 0, T > 0, X ≤ T² and |c| ≤ 1: ∑_{1 ≤ v ≤ X} ∫_{1/T}^∞ |∑_{n ≥ 1} c(n) (−v/n)
> g(nt)| dt/√t ≤ C T^{2+η}, with g = `gaussianMonomial` j and C = C(j, η).

This declaration is shown in the original Lean. Expected ), found |.

**Lean declaration (line 131)**

```lean
lemma sum_thetaTailIntegral_le (hη : 0 < η) : ∃ C, ∀ T > (0 : ℝ), ∀ X : ℕ, X ≤ T ^ 2 → ∀ c : ℕ → ℂ,
    (∀ n, ‖c n‖ ≤ 1) → ∑ v ∈ Ioc 0 X, thetaTailIntegral j (fun n ↦ c n * J(-v | n)) T⁻¹ ≤ C * T ^
  (2 + η) := (sum_sq_gaussianTheta_jacobiSym_le j hη).imp' (√· / η) fun C H T hT X hX c hc ↦ by
  grw [← sum_filter_of_ne fun _ _ ↦ mt integral_undef, ← integral_finsetSum,
    setIntegral_mono_of_nonneg _ (fun t ht ↦ ?_) ((integrableOn_Ioi_rpow_of_lt (a := -1 + -η)
    ..).const_mul (√C * T ^ 2)), integral_const_mul, integral_Ioi_rpow_of_lt]
  any_goals have := (inv_pos.2 hT).trans ht; nth_grw 1 [filter_subset, ← sum_div,
    le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq, show #_ ≤ T ^ 2 by simpa, H T hT t ht.le]
  all_goals simp (disch := positivity) [inv_rpow, rpow_sub, rpow_neg, two_mul, rpow_add, field, *]
  intros; positivity
```

## `zero_density_quadTwist`

> Zero-density bound for quadratic twists: for ξ mod N, η > 0 and real y, only O(x^{1−η/2})
> primes d ≤ x, d ≡ 7 mod 8, d ∤ N, have a zero of L(s, ξ·(·/d)) with Re s ≥ 1/2 + 9η, |Im s|
> ≤ y.
> 
> Known result: Zero density for quadratic twists by mean values over real characters.

**Lemma**

For any real number $y$, assuming $0$ is less than $\eta$ (denoted by $\mathord{\text{hη}}$), $x\in \mathbb{N} \mapsto \left(\#\left\{ d \in \mathord{\text{Ioc}}\left(0, x\right) \;\middle|\; \exists\, \mathord{\text{\_}} : \mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right),\quad d \bmod 8 = 7 \land \mathord{\text{N.Coprime}}\left(d\right) \land \left(\exists\, s,\quad \frac{1}{2} + 9 \cdot \eta \le \mathord{\text{re}}\left(s\right) \land \left\lvert \mathord{\text{im}}\left(s\right) \right\rvert \le y \land \mathord{\text{entireL}}\left(\mathord{\text{quadTwist}}\left(\xi, d\right), s\right) = 0\right) \right\} : \mathbb{R}\right)$ equals $O\left[\mathord{\text{atTop}}\right]\left(x \mapsto \left(x : \mathbb{R}\right)^{1 - \frac{\eta}{2}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hη}} : 0 < \eta,\; y\in \mathbb{R}, \\
\left(x\in \mathbb{N} \mapsto \left(\#\left\{ d \in \mathord{\text{Ioc}}\left(0, x\right) \;\middle|\; \exists\, \mathord{\text{\_}} : \mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right),\quad d \bmod 8 = 7 \land \mathord{\text{N.Coprime}}\left(d\right) \land \left(\exists\, s,\quad \frac{1}{2} + 9 \cdot \eta \le \mathord{\text{re}}\left(s\right) \land \left\lvert \mathord{\text{im}}\left(s\right) \right\rvert \le y \land \mathord{\text{entireL}}\left(\mathord{\text{quadTwist}}\left(\xi, d\right), s\right) = 0\right) \right\} : \mathbb{R}\right)\right) = O\left[\mathord{\text{atTop}}\right]\left(x \mapsto \left(x : \mathbb{R}\right)^{1 - \frac{\eta}{2}}\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma zero_density_quadTwist (hη : 0 < η) (y : ℝ) : (fun x : ℕ ↦ (#{d ∈ Ioc 0 x |
    ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧ ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧
    entireL (quadTwist ξ d) s = 0} : ℝ)) =O[atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2)
```

## `exists_entireL_quadTwist_ne_zero`

> Let β > 1/2, y real, and a a unit mod N whose primes are ≡ 7 mod 8 and prime to N. For some
> prime d ≡ a, no L̃(s, ξ·(·/d)), ξ mod N, vanishes on re s ≥ β, |im s| ≤ y; L̃ is `entireL`.
> 
> Known result: Zero density for quadratic twists by mean values over real characters.

**Lemma**

For any parameter $\beta$, parameter $y$, residue class modulo $N$ $a$, parameter of type $\mathord{\text{IsUnit}}\left(a\right)$ $\mathord{\text{ha}}$, assuming $\frac{1}{2}$ is less than $\beta$ (denoted by $\mathord{\text{hβ}}$) and For any parameter of type $\mathord{\text{Primes}}$ $d$, if $d$ equals $a$, then $\mathord{\text{d.1}} \bmod 8$ equals $7$ and $\mathord{\text{N.Coprime}}\left(d\right)$ holds (denoted by $H$), There exists parameter of type $\mathord{\text{Primes}}$ $d$ such that $d$ equals $a$ and (For any parameter $\xi$, $s$, if $\beta$ is less than or equal to $\mathord{\text{re}}\left(s\right)$ and $\left\lvert \mathord{\text{im}}\left(s\right) \right\rvert$ is less than or equal to $y$, then $\mathord{\text{entireL}}\left(\mathord{@}\mathord{\text{quadTwist}}\left(N, \xi, d, \mathord{\text{\_}}\right), s\right)$ does not equal $0$).

$$
\begin{gathered}
\forall\, \beta,\; y,\; a : \mathord{\text{ZMod}}\left(N\right),\; \mathord{\text{hβ}} : \frac{1}{2} < \beta,\; \mathord{\text{ha}} : \mathord{\text{IsUnit}}\left(a\right),\; H : \forall\, d : \mathord{\text{Primes}},\quad d = a \Longrightarrow \mathord{\text{d.1}} \bmod 8 = 7 \land \mathord{\text{N.Coprime}}\left(d\right), \\
\exists\, d : \mathord{\text{Primes}},\quad d = a \land \left(\forall\, \xi, s,\quad \beta \le \mathord{\text{re}}\left(s\right) \Longrightarrow \left\lvert \mathord{\text{im}}\left(s\right) \right\rvert \le y \Longrightarrow \mathord{\text{entireL}}\left(\mathord{@}\mathord{\text{quadTwist}}\left(N, \xi, d, \mathord{\text{\_}}\right), s\right) \ne 0\right)
\end{gathered}
$$

**Lean declaration (line 193)**

```lean
lemma exists_entireL_quadTwist_ne_zero {β} y {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a) (H :
  ∀ d : Primes, d = a → d.1 % 8 = 7 ∧ N.Coprime d) : ∃ d : Primes, d = a ∧ ∀ ξ s,
  β ≤ re s → |im s| ≤ y → entireL (@quadTwist
  N ξ d _) s ≠ 0
```

## Lean context

```lean
open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols

variable {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) (j : Fin 2) {η : ℝ}

omit [NeZero N] in

open Set HadamardThreeLines in
```
