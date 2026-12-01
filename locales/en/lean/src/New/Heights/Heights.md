# Mathematical notes on `Heights.lean`

Source file `src/New/Heights/Heights.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Heights of families indexed by ℓ-adic embeddings; product formula. A height bound is defined,
> through one auxiliary nonzero number, for families of complex numbers indexed by the isomorphisms of
> C with an algebraic closure of Q_ℓ; bounds add in products and any bound for the constant family 1
> is nonnegative (product formula). The product formula through a
> norm and adelic norms changed place by place are standard. Related work: Gaudron, Pentes des fibrés
> vectoriels adéliques, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006; K.
> Conrad, Zorn's lemma and some applications II, notes.
> 
> This file: Heights of families indexed by ℓ-adic embeddings: additivity and product formula.

## `PrimePadicIso`

> The pairs of a prime l and a field isomorphism ι from ℂ to the algebraic closure of ℚ_l;
> families of complex numbers are indexed by them.

This declaration is shown in the original Lean. Unsupported symbol :.

**Lean declaration (line 17)**

```lean
abbrev PrimePadicIso := Σ l : Nat.Primes, ℂ ≃+* PadicAlgCl l
```

## `HeightLe`

> The family y has height at most c: some H ≠ 0 and reals α, e_l have |σH| ≤ exp α for σ ∈ Aut
> ℂ, |ι(H·y_ι)| ≤ exp e_l for ι : ℂ ≅ ℚ̄_l, and α + Σ_{primes l<M} e_l ≤ c for all large M.

This declaration is shown in the original Lean. Unsupported symbol with.

**Lean declaration (line 21)**

```lean
def HeightLe c (y : _ → ℂ) := ∃ᵉ (H) (α) (e : ℕ → ℝ), H ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ α.exp) ∧
  (∀ ι : PrimePadicIso, ‖ι.2 (H * y ι)‖ ≤ (e ι.1).exp) ∧ ∀ᶠ M in atTop,
  α + ∑ l ∈ range M with l.Prime, e l ≤ c
```

## `log_product_formula`

> The product formula for ℚ, in logarithms: for a rational q ≠ 0 whose numerator (in absolute
> value) and denominator are less than M, log |q| plus the sum of log |q|_p over the primes p
> < M is zero.

This declaration is shown in the original Lean. Unsupported symbol with.

**Lean declaration (line 28)**

```lean
lemma log_product_formula {M} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) : log q + ∑ p ∈ range M with
  p.Prime, log (padicNorm p q) = 0 := have := (congr(log $(Nat.prod_pow_prime_padicValNat · · M ·)))
  by by_cases q = 0 <;> simp_all [log_prod, padicValRat, padicValInt, sub_mul, q.cast_def, log_div]
```

## `HeightLe.mono`

> Monotonicity of the height: if the family y has height at most c, c ≤ c', and |ι(y'_ι)| ≤
> |ι(y_ι)| for every prime l and ι : ℂ ≅ ℚ̄_l, then y' has height at most c'.

**Lemma**

For any parameter of type $\mathord{\text{HeightLe}}\left(c, y\right)$ $h$, assuming $c$ is less than or equal to $c'$ (denoted by $\mathord{\text{hc}}$) and For any parameter of type $\mathord{\text{PrimePadicIso}}$ $\iota$, $\left\lVert \mathord{\text{ι.2}}\left(y'\left(\iota\right)\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{ι.2}}\left(y\left(\iota\right)\right) \right\rVert$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{HeightLe}}\left(c', y'\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HeightLe}}\left(c, y\right),\; \mathord{\text{hc}} : c \le c',\; \mathord{\text{hy}} : \forall\, \iota : \mathord{\text{PrimePadicIso}},\quad \left\lVert \mathord{\text{ι.2}}\left(y'\left(\iota\right)\right) \right\rVert \le \left\lVert \mathord{\text{ι.2}}\left(y\left(\iota\right)\right) \right\rVert, \\
\mathord{\text{HeightLe}}\left(c', y'\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma HeightLe.mono (h : HeightLe c y) (hc : c ≤ c') (hy : ∀ ι :
  PrimePadicIso, ‖ι.2 (y' ι)‖ ≤ ‖ι.2 (y ι)‖) : HeightLe c' y'
```

## `HeightLe.of_le`

> If reals e_l have sum at most c over every finite set of primes, and |ι(y_ι)| ≤ exp(e_l) for
> every prime l and isomorphism ι of ℂ with the algebraic closure of ℚ_l, then the family y
> has height at most c.

**Lemma**

For any parameter of type $\mathbb{N} \to \mathbb{R}$ $e$, assuming For any parameter $T$, if (For any parameter $l$, if $l$ belongs to $T$, then $\mathord{\text{l.Prime}}$ holds), then $\sum_{l \in T} e\left(l\right)$ is less than or equal to $c$ (denoted by $\mathord{\text{he}}$) and For any parameter of type $\mathord{\text{PrimePadicIso}}$ $\iota$, $\left\lVert \mathord{\text{ι.2}}\left(y\left(\iota\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{exp}}\left(e\left(\mathord{\text{ι.1}}\right)\right)$ (denoted by $h$), $\mathord{\text{HeightLe}}\left(c, y\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathbb{N} \to \mathbb{R},\; \mathord{\text{he}} : \forall\, T,\quad \left(\forall\, l,\quad l \in T \Longrightarrow \mathord{\text{l.Prime}}\right) \Longrightarrow \sum_{l \in T} e\left(l\right) \le c,\; h : \forall\, \iota : \mathord{\text{PrimePadicIso}},\quad \left\lVert \mathord{\text{ι.2}}\left(y\left(\iota\right)\right) \right\rVert \le \mathord{\text{exp}}\left(e\left(\mathord{\text{ι.1}}\right)\right), \\
\mathord{\text{HeightLe}}\left(c, y\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma HeightLe.of_le {e : ℕ → ℝ} (he : ∀ T, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h : ∀ ι : PrimePadicIso, ‖ι.2 (y ι)‖ ≤ exp (e ι.1)) : HeightLe c y
```

## `HeightLe.mul`

> Subadditivity of the height: if the families y and y' have heights at most c and c', then their
> pointwise product yy' has height at most c + c'.

**Lemma**

if $\mathord{\text{HeightLe}}\left(c, y\right)$ holds and $\mathord{\text{HeightLe}}\left(c', y'\right)$ holds, then $\mathord{\text{HeightLe}}\left(c + c', y \cdot y'\right)$ holds.

$$
\begin{gathered}
\mathord{\text{HeightLe}}\left(c, y\right)\;\Longrightarrow \\
\mathord{\text{HeightLe}}\left(c', y'\right)\;\Longrightarrow \\
\mathord{\text{HeightLe}}\left(c + c', y \cdot y'\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma HeightLe.mul : HeightLe c y → HeightLe c' y' → HeightLe (c + c') (y * y')
```

## `HeightLe.prod`

> Height bounds add in finite products: if y_i has height at most c_i for each i in a finite
> set s, then ∏_{i∈s} y_i has height at most ∑_{i∈s} c_i.

**Lemma**

For any parameter $\iota$, $s$, parameter of type $\iota \to \mathord{\text{\_}}$ $c$, $y$, parameter of type $\forall\, i,\quad i \in s \Longrightarrow \mathord{\text{HeightLe}}\left(c\left(i\right), y\left(i\right)\right)$ $h$, $\mathord{\text{HeightLe}}\left(\sum_{i \in s} c\left(i\right), \prod_{i \in s} y\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota, s,\; c, y : \iota \to \mathord{\text{\_}},\; h : \forall\, i,\quad i \in s \Longrightarrow \mathord{\text{HeightLe}}\left(c\left(i\right), y\left(i\right)\right), \\
\mathord{\text{HeightLe}}\left(\sum_{i \in s} c\left(i\right), \prod_{i \in s} y\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma HeightLe.prod {ι s} {c y : ι → _} (h : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s,
  c i) (∏ i ∈ s, y i)
```

## `HeightLe.pow`

> If the family y has height at most c, then for every natural number n the family yⁿ, with
> terms y_ι^n, has height at most n·c.

**Lemma**

For any parameter of type $\mathord{\text{HeightLe}}\left(c, y\right)$ $h$, natural number $n$, $\mathord{\text{HeightLe}}\left(n \cdot c, y^{n}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HeightLe}}\left(c, y\right),\; n\in \mathbb{N}, \\
\mathord{\text{HeightLe}}\left(n \cdot c, y^{n}\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma HeightLe.pow (h : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n)
```

## `HeightLe.nonneg`

> Product formula: if the constant family 1 has height at most c, then c ≥ 0.
> 
> Heights of families indexed by ℓ-adic embeddings; product formula.

**Lemma**

For any parameter of type $\mathord{\text{HeightLe}}\left(c, 1\right)$ $h$, $0$ is less than or equal to $c$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HeightLe}}\left(c, 1\right), \\
0 \le c
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma HeightLe.nonneg (h : HeightLe c 1) : 0 ≤ c
```

## Lean context

```lean
open Filter Finset IntermediateField Module Real AdjoinSimple

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
```
