# Mathematical notes on `FrobeniusFactors.lean`

Source file `src/New/TwistedHecke/FrobeniusFactors.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: An approximate projector from averages over generic matrices (see
> New.TwistedHecke.ElementaryDivisors).
> 
> This file: Frobenius-power products of generic matrices: monomial weights track the excess up to
> error.

## `frobGenericMatrix`

> The k × k matrix of polynomials over O whose (b,c) entry is the P^d-th power of the variable
> labelled (s − d, b, c).

**Abbreviation**

define $\mathord{\text{frobGenericMatrix}}$ as $\mathord{\text{of}}\left(b, c : \mathord{\text{Fin}}\left(k\right) \mapsto \mathord{@}X\left(O, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(s - d, b, c\right)\right)^{\mathord{\text{T.P}}^{d}}\right)$.

$$
\mathord{\text{frobGenericMatrix}} = \mathord{\text{of}}\left(b, c : \mathord{\text{Fin}}\left(k\right) \mapsto \mathord{@}X\left(O, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(s - d, b, c\right)\right)^{\mathord{\text{T.P}}^{d}}\right)
$$

**Lean declaration (line 20)**

```lean
abbrev frobGenericMatrix := of fun b c : Fin k ↦ @X O _ _ (s - d, b, c) ^ T.P ^ d
```

## `frobOperator`

> The Kronecker product over s of the n-th symmetric powers of the matrix whose row b is that
> of ψ(s,m−1)⋯ψ(s,0) (s even) or its transposed adjugate (s odd), m = ℓ + `TwistingData.deepIndicator`
> r (b,s).

**Definition**

define $\mathord{\text{frobOperator}}$ as $\mathord{\text{kroneckerPi}}\left(s \mapsto \mathord{\text{symPowMatrix}}\left(n, \left(\mathord{\text{of}}\left(b, c \mapsto \mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), \mathord{\text{id}}, \left(\mathord{\cdot}.\mathord{\text{adjugateᵀ}}\right), \mathord{\text{range}}\left(\mathord{\text{ℓ}} + \mathord{\text{T.deepIndicator}}\left(r, \left(b, s\right)\right)\right).\mathord{\text{map}}\left(\psi\left(s\right)\right).\mathord{\text{reverse.prod}}, b, c\right)\right)\right)\right)\right)$.

$$
\mathord{\text{frobOperator}} = \mathord{\text{kroneckerPi}}\left(s \mapsto \mathord{\text{symPowMatrix}}\left(n, \left(\mathord{\text{of}}\left(b, c \mapsto \mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), \mathord{\text{id}}, \left(\mathord{\cdot}.\mathord{\text{adjugateᵀ}}\right), \mathord{\text{range}}\left(\mathord{\text{ℓ}} + \mathord{\text{T.deepIndicator}}\left(r, \left(b, s\right)\right)\right).\mathord{\text{map}}\left(\psi\left(s\right)\right).\mathord{\text{reverse.prod}}, b, c\right)\right)\right)\right)\right)
$$

**Lean declaration (line 25)**

```lean
def frobOperator := kroneckerPi fun s ↦ symPowMatrix n (of fun b c ↦ ite (T.isEven s) id
  (·.adjugateᵀ) ((range (ℓ + T.deepIndicator r (b, s))).map (ψ s)).reverse.prod b c)
```

## `letterConj`

> For h in GL_k(W) and a letter s, the monoid endomorphism A ↦ ι_s(h)·A·ι_s(h⁻¹) of the k × k
> matrices over O, that is, conjugation by ι_s(h).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 30)**

```lean
def letterConj := MonoidHom.mk ⟨(h.1.map (T.ι s) * · * h⁻¹.1.map (T.ι s)), by simp⟩
  (by simp [mul_assoc, ← (h.1⁻¹.map _).mul_assoc])
```

## `indexWeight`

> For ℓ and indices a,a', the real function of index b equal to (indicator of b=a' minus
> indicator of b=a) divided by P^ℓ.

**Definition**

Given parameter $b$, define $\mathord{\text{indexWeight}}\left(b\right)$ as $\frac{\mathord{\text{ite}}\left(b = a', 1, 0\right) - \mathord{\text{ite}}\left(b = a, 1, 0\right)}{\left(\mathord{\text{T.P}}^{\mathord{\text{ℓ}}} : \mathbb{R}\right)}$.

$$
\mathord{\text{indexWeight}}\left(b\right) = \frac{\mathord{\text{ite}}\left(b = a', 1, 0\right) - \mathord{\text{ite}}\left(b = a, 1, 0\right)}{\left(\mathord{\text{T.P}}^{\mathord{\text{ℓ}}} : \mathbb{R}\right)}
$$

**Lean declaration (line 35)**

```lean
def indexWeight b := (ite (b = a') 1 0 - ite (b = a) 1 0) / (T.P ^ ℓ : ℝ)
```

## `frobOperator_map`

> For a ring map χ: R → O, matrices ψ(s,d) over R and block diagonal h in GL_k(W) (blocks b <
> r, b ≥ r): χ applied to `TwistingData.frobOperator` of ψ equals ρ(h⁻¹)·Q·ρ(h), where Q is
> `TwistingData.frobOperator` of the matrices ι_s(h)·χ(ψ(s,d))·ι_s(h⁻¹).

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} O$ $\chi$, assuming $h$ belongs to $\mathord{\text{levi}}\left(W, \mathord{\text{twoBlock}}\left(k, r\right)\right)$ (denoted by $\mathord{\text{hh}}$), $\mathord{\text{T.frobOperator}}\left(r, \mathord{\text{ℓ}}, n, \psi\right).\mathord{\text{map}}\left(\chi\right)$ equals $\mathord{\text{T.letterRep}}\left(n, h^{-1}\right) \cdot \mathord{\text{T.frobOperator}}\left(r, \mathord{\text{ℓ}}, n, s, d \mapsto \mathord{\text{T.letterConj}}\left(h, s, \psi\left(s, d\right).\mathord{\text{map}}\left(\chi\right)\right)\right) \cdot \mathord{\text{T.letterRep}}\left(n, h\right)$.

$$
\begin{gathered}
\forall\, \chi : R \mathbin{\text{→+*}} O,\; \mathord{\text{hh}} : h \in \mathord{\text{levi}}\left(W, \mathord{\text{twoBlock}}\left(k, r\right)\right), \\
\mathord{\text{T.frobOperator}}\left(r, \mathord{\text{ℓ}}, n, \psi\right).\mathord{\text{map}}\left(\chi\right) = \mathord{\text{T.letterRep}}\left(n, h^{-1}\right) \cdot \mathord{\text{T.frobOperator}}\left(r, \mathord{\text{ℓ}}, n, s, d \mapsto \mathord{\text{T.letterConj}}\left(h, s, \psi\left(s, d\right).\mathord{\text{map}}\left(\chi\right)\right)\right) \cdot \mathord{\text{T.letterRep}}\left(n, h\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma frobOperator_map (χ : R →+* O) (hh : h ∈ levi W (twoBlock k r)) :
  (T.frobOperator r ℓ n ψ).map χ = T.letterRep n h⁻¹ * T.frobOperator r ℓ n (fun s d ↦
  T.letterConj h s ((ψ s d).map χ)) * T.letterRep n h
```

## `frobOperator_mem`

> Let G be a decreasing multiplicative filtration, |α_{s,0}(b)| ≤ u, ∑_b α_{s,d}(b) = 0, and
> ψ(s,d)_{bc} ∈ G(α_{s,d+1}(b) − α_{s,d}(c) − u) for d ≤ ℓ. Then row β of `TwistingData.frobOperator`
> lies in G(x·β − Nnk(ℓ+2)u), where x(b,s) = ±α_{s,ℓ+ε}(b), + for even s, ε =
> `TwistingData.deepIndicator` r (b,s).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 62)**

```lean
lemma frobOperator_mem G [IsRealFiltration G] (α : _ → _ → Fin k → ℝ) x u (e :
  (∀ s b, |α s 0 b| ≤ u) ∧ ∀ s d, ∑ b, α s d b = 0) (hx : ∀ b s, x (b, s) =
  ite (T.isEven s) 1 (-1) * α s (ℓ + T.deepIndicator r (b, s)) b) (H : ∀ s, ∀ d ≤
  ℓ, ∀ b c, ψ s d b c ∈ G (α s (d + 1) b - α s d c - u)) (o : 0 ≤ u := by positivity) :
  T.frobOperator r ℓ n ψ β γ ∈ G (weight x (exponentOf β) - N * (n * (k * ((ℓ + 2) * u)))) :=
  antitone (by simp [← Finset.sum_mul, ← cast_sum, Monomials.degree_eq, ← degree_eq_sum,
  exponentOf]) (prod_mem_graded _ _ _ fun s _ ↦ (show _ ∈ gaussFiltration G (k * ((ℓ + 2) * u) - x
  ⟨·, s⟩) 0 by simpa [linSubst, bind₁_monomial, X, smul_monomial] using
  prod_pow_mem_graded _ 0 _ _ fun c _ ↦ sum_mem fun b _ ↦ monomial_mem_gaussFiltration (by
  simp [↓weight_single, *]
  generalize l : ℓ + _ = m
  replace l : m ≤ ℓ + 1 := by lia
  have h {b c} : ((range m).map (ψ s)).reverse.prod b c ∈ G (α s m b - (m + 1) * u) := by
    induction' m with m I generalizing b <;> simp [range_succ]
    grind [zero_mem, antitone _ (one_mem_graded G)]
    exact sum_mem fun x ↦ by grind [mul_mem_graded (H s m _ b x) (@I _ x)]
  split <;> simp [adjugate, cramer_apply, det_apply]
  exact antitone (by grw [← b.pos.nat_succ_le, l]; grind) h
  exact sum_mem fun π _ ↦ zsmul_mem
    (antitone (by simp [Finset.sum_update_of_mem]; grw [l, card_finset_fin_le]; grind)
    (prod_mem_graded G (update (α s m · - (m + 1) * u) b 0) _
    (by grind [zero_mem, updateCol_apply, transpose_apply, one_mem_graded G]))) _)) _)
```

## `X_mem_gaussFiltration`

**Lemma**

For any parameter $\sigma$, $w$, $\omega$, $v$, $\mathord{@}X\left(O, \sigma, \mathord{\text{\_}}, v\right)$ belongs to $\mathord{\text{gaussFiltration}}\left(\mathord{\text{adicFiltration}}\left(w\right), \omega, \omega\left(v\right)\right)$.

$$
\begin{gathered}
\forall\, \sigma, w, \omega, v, \\
\mathord{@}X\left(O, \sigma, \mathord{\text{\_}}, v\right) \in \mathord{\text{gaussFiltration}}\left(\mathord{\text{adicFiltration}}\left(w\right), \omega, \omega\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma X_mem_gaussFiltration {σ w ω v} : @X O σ _ v ∈ gaussFiltration (adicFiltration w) ω (ω v)
```

## `p_dvd_cj_frobenius_sub`

**Lemma**

For any parameter $Y$, $b$, $c$, $\uparrow \mathord{\text{T.p}}$ divides $\mathord{\text{T.letterConj}}\left(h, s, \left(\mathord{\text{T.letterConj}}\left(h^{-1}, s - d, Y\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}^{\mathord{\text{T.P}}^{d}}\right)\right)\right), b, c\right) - Y\left(b, c\right)^{\mathord{\text{T.P}}^{d}}$.

$$
\begin{gathered}
\forall\, Y, b, c, \\
\uparrow \mathord{\text{T.p}} \mid \mathord{\text{T.letterConj}}\left(h, s, \left(\mathord{\text{T.letterConj}}\left(h^{-1}, s - d, Y\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}^{\mathord{\text{T.P}}^{d}}\right)\right)\right), b, c\right) - Y\left(b, c\right)^{\mathord{\text{T.P}}^{d}}
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma p_dvd_cj_frobenius_sub {Y b c} : ↑T.p ∣ T.letterConj h s ((T.letterConj h⁻¹ (s - d) Y).map
  (· ^ T.P ^ d)) b c - Y b c ^ T.P ^ d
```

## `pow_dvd_coeff_conj_frobOperator`

> Let a' = a+1, Nnk(ℓ+2) ≤ P^ℓ, ℓ ≤ N, and, for j = s − d and e = P^d, ψ(s,d) =
> ι_s(h)(ι_j(h)⁻¹g_jι_j(h))^{(e)}ι_s(h)⁻¹ (entrywise powers). In row β of `TwistingData.frobOperator`,
> w^c divides the coefficient of ν if ν_j has equal row and column `TwistingData.indexWeight`-weights
> for j ≠ i and |excess of β at i+ℓ − row weight of ν_i| > 2c+1.

**Lemma**

For any parameter $i$, parameter $h$, parameter $\psi$, natural number $c$, assuming $a + 1$ equals $\mathord{\text{a'.1}}$ (denoted by $\mathord{\text{ha}}$) and $N \cdot n \cdot k \cdot \left(\mathord{\text{ℓ}} + 2\right)$ is less than or equal to $\mathord{\text{T.P}}^{\mathord{\text{ℓ}}}$ (denoted by $\mathord{\text{hn}}$) and $\mathord{\text{ℓ}}$ is less than or equal to $N$ (denoted by $\mathord{\text{hl}}$) and $\psi$ equals $s,\;d\in \mathbb{N} \mapsto \mathord{\text{map}}\left(C, T\right).\mathord{\text{letterConj}}\left(h, s, \left(\mathord{\text{map}}\left(C, T\right).\mathord{\text{letterConj}}\left(h^{-1}, s - d, \mathord{\text{of}}\left(b, c \mapsto X\left(\left(s - d, b, c\right)\right)\right)\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}^{\mathord{\text{T.P}}^{d}}\right)\right)\right)\right)$ (denoted by $\mathord{\text{hψ}}$) and For any parameter $j$, if $j$ does not equal $i$, then $\mathord{\text{weight}}\left(\left(\mathord{\text{T.indexWeight}}\left(\mathord{\text{ℓ}}, a, a', \mathord{\cdot}.1\right)\right), \mathord{\text{ν.curry}}\left(j\right)\right)$ equals $\mathord{\text{weight}}\left(\left(\mathord{\text{T.indexWeight}}\left(\mathord{\text{ℓ}}, a, a', \mathord{\cdot}.2\right)\right), \mathord{\text{ν.curry}}\left(j\right)\right)$ (denoted by $e$) and $2 \cdot c + 1$ is less than $\left\lvert \mathord{\text{weight}}\left(\mathord{\text{T.excessWeight}}\left(i + \mathord{\text{ℓ}}, a, a'\right), \mathord{\text{exponentOf}}\left(\beta\right)\right) - \mathord{\text{weight}}\left(\left(\mathord{\text{T.indexWeight}}\left(\mathord{\text{ℓ}}, a, a', \mathord{\cdot}.1\right)\right), \mathord{\text{ν.curry}}\left(i\right)\right) \right\rvert$ (denoted by $g$), $\mathord{\text{T.w}}^{c}$ divides $\mathord{\text{T.frobOperator}}\left(a', \mathord{\text{ℓ}}, n, \psi, \beta, \gamma\right).\mathord{\text{coeff}}\left(\nu\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ha}} : a + 1 = \mathord{\text{a'.1}},\; i,\; \mathord{\text{hn}} : N \cdot n \cdot k \cdot \left(\mathord{\text{ℓ}} + 2\right) \le \mathord{\text{T.P}}^{\mathord{\text{ℓ}}},\; \mathord{\text{hl}} : \mathord{\text{ℓ}} \le N,\; h,\; \psi,\; \mathord{\text{hψ}} : \psi = \left(s,\;d\in \mathbb{N} \mapsto \mathord{\text{map}}\left(C, T\right).\mathord{\text{letterConj}}\left(h, s, \left(\mathord{\text{map}}\left(C, T\right).\mathord{\text{letterConj}}\left(h^{-1}, s - d, \mathord{\text{of}}\left(b, c \mapsto X\left(\left(s - d, b, c\right)\right)\right)\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}^{\mathord{\text{T.P}}^{d}}\right)\right)\right)\right)\right),\; c\in \mathbb{N},\; e : \forall\, j,\quad j \ne i \Longrightarrow \mathord{\text{weight}}\left(\left(\mathord{\text{T.indexWeight}}\left(\mathord{\text{ℓ}}, a, a', \mathord{\cdot}.1\right)\right), \mathord{\text{ν.curry}}\left(j\right)\right) = \mathord{\text{weight}}\left(\left(\mathord{\text{T.indexWeight}}\left(\mathord{\text{ℓ}}, a, a', \mathord{\cdot}.2\right)\right), \mathord{\text{ν.curry}}\left(j\right)\right),\; g : 2 \cdot c + 1 < \left\lvert \mathord{\text{weight}}\left(\mathord{\text{T.excessWeight}}\left(i + \mathord{\text{ℓ}}, a, a'\right), \mathord{\text{exponentOf}}\left(\beta\right)\right) - \mathord{\text{weight}}\left(\left(\mathord{\text{T.indexWeight}}\left(\mathord{\text{ℓ}}, a, a', \mathord{\cdot}.1\right)\right), \mathord{\text{ν.curry}}\left(i\right)\right) \right\rvert, \\
\mathord{\text{T.w}}^{c} \mid \mathord{\text{T.frobOperator}}\left(a', \mathord{\text{ℓ}}, n, \psi, \beta, \gamma\right).\mathord{\text{coeff}}\left(\nu\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma pow_dvd_coeff_conj_frobOperator (ha : a + 1 = a'.1) i (hn : N * n * k * (ℓ + 2) ≤
  T.P ^ ℓ) (hl : ℓ ≤ N) h {ψ} (hψ : ψ = fun s (d : ℕ) ↦ (map C T).letterConj h s
  (((map C T).letterConj h⁻¹ (s - d) (of fun b c ↦ X (s - d, b, c))).map (· ^ T.P ^ d))) {c : ℕ}
  (e : ∀ j ≠ i, weight (T.indexWeight ℓ a a' ·.1) (ν.curry j) = weight (T.indexWeight ℓ a a' ·.2)
  (ν.curry j)) (g : 2 * c + 1 < |weight (T.excessWeight (i + ℓ) a a') (exponentOf β) - weight
  (T.indexWeight ℓ a a' ·.1) (ν.curry i)|) : T.w ^ c ∣ (T.frobOperator a' ℓ n ψ β γ).coeff ν
```

## `degree_le_of_coeff_frobOperator`

**Lemma**

For any parameter $j$, assuming $\mathord{\text{T.frobOperator}}\left(\left(k := k\right), r, \mathord{\text{ℓ}}, n, \mathord{\text{T.frobGenericMatrix}}, \beta, \gamma\right).\mathord{\text{coeff}}\left(\nu\right)$ does not equal $0$ (denoted by $e$), $\mathord{\text{degree}}\left(\mathord{\text{ν.curry}}\left(j\right)\right)$ is less than or equal to $N \cdot \left(n \cdot \left(k \cdot \left(\left(\mathord{\text{ℓ}} + 2\right) \cdot \mathord{\text{T.P}}^{\mathord{\text{ℓ}}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{T.frobOperator}}\left(\left(k := k\right), r, \mathord{\text{ℓ}}, n, \mathord{\text{T.frobGenericMatrix}}, \beta, \gamma\right).\mathord{\text{coeff}}\left(\nu\right) \ne 0,\; j, \\
\mathord{\text{degree}}\left(\mathord{\text{ν.curry}}\left(j\right)\right) \le N \cdot \left(n \cdot \left(k \cdot \left(\left(\mathord{\text{ℓ}} + 2\right) \cdot \mathord{\text{T.P}}^{\mathord{\text{ℓ}}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma degree_le_of_coeff_frobOperator (e : (T.frobOperator (k := k) r ℓ n
  T.frobGenericMatrix β γ).coeff ν ≠ 0) j : degree (ν.curry j) ≤ N *
    (n * (k * ((ℓ + 2) * T.P ^ ℓ)))
```

## Lean context

```lean
noncomputable section

namespace TwistingData

open MvPolynomial Matrix Finsupp SetLike IsRealFiltration Ideal.Quotient Fintype Function List Nat

variable {N k W O R} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O] [CommRing R]
  (T : TwistingData N W O) (h : GL (Fin k) W) (s : ZMod N) (r ℓ n d : ℕ) (a a' : Fin k)
  (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R)

variable {r ℓ n d s a a' h ψ β γ ν}

attribute [local simp] weight_eq_sum sum_prod_type_right indexWeight letterConj mul_sub map
  Matrix.mul_apply letterMatrix deepIndicator

omit [NeZero N] in
```
