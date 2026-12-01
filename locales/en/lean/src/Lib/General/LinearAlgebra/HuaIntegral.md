# Mathematical notes on `HuaIntegral.lean`

Source file `src/Lib/General/LinearAlgebra/HuaIntegral.lean`

Declarations identified: 36.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Known result: the Ostrowski-Taussky inequality and an upper bound for Hua's determinant integral.
> Here the determinant of a complex matrix is bounded below through any positive semidefinite matrix
> under twice its hermitian part. Hua's integral is given only as an upper bound, with an affine
> change of the rows, in place of the exact value. Source: Ostrowski and Taussky, 1951; Hua, Harmonic
> Analysis in the Classical Domains, 1963.
> 
> This file: Real Heisenberg bicharacter, Gaussian vacuum, creation and annihilation operators, Lie
> algebra action. Euclidean volume normalised by Gaussian integral one; products and powers. Principal
> minors: norm bound, multiplicativity, Jacobi's complementary minor theorem. Upper bound for Hua's
> determinant integral; beta-type integrals.

## `realHeis`

> For signs ε, the Heisenberg datum on ℂ^ι given by the continuous unit-modulus bicharacter
> β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 24)**

```lean
def realHeis : Heisenberg (ι → ℂ) := by
  use fun x y ↦ ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2).exp
  repeat simp [← Complex.exp_add] <;> grind
  simp [signMatrix, dotProduct]; grind; fun_prop
```

## `realVac`

> The function on ℂ^ι sending x to exp(−|x|²/2).

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 30)**

```lean
def realVac := (-(star x ⬝ᵥ x) / 2).exp
```

## `posProj`

> The diagonal complex matrix P₊ with entry 1 where ε_i = 1 and 0 elsewhere; for −ε it is the
> projection P₋ on the negative coordinates.

**Definition**

define $\mathord{\text{posProj}}$ as $\mathord{\text{diagonal}}\left(i \mapsto \mathord{\text{ite}}\left(\varepsilon\left(i\right) = 1, \left(1 : \mathbb{C}\right), 0\right)\right)$.

$$
\mathord{\text{posProj}} = \mathord{\text{diagonal}}\left(i \mapsto \mathord{\text{ite}}\left(\varepsilon\left(i\right) = 1, \left(1 : \mathbb{C}\right), 0\right)\right)
$$

**Lean declaration (line 34)**

```lean
def posProj := diagonal fun i ↦ ite (ε i = 1) (1 : ℂ) 0
```

## `holCoord`

> For signs ε and x in ℂ^ι, the vector whose i-th coordinate is the conjugate of xᵢ if εᵢ = 1
> and xᵢ otherwise.

**Definition**

define $\mathord{\text{holCoord}}$ as $\left(1 + \mathord{\text{posProj}}\left(\varepsilon\right).\mathord{\text{mulVecBilin}}\left(\mathbb{R}, \mathbb{R}\right) \cdot \left(\mathord{\text{starL'}}\left(\mathbb{R}\right).1.1 - 1\right)\right).\mathord{\text{toContinuousLinearMap}}$.

$$
\mathord{\text{holCoord}} = \left(1 + \mathord{\text{posProj}}\left(\varepsilon\right).\mathord{\text{mulVecBilin}}\left(\mathbb{R}, \mathbb{R}\right) \cdot \left(\mathord{\text{starL'}}\left(\mathbb{R}\right).1.1 - 1\right)\right).\mathord{\text{toContinuousLinearMap}}
$$

**Lean declaration (line 38)**

```lean
def holCoord := (1 + (posProj ε).mulVecBilin ℝ ℝ * ((starL' ℝ).1.1 - 1)).toContinuousLinearMap
```

## `holCoord_eq`

**Lemma**

$\mathord{\text{holCoord}}\left(\varepsilon, x\right)$ equals $i \mapsto \mathord{\text{ite}}\left(\varepsilon\left(i\right) = 1, \mathord{\text{star}}\left(x, i\right), x\left(i\right)\right)$.

$$
\mathord{\text{holCoord}}\left(\varepsilon, x\right) = \left(i \mapsto \mathord{\text{ite}}\left(\varepsilon\left(i\right) = 1, \mathord{\text{star}}\left(x, i\right), x\left(i\right)\right)\right)
$$

**Lean declaration (line 40)**

```lean
lemma holCoord_eq : holCoord ε x = fun i ↦
  ite (ε i = 1) (star x i) (x i)
```

## `raiseOp`

> For signs ε and index a, the linear operator on complex polynomials: multiplication by X_a
> if ε_a = 1, otherwise −∂/∂X_a.

**Definition**

define $\mathord{\text{raiseOp}}$ as $\mathord{\text{ite}}\left(\varepsilon\left(a\right) = 1, \mathord{\text{.mulLeft}}\left(\mathbb{C}, X\left(a\right)\right), -\mathord{\text{pderiv}}\left(a\right).1\right)$.

$$
\mathord{\text{raiseOp}} = \mathord{\text{ite}}\left(\varepsilon\left(a\right) = 1, \mathord{\text{.mulLeft}}\left(\mathbb{C}, X\left(a\right)\right), -\mathord{\text{pderiv}}\left(a\right).1\right)
$$

**Lean declaration (line 45)**

```lean
def raiseOp := ite (ε a = 1) (.mulLeft ℂ (X a)) (-(pderiv a).1)
```

## `lowerOp`

> For signs ε and index a, the linear operator on complex polynomials: ∂/∂X_a if ε_a = 1,
> otherwise multiplication by X_a.

**Definition**

define $\mathord{\text{lowerOp}}$ as $\mathord{\text{ite}}\left(\varepsilon\left(a\right) = 1, \mathord{\text{pderiv}}\left(a\right).1, \mathord{\text{.mulLeft}}\left(\mathbb{C}, X\left(a\right)\right)\right)$.

$$
\mathord{\text{lowerOp}} = \mathord{\text{ite}}\left(\varepsilon\left(a\right) = 1, \mathord{\text{pderiv}}\left(a\right).1, \mathord{\text{.mulLeft}}\left(\mathbb{C}, X\left(a\right)\right)\right)
$$

**Lean declaration (line 49)**

```lean
def lowerOp := ite (ε a = 1) (pderiv a).1 (.mulLeft ℂ (X a))
```

## `glOp`

> For indices a, b, the composite A_a∘B_b on polynomials, with A_a = X_a or −∂_a and B_b = ∂_b
> or X_b according as the sign is positive or negative.

**Definition**

define $\mathord{\text{glOp}}$ as $\mathord{\text{raiseOp}}\left(\varepsilon, a\right) \cdot \mathord{\text{lowerOp}}\left(\varepsilon, b\right)$.

$$
\mathord{\text{glOp}} = \mathord{\text{raiseOp}}\left(\varepsilon, a\right) \cdot \mathord{\text{lowerOp}}\left(\varepsilon, b\right)
$$

**Lean declaration (line 53)**

```lean
def glOp := raiseOp ε a * lowerOp ε b
```

## `weilDeriv`

> For signs ε, the complex-linear map from ι×ι matrices to operators on polynomials, u ↦
> Σ_{a,b} u_{ab} A_a B_b.

**Definition**

define $\mathord{\text{weilDeriv}}$ as $\sum_{a} \sum_{b} \mathord{\text{entryLinearMap}}\left(\mathbb{C}, \mathbb{C}, a, b\right).\mathord{\text{smulRight}}\left(\mathord{\text{glOp}}\left(\varepsilon, a, b\right)\right)$.

$$
\mathord{\text{weilDeriv}} = \sum_{a} \sum_{b} \mathord{\text{entryLinearMap}}\left(\mathbb{C}, \mathbb{C}, a, b\right).\mathord{\text{smulRight}}\left(\mathord{\text{glOp}}\left(\varepsilon, a, b\right)\right)
$$

**Lean declaration (line 57)**

```lean
def weilDeriv := ∑ a, ∑ b, (entryLinearMap ℂ ℂ a b).smulRight (glOp ε a b)
```

## `heisDeriv`

> With ζ = `holCoord` ε, for x in ℂ^ι the operator Σᵢ (conj(ζᵢ(x))·Xᵢ − ζᵢ(x)·∂/∂Xᵢ) on complex
> polynomials.

**Definition**

define $\mathord{\text{heisDeriv}}$ as $\sum_{i} \left(x\left(i\right) \cdot \mathord{\text{raiseOp}}\left(\varepsilon, i\right) - \mathord{\text{star}}\left(x\left(i\right) \cdot \varepsilon\left(i\right)\right) \cdot \mathord{\text{lowerOp}}\left(\varepsilon, i\right)\right)$.

$$
\mathord{\text{heisDeriv}} = \sum_{i} \left(x\left(i\right) \cdot \mathord{\text{raiseOp}}\left(\varepsilon, i\right) - \mathord{\text{star}}\left(x\left(i\right) \cdot \varepsilon\left(i\right)\right) \cdot \mathord{\text{lowerOp}}\left(\varepsilon, i\right)\right)
$$

**Lean declaration (line 61)**

```lean
def heisDeriv := ∑ i, (x i • raiseOp ε i - star (x i * ε i) • lowerOp ε i)
```

## `HasGaussianIntegral`

> The volume on V is Gaussian-normalised for the real function q with exponent a: ∫ exp(−t
> q(x)) dx = (π/t)^a for all t > 0.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 68)**

```lean
class HasGaussianIntegral (a : outParam ℝ) (q : outParam (V → ℝ)) where
  integral_exp_eq {t} : 0 < t → ∫ x, Real.exp (-t * q x) = (π / t) ^ a
```

## `lintegral_inv_add_rpow`

> Let the volume on V be σ-finite, q ≥ 0 measurable, and ∫ exp(−tq) = (π/t)^a for all t > 0.
> For c > 0, s > 0, s > a: ∫ (c + q)^{−s} = π^a c^{a−s} Γ(s−a)/Γ(s).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 75)**

```lean
lemma lintegral_inv_add_rpow {s c} (hc : 0 < c) (ha : a < s) (h0 : ∀ x, 0 ≤ q x) (hs : 0 < s)
    (hq : Measurable q := by fun_prop) : ∫⁻ x, .ofReal ((c + q x)⁻¹ ^ s) =
    .ofReal (π ^ a / Real.Gamma s * ((1 / c) ^ (s - a) * Real.Gamma (s - a))) := by
  have j {β m ν f c} (e : @integral β _ _ _ m ν f = c) hc :=
    e ▸ ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (e.trans_ne hc))
  have k {a} r c ha hr (_ : 0 < c) := j (@integral_rpow_mul_exp_neg_mul_Ioi a r ha hr ▸
    integral_const_mul c _) (by positivity) (ae_restrict_of_forall_mem (by simp) (by simp; bound))
  rw [lintegral_congr fun x ↦ .trans (by field_simp) (k (c + q x) s.Gamma⁻¹ hs (by grind) ?_),
    lintegral_lintegral_swap (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi
    fun t (p : 0 < t) ↦ (j ?_ ?_ (.of_forall ?_)).symm, k]
  any_goals finiteness
  simp_all [← neg_mul, h.1, mul_comm _ t, mul_add, Real.exp_add, rpow_sub,
    div_rpow, le_of_lt, pi_pos, field]
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{HasGaussianIntegral}}\left(\mathbb{R}, \mathord{\text{\_}}, \frac{1}{2}, \left(\mathord{\cdot}^{2}\right)\right)$.

$$
\mathord{@}\mathord{\text{HasGaussianIntegral}}\left(\mathbb{R}, \mathord{\text{\_}}, \frac{1}{2}, \left(\mathord{\cdot}^{2}\right)\right)
$$

**Lean declaration (line 89)**

```lean
instance : @HasGaussianIntegral ℝ _ (1 / 2) (· ^ 2)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{HasGaussianIntegral}}\left(\mathbb{C}, \mathord{\text{\_}}, 1, \left(\left\lVert \mathord{\cdot} \right\rVert^{2}\right)\right)$.

$$
\mathord{@}\mathord{\text{HasGaussianIntegral}}\left(\mathbb{C}, \mathord{\text{\_}}, 1, \left(\left\lVert \mathord{\cdot} \right\rVert^{2}\right)\right)
$$

**Lean declaration (line 91)**

```lean
instance : @HasGaussianIntegral ℂ _ 1 (‖·‖ ^ 2)
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{HasGaussianIntegral}}\left(b, q'\right)$ is available, provide an instance of $\mathord{\text{HasGaussianIntegral}}\left(a + b, x : V \times W \mapsto q\left(\mathord{\text{x.1}}\right) + q'\left(\mathord{\text{x.2}}\right)\right)$.

$$
\mathord{\text{HasGaussianIntegral}}\left(a + b, x : V \times W \mapsto q\left(\mathord{\text{x.1}}\right) + q'\left(\mathord{\text{x.2}}\right)\right)
$$

**Lean declaration (line 93)**

```lean
instance [k : HasGaussianIntegral b q'] : HasGaussianIntegral (a + b) fun x : V × W ↦
  q x.1 + q' x.2
```

## `HasGaussianIntegral.pi`

**Typeclass instance**

provide an instance of $\mathord{\text{HasGaussianIntegral}}\left(a \cdot \mathord{\text{card}}\left(\iota\right), x : \iota \to V \mapsto \sum_{i} q\left(x\left(i\right)\right)\right)$.

$$
\mathord{\text{HasGaussianIntegral}}\left(a \cdot \mathord{\text{card}}\left(\iota\right), x : \iota \to V \mapsto \sum_{i} q\left(x\left(i\right)\right)\right)
$$

**Lean declaration (line 97)**

```lean
instance HasGaussianIntegral.pi : HasGaussianIntegral (a * card ι) fun x : ι → V ↦ ∑ i, q (x i)
```

## `pow_le_exp_log_factorial_add`

> For a natural number l, real x ≥ 0 and real v: x^l ≤ l!·exp(lv + x·e^{−v}).

**Lemma**

For any natural number $l$, parameter of type $\mathord{\text{NNReal}}$ $x$, parameter $v$, $x^{l}$ is less than or equal to $\mathord{\text{Real.exp}}\left(\mathord{\text{.log}}\left(\mathord{\text{l.factorial}}\right) + l \cdot v + \frac{x}{\mathord{\text{.exp}}\left(v\right)}\right)$.

$$
\begin{gathered}
\forall\, l\in \mathbb{N},\; x : \mathord{\text{NNReal}},\; v, \\
x^{l} \le \mathord{\text{Real.exp}}\left(\mathord{\text{.log}}\left(\mathord{\text{l.factorial}}\right) + l \cdot v + \frac{x}{\mathord{\text{.exp}}\left(v\right)}\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma pow_le_exp_log_factorial_add (l : ℕ) (x : NNReal) v : x ^ l ≤ Real.exp (.log l.factorial + l *
  v + x / .exp v)
```

## `principalMinor`

> The principal minor of the complex matrix y on the set of indices satisfying the condition p.

**Definition**

Given parameter $p$, an instance of $\mathord{@}\mathord{\text{DecidablePred}}\left(n, p\right)$ is available, define $\mathord{\text{principalMinor}}\left(p\right)$ as $\mathord{\text{toSquareBlockProp}}\left(y, p\right).\mathord{\text{det}}$ with values of type $\mathbb{C}$.

$$
\mathord{\text{principalMinor}}\left(p\right) = \mathord{\text{toSquareBlockProp}}\left(y, p\right).\mathord{\text{det}}
$$

**Lean declaration (line 111)**

```lean
def principalMinor p [@DecidablePred n p] : ℂ := (toSquareBlockProp y p).det
```

## `norm_principalMinor_le_pow`

> A principal minor of size k of x has modulus at most ‖x‖^k (operator norm).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 114)**

```lean
lemma norm_principalMinor_le_pow : ‖principalMinor x p‖ ≤ ‖x‖ ^ Fintype.card {i // p i} := by
  simpa [← sq, pow_right_comm, sq_le_sq, toBlock_diagonal_self] using!
    norm_det_le_norm_det_of_posSemidef
    (x.toBlock p p).posSemidef_conjTranspose_mul_self (le_of_add_le_of_nonneg_left
    ((toBlock_mul_eq_add p p p _ x).ge.trans (star_mul_le_algebraMap_norm_sq (a := x).submatrix
    _)) (posSemidef_conjTranspose_mul_self _).nonneg) (Q := toBlock _ p p)
```

## `principalMinor_eq_det`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 125)**

```lean
@[local simp low] lemma principalMinor_eq_det : principalMinor x p =
  (1 - diagonal (if p · then 1 else 0) * (1 - x)).det := by rw [twoBlockTriangular_det₀ _ p,
  principalMinor, (_ : toSquareBlockProp _ (¬p ·) = 1)] <;> aesop
```

## `principalMinor_fromBlocks`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 129)**

```lean
lemma principalMinor_fromBlocks {y p} [@DecidablePred (n ⊕ m) p] :
  principalMinor (fromBlocks x 0 0 y) p = principalMinor x (p <| .inl
  ·) * principalMinor y (p <| .inr ·) := by simp [← det_fromBlocks_zero₂₁' _ _ 0, fromBlocks]; aesop
```

## `principalMinor_blockDiagonal`

**Lemma**

For any parameter $u$, $p$, assuming an instance of $\mathord{@}\mathord{\text{DecidablePred}}\left(m \times n, p\right)$ is available, $\mathord{\text{principalMinor}}\left(\mathord{\text{blockDiagonal}}\left(u\right).\mathord{\text{submatrix}}\left(\mathord{\text{.swap}}, \mathord{\text{.swap}}\right), p\right)$ equals $\prod_{\tau} \mathord{\text{principalMinor}}\left(u\left(\tau\right), \left(p\left(\left\langle \tau, \mathord{\cdot} \right\rangle\right)\right)\right)$.

$$
\begin{gathered}
\forall\, u, p,\; \left[\mathord{@}\mathord{\text{DecidablePred}}\left(m \times n, p\right)\right], \\
\mathord{\text{principalMinor}}\left(\mathord{\text{blockDiagonal}}\left(u\right).\mathord{\text{submatrix}}\left(\mathord{\text{.swap}}, \mathord{\text{.swap}}\right), p\right) = \prod_{\tau} \mathord{\text{principalMinor}}\left(u\left(\tau\right), \left(p\left(\left\langle \tau, \mathord{\cdot} \right\rangle\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
@[simp] lemma principalMinor_blockDiagonal u p [@DecidablePred (m × n) p] : principalMinor
  ((blockDiagonal u).submatrix .swap .swap) p = ∏ τ, principalMinor (u τ) (p ⟨τ, ·⟩)
```

## `jacobi_complementary_minor`

> Jacobi's complementary minor identity: for a complex square matrix x with det x ≠ 0, the
> principal minor of x⁻¹ on the indices satisfying p equals the principal minor of x on the
> complementary indices divided by det x.

**Lemma**

assuming $\mathord{\text{x.det}}$ does not equal $0$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{principalMinor}}\left(x^{-1}, p\right)$ equals $\frac{\mathord{\text{principalMinor}}\left(x, \left(\neg p\left(\mathord{\cdot}\right)\right)\right)}{\mathord{\text{x.det}}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : \mathord{\text{x.det}} \ne 0, \\
\mathord{\text{principalMinor}}\left(x^{-1}, p\right) = \frac{\mathord{\text{principalMinor}}\left(x, \left(\neg p\left(\mathord{\cdot}\right)\right)\right)}{\mathord{\text{x.det}}}
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma jacobi_complementary_minor (hx : x.det ≠ 0) : principalMinor x⁻¹ p =
  principalMinor x (¬p ·) / x.det
```

## `continuous_principalMinor`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{principalMinor}}\left(\mathord{\cdot}, p\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{principalMinor}}\left(\mathord{\cdot}, p\right)\right)\right)
$$

**Lean declaration (line 143)**

```lean
@[fun_prop] lemma continuous_principalMinor : Continuous (principalMinor · p)
```

## `principalMinor_of_forall`

**Lemma**

For any parameter of type $\forall\, i,\quad p\left(i\right)$ $h$, $\mathord{\text{principalMinor}}\left(x, p\right)$ equals $\mathord{\text{x.det}}$.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad p\left(i\right), \\
\mathord{\text{principalMinor}}\left(x, p\right) = \mathord{\text{x.det}}
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma principalMinor_of_forall (h : ∀ i, p i) : principalMinor x p = x.det
```

## `principalMinor_of_forall_not`

**Lemma**

assuming For any parameter $i$, it is not the case that $p\left(i\right)$ holds (denoted by $h$), $\mathord{\text{principalMinor}}\left(x, p\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad \neg p\left(i\right), \\
\mathord{\text{principalMinor}}\left(x, p\right) = 1
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma principalMinor_of_forall_not (h : ∀ i, ¬p i) : principalMinor x p = 1
```

## `principalMinor_one`

**Lemma**

$\mathord{\text{principalMinor}}\left(1, p\right)$ equals $1$.

$$
\mathord{\text{principalMinor}}\left(1, p\right) = 1
$$

**Lean declaration (line 149)**

```lean
@[simp] lemma principalMinor_one : principalMinor 1 p = 1
```

## `principalMinor_transpose`

**Lemma**

$\mathord{\text{principalMinor}}\left(\mathord{\text{xᵀ}}, p\right)$ equals $\mathord{\text{principalMinor}}\left(x, p\right)$.

$$
\mathord{\text{principalMinor}}\left(\mathord{\text{xᵀ}}, p\right) = \mathord{\text{principalMinor}}\left(x, p\right)
$$

**Lean declaration (line 151)**

```lean
@[simp] lemma principalMinor_transpose : principalMinor xᵀ p = principalMinor x p
```

## `principalMinor_conjTranspose`

**Lemma**

$\mathord{\text{principalMinor}}\left(\mathord{\text{xᴴ}}, p\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{principalMinor}}\left(x, p\right)\right)$.

$$
\mathord{\text{principalMinor}}\left(\mathord{\text{xᴴ}}, p\right) = \mathord{\text{conj}}\left(\mathord{\text{principalMinor}}\left(x, p\right)\right)
$$

**Lean declaration (line 153)**

```lean
@[simp] lemma principalMinor_conjTranspose : principalMinor xᴴ p = conj (principalMinor x p)
```

## `principalMinor_mul`

> If x_ij = 0 or b_jk = 0 whenever i and k satisfy p and j does not, the principal minors on p
> satisfy Δ_p(xb) = Δ_p(x)Δ_p(b).

**Lemma**

assuming For any parameter $i$, $j$, $k$, if $p\left(i\right)$ holds and it is not the case that $p\left(j\right)$ holds and $p\left(k\right)$ holds, then $x\left(i, j\right)$ equals $0$ or $b\left(j, k\right)$ equals $0$ (denoted by $h$), $\mathord{\text{principalMinor}}\left(x \cdot b, p\right)$ equals $\mathord{\text{principalMinor}}\left(x, p\right) \cdot \mathord{\text{principalMinor}}\left(b, p\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, i, j, k,\quad p\left(i\right) \Longrightarrow \neg p\left(j\right) \Longrightarrow p\left(k\right) \Longrightarrow x\left(i, j\right) = 0 \lor b\left(j, k\right) = 0, \\
\mathord{\text{principalMinor}}\left(x \cdot b, p\right) = \mathord{\text{principalMinor}}\left(x, p\right) \cdot \mathord{\text{principalMinor}}\left(b, p\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma principalMinor_mul (h : ∀ i j k, p i → ¬p j → p k → x i j = 0 ∨ b j k = 0) :
  principalMinor (x * b) p = principalMinor x p * principalMinor b p
```

## `principalMinor_submatrix`

**Lemma**

For any parameter of type $m \simeq n$ $e$, $\mathord{\text{principalMinor}}\left(\mathord{\text{x.submatrix}}\left(e, e\right), \left(p \mathbin{<\!|} e\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{principalMinor}}\left(x, p\right)$.

$$
\begin{gathered}
\forall\, e : m \simeq n, \\
\mathord{\text{principalMinor}}\left(\mathord{\text{x.submatrix}}\left(e, e\right), \left(p \mathbin{<\!|} e\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{principalMinor}}\left(x, p\right)
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
lemma principalMinor_submatrix (e : m ≃ n) : principalMinor (x.submatrix e e) (p <| e ·) =
  principalMinor x p
```

## `U.principalMinor_coe_inv`

> For g in U(diag ε), each principal minor of g⁻¹ is the complex conjugate of the same
> principal minor of g.

**Lemma**

$\mathord{\text{principalMinor}}\left(\uparrow g^{-1}, p\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{principalMinor}}\left(g, p\right)\right)$.

$$
\mathord{\text{principalMinor}}\left(\uparrow g^{-1}, p\right) = \mathord{\text{conj}}\left(\mathord{\text{principalMinor}}\left(g, p\right)\right)
$$

**Lean declaration (line 167)**

```lean
lemma U.principalMinor_coe_inv : principalMinor ↑g⁻¹ p = conj
  (principalMinor g p)
```

## `U.principalMinor_compl`

> For g in U(diag ε), the principal minor on the complement of p is det g times the conjugate
> of the principal minor on p.

**Lemma**

$\mathord{\text{principalMinor}}\left(g, \left(\neg p\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{g.1.1.det}} \cdot \mathord{\text{conj}}\left(\mathord{\text{principalMinor}}\left(g, p\right)\right)$.

$$
\mathord{\text{principalMinor}}\left(g, \left(\neg p\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{g.1.1.det}} \cdot \mathord{\text{conj}}\left(\mathord{\text{principalMinor}}\left(g, p\right)\right)
$$

**Lean declaration (line 173)**

```lean
lemma U.principalMinor_compl : principalMinor g (¬p ·) = g.1.1.det * conj (principalMinor g p)
```

## `norm_det_le_norm_pow`

**Lemma**

$\left\lVert \mathord{\text{x.det}} \right\rVert$ is less than or equal to $\left\lVert x \right\rVert^{\mathord{\text{Fintype.card}}\left(n\right)}$.

$$
\left\lVert \mathord{\text{x.det}} \right\rVert \le \left\lVert x \right\rVert^{\mathord{\text{Fintype.card}}\left(n\right)}
$$

**Lean declaration (line 176)**

```lean
lemma norm_det_le_norm_pow : ‖x.det‖ ≤ ‖x‖ ^ Fintype.card
  n
```

## `lintegral_norm_add_rpow`

> Euler's beta integral: for Im z > 0 and s > 1/2, the integral over real t of |z + t|^{−2s}
> equals √π Γ(s − 1/2)/Γ(s) · (Im z)^{1−2s}.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 181)**

```lean
lemma lintegral_norm_add_rpow (z : ℂ) {s} (hz : 0 < z.im) (hs : 1 / 2 < s) : ∫⁻ t : ℝ,
  .ofReal (‖z + t‖ ^ (-2 * s)) = .ofReal (√π * Real.Gamma (s - 1 / 2) / Real.Gamma s * z.im ^
  (-(2 * s - 1))) := by convert! (lintegral_add_left_eq_self _ z.re).trans (lintegral_inv_add_rpow
  (pow_pos hz 2) hs sq_nonneg (by bound)) using 2 <;> simp (disch := bound) [field, ↓rpow_sub,
  ↓← sqrt_eq_rpow, ↓rpow_neg_eq_inv_rpow, rpow_mul, add_comm, Complex.norm_eq_sqrt_sq_add_sq]
```

## `hua_integral_le`

> Hua's integral bound: for M positive definite and S invertible of size k, c ≥ 0, r ≥ k, y_i
> = x_iS + a_i, the integral of c|det(M + Σ_{i∈s} y_iᴴy_i)|^{−(|s|+r)} over rows x_i ∈ ℂ^k, i
> ∈ s, is at most c(π^k/(k!|det S|²))^{|s|}|det M|^{−r}.
> 
> Known result: an upper bound for Hua's determinant integral.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 192)**

```lean
lemma hua_integral_le {ι κ : Type} [Fintype κ] {M : Matrix κ κ ℂ} S (hS : det S ≠ 0) (a :
  ι → _) (hM : M.PosDef) {c} (hc : 0 ≤ c) s {r} (hr : Fintype.card κ ≤ r) x :
  (∫⋯∫⁻_s, fun x ↦ .ofReal (c * ‖(M + ∑ i ∈ s,
  vecMulVec (star (x i ᵥ* S + a i)) (x i ᵥ* S + a i)).det‖⁻¹ ^ (s.card + r))) x ≤ .ofReal (c *
  ((π ^ Fintype.card κ / (Fintype.card κ).factorial / ‖S.det‖ ^ 2) ^ s.card * ‖M.det‖⁻¹ ^ r)) := by
  induction' s using Finset.induction with i s hi ih generalizing M r x; simp
  grw [lmarginal_insert _ (by fun_prop) hi, lintegral_mono fun v ↦ (ih (hM.add_posSemidef
    (posSemidef_vecMulVec_star_self (v ᵥ* S + a i))) hr.step (update x i v)).trans' (by
    grind [updateFinset, lmarginal])]
  obtain ⟨C, _, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hM.isStrictlyPositive
  have := by exact_mod_cast lintegral_inv_add_rpow (V := κ → ℂ) one_pos (lt_add_one _)
  simp_all [Real.Gamma_nat_eq_factorial, isUnit_iff_isUnit_det, star_eq_conjTranspose]
  grw [pow_succ' (_ / _), mul_assoc, div_mul_comm, ENNReal.ofReal_mul, ← this, add_le_add_left hr,
    ← lintegral_add_right_eq_self _ (-a i ᵥ* S⁻¹), lintegral_eq_det_mul (C * S⁻¹)ᵀ]
  simp (disch := finiteness) only [← lintegral_const_mul', ← ENNReal.ofReal_mul]; congr! 3
  any_goals simp [vecMulVec_eq Unit, mul_apply, RCLike.mul_conj, mul_pow, ↓mulVec_transpose, *,
    ← conjTranspose_replicateRow, replicateRow_vecMul, Matrix.mul_assoc, det_add_mul, add_vecMul]
  rw_mod_cast [norm_of_nonneg]; field; repeat finiteness
```

## Lean context

```lean
noncomputable section

open Matrix Complex MvPolynomial MeasureTheory Real GaussianFourier Finset Fintype

variable {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

variable {V W} [MeasureSpace.{0} V] [MeasureSpace W] {q q'} {a b ι : _} [Fintype ι] [SigmaFinite
  (@volume V _)] [SFinite (@volume W _)]

variable [h : @HasGaussianIntegral V _ a q]

open CStarAlgebra ComplexConjugate ComplexOrder MatrixOrder Norms.L2Operator Function

variable {n m} [Fintype n] [Fintype m] {x b : Matrix n n ℂ} (y) {p} [@DecidablePred n p]
  {ε : n → _} (g : USign ε)

attribute [local aesop 1%] congr

attribute [local simp] Fintype.sum_eq_zero toSquareBlockProp
```
