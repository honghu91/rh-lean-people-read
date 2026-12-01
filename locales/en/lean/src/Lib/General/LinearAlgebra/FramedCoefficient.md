# Mathematical notes on `FramedCoefficient.lean`

Source file `src/Lib/General/LinearAlgebra/FramedCoefficient.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> This file: Hilbert-Schmidt estimates, matrix logarithm and integrated Jacobi formula near the
> identity. Lagrange's identity for the top coefficient, with weights at decreasing integer nodes.
> Transport of the coefficient, its measure and product formula through a frame to U(J).

## `intDiagonal`

> The complex diagonal matrix diag(w) of an integer vector w.

**Abbreviation**

Given parameter of type $n \to \mathbb{Z}$ $w$, define $\mathord{\text{intDiagonal}}\left(w\right)$ as $\mathord{\text{diagonal}}\left(\left(\left(w\left(\mathord{\cdot}\right) : n \to \mathbb{C}\right)\right)\right)$.

$$
\mathord{\text{intDiagonal}}\left(w\right) = \mathord{\text{diagonal}}\left(\left(\left(w\left(\mathord{\cdot}\right) : n \to \mathbb{C}\right)\right)\right)
$$

**Lean declaration (line 15)**

```lean
@[simp] abbrev intDiagonal (w : n → ℤ) := diagonal (w · : n → ℂ)
```

## `frobenius_norm_sq_eq_sum`

**Lemma**

$\left\lVert X \right\rVert^{2}$ equals $\sum_{i} \sum_{j} \left\lVert X\left(i, j\right) \right\rVert^{2}$.

$$
\left\lVert X \right\rVert^{2} = \sum_{i} \sum_{j} \left\lVert X\left(i, j\right) \right\rVert^{2}
$$

**Lean declaration (line 17)**

```lean
lemma frobenius_norm_sq_eq_sum : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2
```

## `norm_trace_mul_le`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 20)**

```lean
lemma norm_trace_mul_le (a : ‖X‖ ≤ ρ := by rfl) (b : ‖Y‖ ≤ σ := by rfl) : ‖(X * Y).trace‖ ≤ ρ * σ :=
  ((innerSL ℂ (toLp 2 (toLp 2 <| Xᴴ ·))).le_of_opNorm_le_of_le (x := toLp ..)
  (by simpa using norm_star X ▸ a) b).trans' (by simp [↓X.trace_mul_comm, inner, trace, mul_apply])
```

## `trace_star_mul_self_eq_norm_sq`

**Lemma**

$\left(\mathord{\text{Xᴴ}} \cdot X\right).\mathord{\text{trace}}$ equals $\uparrow \left(\left\lVert X \right\rVert^{2}\right)$.

$$
\left(\mathord{\text{Xᴴ}} \cdot X\right).\mathord{\text{trace}} = \uparrow \left(\left\lVert X \right\rVert^{2}\right)
$$

**Lean declaration (line 24)**

```lean
lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ↑(‖X‖ ^ 2)
```

## `frobenius_norm_mul_of_unitary`

**Lemma**

For any parameter $Y$, assuming $\mathord{\text{Xᴴ}} \cdot X$ equals $1$ (denoted by $h$), $\left\lVert X \cdot Y \right\rVert$ equals $\left\lVert Y \right\rVert$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Xᴴ}} \cdot X = 1,\; Y, \\
\left\lVert X \cdot Y \right\rVert = \left\lVert Y \right\rVert
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma frobenius_norm_mul_of_unitary (h : Xᴴ * X = 1) Y : ‖X * Y‖ = ‖Y‖
```

## `norm_smul_le_of_le_one`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 30)**

```lean
lemma norm_smul_le_of_le_one (ρ : ℝ) (a : ‖X‖ ≤ σ) (h : 0 ≤ ρ ∧ ρ ≤ 1 := by grind) : ‖ρ • X‖ ≤
  σ := by grw [norm_smul_of_nonneg, h.2, a] <;> bound
```

## `inv_one_add_bounds`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 33)**

```lean
lemma inv_one_add_bounds (h : ‖X‖ ≤ σ) (hσ : σ ≤ 2⁻¹ := by nlinarith) : ((1 + X).det ≠ 0 ∧ (1 + X) *
    (1 + X)⁻¹ = 1 ∧ (1 + X)⁻¹ * (1 + X) = 1) ∧ ‖(1 + X)⁻¹ - 1‖ ≤ 2 * σ := by
  let ⟨V, e⟩ := (add_left_surjective 1).exists.1 (IsUnit.exists_left_inv
    ⟨.oneSub _ (by simp; grind), sub_neg_eq_add _ X⟩)
  simp_all [inv_eq_left_inv e, ↓mul_nonsing_inv, det_ne_zero_of_left_inverse e, mul_add, add_mul,
    add_assoc, add_eq_zero_iff_neg_eq]
  grind [norm_neg, norm_add_le, norm_mul_le_of_le (refl ‖V‖) (h.trans hσ)]
```

## `logOneAdd`

> The matrix ∫₀¹ (1+sX)⁻¹X ds, the logarithm of 1+X for small X.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 42)**

```lean
def logOneAdd (X : Matrix n n ℂ) := ∫ s in 0..1, (1 + s • X)⁻¹ * X
```

## `trace_mul_logOneAdd`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 44)**

```lean
lemma trace_mul_logOneAdd (h : ‖X‖ ≤ 2⁻¹) D : let f s := trace (D * ((1 + s • X)⁻¹ * X))
  IntervalIntegrable f MeasureTheory.volume 0 1 ∧ ∫ s in 0..1, f s = (D * logOneAdd X).trace := by
  use ?_, (traceLinearMap .. ∘ₗ .mulLeft ℂ D).toContinuousLinearMap.intervalIntegral_comp_comm
    ?_ <;> apply ContinuousOn.intervalIntegrable <;> simp [Matrix.inv_def] <;> fun_prop
    (disch := grind [inv_one_add_bounds (norm_smul_le_of_le_one _ h _)])
```

## `det_one_add_eq_exp_trace_logOneAdd`

> If X has Hilbert–Schmidt norm at most ½, then det(1+X) = exp(tr lg X), where lg is
> `logOneAdd`; an integrated form of Jacobi's formula.

**Lemma**

assuming $\left\lVert X \right\rVert$ is less than or equal to $2^{-1}$ (denoted by $h$), $\left(1 + X\right).\mathord{\text{det}}$ equals $\mathord{\text{cexp}}\left(\mathord{\text{logOneAdd}}\left(X\right).\mathord{\text{trace}}\right)$.

$$
\begin{gathered}
\forall\, h : \left\lVert X \right\rVert \le 2^{-1}, \\
\left(1 + X\right).\mathord{\text{det}} = \mathord{\text{cexp}}\left(\mathord{\text{logOneAdd}}\left(X\right).\mathord{\text{trace}}\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma det_one_add_eq_exp_trace_logOneAdd (h : ‖X‖ ≤ 2⁻¹) :
  (1 + X).det = cexp (logOneAdd X).trace
```

## `norm_logOneAdd_le`

**Lemma**

assuming $\left\lVert X \right\rVert$ is less than or equal to $2^{-1}$ (denoted by $h$), $\left\lVert \mathord{\text{logOneAdd}}\left(X\right) \right\rVert$ is less than or equal to $2 \cdot \left\lVert X \right\rVert$.

$$
\begin{gathered}
\forall\, h : \left\lVert X \right\rVert \le 2^{-1}, \\
\left\lVert \mathord{\text{logOneAdd}}\left(X\right) \right\rVert \le 2 \cdot \left\lVert X \right\rVert
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma norm_logOneAdd_le (h : ‖X‖ ≤ 2⁻¹) : ‖logOneAdd X‖ ≤ 2 * ‖X‖
```

## `norm_proj_mul_le`

**Lemma**

For any parameter of type $\mathord{\text{IsStarProjection}}\left(P\right)$ $h$, assuming $\left\lVert X \right\rVert$ is less than or equal to $\rho$ (denoted by $a$), $\left\lVert P \cdot X \right\rVert$ is less than or equal to $\rho$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsStarProjection}}\left(P\right),\; a : \left\lVert X \right\rVert \le \rho, \\
\left\lVert P \cdot X \right\rVert \le \rho
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma norm_proj_mul_le (h : IsStarProjection P) (a : ‖X‖ ≤ ρ) : ‖P * X‖ ≤ ρ
```

## `coordProj`

> The diagonal complex matrix with entry 1 at the indices satisfying the condition p and 0 at
> the other indices.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 77)**

```lean
def coordProj : Matrix n n ℂ := diagonal (if p · then 1 else 0)
```

## `isStarProjection_coordProj`

**Lemma**

$\mathord{\text{IsStarProjection}}\left(\mathord{\text{coordProj}}\left(p\right)\right)$ holds.

$$
\mathord{\text{IsStarProjection}}\left(\mathord{\text{coordProj}}\left(p\right)\right)
$$

**Lean declaration (line 79)**

```lean
lemma isStarProjection_coordProj :
  IsStarProjection (coordProj p)
```

## `norm_entryMask_le`

**Lemma**

For any parameter $r$, assuming an instance of $\mathord{\text{DecidableRel}}\left(r\right)$ is available, $\left\lVert \mathord{\text{entryMask}}\left(r, X\right) \right\rVert$ is less than or equal to $\left\lVert X \right\rVert$.

$$
\begin{gathered}
\forall\, r,\; \left[\mathord{\text{DecidableRel}}\left(r\right)\right], \\
\left\lVert \mathord{\text{entryMask}}\left(r, X\right) \right\rVert \le \left\lVert X \right\rVert
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma norm_entryMask_le {r} [DecidableRel r] : ‖entryMask r
  X‖ ≤ ‖X‖
```

## `isAccretive_of_norm_sub_one_lt`

**Lemma**

assuming $\left\lVert X - 1 \right\rVert$ is less than $1$ (denoted by $h$), $\mathord{\text{X.IsAccretive}}$ holds.

$$
\begin{gathered}
\forall\, h : \left\lVert X - 1 \right\rVert < 1, \\
\mathord{\text{X.IsAccretive}}
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma isAccretive_of_norm_sub_one_lt (h : ‖X - 1‖ < 1) : X.IsAccretive
```

## `flenstedJensen_shift_eq_conj`

**Lemma**

For any parameter of type $\mathord{\text{l.HasGap}}\left(h\right)$ $\mathord{\text{hg}}$, parameter $u$, parameter of type $\mathord{\text{X.IsAccretive}}$ $a$, parameter of type $\left(\left(1 - u\right) \cdot X\right).\mathord{\text{IsAccretive}}$ $b$, assuming For any parameter $i$, $j$, if it is not the case that ($l\left(i\right)$ is less than $l\left(j\right)$ and $\varepsilon\left(i\right)$ equals $\varepsilon\left(j\right)$), then $u\left(i, j\right)$ equals $0$ (denoted by $\mathord{\text{hu}}$), $\mathord{\text{l.flenstedJensen}}\left(1, \left(1 - u\right) \cdot X, \mathord{\text{ᴴ}}\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{l.flenstedJensen}}\left(1, X\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \mathord{\text{l.HasGap}}\left(h\right),\; u,\; \mathord{\text{hu}} : \forall\, i, j,\quad \neg \left(l\left(i\right) < l\left(j\right) \land \varepsilon\left(i\right) = \varepsilon\left(j\right)\right) \Longrightarrow u\left(i, j\right) = 0,\; a : \mathord{\text{X.IsAccretive}},\; b : \left(\left(1 - u\right) \cdot X\right).\mathord{\text{IsAccretive}}, \\
\mathord{\text{l.flenstedJensen}}\left(1, \left(1 - u\right) \cdot X, \mathord{\text{ᴴ}}\right) = \mathord{\text{conj}}\left(\mathord{\text{l.flenstedJensen}}\left(1, X\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma flenstedJensen_shift_eq_conj (hg : l.HasGap h) {u} (hu : ∀ i j, ¬(l i < l j ∧ ε i = ε j) →
  u i j = 0) (a : X.IsAccretive) (b : ((1 - u) * X).IsAccretive) :
  l.flenstedJensen 1 ((1 - u) * X)ᴴ = conj (l.flenstedJensen 1 X)
```

## `exists_lagrange_weights`

> Lagrange weights: for integers x_0 > … > x_{M−1} there are reals c_k ≥ 1 with c_k² = (−1)^k
> ∏_{j≠k}(x_k−x_j) =
> |∏_{j≠k}(x_k−x_j)| such that every real polynomial P of degree < M has X^{M−1}-coefficient
> Σ_k (−1)^k P(x_k)/c_k².

**Lemma**

For any parameter $M$, parameter of type $\mathord{\text{Fin}}\left(M\right) \to \mathbb{Z}$ $x$, parameter of type $\mathord{\text{StrictAnti}}\left(x\right)$ $\mathord{\text{hx}}$, There exists parameter of type $\mathord{\text{\_}} \to \mathbb{R}$ $c$ such that (For any parameter $k$, $1$ is less than or equal to $c\left(k\right)$ and $c\left(k\right)^{2}$ equals $\left(-1\right)^{\mathord{\text{k.1}}} \cdot \left(\prod_{j \in \mathord{\text{univ.erase}}\left(k\right)} \left(x\left(k\right) - x\left(j\right) : \mathbb{R}\right)\right)$) and (For any parameter of type $\mathbb{R}\left[X\right]$ $P$, if $\mathord{\text{P.degree}}$ is less than $M$, then $\mathord{\text{P.coeff}}\left(M - 1\right)$ equals $\sum_{k} \left(-1\right)^{\mathord{\text{k.1}}} \cdot \frac{\mathord{\text{P.eval}}\left(\left(x\left(k\right) : \mathbb{R}\right)\right)}{c\left(k\right)^{2}}$).

$$
\begin{gathered}
\forall\, M,\; x : \mathord{\text{Fin}}\left(M\right) \to \mathbb{Z},\; \mathord{\text{hx}} : \mathord{\text{StrictAnti}}\left(x\right), \\
\exists\, c : \mathord{\text{\_}} \to \mathbb{R},\quad \left(\forall\, k,\quad 1 \le c\left(k\right) \land c\left(k\right)^{2} = \left(-1\right)^{\mathord{\text{k.1}}} \cdot \left(\prod_{j \in \mathord{\text{univ.erase}}\left(k\right)} \left(x\left(k\right) - x\left(j\right) : \mathbb{R}\right)\right)\right) \land \left(\forall\, P : \mathbb{R}\left[X\right],\quad \mathord{\text{P.degree}} < M \Longrightarrow \mathord{\text{P.coeff}}\left(M - 1\right) = \sum_{k} \left(-1\right)^{\mathord{\text{k.1}}} \cdot \frac{\mathord{\text{P.eval}}\left(\left(x\left(k\right) : \mathbb{R}\right)\right)}{c\left(k\right)^{2}}\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma exists_lagrange_weights {M} {x : Fin M → ℤ} (hx : StrictAnti x) : ∃ c : _ → ℝ, (∀ k, 1 ≤ c k ∧
    c k ^ 2 = (-1) ^ k.1 * ∏ j ∈ univ.erase k, (x k - x j : ℝ)) ∧ ∀ P : ℝ[X], P.degree < M →
    P.coeff (M - 1) = ∑ k, (-1) ^ k.1 * (P.eval (x k : ℝ) / c k ^ 2)
```

## `SignFrame`

> A frame for the complex matrix J with signs ε: an invertible matrix p with pᴴJp = diag(ε).

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 117)**

```lean
class SignFrame (J ε : outParam _) where (p : GL n ℂ) (gram_eq : p.1ᴴ * J * p.1 = signMatrix ε)
```

## `frameEquiv`

> The isomorphism of topological groups U(J) → U(diag ε), g ↦ p⁻¹gp, for an invertible p with
> p*Jp = diag(ε).

**Definition**

define $\mathord{\text{frameEquiv}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{p.2}}\right).\mathord{\text{symm}}\right)$ with values of type $U\left(J\right) \simeq \mathord{\text{ₜ}} \cdot \mathord{\text{USign}}\left(\varepsilon\right)$.

$$
\mathord{\text{frameEquiv}} = \mathord{\text{.mk}}\left(\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{p.2}}\right).\mathord{\text{symm}}\right)
$$

**Lean declaration (line 123)**

```lean
def frameEquiv : U J ≃ₜ* USign ε := .mk (U.conj _ p.2).symm
```

## `HCParam.psiInFrame`

> The function g ↦ ψ_λ(p⁻¹gp) on U(J), for l = 2λ and a frame p with p*Jp = diag(ε).

**Definition**

Given parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, parameter of type $U\left(J\right)$ $g$, define $\mathord{\text{HCParam.psiInFrame}}\left(l, g\right)$ as $\mathord{\text{l.dsCoeff}}\left(\mathord{\text{frameEquiv}}\left(g\right)\right)$.

$$
\mathord{\text{HCParam.psiInFrame}}\left(l, g\right) = \mathord{\text{l.dsCoeff}}\left(\mathord{\text{frameEquiv}}\left(g\right)\right)
$$

**Lean declaration (line 126)**

```lean
def HCParam.psiInFrame (l : HCParam ε) (g : U J) := l.dsCoeff (frameEquiv g)
```

## `continuous_psiInFrame`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{l.psiInFrame}}\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{l.psiInFrame}}\right)
$$

**Lean declaration (line 129)**

```lean
@[fun_prop] lemma continuous_psiInFrame :
  Continuous l.psiInFrame
```

## `measurePreserving_frameEquiv`

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\mathord{\text{frameEquiv}}\left(\left(p := p\right)\right)\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\mathord{\text{frameEquiv}}\left(\left(p := p\right)\right)\right)
$$

**Lean declaration (line 132)**

```lean
lemma measurePreserving_frameEquiv : MeasurePreserving (frameEquiv (p := p))
```

## `integral_comp_frameEquiv`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 135)**

```lean
lemma integral_comp_frameEquiv {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : USign ε → E) :
    ∫ g, f (frameEquiv g) = ∫ g, f g :=
  measurePreserving_frameEquiv.integral_comp frameEquiv.measurableEmbedding _
```

## `isIdempotentKernel_psiInFrame`

> Let l = 2λ have gap 500n³+A for ε, n ≥ 1, J a hermitian involution, p invertible with p*Jp =
> diag(ε). Then g ↦ deg_λ·ψ_λ(p⁻¹gp) is a kernel (`IsIdempotentKernel`) on U(J) for the compact dual
> measure.

**Lemma**

For any parameter of type $\mathord{\text{l.HasLargeGap}}\left(A\right)$ $\mathord{\text{hg}}$, assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $\mathord{\text{IsIdempotentKernel}}\left(\left(\mathord{\text{l.formalDegree}} \cdot \mathord{\text{l.psiInFrame}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; \mathord{\text{hg}} : \mathord{\text{l.HasLargeGap}}\left(A\right), \\
\mathord{\text{IsIdempotentKernel}}\left(\left(\mathord{\text{l.formalDegree}} \cdot \mathord{\text{l.psiInFrame}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma isIdempotentKernel_psiInFrame [Nonempty n]
    (hg : l.HasLargeGap A) : IsIdempotentKernel (l.formalDegree *
  l.psiInFrame ·)
```

## Lean context

```lean
noncomputable section

open Matrix Finset Norms.Frobenius Complex intervalIntegral ComplexConjugate MatrixOrder WithLp

variable {n} [Fintype n] {ε h} {l : @HCParam n ε} {P X Y : Matrix n n ℂ} {ρ σ : ℝ}

variable (p) [@DecidablePred.{1} n p]

open Polynomial Lagrange Real Calc MeasureTheory

variable {n : _} [Fintype n]

variable {ε : _} {A J} {l : @HCParam n ε} [p : SignFrame J ε] [IsHermInvolution J]

omit [IsHermInvolution J] in
```
