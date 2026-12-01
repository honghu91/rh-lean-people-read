# Mathematical notes on `LogDerivative.lean`

Source file `src/Lib/DiscreteSeries/Haar/LogDerivative.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth (known
> result; see Lib.DiscreteSeries.Haar.RegularRepL2).
> 
> This file: Logarithmic derivative on U(J), determinant of congruence, measure-preserving
> isometries.

## `DifferentiableAtU`

> The condition that a map Φ from a real normed space to U(J), viewed as matrix-valued, is
> real differentiable at the point p.

**Abbreviation**

define $\mathord{\text{DifferentiableAtU}}$ as $\mathord{\text{DifferentiableAt}}\left(\mathbb{R}, \left(\Phi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), p\right)$.

$$
\mathord{\text{DifferentiableAtU}} = \mathord{\text{DifferentiableAt}}\left(\mathbb{R}, \left(\Phi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), p\right)
$$

**Lean declaration (line 19)**

```lean
abbrev DifferentiableAtU := DifferentiableAt ℝ (Φ · |>.1.1) p
```

## `logDerivU`

> For Φ: V → U(J), the real linear map v ↦ Φ(p)*J dΦ_p(v), that is the form Jg⁻¹dg pulled back
> by Φ at p.

**Definition**

define $\mathord{\text{logDerivU}}$ as $\mathord{\text{mulLeft}}\left(\mathbb{R}, \Phi\left(p\right).1.1\left(\mathord{\text{ᴴ}}\right) \cdot J\right) \circ \mathord{\text{ₗ}}\left(\left(\mathord{\text{fderiv}}\left(\mathbb{R}, \left(\Phi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), p\right)\right).1\right)$.

$$
\mathord{\text{logDerivU}} = \mathord{\text{mulLeft}}\left(\mathbb{R}, \Phi\left(p\right).1.1\left(\mathord{\text{ᴴ}}\right) \cdot J\right) \circ \mathord{\text{ₗ}}\left(\left(\mathord{\text{fderiv}}\left(\mathbb{R}, \left(\Phi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), p\right)\right).1\right)
$$

**Lean declaration (line 23)**

```lean
noncomputable def logDerivU := mulLeft ℝ ((Φ p).1.1ᴴ * J) ∘ₗ (fderiv ℝ (Φ · |>.1.1) p).1
```

## `conjTranspose_logDerivU`

**Lemma**

For any parameter of type $\mathord{\text{DifferentiableAtU}}\left(\Phi, p\right)$ $h$, parameter $v$, assuming an instance of $\mathord{\text{IsHermInvolution}}\left(J\right)$ is available, $\mathord{\text{logDerivU}}\left(\Phi, p, v, \mathord{\text{ᴴ}}\right)$ equals $-\mathord{\text{logDerivU}}\left(\Phi, p, v\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermInvolution}}\left(J\right)\right],\; h : \mathord{\text{DifferentiableAtU}}\left(\Phi, p\right),\; v, \\
\mathord{\text{logDerivU}}\left(\Phi, p, v, \mathord{\text{ᴴ}}\right) = -\mathord{\text{logDerivU}}\left(\Phi, p, v\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma conjTranspose_logDerivU [IsHermInvolution J] (h : DifferentiableAtU Φ p) v :
  (logDerivU Φ p v)ᴴ = -logDerivU Φ p v
```

## `logDerivU_mul`

**Lemma**

For any parameter $\Psi$, parameter of type $\mathord{\text{DifferentiableAtU}}\left(\Phi, p\right)$ $h$, parameter of type $\mathord{\text{DifferentiableAtU}}\left(\Psi, p\right)$ $h'$, parameter $v$, $\mathord{\text{logDerivU}}\left(p \mapsto \Phi\left(p\right) \cdot \Psi\left(p\right), p, v\right)$ equals $\Psi\left(p\right).1.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{logDerivU}}\left(\Phi, p, v\right) \cdot \Psi\left(p\right).1.1 + \mathord{\text{logDerivU}}\left(\Psi, p, v\right)$.

$$
\begin{gathered}
\forall\, \Psi,\; h : \mathord{\text{DifferentiableAtU}}\left(\Phi, p\right),\; h' : \mathord{\text{DifferentiableAtU}}\left(\Psi, p\right),\; v, \\
\mathord{\text{logDerivU}}\left(p \mapsto \Phi\left(p\right) \cdot \Psi\left(p\right), p, v\right) = \Psi\left(p\right).1.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{logDerivU}}\left(\Phi, p, v\right) \cdot \Psi\left(p\right).1.1 + \mathord{\text{logDerivU}}\left(\Psi, p, v\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma logDerivU_mul {Ψ} (h : DifferentiableAtU Φ p) (h' : DifferentiableAtU Ψ p) v :
  logDerivU (fun p ↦ Φ p * Ψ p) p v = (Ψ p).1.1ᴴ * logDerivU Φ p v * (Ψ p).1.1 + logDerivU Ψ p
  v
```

## `abs_det_skew_congruence`

> For a complex n×n matrix C, the congruence S ↦ CᴴSC on skew-hermitian matrices, written in
> the real coordinates of `skewOfReal` and `skewCoords`, has determinant of absolute value |det
> C|^{2n}.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} V$ $e$, parameter $C$, $L$, $\left\lvert \left(\mathord{\text{e.1}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewCoords}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeftRight}}, \mathbb{R}, \left(\mathord{\text{Cᴴ}}, C\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{@}\mathord{\text{skewOfReal}}, n\right) \circ \mathord{\text{ₗ}}\left(L\right)\right).\mathord{\text{det}} \right\rvert$ equals $\left\lVert \mathord{\text{C.det}} \right\rVert^{2 \cdot \mathord{\text{card}}\left(n\right)} \cdot \left\lvert \left(e \circ \mathord{\text{ₗ}}\left(L\right)\right).\mathord{\text{det}} \right\rvert$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} V,\; C, L, \\
\left\lvert \left(\mathord{\text{e.1}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{skewCoords}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeftRight}}, \mathbb{R}, \left(\mathord{\text{Cᴴ}}, C\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{@}\mathord{\text{skewOfReal}}, n\right) \circ \mathord{\text{ₗ}}\left(L\right)\right).\mathord{\text{det}} \right\rvert = \left\lVert \mathord{\text{C.det}} \right\rVert^{2 \cdot \mathord{\text{card}}\left(n\right)} \cdot \left\lvert \left(e \circ \mathord{\text{ₗ}}\left(L\right)\right).\mathord{\text{det}} \right\rvert
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma abs_det_skew_congruence (e : _ ≃ₗ[ℝ] V) C L : |(e.1 ∘ₗ skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ
    @skewOfReal n ∘ₗ L).det| = ‖C.det‖ ^ (2 * card n) * |(e ∘ₗ L).det|
```

## `Haar.det_eq_mul_of_block_triangular`

> Block triangular determinant: if an endomorphism T of V × W (finite-dimensional, real) has
> first component (v,w) ↦ Av and its W-to-W block has determinant d, then det T = det A · d.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 50)**

```lean
lemma Haar.det_eq_mul_of_block_triangular [FiniteDimensional ℝ V]
    {T : End ℝ (V × W)} (A : End ℝ V) (h : ∀ v, (T v).1 =
  A v.1) {B} (h' : B = snd .. ∘ₗ T ∘ₗ inr .. := by rfl) : T.det = A.det * B.det := by
  simp_rw [← det_toMatrix ((finBasis ℝ V).prod (finBasis ℝ W)), ← det_toMatrix (finBasis ..)]
  convert det_fromBlocks_zero₁₂' ..; simp_all [← ext_iff, toMatrix_apply]; tauto
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(V \times W, \mathord{\text{\_}}\right).\mathord{\text{IsAddHaarMeasure}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(V \times W, \mathord{\text{\_}}\right).\mathord{\text{IsAddHaarMeasure}}
$$

**Lean declaration (line 61)**

```lean
instance : (@volume (V × W) _).IsAddHaarMeasure
```

## `Instance 2`

**Typeclass instance**

Given parameter $m$, $m$ is a finite type, provide an instance of $\mathord{@}\mathord{\text{HasGaussianIntegral}}\left(\mathord{\text{Matrix}}\left(m, n, V\right), \mathord{\text{\_}}, a \cdot \mathord{\text{card}}\left(n\right) \cdot \mathord{\text{card}}\left(m\right), x \mapsto \sum_{a} \sum_{b} q\left(x\left(a, b\right)\right)\right)$.

$$
\mathord{@}\mathord{\text{HasGaussianIntegral}}\left(\mathord{\text{Matrix}}\left(m, n, V\right), \mathord{\text{\_}}, a \cdot \mathord{\text{card}}\left(n\right) \cdot \mathord{\text{card}}\left(m\right), x \mapsto \sum_{a} \sum_{b} q\left(x\left(a, b\right)\right)\right)
$$

**Lean declaration (line 63)**

```lean
instance {m} [Fintype m] : @HasGaussianIntegral (Matrix m n V) _ (a * card n * card m)
    fun x ↦ ∑ a, ∑ b, q (x a b)
```

## `circleScalar`

> For real t, the scalar matrix e^{it}·1 as an element of U(J).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 67)**

```lean
noncomputable def circleScalar (t : ℝ) : U J :=
  U.of isUnit ((t * I).exp • 1) (by simp [smul_smul, mul_conj'])
```

## `lintegral_gaussian_eq_one`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 74)**

```lean
lemma lintegral_gaussian_eq_one : ∫⁻ x, ‖rexp (-π * q x)‖ₑ = 1 := by
  simp [-neg_mul, h.1 pi_pos, ← ofReal_integral_norm_eq_lintegral_enorm (.of_integral_ne_zero _)]
```

## `HasGaussianIntegral.measurePreserving`

> If the Haar volumes on finite-dimensional real spaces V, W satisfy the Gaussian
> normalisation `HasGaussianIntegral` for q, q', then a linear isomorphism e: V → W with q'(e x) =
> q(x) for all x is measure preserving.

**Lemma**

For any parameter of type $V \mathbin{\text{≃ₗ}_{\mathbb{R}}} W$ $e$, assuming an instance of $\mathord{\text{HasGaussianIntegral}}\left(b, q'\right)$ is available and For any parameter $x$, $q'\left(e\left(x\right)\right)$ equals $q\left(x\right)$ (denoted by $\mathord{\text{he}}$), $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds.

$$
\begin{gathered}
\forall\, e : V \mathbin{\text{≃ₗ}_{\mathbb{R}}} W,\; \left[k : \mathord{\text{HasGaussianIntegral}}\left(b, q'\right)\right],\; \mathord{\text{he}} : \forall\, x,\quad q'\left(e\left(x\right)\right) = q\left(x\right), \\
\mathord{\text{MeasurePreserving}}\left(e\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma HasGaussianIntegral.measurePreserving (e : V ≃ₗ[ℝ] W) [k : HasGaussianIntegral b q'] (he :
  ∀ x, q' (e x) = q x) : MeasurePreserving e
```

## `HasGaussianIntegral.exists_measurePreserving_equiv`

> Let the volume on V satisfy `HasGaussianIntegral` for q and dim V = n². A linear map f from real
> n×n matrices to V with q(f y) = Σ y_ab² is the inverse of a measure preserving linear
> isomorphism from V to real matrices.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{R}\right) \mathbin{\text{→ₗ}_{\mathbb{R}}} V$ $f$, assuming For any parameter $y$, $q\left(f\left(y\right)\right)$ equals $\sum_{a} \sum_{b} y\left(a, b\right)^{2}$ (denoted by $\mathord{\text{hf}}$) and $\mathord{\text{finrank}}\left(\mathbb{R}, \mathord{\text{Matrix}}\left(n, n, \mathbb{R}\right)\right)$ equals $\mathord{\text{finrank}}\left(\mathbb{R}, V\right)$ (denoted by $\mathord{\text{hd}}$), There exists parameter of type $V \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}}$ $e$ such that $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds and $\Uparrow \mathord{\text{e.symm}}$ equals $f$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{Matrix}}\left(n, n, \mathbb{R}\right) \mathbin{\text{→ₗ}_{\mathbb{R}}} V,\; \mathord{\text{hf}} : \forall\, y,\quad q\left(f\left(y\right)\right) = \sum_{a} \sum_{b} y\left(a, b\right)^{2},\; \mathord{\text{hd}} : \mathord{\text{finrank}}\left(\mathbb{R}, \mathord{\text{Matrix}}\left(n, n, \mathbb{R}\right)\right) = \mathord{\text{finrank}}\left(\mathbb{R}, V\right), \\
\exists\, e : V \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}},\quad \mathord{\text{MeasurePreserving}}\left(e\right) \land \Uparrow \mathord{\text{e.symm}} = f
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma HasGaussianIntegral.exists_measurePreserving_equiv (f : Matrix n n ℝ →ₗ[ℝ] V) (hf : ∀ y,
  q (f y) = ∑ a, ∑ b, y a b ^ 2)
  (hd : finrank ℝ (Matrix n n ℝ) = finrank ℝ V) : ∃ e : V ≃ₗ[ℝ] _, MeasurePreserving e ∧
  ⇑e.symm = f
```

## Lean context

```lean
open Matrix MeasureTheory Module Real Complex LinearMap Fintype Norms.L2Operator IsHermInvolution
  MatMul

variable {n} [Fintype.{0} n] {J : Matrix n n ℂ} {V W} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (Φ : V → U J) (p)

variable {Φ p} [FiniteDimensional ℝ W]

variable [IsHermInvolution J] [FiniteDimensional ℝ V]

variable [MeasureSpace V] [BorelSpace V] [(@volume V _).IsAddHaarMeasure] [MeasureSpace W]
  [BorelSpace W] [(@volume W _).IsAddHaarMeasure] {a b q q'} [h : @HasGaussianIntegral V _ a q]

include h

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
  [(@volume V _).IsAddHaarMeasure] in
```
