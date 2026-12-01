# Mathematical notes on `UnitaryNorm.lean`

Source file `src/Lib/DiscreteSeries/Haar/UnitaryNorm.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth (known
> result; see Lib.DiscreteSeries.Haar.RegularRepL2).
> 
> This file: Hermitian involutions and real coordinates on skew-hermitian matrices. Operator norm and
> determinant of elements of U(p,q).

## `IsHermInvolution`

> The complex matrix J is a hermitian involution: J* = J and J² = 1.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 12)**

```lean
class IsHermInvolution {n} [Fintype n] (J :
  Matrix n n ℂ) where (isHermitian : J.IsHermitian) (mul_self : J * J = 1)
```

## `Instance 1`

**Typeclass instance**

Given parameter of type $n \to \mathord{\text{\_}}$ $\varepsilon$, provide an instance of $\mathord{\text{IsHermInvolution}}\left(\mathord{\text{signMatrix}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{IsHermInvolution}}\left(\mathord{\text{signMatrix}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 17)**

```lean
instance (ε : n → _) : IsHermInvolution (signMatrix ε)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsHermInvolution}}\left(n, \mathord{\text{\_}}, 1\right)$.

$$
\mathord{@}\mathord{\text{IsHermInvolution}}\left(n, \mathord{\text{\_}}, 1\right)
$$

**Lean declaration (line 20)**

```lean
instance : @IsHermInvolution n _ 1
```

## `IsHermInvolution.det_ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $J$, assuming an instance of $\mathord{\text{IsHermInvolution}}\left(J\right)$ is available, $\mathord{\text{J.det}}$ does not equal $0$.

$$
\begin{gathered}
\forall\, J : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right),\; \left[\mathord{\text{IsHermInvolution}}\left(J\right)\right], \\
\mathord{\text{J.det}} \ne 0
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma IsHermInvolution.det_ne_zero (J : Matrix n n ℂ) [IsHermInvolution J] : J.det ≠ 0
```

## `skewOfReal`

> The real linear map sending a real matrix y to the skew-hermitian matrix with entries i·y_aa
> on the diagonal and ((1+i)y_ab − (1−i)y_ba)/√2 off it.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 27)**

```lean
noncomputable def skewOfReal :
  Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ := by use! (fun y ↦ Matrix.of fun a b ↦ ((1 +
  Complex.I) * y a b - (1 - Complex.I) * y b a) / ite (a = b) 2 √2) <;> simp [funext_iff] <;> grind
```

## `skewCoords`

> The real linear map sending a complex matrix x to the real matrix with entries Re x_ab + Im
> x_ab, divided by √2 off the diagonal; a left inverse of `skewOfReal`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 33)**

```lean
noncomputable def skewCoords : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ := by use! (fun x ↦
  Matrix.of fun a b ↦ ((x a b).re + (x a b).im) / ite (a = b) 1 √2) <;> simp [funext_iff] <;> grind
```

## `IsHermInvolution.isUnit`

**Lemma**

$\mathord{\text{IsUnit}}\left(J\right)$ holds.

$$
\mathord{\text{IsUnit}}\left(J\right)
$$

**Lean declaration (line 36)**

```lean
lemma IsHermInvolution.isUnit : IsUnit J
```

## `IsHermInvolution.mem_unitary`

**Lemma**

$J$ belongs to $\mathord{\text{\_root\_.unitary}}\left(\mathord{\text{\_}}\right)$.

$$
J \in \mathord{\text{\_root\_.unitary}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 38)**

```lean
lemma IsHermInvolution.mem_unitary :
  J ∈ _root_.unitary _
```

## `U.norm_det`

**Lemma**

$\left\lVert \mathord{\text{g.1.1.det}} \right\rVert$ equals $1$.

$$
\left\lVert \mathord{\text{g.1.1.det}} \right\rVert = 1
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma U.norm_det : ‖g.1.1.det‖ = 1
```

## `U.norm_inv`

**Lemma**

$\left\lVert g^{-1}.1.1 \right\rVert$ equals $\left\lVert \mathord{\text{g.1.1}} \right\rVert$.

$$
\left\lVert g^{-1}.1.1 \right\rVert = \left\lVert \mathord{\text{g.1.1}} \right\rVert
$$

**Lean declaration (line 46)**

```lean
lemma U.norm_inv : ‖g⁻¹.1.1‖ = ‖g.1.1‖
```

## `U.one_le_norm`

**Lemma**

assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $1$ is less than or equal to $\left\lVert \mathord{\text{g.1.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right], \\
1 \le \left\lVert \mathord{\text{g.1.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma U.one_le_norm [Nonempty n] : 1 ≤ ‖g.1.1‖
```

## Lean context

```lean
variable {n} [Fintype n] {J : Matrix n n ℂ} [IsHermInvolution J] (g : U J)

open CStarRing Matrix.Norms.L2Operator
```
