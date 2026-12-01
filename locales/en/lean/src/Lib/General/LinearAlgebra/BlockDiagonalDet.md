# Mathematical notes on `BlockDiagonalDet.lean`

Source file `src/Lib/General/LinearAlgebra/BlockDiagonalDet.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> This file: |det| of the block diagonal part of g in U(p,q) is at least (‖g‖/2)².

## `norm_det_blockDiagPart`

**Lemma**

$\left\lVert \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \right\rVert$ equals $\left\lVert \mathord{\text{principalMinor}}\left(g, \left(\varepsilon\left(\mathord{\cdot}\right) = \sigma\right)\right) \right\rVert^{2}$.

$$
\left\lVert \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \right\rVert = \left\lVert \mathord{\text{principalMinor}}\left(g, \left(\varepsilon\left(\mathord{\cdot}\right) = \sigma\right)\right) \right\rVert^{2}
$$

**Lean declaration (line 11)**

```lean
lemma norm_det_blockDiagPart : ‖(blockDiagPart ε g).det‖ = ‖principalMinor g (ε · =
  σ)‖ ^ 2
```

## `U.principalMinor_sign_ne_zero`

**Lemma**

$\mathord{\text{principalMinor}}\left(g, \left(\varepsilon\left(\mathord{\cdot}\right) = \sigma\right)\right)$ does not equal $0$.

$$
\mathord{\text{principalMinor}}\left(g, \left(\varepsilon\left(\mathord{\cdot}\right) = \sigma\right)\right) \ne 0
$$

**Lean declaration (line 16)**

```lean
@[simp] lemma U.principalMinor_sign_ne_zero : principalMinor g (ε · = σ) ≠ 0
```

## `sq_le_norm_det_blockDiagPart`

**Lemma**

assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $\frac{\left\lVert \mathord{\text{g.1.1}} \right\rVert}{2}^{2}$ is less than or equal to $\left\lVert \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \right\rVert$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right], \\
\frac{\left\lVert \mathord{\text{g.1.1}} \right\rVert}{2}^{2} \le \left\lVert \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma sq_le_norm_det_blockDiagPart [Nonempty n] :
  (‖g.1.1‖ / 2) ^ 2 ≤ ‖(blockDiagPart ε g).det‖
```

## Lean context

```lean
open Matrix Norms.L2Operator MatrixOrder CStarAlgebra Finset Real Unitary Complex U CStarRing Sgn

variable {n} [Fintype.{0} n] {ε} (σ) (g : @USign n _ ε)
```
