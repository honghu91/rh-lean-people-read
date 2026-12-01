# Mathematical notes on `PsiDecay.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/PsiDecay.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
> (known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> This file: Decay of the coefficient like (2/‖g‖)^h, constant free of the parameter.

## `weightMinors_pos`

**Lemma**

For any parameter $z$, parameter of type $\mathord{\text{PosDef}}\left(z\right)$ $\mathord{\text{hz}}$, parameter $w$, $0$ is less than $\mathord{@}\mathord{\text{weightMinors}}\left(n, \mathord{\text{\_}}, w, z\right)$.

$$
\begin{gathered}
\forall\, z,\; \mathord{\text{hz}} : \mathord{\text{PosDef}}\left(z\right),\; w, \\
0 < \mathord{@}\mathord{\text{weightMinors}}\left(n, \mathord{\text{\_}}, w, z\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma weightMinors_pos {z} (hz :
  PosDef z) w : 0 < @weightMinors n _ w z
```

## `norm_dsCoeff_sq_mul_det_pow_le_one`

> For l = 2λ of gap h, a natural number c ≤ h and g in U(diag ε): |ψ_λ(g)|²·|det a_g|^c ≤ 1, where
> a_g is the block diagonal part of g.

**Lemma**

$\left\lVert \mathord{\text{l.dsCoeff}}\left(g\right) \right\rVert^{2} \cdot \left\lVert \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \right\rVert^{c}$ is less than or equal to $1$.

$$
\left\lVert \mathord{\text{l.dsCoeff}}\left(g\right) \right\rVert^{2} \cdot \left\lVert \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \right\rVert^{c} \le 1
$$

**Lean declaration (line 20)**

```lean
lemma norm_dsCoeff_sq_mul_det_pow_le_one : ‖l.dsCoeff g‖ ^ 2 * ‖(blockDiagPart ε g).det‖ ^
  c ≤ 1
```

## `norm_dsCoeff_le_pow`

> For a parameter l = 2λ of gap h, a natural number c ≤ h and g in U(diag ε): |ψ_λ(g)| ≤
> (2/‖g‖)^c, with the operator norm.

**Lemma**

assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $\left\lVert \mathord{\text{l.dsCoeff}}\left(g\right) \right\rVert$ is less than or equal to $\frac{2}{\left\lVert \mathord{\text{g.1.1}} \right\rVert}^{c}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right], \\
\left\lVert \mathord{\text{l.dsCoeff}}\left(g\right) \right\rVert \le \frac{2}{\left\lVert \mathord{\text{g.1.1}} \right\rVert}^{c}
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma norm_dsCoeff_le_pow [Nonempty n] : ‖l.dsCoeff g‖ ≤ (2 / ‖g.1.1‖) ^ c
```

## Lean context

```lean
open Matrix MeasureTheory Finset Real ComplexOrder Norms.L2Operator PosDef U

variable {n} [Fintype n] {ε l h} (hg : @HasGap n _ ε l h) {c : ℕ} (hc : c ≤ h) (g : USign ε)

include hg hc
```
