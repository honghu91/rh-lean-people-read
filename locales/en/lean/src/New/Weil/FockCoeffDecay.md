# Mathematical notes on `FockCoeffDecay.lean`

Source file `src/New/Weil/FockCoeffDecay.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Products of theta forms detect all good forms (see New.Rows.Separation).
> 
> This file: Explicit degree-uniform decay of Heisenberg matrix coefficients of homogeneous Fock
> vectors.

## `norm_realInner_realHeisOp_le`

> Let P be homogeneous of degree d in |ι| > 0 variables, v = v_P, σ in U(ε), A ≥ d + |ι| and n
> natural numbers, y ≠ 0. Then |⟨v, ϱ(y)ω(σ)v⟩| ≤ (4(A+n))^n |y|^{−2n} ‖σ‖^{|ι|+2n} ⟨v,v⟩,
> with Euclidean and ℓ² operator norms.

**Lemma**

For any type $\iota$, parameter $\varepsilon$, $P$, $v$, $y$, parameter of type $\mathord{\text{USign}}\left(\left(n := \iota\right), \varepsilon\right)$ $\sigma$, parameter $d$, $A$, $n$, assuming $\iota$ is a finite type and an instance of $\mathord{\text{Nonempty}}\left(\iota\right)$ is available and $v$ equals $\mathord{\text{polyVector}}\left(\varepsilon, P\right)$ (denoted by $\mathord{\text{hv}}$) and For any real number $c$, parameter $x$, $\mathord{\text{eval}}\left(c \cdot x, P\right)$ equals $c^{d} \cdot \mathord{\text{eval}}\left(x, P\right)$ (denoted by $\mathord{\text{hP}}$) and $d + \mathord{\text{card}}\left(\iota\right)$ is less than or equal to $A$ (denoted by $\mathord{\text{hA}}$) and $A$ does not equal $0$ (denoted by $\mathord{\text{h0}}$) and $0$ is less than $\left\lVert \mathord{\text{toLp}}\left(2, y\right) \right\rVert$ (denoted by $\mathord{\text{hy}}$), $\left\lVert \mathord{\text{realInner}}\left(v, \mathord{\text{realHeisOp}}\left(y, \mathord{\text{realWeil}}\left(\sigma, v\right)\right)\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{σ.1.1}} \right\rVert^{\mathord{\text{card}}\left(\iota\right) + 2 \cdot n} \cdot \mathord{\text{realInner}}\left(v, v\right).\mathord{\text{re}} \cdot \left(4 \cdot \left(A + n\right)\right)^{n} \cdot \left(\left\lVert \mathord{\text{toLp}}\left(2, y\right) \right\rVert^{-1}\right)^{2 \cdot n}$.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{Type}},\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \left[\mathord{\text{Nonempty}}\left(\iota\right)\right],\; \varepsilon, P, v, y,\; \sigma : \mathord{\text{USign}}\left(\left(n := \iota\right), \varepsilon\right),\; \mathord{\text{hv}} : v = \mathord{\text{polyVector}}\left(\varepsilon, P\right),\; d, A, n,\; \mathord{\text{hP}} : \forall\, c\in \mathbb{R},\;x,\quad \mathord{\text{eval}}\left(c \cdot x, P\right) = c^{d} \cdot \mathord{\text{eval}}\left(x, P\right),\; \mathord{\text{hA}} : d + \mathord{\text{card}}\left(\iota\right) \le A,\; \mathord{\text{h0}} : A \ne 0,\; \mathord{\text{hy}} : 0 < \left\lVert \mathord{\text{toLp}}\left(2, y\right) \right\rVert, \\
\left\lVert \mathord{\text{realInner}}\left(v, \mathord{\text{realHeisOp}}\left(y, \mathord{\text{realWeil}}\left(\sigma, v\right)\right)\right) \right\rVert \le \left\lVert \mathord{\text{σ.1.1}} \right\rVert^{\mathord{\text{card}}\left(\iota\right) + 2 \cdot n} \cdot \mathord{\text{realInner}}\left(v, v\right).\mathord{\text{re}} \cdot \left(4 \cdot \left(A + n\right)\right)^{n} \cdot \left(\left\lVert \mathord{\text{toLp}}\left(2, y\right) \right\rVert^{-1}\right)^{2 \cdot n}
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma norm_realInner_realHeisOp_le {ι : Type} [Fintype ι] [Nonempty ι] {ε P v y} (σ : USign (n := ι)
  ε) (hv : v = polyVector ε P) {d A n} (hP : ∀ (c : ℝ) x, eval (c • x) P = c ^ d * eval x P) (hA :
  d + card ι ≤ A) (h0 : A ≠ 0) (hy : 0 < ‖toLp 2 y‖) : ‖realInner v (realHeisOp y (realWeil σ v))‖ ≤
  ‖σ.1.1‖ ^ (card ι + 2 * n) * (realInner v v).re * (4 * (A + n)) ^ n * ‖toLp 2 y‖⁻¹ ^ (2 * n)
```

## Lean context

```lean
open MeasureTheory Real Fintype MvPolynomial Matrix.Norms.L2Operator Heisenberg IsVacuum Rep WithLp
```
