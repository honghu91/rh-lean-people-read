# Mathematical notes on `TwoFactorSetup.lean`

Source file `src/New/DiscreteSeries/TwoFactorSetup.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
> New.DiscreteSeries.RestrictionLemma).
> 
> This file: Steep parameters, phase cancellation; integrand is large only near diagonal U(X).

## `HCParam.phase`

> For a pair of matrices x = (x₁, x₂), the number tr(Λx₁) − tr(Λ'x₂), with Λ, Λ' the diagonal
> matrices of the weights `HCParam.lowestKType` of l and k.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right) \times \mathord{\text{Matrix}}\left(m, m, \mathbb{C}\right)$ $x$, define $\mathord{\text{HCParam.phase}}\left(x\right)$ as $\left(\mathord{\text{intDiagonal}}\left(\mathord{\text{l.lowestKType}}\right) \cdot \mathord{\text{x.1}}\right).\mathord{\text{trace}} - \left(\mathord{\text{intDiagonal}}\left(\mathord{\text{k.lowestKType}}\right) \cdot \mathord{\text{x.2}}\right).\mathord{\text{trace}}$.

$$
\mathord{\text{HCParam.phase}}\left(x\right) = \left(\mathord{\text{intDiagonal}}\left(\mathord{\text{l.lowestKType}}\right) \cdot \mathord{\text{x.1}}\right).\mathord{\text{trace}} - \left(\mathord{\text{intDiagonal}}\left(\mathord{\text{k.lowestKType}}\right) \cdot \mathord{\text{x.2}}\right).\mathord{\text{trace}}
$$

**Lean declaration (line 19)**

```lean
def HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace
```

## `IsSteep`

> With indices numbered by X and 0 ≤ i < M: sign + and Λ = 0 on X; on the rest, signs (−1)^i
> and Λ strictly decreasing within [−3B, −B].

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 24)**

```lean
structure IsSteep where
  sign_inl x : ε (e (.inl x)) = 1
  sign_inr i : ε (e (.inr i)) = (-1) ^ i.1
  weight_eq_zero x : l.lowestKType (e (.inl x)) = 0
  weight_strictAnti : StrictAnti fun i ↦ l.lowestKType (e (.inr i))
  weight_mem i : (l.lowestKType (e (.inr i)) : ℝ) ∈ Icc (-3 * B) (-B)
```

## `subOnePair`

> For a homomorphism j : S → U(diag ε) × U(diag η) and s in S, the pair of matrices (g − 1, g'
> − 1), where j(s) = (g, g').

**Abbreviation**

Given parameter $s$, define $\mathord{\text{subOnePair}}\left(s\right)$ as $\left(j\left(s\right).1.1.1 - 1, j\left(s\right).2.1.1 - 1\right)$.

$$
\mathord{\text{subOnePair}}\left(s\right) = \left(j\left(s\right).1.1.1 - 1, j\left(s\right).2.1.1 - 1\right)
$$

**Lean declaration (line 33)**

```lean
abbrev subOnePair s := ((j s).1.1.1 - 1, (j s).2.1.1 - 1)
```

## `HCParam.laplaceIntegrand`

> For parameters l = 2λ, k = 2λ', j(s) = (g, g') and any function φ on S, the function θ(s) =
> ψ_λ(g) conj(ψ_λ'(g')) e^{−φ(s)}.

**Definition**

Given parameter $s$, define $\mathord{\text{HCParam.laplaceIntegrand}}\left(s\right)$ as $\mathord{\text{l.dsCoeff}}\left(j\left(s\right).1\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{k.dsCoeff}}\left(j\left(s\right).2\right)\right) \cdot \mathord{\text{cexp}}\left(-\varphi\left(s\right)\right)$.

$$
\mathord{\text{HCParam.laplaceIntegrand}}\left(s\right) = \mathord{\text{l.dsCoeff}}\left(j\left(s\right).1\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{k.dsCoeff}}\left(j\left(s\right).2\right)\right) \cdot \mathord{\text{cexp}}\left(-\varphi\left(s\right)\right)
$$

**Lean declaration (line 37)**

```lean
def HCParam.laplaceIntegrand s := l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)
```

## `IsTwoFactor`

> Hypotheses for Laplace's method on S, j(s) = (g, g'): `IsSteep`; φ = tr Λ(g−1) − tr
> Λ'(g'−1), additive, imaginary; tr(g−1) = tr(g'−1); j(S) contains U(X) diagonally; sign and
> size conditions on Λ'.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 42)**

```lean
structure IsTwoFactor extends IsSteep l B e where
  phase_eq s : l.phase k (subOnePair j s) = φ s
  trace_eq s : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  phase_mul s t : φ (s * t) = φ s + φ t
  re_phase s : (φ s).re = 0
  sign_weight_right x : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0
  weight_bounds_right i i' : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s, subOnePair j s = (inclMatrix ℂ (e ∘ .inl) *
    (u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ, inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)
```

## `exists_unitary_sub_one_eq_inclMatrix`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 54)**

```lean
lemma exists_unitary_sub_one_eq_inclMatrix {Y} [Fintype Y] (e : X ⊕ Y ≃ n) (h : ∀ x,
  ε (e (.inl x)) = 1) (k : uᴴ * u = 1) : ∃ s : USign ε, s.1.1 - 1 =
  inclMatrix ℂ (e ∘ .inl) * (u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ := ⟨U.of IsHermInvolution.isUnit _
  (by simp_all [← ext_iff, inclMatrix, signMatrix, reindex_equiv e]), add_sub_cancel_left ..⟩
```

## `norm_sq_add_re_trace_le`

**Lemma**

For any parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $g$, real number $a$, $C$, parameter of type $n \to \mathbb{Z}$ $v$, $w$, assuming For any parameter $i$, $j$, $a \cdot v\left(i\right)^{2}$ is less than or equal to $w\left(i\right)$ and (if $\varepsilon\left(i\right)$ does not equal $\varepsilon\left(j\right)$, then $w\left(i\right)$ is less than or equal to $C$) (denoted by $h$), $a \cdot \left\lVert \mathord{\text{intDiagonal}}\left(v\right) \cdot \left(\mathord{\text{g.1.1}} - 1\right) \right\rVert^{2} + 2 \cdot \left(\mathord{\text{intDiagonal}}\left(w\right) \cdot \left(\mathord{\text{g.1.1}} - 1\right)\right).\mathord{\text{trace.re}}$ is less than or equal to $2 \cdot C \cdot \left\lVert \mathord{\text{g.1.1}} - \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right) \right\rVert^{2}$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{USign}}\left(\varepsilon\right),\; a, C\in \mathbb{R},\; v, w : n \to \mathbb{Z},\; h : \forall\, i, j,\quad a \cdot v\left(i\right)^{2} \le w\left(i\right) \land \left(\varepsilon\left(i\right) \ne \varepsilon\left(j\right) \Longrightarrow w\left(i\right) \le C\right), \\
a \cdot \left\lVert \mathord{\text{intDiagonal}}\left(v\right) \cdot \left(\mathord{\text{g.1.1}} - 1\right) \right\rVert^{2} + 2 \cdot \left(\mathord{\text{intDiagonal}}\left(w\right) \cdot \left(\mathord{\text{g.1.1}} - 1\right)\right).\mathord{\text{trace.re}} \le 2 \cdot C \cdot \left\lVert \mathord{\text{g.1.1}} - \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma norm_sq_add_re_trace_le (g : USign ε) (a C : ℝ) (v w : n → ℤ) (h : ∀ i j, a * v i ^ 2 ≤ w i ∧
    (ε i ≠ ε j → w i ≤ C)) : a * ‖intDiagonal v * (g.1.1 - 1)‖ ^ 2 + 2 *
  (intDiagonal w * (g.1.1 - 1)).trace.re ≤ 2 * C * ‖g.1.1 - blockDiagPart ε g‖ ^ 2
```

## `IsTwoFactor.phase_logOneAdd`

**Lemma**

For any parameter of type $\mathord{\text{IsTwoFactor}}\left(l, k, j, \tau, B, e, \varphi\right)$ $H$, parameter $s$, assuming $\left\lVert \mathord{\text{subOnePair}}\left(j, s\right).1 \right\rVert$ is less than or equal to $2^{-1}$ (denoted by $a$) and $\left\lVert \mathord{\text{subOnePair}}\left(j, s\right).2 \right\rVert$ is less than or equal to $2^{-1}$ (denoted by $b$), $\mathord{\text{l.phase}}\left(k, \mathord{\text{subOnePair}}\left(j, s\right).\mathord{\text{map}}\left(\mathord{\text{logOneAdd}}, \mathord{\text{logOneAdd}}\right)\right)$ equals $\varphi\left(s\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{IsTwoFactor}}\left(l, k, j, \tau, B, e, \varphi\right),\; s,\; a : \left\lVert \mathord{\text{subOnePair}}\left(j, s\right).1 \right\rVert \le 2^{-1},\; b : \left\lVert \mathord{\text{subOnePair}}\left(j, s\right).2 \right\rVert \le 2^{-1}, \\
\mathord{\text{l.phase}}\left(k, \mathord{\text{subOnePair}}\left(j, s\right).\mathord{\text{map}}\left(\mathord{\text{logOneAdd}}, \mathord{\text{logOneAdd}}\right)\right) = \varphi\left(s\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma IsTwoFactor.phase_logOneAdd (H :
  IsTwoFactor l k j τ B e φ) s (a : ‖(subOnePair j s).1‖ ≤ 2⁻¹) (b : ‖(subOnePair j s).2‖ ≤ 2⁻¹) :
  l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s
```

## `dsCoeff_mul_eq_of_zero_weight_block`

**Lemma**

For any parameter $\sigma$, parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $k$, $g$, $t$, assuming For any parameter of type $X$ $x$, $\varepsilon\left(\sigma\left(x\right)\right)$ equals $1$ and $\mathord{\text{l.lowestKType}}\left(\sigma\left(x\right)\right)$ equals $0$ (denoted by $z$) and $\mathord{\text{k.1.1}} - 1$ equals $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \sigma\right) \cdot \left(u \cdot \mathord{\text{inclMatrix}}\left(\mathbb{C}, \sigma, \mathord{\text{ᴴ}}\right)\right)$ (denoted by $\mathord{\text{hk}}$) and $t$ equals $k \cdot g$ (denoted by $e$), $\mathord{\text{intDiagonal}}\left(\mathord{\text{l.lowestKType}}\right) \cdot \left(\mathord{\text{k.1.1}} - 1\right)$ equals $0$ and ($\mathord{\text{l.dsCoeff}}\left(t\right)$ equals $\mathord{\text{l.dsCoeff}}\left(g\right)$ and $\left\lVert \mathord{\text{t.1.1}} - 1 \right\rVert^{2} + 2 \cdot \left(\mathord{\text{t.1.1}} - 1\right).\mathord{\text{trace.re}}$ is less than or equal to $2 \cdot \left\lVert \mathord{\text{g.1.1}} - \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right) \right\rVert^{2}$).

$$
\begin{gathered}
\forall\, \sigma,\; z : \forall\, x : X,\quad \varepsilon\left(\sigma\left(x\right)\right) = 1 \land \mathord{\text{l.lowestKType}}\left(\sigma\left(x\right)\right) = 0,\; k, g, t : \mathord{\text{USign}}\left(\varepsilon\right),\; \mathord{\text{hk}} : \mathord{\text{k.1.1}} - 1 = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \sigma\right) \cdot \left(u \cdot \mathord{\text{inclMatrix}}\left(\mathbb{C}, \sigma, \mathord{\text{ᴴ}}\right)\right),\; e : t = k \cdot g, \\
\mathord{\text{intDiagonal}}\left(\mathord{\text{l.lowestKType}}\right) \cdot \left(\mathord{\text{k.1.1}} - 1\right) = 0 \land \mathord{\text{l.dsCoeff}}\left(t\right) = \mathord{\text{l.dsCoeff}}\left(g\right) \land \left\lVert \mathord{\text{t.1.1}} - 1 \right\rVert^{2} + 2 \cdot \left(\mathord{\text{t.1.1}} - 1\right).\mathord{\text{trace.re}} \le 2 \cdot \left\lVert \mathord{\text{g.1.1}} - \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma dsCoeff_mul_eq_of_zero_weight_block {σ} (z : ∀ x : X, ε (σ x) = 1 ∧ l.lowestKType (σ x) = 0)
  {k g t : USign ε} (hk : k.1.1 - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) (e : t = k * g) :
  intDiagonal l.lowestKType * (k.1.1 - 1) = 0 ∧ l.dsCoeff t =
  l.dsCoeff g ∧ ‖t.1.1 - 1‖ ^ 2 + 2 * (t.1.1 - 1).trace.re ≤ 2 * ‖g.1.1 - blockDiagPart ε g‖ ^ 2
```

## `norm_dsCoeff_pow_four_le`

**Lemma**

For any parameter $h$, parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $g$, assuming an instance of $\mathord{\text{l.HasLargeGap}}\left(h\right)$ is available, $\left\lVert \mathord{\text{l.dsCoeff}}\left(g\right) \right\rVert^{4}$ is less than or equal to $\left(\left(1 + \left\lVert \mathord{\text{g.1.1}} - \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right) \right\rVert^{2}\right)^{-1}\right)^{h}$.

$$
\begin{gathered}
\forall\, h,\; \left[\mathord{\text{hg}} : \mathord{\text{l.HasLargeGap}}\left(h\right)\right],\; g : \mathord{\text{USign}}\left(\varepsilon\right), \\
\left\lVert \mathord{\text{l.dsCoeff}}\left(g\right) \right\rVert^{4} \le \left(\left(1 + \left\lVert \mathord{\text{g.1.1}} - \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right) \right\rVert^{2}\right)^{-1}\right)^{h}
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma norm_dsCoeff_pow_four_le {h} [hg : l.HasLargeGap h] (g : USign ε) : ‖l.dsCoeff g‖ ^ 4 ≤
  (1 + ‖g.1.1 - blockDiagPart ε g‖ ^ 2)⁻¹ ^ h
```

## `IsTwoFactor.exists_near_one`

> Assume `IsTwoFactor`, B ≥ 1, 0 < r ≤ 1/100. If j(s) = (g, g') has ‖g−a_g‖²+‖g'−a_{g'}‖² ≤ r²
> (Frobenius, a the block diagonal part), some t has θ(t) = θ(s), θ = `HCParam.laplaceIntegrand`, with
> both components of j(t)−1 of norm ≤ 10r.

**Lemma**

For any parameter of type $\mathord{\text{IsTwoFactor}}\left(l, k, j, \tau, B, e, \varphi\right)$ $H$, parameter $r$, parameter $s$, assuming $1$ is less than or equal to $B$ (denoted by $\mathord{\text{hB}}$) and $0$ is less than $r$ (denoted by $\mathord{\text{e0}}$) and $r$ is less than or equal to $100^{-1}$ (denoted by $\mathord{\text{he}}$) and $\left\lVert j\left(s\right).1.1.1 - \mathord{\text{blockDiagPart}}\left(\varepsilon, j\left(s\right).1\right) \right\rVert^{2} + \left\lVert j\left(s\right).2.1.1 - \mathord{\text{blockDiagPart}}\left(\eta, j\left(s\right).2\right) \right\rVert^{2}$ is less than or equal to $r^{2}$ (denoted by $h$), There exists parameter $t$ such that $\mathord{\text{l.laplaceIntegrand}}\left(k, j, \varphi, s\right)$ equals $\mathord{\text{l.laplaceIntegrand}}\left(k, j, \varphi, t\right)$ and ($\left\lVert \mathord{\text{subOnePair}}\left(j, t\right).1 \right\rVert$ is less than or equal to $10 \cdot r$ and $\left\lVert \mathord{\text{subOnePair}}\left(j, t\right).2 \right\rVert$ is less than or equal to $10 \cdot r$).

$$
\begin{gathered}
\forall\, H : \mathord{\text{IsTwoFactor}}\left(l, k, j, \tau, B, e, \varphi\right),\; r,\; \mathord{\text{hB}} : 1 \le B,\; \mathord{\text{e0}} : 0 < r,\; \mathord{\text{he}} : r \le 100^{-1},\; s,\; h : \left\lVert j\left(s\right).1.1.1 - \mathord{\text{blockDiagPart}}\left(\varepsilon, j\left(s\right).1\right) \right\rVert^{2} + \left\lVert j\left(s\right).2.1.1 - \mathord{\text{blockDiagPart}}\left(\eta, j\left(s\right).2\right) \right\rVert^{2} \le r^{2}, \\
\exists\, t,\quad \mathord{\text{l.laplaceIntegrand}}\left(k, j, \varphi, s\right) = \mathord{\text{l.laplaceIntegrand}}\left(k, j, \varphi, t\right) \land \left\lVert \mathord{\text{subOnePair}}\left(j, t\right).1 \right\rVert \le 10 \cdot r \land \left\lVert \mathord{\text{subOnePair}}\left(j, t\right).2 \right\rVert \le 10 \cdot r
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma IsTwoFactor.exists_near_one (H : IsTwoFactor l k j τ B e φ) r (hB : 1 ≤ B) (e0 : 0 < r) (he :
  r ≤ 100⁻¹) s (h : ‖(j s).1.1.1 - blockDiagPart ε (j s).1‖ ^ 2 + ‖(j s).2.1.1 - blockDiagPart η
  (j s).2‖ ^ 2 ≤ r ^ 2) : ∃ t, l.laplaceIntegrand k j φ s =
  l.laplaceIntegrand k j φ t ∧ ‖(subOnePair j t).1‖ ≤ 10 * r ∧ ‖(subOnePair j t).2‖ ≤ 10 * r
```

## Lean context

```lean
noncomputable section

open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn

variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}

attribute [local simp] diagonal_apply phase Matrix.mul_apply

variable {l k j τ B e φ}

open MatMul
```
