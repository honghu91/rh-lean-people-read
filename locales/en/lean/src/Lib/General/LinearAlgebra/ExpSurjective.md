# Mathematical notes on `ExpSurjective.lean`

Source file `src/Lib/General/LinearAlgebra/ExpSurjective.lean`

Declarations identified: 45.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> This file: Products of principal minors of weight w: transpose, inverse, triangular laws,
> analyticity. Fischer's inequality for principal minors of positive semidefinite matrices. Maximal
> compact subgroup, its complexification, block diagonal part, Haar probability on K. Polar
> decomposition in U(p,q); basic properties of accretive matrices. Exponential is onto K; every
> element of U(p,q) is a product of two exponentials.

## `neg_sum_abs_le_and_le_sum_abs`

**Lemma**

For any parameter of type $n \to \mathbb{Z}$ $w$, parameter $i$, $-\left(\sum_{j} \left\lvert w\left(j\right) \right\rvert\right)$ is less than or equal to $w\left(i\right)$ and $w\left(i\right)$ is less than or equal to $\sum_{j} \left\lvert w\left(j\right) \right\rvert$.

$$
\begin{gathered}
\forall\, w : n \to \mathbb{Z},\; i, \\
-\left(\sum_{j} \left\lvert w\left(j\right) \right\rvert\right) \le w\left(i\right) \land w\left(i\right) \le \sum_{j} \left\lvert w\left(j\right) \right\rvert
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma neg_sum_abs_le_and_le_sum_abs (w : n → ℤ) i : -∑ j, |w j| ≤ w i ∧ w i ≤ ∑ j, |w j|
```

## `weightMinors_transpose`

**Lemma**

$\mathord{\text{weightMinors}}\left(w, \mathord{\text{xᵀ}}\right)$ equals $\mathord{\text{weightMinors}}\left(w, x\right)$.

$$
\mathord{\text{weightMinors}}\left(w, \mathord{\text{xᵀ}}\right) = \mathord{\text{weightMinors}}\left(w, x\right)
$$

**Lean declaration (line 23)**

```lean
lemma weightMinors_transpose : weightMinors w xᵀ = weightMinors w x
```

## `conj_weightMinors`

**Lemma**

$\mathord{\text{conj}}\left(\mathord{\text{weightMinors}}\left(w, x\right)\right)$ equals $\mathord{\text{weightMinors}}\left(w, \mathord{\text{xᴴ}}\right)$.

$$
\mathord{\text{conj}}\left(\mathord{\text{weightMinors}}\left(w, x\right)\right) = \mathord{\text{weightMinors}}\left(w, \mathord{\text{xᴴ}}\right)
$$

**Lean declaration (line 25)**

```lean
lemma conj_weightMinors : conj (weightMinors w x) = weightMinors w xᴴ
```

## `weightMinors_neg`

**Lemma**

For any parameter $w$, $\mathord{\text{weightMinors}}\left(-w, x\right)$ equals $\mathord{\text{weightMinors}}\left(w, x^{-1}\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{weightMinors}}\left(-w, x\right) = \mathord{\text{weightMinors}}\left(w, x^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma weightMinors_neg w : weightMinors (-w) x = weightMinors w x⁻¹
```

## `weightMinors_eq_det_zpow_mul_prod`

> If det x ≠ 0 and a ≤ w_i ≤ b for all i, with a, b integers, then m_w(x) = (det x)^a
> ∏_{a<t≤b} Δ_t(x), where Δ_t is the principal minor on {i : w_i ≥ t}.

**Lemma**

For any parameter $a$, $b$, assuming For any parameter $i$, $a$ is less than or equal to $w\left(i\right)$ and $w\left(i\right)$ is less than or equal to $b$ (denoted by $h$), $\mathord{\text{weightMinors}}\left(w, x\right)$ equals $\mathord{\text{x.det}}^{a} \cdot \left(\prod_{t \in \mathord{\text{Ioc}}\left(a, b\right)} \mathord{\text{principalMinor}}\left(x, \left(t \le w\left(\mathord{\cdot}\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, a, b,\; h : \forall\, i,\quad a \le w\left(i\right) \land w\left(i\right) \le b, \\
\mathord{\text{weightMinors}}\left(w, x\right) = \mathord{\text{x.det}}^{a} \cdot \left(\prod_{t \in \mathord{\text{Ioc}}\left(a, b\right)} \mathord{\text{principalMinor}}\left(x, \left(t \le w\left(\mathord{\cdot}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma weightMinors_eq_det_zpow_mul_prod a b (h : ∀ i, a ≤ w i ∧ w i ≤ b) : weightMinors w x =
  x.det ^ a * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·)
```

## `analyticAt_weightMinors`

**Lemma**

$\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{weightMinors}}\left(w\right), x\right)$ holds.

$$
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{weightMinors}}\left(w\right), x\right)
$$

**Lean declaration (line 42)**

```lean
lemma analyticAt_weightMinors :
  AnalyticAt ℂ (weightMinors w) x
```

## `weightMinors_const`

**Lemma**

For any parameter $c$, $\mathord{\text{weightMinors}}\left(\mathord{\text{\_}} \mapsto c, x\right)$ equals $\mathord{\text{x.det}}^{c}$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{weightMinors}}\left(\mathord{\text{\_}} \mapsto c, x\right) = \mathord{\text{x.det}}^{c}
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
@[simp] lemma weightMinors_const c : weightMinors (fun _ ↦ c) x = x.det ^ c
```

## `weightMinors_add_ite`

> For invertible x, an integer c ≥ 0 and a set p of indices with w_j ≤ w_i for i in p, j not
> in p: adding c to the entries of w on p multiplies m_w(x) by the c-th power of the principal
> minor on p.

**Lemma**

assuming $0$ is less than or equal to $c$ (denoted by $\mathord{\text{hc}}$) and For any parameter $i$, $j$, if $p\left(i\right)$ holds and it is not the case that $p\left(j\right)$ holds, then $w\left(j\right)$ is less than or equal to $w\left(i\right)$ (denoted by $h$), $\mathord{\text{weightMinors}}\left(i \mapsto w\left(i\right) + \mathord{\text{ite}}\left(p\left(i\right), c, 0\right), x\right)$ equals $\mathord{\text{weightMinors}}\left(w, x\right) \cdot \mathord{\text{principalMinor}}\left(x, p\right)^{c}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : 0 \le c,\; h : \forall\, i, j,\quad p\left(i\right) \Longrightarrow \neg p\left(j\right) \Longrightarrow w\left(j\right) \le w\left(i\right), \\
\mathord{\text{weightMinors}}\left(i \mapsto w\left(i\right) + \mathord{\text{ite}}\left(p\left(i\right), c, 0\right), x\right) = \mathord{\text{weightMinors}}\left(w, x\right) \cdot \mathord{\text{principalMinor}}\left(x, p\right)^{c}
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma weightMinors_add_ite (hc : 0 ≤ c) (h : ∀ i j, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i ↦ w i + ite (p i) c 0) x = weightMinors w x * principalMinor x p ^ c
```

## `weightMinors_ite_eq_zpow`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 64)**

```lean
lemma weightMinors_ite_eq_zpow (hc : 0 ≤ c) : weightMinors (if p · then c else 0) x =
  principalMinor x p ^ c := by simpa [*] using weightMinors_add_ite (w := fun _ ↦ 0) hx hc
```

## `weightMinors_diagonal_mul`

**Lemma**

assuming For any parameter $i$, $d\left(i\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{weightMinors}}\left(w, \mathord{\text{diagonal}}\left(d\right) \cdot x\right)$ equals $\left(\prod_{i} d\left(i\right)^{w\left(i\right)}\right) \cdot \mathord{\text{weightMinors}}\left(w, x\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad d\left(i\right) \ne 0, \\
\mathord{\text{weightMinors}}\left(w, \mathord{\text{diagonal}}\left(d\right) \cdot x\right) = \left(\prod_{i} d\left(i\right)^{w\left(i\right)}\right) \cdot \mathord{\text{weightMinors}}\left(w, x\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
@[simp] lemma weightMinors_diagonal_mul (h : ∀ i, d i ≠ 0) : weightMinors w (diagonal d * x) = (∏ i,
  d i ^ w i) * weightMinors w x
```

## `weightMinors_one`

**Lemma**

$\mathord{\text{weightMinors}}\left(w, 1\right)$ equals $1$.

$$
\mathord{\text{weightMinors}}\left(w, 1\right) = 1
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma weightMinors_one : weightMinors w 1 = 1
```

## `weightMinors_diagonal`

**Lemma**

assuming For any parameter $i$, $d\left(i\right)$ does not equal $0$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{weightMinors}}\left(w, \mathord{\text{diagonal}}\left(d\right)\right)$ equals $\prod_{i} d\left(i\right)^{w\left(i\right)}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hd}} : \forall\, i,\quad d\left(i\right) \ne 0, \\
\mathord{\text{weightMinors}}\left(w, \mathord{\text{diagonal}}\left(d\right)\right) = \prod_{i} d\left(i\right)^{w\left(i\right)}
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
@[simp] lemma weightMinors_diagonal (hd : ∀ i, d i ≠ 0) : weightMinors w (diagonal d) = ∏ i,
  d i ^ w i
```

## `det_eq_prod_diag_of_blockTriangular`

**Lemma**

if $\mathord{\text{b.BlockTriangular}}\left(o\right)$ holds, then $\mathord{\text{b.det}}$ equals $\prod_{i} b\left(i, i\right)$.

$$
\begin{gathered}
\mathord{\text{b.BlockTriangular}}\left(o\right)\;\Longrightarrow \\
\mathord{\text{b.det}} = \prod_{i} b\left(i, i\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma det_eq_prod_diag_of_blockTriangular : b.BlockTriangular o → b.det = ∏ i,
  b i i
```

## `IsBorelMatrix.mul`

**Lemma**

if $\mathord{\text{IsBorelMatrix}}\left(o, b'\right)$ holds, then $\mathord{\text{IsBorelMatrix}}\left(o, b \cdot b'\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsBorelMatrix}}\left(o, b'\right)\;\Longrightarrow \\
\mathord{\text{IsBorelMatrix}}\left(o, b \cdot b'\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma IsBorelMatrix.mul : IsBorelMatrix o b' →
  IsBorelMatrix o (b * b')
```

## `IsBorelMatrix.inv`

**Lemma**

$\mathord{\text{IsBorelMatrix}}\left(o, b^{-1}\right)$ holds.

$$
\mathord{\text{IsBorelMatrix}}\left(o, b^{-1}\right)
$$

**Lean declaration (line 91)**

```lean
lemma IsBorelMatrix.inv : IsBorelMatrix o b⁻¹
```

## `IsBorelMatrix.diag_ne_zero`

**Lemma**

For any parameter $i$, $b\left(i, i\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, i, \\
b\left(i, i\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma IsBorelMatrix.diag_ne_zero i :
  b i i ≠ 0
```

## `IsBorelMatrix.mul_apply_diag`

**Lemma**

For any parameter of type $\mathord{\text{IsBorelMatrix}}\left(o, b'\right)$ $\mathord{\text{hc}}$, parameter $i$, $\left(b \cdot b'\right)\left(i, i\right)$ equals $b\left(i, i\right) \cdot b'\left(i, i\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \mathord{\text{IsBorelMatrix}}\left(o, b'\right),\; i, \\
\left(b \cdot b'\right)\left(i, i\right) = b\left(i, i\right) \cdot b'\left(i, i\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma IsBorelMatrix.mul_apply_diag (hc : IsBorelMatrix o b') i : (b * b') i i = b i i * b' i i
```

## `IsBorelMatrix.inv_apply_diag`

**Lemma**

For any parameter $i$, $b^{-1}\left(i, i\right)$ equals $b\left(i, i\right)^{-1}$.

$$
\begin{gathered}
\forall\, i, \\
b^{-1}\left(i, i\right) = b\left(i, i\right)^{-1}
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma IsBorelMatrix.inv_apply_diag i : b⁻¹ i i =
  (b i i)⁻¹
```

## `fischer_det_inequality`

> Fischer's inequality: for a positive semidefinite complex matrix z in 2×2 block form, |det
> z| ≤ |det z₁₁| · |det z₂₂|, with z₁₁, z₂₂ the diagonal blocks.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 111)**

```lean
lemma fischer_det_inequality {n} [Fintype n] {m} [Fintype m] {z : Matrix (m ⊕ n) _ ℂ} (h :
  z.PosSemidef) : ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by simpa [← two_smul ℂ] using
  (ostrowski_taussky (Θ := fromBlocks _ ((z + z).submatrix .inl .inr) 0 _) (h.add h)
  (Eq.subst (by ext ⟨⟩ ⟨⟩ <;> simp [h.1.apply, toBlocks₁₁, toBlocks₂₂]) .zero))
```

## `fischer_inequality`

**Lemma**

For any parameter $n$, parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $z$, parameter of type $\mathord{\text{z.PosSemidef}}$ $\mathord{\text{hz}}$, parameter $p$, $q$, parameter $r$, assuming $n$ is a finite type and an instance of $\mathord{\text{DecidablePred}}\left(p\right)$ is available and an instance of $\mathord{\text{DecidablePred}}\left(q\right)$ is available and an instance of $\mathord{\text{DecidablePred}}\left(r\right)$ is available and For any parameter $i$, if $p\left(i\right)$ holds, then it is not the case that $q\left(i\right)$ holds (denoted by $h$) and For any parameter $i$, $r\left(i\right)$ holds if and only if ($p\left(i\right)$ holds or $q\left(i\right)$ holds) (denoted by $e$), $\left\lVert \mathord{\text{principalMinor}}\left(z, r\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{principalMinor}}\left(z, p\right) \right\rVert \cdot \left\lVert \mathord{\text{principalMinor}}\left(z, q\right) \right\rVert$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; z : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right),\; \mathord{\text{hz}} : \mathord{\text{z.PosSemidef}},\; p, q,\; r,\; \left[\mathord{\text{DecidablePred}}\left(p\right)\right],\; \left[\mathord{\text{DecidablePred}}\left(q\right)\right],\; \left[\mathord{\text{DecidablePred}}\left(r\right)\right],\; h : \forall\, i,\quad p\left(i\right) \Longrightarrow \neg q\left(i\right),\; e : \forall\, i,\quad r\left(i\right) \iff p\left(i\right) \lor q\left(i\right), \\
\left\lVert \mathord{\text{principalMinor}}\left(z, r\right) \right\rVert \le \left\lVert \mathord{\text{principalMinor}}\left(z, p\right) \right\rVert \cdot \left\lVert \mathord{\text{principalMinor}}\left(z, q\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma fischer_inequality {n} [Fintype n] {z : Matrix n n ℂ} (hz : z.PosSemidef) p q {r}
  [DecidablePred p] [DecidablePred q] [DecidablePred r] (h : ∀ i, p i → ¬q i) (e : ∀ i, r i ↔ p i ∨
  q i) : ‖principalMinor z r‖ ≤ ‖principalMinor z p‖ * ‖principalMinor z q‖
```

## `hadamard_det_inequality`

> Hadamard's inequality: for a positive semidefinite complex matrix z, |det z| is at most the
> product of the |z_ii|.

**Lemma**

For any parameter $k$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(k\right), \mathord{\text{\_}}, \mathbb{C}\right)$ $z$, parameter of type $\mathord{\text{z.PosSemidef}}$ $h$, $\left\lVert \mathord{\text{z.det}} \right\rVert$ is less than or equal to $\prod_{i} \left\lVert z\left(i, i\right) \right\rVert$.

$$
\begin{gathered}
\forall\, k,\; z : \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(k\right), \mathord{\text{\_}}, \mathbb{C}\right),\; h : \mathord{\text{z.PosSemidef}}, \\
\left\lVert \mathord{\text{z.det}} \right\rVert \le \prod_{i} \left\lVert z\left(i, i\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma hadamard_det_inequality {k} {z : Matrix (Fin k) _ ℂ} (h : z.PosSemidef) : ‖z.det‖ ≤ ∏ i, ‖z i
  i‖
```

## `mem_blockDiagAlg_iff_commute`

**Lemma**

$x$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$ if and only if $\mathord{\text{Commute}}\left(\mathord{\text{signMatrix}}\left(\varepsilon\right), x\right)$ holds.

$$
x \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right) \iff \mathord{\text{Commute}}\left(\mathord{\text{signMatrix}}\left(\varepsilon\right), x\right)
$$

**Lean declaration (line 132)**

```lean
lemma mem_blockDiagAlg_iff_commute : x ∈ blockDiagAlg ε ↔ Commute (signMatrix ε) x
```

## `diagonal_mem_blockDiagAlg`

**Lemma**

For any parameter $d$, $\mathord{\text{diagonal}}\left(d\right)$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$.

$$
\begin{gathered}
\forall\, d, \\
\mathord{\text{diagonal}}\left(d\right) \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma diagonal_mem_blockDiagAlg d : diagonal d ∈ blockDiagAlg ε
```

## `blockDiagPart_eq`

**Lemma**

For any parameter $x$, $\mathord{\text{blockDiagPart}}\left(\varepsilon, x\right)$ equals $\left(2^{-1} : \mathbb{C}\right) \cdot \left(x + \mathord{\text{signMatrix}}\left(\varepsilon\right) \cdot x \cdot \mathord{\text{signMatrix}}\left(\varepsilon\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{blockDiagPart}}\left(\varepsilon, x\right) = \left(2^{-1} : \mathbb{C}\right) \cdot \left(x + \mathord{\text{signMatrix}}\left(\varepsilon\right) \cdot x \cdot \mathord{\text{signMatrix}}\left(\varepsilon\right)\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma blockDiagPart_eq x : blockDiagPart ε x = (2⁻¹ : ℂ) • (x + signMatrix ε * x * signMatrix
  ε)
```

## `mem_blockDiagAlg`

**Lemma**

$x$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$ if and only if (For any parameter $i$, $j$, if $\varepsilon\left(i\right)$ does not equal $\varepsilon\left(j\right)$, then $x\left(i, j\right)$ equals $0$).

$$
x \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right) \iff \left(\forall\, i, j,\quad \varepsilon\left(i\right) \ne \varepsilon\left(j\right) \Longrightarrow x\left(i, j\right) = 0\right)
$$

**Lean declaration (line 140)**

```lean
@[local simp] lemma mem_blockDiagAlg : x ∈ blockDiagAlg ε ↔ ∀ i j, ε i ≠ ε j → x i j = 0
```

## `mem_blockDiagAlg_one`

**Lemma**

$x$ belongs to $\mathord{\text{blockDiagAlg}}\left(1\right)$.

$$
x \in \mathord{\text{blockDiagAlg}}\left(1\right)
$$

**Lean declaration (line 143)**

```lean
@[simp] lemma mem_blockDiagAlg_one : x ∈ blockDiagAlg 1
```

## `blockDiagPart_mem`

**Lemma**

For any parameter $x$, $\mathord{\text{blockDiagPart}}\left(\varepsilon, x\right)$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{blockDiagPart}}\left(\varepsilon, x\right) \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma blockDiagPart_mem x : blockDiagPart ε x ∈ blockDiagAlg ε
```

## `U.inv_mat`

**Lemma**

$\mathord{\text{g.1.1}}^{-1}$ equals $\mathord{\text{signMatrix}}\left(\varepsilon\right) \cdot \mathord{\text{gᴴ}} \cdot \mathord{\text{signMatrix}}\left(\varepsilon\right)$.

$$
\mathord{\text{g.1.1}}^{-1} = \mathord{\text{signMatrix}}\left(\varepsilon\right) \cdot \mathord{\text{gᴴ}} \cdot \mathord{\text{signMatrix}}\left(\varepsilon\right)
$$

**Lean declaration (line 147)**

```lean
lemma U.inv_mat : g.1.1⁻¹ =
  signMatrix ε * gᴴ * signMatrix ε
```

## `maxCompactU.coe_inv`

**Lemma**

For any parameter of type $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ $k$, $\mathord{\text{k.1.1.1}}^{-1}$ equals $\mathord{\text{kᴴ}}$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{maxCompactU}}\left(\varepsilon\right), \\
\mathord{\text{k.1.1.1}}^{-1} = \mathord{\text{kᴴ}}
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma maxCompactU.coe_inv (k : maxCompactU ε) : k.1.1.1⁻¹ = kᴴ
```

## `mem_maxCompactU`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ if and only if $\uparrow g$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$.

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{maxCompactU}}\left(\varepsilon\right) \iff \uparrow g \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right)
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma mem_maxCompactU {g} : g ∈ maxCompactU ε ↔ ↑g ∈ blockDiagAlg ε
```

## `fderiv_eq_on_blockDiagAlg`

**Lemma**

For any parameter $\Phi$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$ $D$, parameter of type $\mathord{\text{HasFDerivAt}}\left(\Phi, D, 1\right)$ $d$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $\varphi$, assuming For any parameter $Y$, if (For any real number $t$, $\mathord{\text{expU}}\left(t \cdot Y\right)$ belongs to $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$), then $\mathord{\text{deriv}}\left(\left(\Phi \mathbin{<\!|} \mathord{\text{exp}} \mathbin{<\!|} \mathord{\cdot} \cdot \mathord{\text{Y.1}}\right), \left(0 : \mathbb{R}\right)\right)$ equals $\varphi\left(\mathord{\text{Y.1}}\right)$ (denoted by $h$) and $x$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$ (denoted by $m$), $D\left(x\right)$ equals $\varphi\left(x\right)$.

$$
\begin{gathered}
\forall\, \Phi,\; D : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\; d : \mathord{\text{HasFDerivAt}}\left(\Phi, D, 1\right),\; \varphi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\; h : \forall\, Y,\quad \left(\forall\, t\in \mathbb{R},\quad \mathord{\text{expU}}\left(t \cdot Y\right) \in \mathord{\text{maxCompactU}}\left(\varepsilon\right)\right) \Longrightarrow \mathord{\text{deriv}}\left(\left(\Phi \mathbin{<\!|} \mathord{\text{exp}} \mathbin{<\!|} \mathord{\cdot} \cdot \mathord{\text{Y.1}}\right), \left(0 : \mathbb{R}\right)\right) = \varphi\left(\mathord{\text{Y.1}}\right),\; m : x \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right), \\
D\left(x\right) = \varphi\left(x\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma fderiv_eq_on_blockDiagAlg {Φ} {D : _ →L[ℂ] ℂ} (d : HasFDerivAt Φ D 1) (φ : _ →ₗ[ℂ] _) (h :
  ∀ Y, (∀ t : ℝ, expU (t • Y) ∈ maxCompactU ε) → deriv (Φ <| exp <| · • Y.1) (0 : ℝ) = φ Y.1) (m :
  x ∈ blockDiagAlg ε) : D x = φ x
```

## `diagTorusK`

> For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as an element
> of the compact group K = U(diag ε) ∩ U(n).

**Abbreviation**

Given parameter $t$, define $\mathord{\text{diagTorusK}}\left(t\right)$ as $\left(\left\langle \mathord{\text{diagTorus}}\left(\varepsilon, t\right), \mathord{\text{mem\_maxCompactU.2}}\left(\mathord{\text{diagonal\_mem\_blockDiagAlg}}\left(\mathord{\text{\_}}\right)\right) \right\rangle : \mathord{\text{maxCompactU}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{diagTorusK}}\left(t\right) = \left(\left\langle \mathord{\text{diagTorus}}\left(\varepsilon, t\right), \mathord{\text{mem\_maxCompactU.2}}\left(\mathord{\text{diagonal\_mem\_blockDiagAlg}}\left(\mathord{\text{\_}}\right)\right) \right\rangle : \mathord{\text{maxCompactU}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 166)**

```lean
noncomputable abbrev diagTorusK t :=
  (⟨diagTorus ε t, mem_maxCompactU.2 (diagonal_mem_blockDiagAlg _)⟩ : maxCompactU ε)
```

## `continuous_diagTorus`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{diagTorus}}\left(\varepsilon\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{diagTorus}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 169)**

```lean
@[fun_prop] lemma continuous_diagTorus : Continuous (diagTorus ε)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsProbabilityMeasure}}\left(\mathord{\text{haarK}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{IsProbabilityMeasure}}\left(\mathord{\text{haarK}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 172)**

```lean
instance : IsProbabilityMeasure (haarK ε)
```

## `blockDiagPart_of_mem`

**Lemma**

$\mathord{\text{blockDiagPart}}\left(\varepsilon, x\right)$ equals $x$.

$$
\mathord{\text{blockDiagPart}}\left(\varepsilon, x\right) = x
$$

**Lean declaration (line 178)**

```lean
@[simp] lemma blockDiagPart_of_mem : blockDiagPart ε x = x
```

## `blockDiagPart_mul`

**Lemma**

For any parameter $y$, $\mathord{\text{blockDiagPart}}\left(\varepsilon, x \cdot y\right)$ equals $x \cdot \mathord{\text{blockDiagPart}}\left(\varepsilon, y\right)$ and $\mathord{\text{blockDiagPart}}\left(\varepsilon, y \cdot x\right)$ equals $\mathord{\text{blockDiagPart}}\left(\varepsilon, y\right) \cdot x$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{blockDiagPart}}\left(\varepsilon, x \cdot y\right) = x \cdot \mathord{\text{blockDiagPart}}\left(\varepsilon, y\right) \land \mathord{\text{blockDiagPart}}\left(\varepsilon, y \cdot x\right) = \mathord{\text{blockDiagPart}}\left(\varepsilon, y\right) \cdot x
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
@[simp] lemma blockDiagPart_mul y : blockDiagPart ε (x * y) = x * blockDiagPart ε y ∧
  blockDiagPart ε (y * x) = blockDiagPart ε y * x
```

## `blockDiagAlg.inv_mem`

**Lemma**

$x^{-1}$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$.

$$
x^{-1} \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right)
$$

**Lean declaration (line 184)**

```lean
@[simp] lemma blockDiagAlg.inv_mem : x⁻¹ ∈ blockDiagAlg ε
```

## `exists_polar`

> Polar decomposition: every g in U(diag ε) is kz with k in K = U(diag ε)∩U(n) and z in U(diag
> ε) positive definite and the exponential of an element of the Lie algebra.

**Lemma**

There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ $k$, parameter $z$ such that $\mathord{\text{z.1.1.PosDef}}$ holds and ($g$ equals $k \cdot z$ and $z$ belongs to $\mathord{\text{Set.range}}\left(\mathord{\text{expU}}\right)$).

$$
\exists\, \mathord{\text{ᵉ}},\;k : \mathord{\text{maxCompactU}}\left(\varepsilon\right),\;z,\quad \mathord{\text{z.1.1.PosDef}} \land g = k \cdot z \land z \in \mathord{\text{Set.range}}\left(\mathord{\text{expU}}\right)
$$

**Lean declaration (line 196)**

```lean
lemma exists_polar : ∃ᵉ (k : maxCompactU ε) (z), z.1.1.PosDef ∧ g = k * z ∧ z ∈ Set.range expU
```

## `Matrix.IsAccretive.setOf_mem_nhds`

**Lemma**

if $\mathord{\text{z.IsAccretive}}$ holds, then $\left\{ y \;\middle|\; \mathord{\text{y.IsAccretive}} \right\}$ belongs to $\mathord{\text{\_root\_.nhds}}\left(z\right)$.

$$
\begin{gathered}
\mathord{\text{z.IsAccretive}}\;\Longrightarrow \\
\left\{ y \;\middle|\; \mathord{\text{y.IsAccretive}} \right\} \in \mathord{\text{\_root\_.nhds}}\left(z\right)
\end{gathered}
$$

**Lean declaration (line 207)**

```lean
lemma Matrix.IsAccretive.setOf_mem_nhds : z.IsAccretive →
  {y | y.IsAccretive} ∈ _root_.nhds z
```

## `Matrix.IsAccretive.weightMinors_ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{z.IsAccretive}}$ $\mathord{\text{hz}}$, parameter $w$, $\mathord{\text{weightMinors}}\left(w, z\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hz}} : \mathord{\text{z.IsAccretive}},\; w, \\
\mathord{\text{weightMinors}}\left(w, z\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 213)**

```lean
@[simp] lemma Matrix.IsAccretive.weightMinors_ne_zero (hz : z.IsAccretive) w :
  weightMinors w z ≠ 0
```

## `Matrix.IsAccretive.conjTranspose_mul_mul`

**Lemma**

For any parameter of type $\mathord{\text{z.IsAccretive}}$ $h$, assuming $\mathord{\text{k.det}}$ does not equal $0$ (denoted by $e$), $\left(\mathord{\text{kᴴ}} \cdot z \cdot k\right).\mathord{\text{IsAccretive}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{z.IsAccretive}},\; e : \mathord{\text{k.det}} \ne 0, \\
\left(\mathord{\text{kᴴ}} \cdot z \cdot k\right).\mathord{\text{IsAccretive}}
\end{gathered}
$$

**Lean declaration (line 217)**

```lean
@[simp] lemma Matrix.IsAccretive.conjTranspose_mul_mul (h : z.IsAccretive) (e : k.det ≠ 0) :
  (kᴴ * z * k).IsAccretive
```

## `Matrix.IsAccretive.det_ne_zero_and_inv_mul`

**Lemma**

For any parameter of type $\left(k^{-1} \cdot z\right).\mathord{\text{IsAccretive}}$ $h$, $\mathord{\text{z.det}}$ does not equal $0$ and $\left(z^{-1} \cdot k\right).\mathord{\text{IsAccretive}}$ holds.

$$
\begin{gathered}
\forall\, h : \left(k^{-1} \cdot z\right).\mathord{\text{IsAccretive}}, \\
\mathord{\text{z.det}} \ne 0 \land \left(z^{-1} \cdot k\right).\mathord{\text{IsAccretive}}
\end{gathered}
$$

**Lean declaration (line 221)**

```lean
lemma Matrix.IsAccretive.det_ne_zero_and_inv_mul (h : (k⁻¹ * z).IsAccretive) : z.det ≠ 0 ∧
  (z⁻¹ * k).IsAccretive
```

## `isAccretive_blockDiagPart_inv_mul`

**Lemma**

$\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}}$ does not equal $0$ and $\left(\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right)^{-1} \cdot g\right).\mathord{\text{IsAccretive}}$ holds.

$$
\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right).\mathord{\text{det}} \ne 0 \land \left(\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right)^{-1} \cdot g\right).\mathord{\text{IsAccretive}}
$$

**Lean declaration (line 225)**

```lean
@[simp] lemma isAccretive_blockDiagPart_inv_mul : (blockDiagPart ε g).det ≠ 0 ∧
  ((blockDiagPart ε g)⁻¹ * g).IsAccretive
```

## `exists_expU_eq_maxCompactU`

**Lemma**

For any parameter $n$, parameter of type $n \to \mathord{\text{\_}}$ $\varepsilon$, parameter of type $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ $k$, assuming $n$ is a finite type, There exists parameter $X$ such that $\mathord{\text{expU}}\left(X\right)$ equals $\mathord{\text{k.1}}$ and $\uparrow X$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \varepsilon : n \to \mathord{\text{\_}},\; k : \mathord{\text{maxCompactU}}\left(\varepsilon\right), \\
\exists\, X,\quad \mathord{\text{expU}}\left(X\right) = \mathord{\text{k.1}} \land \uparrow X \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right)
\end{gathered}
$$

**Lean declaration (line 230)**

```lean
lemma exists_expU_eq_maxCompactU {n} [Fintype n] {ε : n → _} (k : maxCompactU ε) :
  ∃ X, expU X = k.1 ∧ ↑X ∈ blockDiagAlg ε
```

## `exists_eq_expU_mul_expU`

**Lemma**

For any parameter $n$, parameter of type $n \to \mathord{\text{\_}}$ $\varepsilon$, parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $g$, assuming $n$ is a finite type, There exists parameter $X$, $Y$ such that $g$ equals $\mathord{\text{expU}}\left(X\right) \cdot \mathord{\text{expU}}\left(Y\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \varepsilon : n \to \mathord{\text{\_}},\; g : \mathord{\text{USign}}\left(\varepsilon\right), \\
\exists\, X, Y,\quad g = \mathord{\text{expU}}\left(X\right) \cdot \mathord{\text{expU}}\left(Y\right)
\end{gathered}
$$

**Lean declaration (line 239)**

```lean
lemma exists_eq_expU_mul_expU {n} [Fintype n] {ε : n → _} (g : USign ε) :
    ∃ X Y, g = expU X * expU Y
```

## Lean context

```lean
section

open Matrix Finset Complex ComplexConjugate Norms.L2Operator

variable {n} [Fintype n] {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p c d} [DecidablePred p]
  (hx : x.det ≠ 0) (ho : o.Injective) (hb : IsBorelMatrix o b)

attribute [simp] GeneralLinearGroup.det_ne_zero zpow_ne_zero blockTriangular_one abs_unit_intCast

include hx

omit hx

include ho in

include hb

include ho

end

open Fin ComplexOrder Matrix MeasureTheory Measure NormedSpace Norms.L2Operator Sgn

variable {n} [Fintype n] {ε x} (hx : x ∈ @blockDiagAlg n _ ε) (g : USign ε)

include hx

omit hx

open MatrixOrder CFC IsHermInvolution U Complex spectrum

variable {n : _} [Fintype n] {ε : _} (g : @USign n _ ε) {z k : Matrix n n ℂ}

attribute [local simp] IsAccretive mul_add add_mul mul_assoc
```
