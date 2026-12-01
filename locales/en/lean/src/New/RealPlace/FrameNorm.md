# Mathematical notes on `FrameNorm.lean`

Source file `src/New/RealPlace/FrameNorm.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> This file: Basic properties of frame vectors and the size function modulo the Bessel subgroup. Norm
> bounds for unitary elements from bounded frames and bounded dual frames.

## `continuous_frameVector`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{@}\mathord{\text{frameVector}}\left(\mathord{\text{𝔰}}, \mathord{\cdot}, a\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{@}\mathord{\text{frameVector}}\left(\mathord{\text{𝔰}}, \mathord{\cdot}, a\right)\right)\right)
$$

**Lean declaration (line 12)**

```lean
@[fun_prop] lemma continuous_frameVector :
  Continuous (@frameVector 𝔰 · a)
```

## `frameVector_mul`

**Lemma**

assuming $s$ belongs to $\mathord{\text{besselU0}} \sqcup \mathord{\text{besselH}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{frameVector}}\left(s \cdot y\right)$ equals $\mathord{\text{frameVector}}\left(y\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{besselU0}} \sqcup \mathord{\text{besselH}}, \\
\mathord{\text{frameVector}}\left(s \cdot y\right) = \mathord{\text{frameVector}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma frameVector_mul (hs : s ∈ besselU0 ⊔ besselH) : frameVector (s * y) = frameVector y
```

## `frameVector_eq_sum`

**Lemma**

assuming $s$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{frameVector}}\left(y, a\right)$ equals $\sum_{b} \mathord{\text{frameMatrix}}\left(s, b, a\right) \cdot \mathord{\text{frameVector}}\left(s \cdot y, b\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{besselU}}, \\
\mathord{\text{frameVector}}\left(y, a\right) = \sum_{b} \mathord{\text{frameMatrix}}\left(s, b, a\right) \cdot \mathord{\text{frameVector}}\left(s \cdot y, b\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma frameVector_eq_sum (hs : s ∈ besselU) : frameVector y a = ∑ b,
  frameMatrix s b a • frameVector (s * y) b
```

## `norm_frameVector_le`

**Lemma**

$\left\lVert \mathord{\text{frameVector}}\left(y, a\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{y.1.1}} \right\rVert$.

$$
\left\lVert \mathord{\text{frameVector}}\left(y, a\right) \right\rVert \le \left\lVert \mathord{\text{y.1.1}} \right\rVert
$$

**Lean declaration (line 25)**

```lean
lemma norm_frameVector_le : ‖frameVector y a‖ ≤ ‖y.1.1‖
```

## `norm_sum_le_mul_norm_sum_frameVector`

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $e$, $c$, parameter $i$, assuming $\iota$ is a finite type, $\left\lVert \sum_{a} c\left(a\right) \cdot \mathord{\text{s.1}}\left(i, \mathord{\text{𝔰.besselFrame}}\left(e\left(a\right)\right)\right) \right\rVert$ is less than or equal to $\left\lVert \left(s \cdot y\right).1.1 \right\rVert \cdot \left\lVert \sum_{a} c\left(a\right) \cdot \mathord{\text{frameVector}}\left(y, e\left(a\right)\right) \right\rVert$.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; e, c : \iota \to \mathord{\text{\_}},\; i, \\
\left\lVert \sum_{a} c\left(a\right) \cdot \mathord{\text{s.1}}\left(i, \mathord{\text{𝔰.besselFrame}}\left(e\left(a\right)\right)\right) \right\rVert \le \left\lVert \left(s \cdot y\right).1.1 \right\rVert \cdot \left\lVert \sum_{a} c\left(a\right) \cdot \mathord{\text{frameVector}}\left(y, e\left(a\right)\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma norm_sum_le_mul_norm_sum_frameVector {ι} [Fintype ι] (e c : ι → _) i :
  ‖∑ a, c a * s.1 i (𝔰.besselFrame (e a))‖ ≤ ‖(s * y).1.1‖ * ‖∑ a, c a • frameVector y (e a)‖
```

## `besselSize_le`

**Lemma**

assuming $s$ belongs to $\mathord{\text{besselS}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{besselSize}}\left(y\right)$ is less than or equal to $\left\lVert \left(s \cdot y\right).1.1 \right\rVert + 1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{besselS}}, \\
\mathord{\text{besselSize}}\left(y\right) \le \left\lVert \left(s \cdot y\right).1.1 \right\rVert + 1
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma besselSize_le (hs : s ∈ besselS) : besselSize y ≤ ‖(s * y).1.1‖ + 1
```

## `exists_norm_le_of_besselSize_le`

> If `besselSize` y ≤ T, then some u in the Bessel unipotent group 𝖴 has operator norm ‖uy‖ ≤
> T.

**Lemma**

For any parameter $T$, assuming $\mathord{\text{besselSize}}\left(y\right)$ is less than or equal to $T$ (denoted by $h$), There exists parameter $u$ such that $u$ belongs to $\mathord{\text{besselU}}$ and $\left\lVert \left(u \cdot y\right).1.1 \right\rVert$ is less than or equal to $T$.

$$
\begin{gathered}
\forall\, T,\; h : \mathord{\text{besselSize}}\left(y\right) \le T, \\
\exists\, u,\quad u \in \mathord{\text{besselU}} \land \left\lVert \left(u \cdot y\right).1.1 \right\rVert \le T
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma exists_norm_le_of_besselSize_le {T} (h : besselSize y ≤ T) : ∃ u ∈ besselU, ‖(u * y).1.1‖ ≤
  T
```

## `besselSize_besselS_mul`

**Lemma**

assuming $s$ belongs to $\mathord{\text{besselS}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{besselSize}}\left(s \cdot y\right)$ equals $\mathord{\text{besselSize}}\left(y\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{besselS}}, \\
\mathord{\text{besselSize}}\left(s \cdot y\right) = \mathord{\text{besselSize}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma besselSize_besselS_mul (hs : s ∈ besselS) :
    besselSize (s * y) = besselSize y
```

## `besselSize_le_norm_mul`

**Lemma**

$\mathord{\text{besselSize}}\left(y'\right)$ is less than or equal to $\left\lVert \left(x^{-1} \cdot y'\right).1.1 \right\rVert \cdot \mathord{\text{besselSize}}\left(x\right)$.

$$
\mathord{\text{besselSize}}\left(y'\right) \le \left\lVert \left(x^{-1} \cdot y'\right).1.1 \right\rVert \cdot \mathord{\text{besselSize}}\left(x\right)
$$

**Lean declaration (line 47)**

```lean
lemma besselSize_le_norm_mul : besselSize y' ≤ ‖(x⁻¹ * y').1.1‖ * besselSize x
```

## `continuous_besselSize`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{besselSize}}\left(\mathord{\text{𝔰}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{besselSize}}\left(\mathord{\text{𝔰}}\right)\right)
$$

**Lean declaration (line 52)**

```lean
@[fun_prop] lemma continuous_besselSize : Continuous (@besselSize 𝔰)
```

## `norm_inclMatrix_le_one`

**Lemma**

For any type $m$, $n$, parameter of type $n \to m$ $e$, parameter of type $\mathord{\text{e.Injective}}$ $h$, assuming $m$ is a finite type and $n$ is a finite type, $\left\lVert \mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, m, n : \mathord{\text{Type}},\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; e : n \to m,\; h : \mathord{\text{e.Injective}}, \\
\left\lVert \mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma norm_inclMatrix_le_one {m n : Type} [Fintype m] [Fintype n] {e : n → m} (h : e.Injective) :
    ‖inclMatrix ℂ e‖ ≤ 1
```

## `norm_J₁`

**Lemma**

$\left\lVert \mathord{\text{𝔰.J₁}} \right\rVert$ equals $1$.

$$
\left\lVert \mathord{\text{𝔰.J₁}} \right\rVert = 1
$$

**Lean declaration (line 61)**

```lean
@[local simp] lemma norm_J₁ : ‖𝔰.J₁‖ = 1
```

## `norm_le_of_mem_frameBox`

> Let x in G₁ have all |x⁻¹f_i| ≤ M and all |x⁻¹e*_a| ≤ M, with 1 ≤ M. Then ‖x‖ + 1 ≤ 8(ϱ+1)M.

**Lemma**

assuming $x$ belongs to $\mathord{\text{frameBox}}\left(M\right)$ (denoted by $h$) and $1$ is less than or equal to $M$ (denoted by $\mathord{\text{h1}}$) and For any parameter $a$, $\left\lVert \mathord{\text{toLp}}\left(2, \left(x^{-1}.1\left(\mathord{\cdot}, \mathord{\text{eStar}}\left(a\right)\right)\right)\right) \right\rVert$ is less than or equal to $M$ (denoted by $h'$), $\left\lVert \mathord{\text{x.1.1}} \right\rVert + 1$ is less than or equal to $8 \cdot \left(\mathord{\text{𝔰.ϱ}} + 1\right) \cdot M$.

$$
\begin{gathered}
\forall\, h : x \in \mathord{\text{frameBox}}\left(M\right),\; \mathord{\text{h1}} : 1 \le M,\; h' : \forall\, a,\quad \left\lVert \mathord{\text{toLp}}\left(2, \left(x^{-1}.1\left(\mathord{\cdot}, \mathord{\text{eStar}}\left(a\right)\right)\right)\right) \right\rVert \le M, \\
\left\lVert \mathord{\text{x.1.1}} \right\rVert + 1 \le 8 \cdot \left(\mathord{\text{𝔰.ϱ}} + 1\right) \cdot M
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma norm_le_of_mem_frameBox (h : x ∈ frameBox M) (h1 : 1 ≤ M) (h' :
  ∀ a, ‖toLp 2 (x⁻¹.1 · (eStar a))‖ ≤ M) : ‖x.1.1‖ + 1 ≤ 8 * (𝔰.ϱ + 1) * M
```

## `norm_inner_J₁_le`

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 77)**

```lean
lemma norm_inner_J₁_le {v w} : ‖⟪v, toEuclideanLin 𝔰.J₁ w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ := by
  grw [norm_inner_le_norm, ← one_mul ‖w‖, ← norm_J₁, ← l2_opNorm_mulVec]; rfl
```

## `realFrameGram_eq_inner`

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 80)**

```lean
lemma realFrameGram_eq_inner : realFrameGram x a' b = ⟪frameVector y' a',
  toEuclideanLin 𝔰.J₁ (frameVector (x⁻¹ * y') b)⟫_ℂ :=
  congr(($(y'⁻¹.2.symm) * x) _ _).trans (by simp_rw [mul_assoc]; apply dotProduct_comm)
```

## `realFrameGram_mul_invariant`

**Lemma**

For any parameter $s$, assuming $s$ belongs to $\mathord{\text{besselU0}} \sqcup \mathord{\text{besselH}}$ (denoted by $t$), $\mathord{\text{realFrameGram}}\left(s \cdot x\right)$ equals $\mathord{\text{realFrameGram}}\left(x\right)$ and $\mathord{\text{realFrameGram}}\left(x \cdot s\right)$ equals $\mathord{\text{realFrameGram}}\left(x\right)$.

$$
\begin{gathered}
\forall\, s,\; t : s \in \mathord{\text{besselU0}} \sqcup \mathord{\text{besselH}}, \\
\mathord{\text{realFrameGram}}\left(s \cdot x\right) = \mathord{\text{realFrameGram}}\left(x\right) \land \mathord{\text{realFrameGram}}\left(x \cdot s\right) = \mathord{\text{realFrameGram}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma realFrameGram_mul_invariant {s} (t : s ∈ besselU0 ⊔ besselH) : realFrameGram (s * x) =
  realFrameGram x ∧ realFrameGram (x * s) = realFrameGram x
```

## `realFrameGram_eq_frameMatrix_mul`

**Lemma**

For any parameter $s$, assuming $s$ belongs to $\mathord{\text{besselU}}$ (denoted by $h$), $\mathord{\text{realFrameGram}}\left(x\right)$ equals $\mathord{\text{frameMatrix}}\left(s, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{realFrameGram}}\left(s \cdot x\right)$.

$$
\begin{gathered}
\forall\, s,\; h : s \in \mathord{\text{besselU}}, \\
\mathord{\text{realFrameGram}}\left(x\right) = \mathord{\text{frameMatrix}}\left(s, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{realFrameGram}}\left(s \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma realFrameGram_eq_frameMatrix_mul {s} (h : s ∈ besselU) : realFrameGram x =
  (frameMatrix s)ᴴ * realFrameGram (s * x)
```

## `norm_realFrameGram_le_mul`

**Lemma**

$\left\lVert \mathord{\text{realFrameGram}}\left(x, a', b\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{frameVector}}\left(y', a'\right) \right\rVert \cdot \left\lVert \mathord{\text{frameVector}}\left(x^{-1} \cdot y', b\right) \right\rVert$.

$$
\left\lVert \mathord{\text{realFrameGram}}\left(x, a', b\right) \right\rVert \le \left\lVert \mathord{\text{frameVector}}\left(y', a'\right) \right\rVert \cdot \left\lVert \mathord{\text{frameVector}}\left(x^{-1} \cdot y', b\right) \right\rVert
$$

**Lean declaration (line 92)**

```lean
lemma norm_realFrameGram_le_mul : ‖realFrameGram x a' b‖ ≤ ‖frameVector y' a'‖ * ‖frameVector
  (x⁻¹ * y') b‖
```

## `besselSize_le_of_dual`

> Let V_0, …, V_{2ϱ} have lengths at most M ≥ 1, with V_a = x⁻¹f_{a+1} for a ≤ ϱ, and h(V_a,
> V_b) = −1 if a+b = 2ϱ, 0 if a+b < 2ϱ. Then `besselSize` x ≤ 8(ϱ+1)M.

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 97)**

```lean
lemma besselSize_le_of_dual (hM : 1 ≤ M) (V : ℕ → _) (h : ∀ a, frameVector x a = V a) (n :
  ∀ a ≤ 2 * 𝔰.ϱ, ‖V a‖ ≤ M) (k : ∀ a b, a + b ≤ 2 * 𝔰.ϱ → ⟪V a, toEuclideanLin 𝔰.J₁ (V b)⟫_ℂ =
  ite (a + b = 2 * 𝔰.ϱ) (-1) 0) : besselSize x ≤ 8 * (𝔰.ϱ + 1) * M := by
  have d := gramSchmidt_def'' ℂ (frameVector x)
  set f := gramSchmidt ℂ (frameVector x)
  have hu := liftUnitri_mem_besselU fun ⟨(a, b), _⟩ ↦ ⟪f a, frameVector x b⟫_ℂ / ‖f a‖ ^ 2
  set u := liftUnitri _
  have e : frameVector (u * x) = f :=
    funext (WellFoundedLT.fix fun b i ↦ by simpa +contextual [u, i, unitriMatrix,
    (add_comm (f b)), sum_ite, filter_gt_eq_Iio] using (frameVector_eq_sum b hu).symm.trans (d b))
  have l a : 1 ≤ ‖f a‖ * M := by grw [← n (2 * 𝔰.ϱ - a), ← norm_inner_J₁_le, ← e,
    frameVector_eq_sum a (inv_mem
    hu), sum_inner, sum_eq_single a (lt_or_ge · a |>.rec ?_ ?_)] <;> simp +contextual (disch := lia)
    [↓frameMatrix_unitriangular (inv_mem hu), inner_smul_left, *]
  have z a : 0 < ‖f a‖ := by nlinarith [l a]
  replace d a : ‖f a‖ ≤ M := le_of_mul_le_mul_left (by
    grw [← n a (by lia), ← h, ← @norm_inner_le_norm ℂ, d]; simp +contextual [f, ← mem_Iio,
    ne_of_gt, gramSchmidt_orthogonal, sq, inner_add_right, inner_sum, inner_smul_right]) (z a)
  let v a := ‖f a‖⁻¹ ^ 2 • f a
  have ⟨q, k⟩ := (by simpa only [Matrix.mul_assoc, mul_mul_eq_of_mul_eq IsHermInvolution.mul_self,
    mul_inclMatrix, Matrix.one_mul] using
    (@exists_mul_unipotentOf_dualCols_eq _ (u * x)⁻¹ (𝔰.J₁ * (of (v ·.castSucc ·))ᵀ)) :) ?_ ?_
  exact besselSize_besselS_mul (mem_unitriGroup_of_mem_besselU hu) ▸
    (besselSize_le (mem_unitriGroup_of_mem_besselU (inv_mem (unipotentOf_mem_besselU0 q).1))).trans
    (norm_le_of_mem_frameBox _ (by simp_all [frameBox, frameVector_mul, mem_sup_left,
    unipotentOf_mem_besselU0]) hM fun j ↦ .trans (congr(‖toLp 2
    ($kᵀ j)‖).trans_le (l2_opNorm_mulVec _ (v _))) (by simp [*, v, norm_smul, field]))
  all_goals ext; apply (dotProduct_comm ..).trans
  show ⟪frameVector (u * x) _, v _⟫_ℂ = ite ..; aesop (add simp gramSchmidt_orthogonal)
  show ⟪toEuclideanLin _ (v _), v _⟫_ℂ = 0
  simp [inner_eq_zero_symm, v, ← by simpa [e] using realFrameGram_eq_inner 1 (u * x), frameGram]
```

## Lean context

```lean
open CStarRing Finset InnerProductSpace MatMul Matrix Subgroup WithLp Norms.L2Operator

variable {𝔰 : Shape} (a) {y s : 𝔰.G₁} (x y' : 𝔰.G₁) {M} (a' b)
```
