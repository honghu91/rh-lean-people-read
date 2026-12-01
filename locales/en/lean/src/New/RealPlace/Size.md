# Mathematical notes on `Size.lean`

Source file `src/New/RealPlace/Size.lean`

Declarations identified: 26.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Tower method: pairings of kernels bounded floor by floor (see
> New.RealPlace.LocalTheorem).
> 
> This file: Size filtrations; size bounds for minors, heads and group elements near two frames.
> Q_j is `Shape.Form.unitriGroup`, 𝒩_{<j} is `Shape.Form.unipotentBelow`, w_p is `weylElem`.

## `Size`

> A size: sets B_i ∋ 0, 1 of A, stable under − and involution, B_iB_j ⊂ B_{i+j}, sums of ≤
> rank+1 terms of B_i in B_{i+1}, Gram matrix and inverse in B₁.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 15)**

```lean
structure Size where
  ofSize : ℕ → Set A
  mul_mem_ofSize {i j x y} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)
  sum_mem_ofSize {i} {n : Type} [Fintype n] {f : n → A} :
    card n ≤ 𝔰.r + 1 → (∀ a, f a ∈ ofSize i) → ∑ a, f a ∈ ofSize (i + 1)
  neg_star_mem_ofSize {i x} : (-x ∈ ofSize i ↔ x ∈ ofSize i) ∧ (star x ∈ ofSize i ↔ x ∈ ofSize i)
  zero_one_mem_ofSize i : 0 ∈ ofSize i ∧ 1 ∈ ofSize i
  gram_mem_ofSize : (∀ i j, T.splitGram i j ∈ ofSize 1) ∧ ∀ i j, T.splitGram⁻¹ i j ∈ ofSize 1
```

## `weylRatio`

> The element w_q⁻¹w_p of the unitary group of V over A, for the Weyl elements w_p, w_q of
> length j.

**Definition**

Given parameter $j$, $p$, $q$, define $\mathord{\text{weylRatio}}\left(j, p, q\right)$ as $\mathord{\text{weylElem}}\left(j, q\right)^{-1} \cdot \left(\mathord{\text{weylElem}}\left(j, p\right) : \mathord{\text{T.G}}\right)$.

$$
\mathord{\text{weylRatio}}\left(j, p, q\right) = \mathord{\text{weylElem}}\left(j, q\right)^{-1} \cdot \left(\mathord{\text{weylElem}}\left(j, p\right) : \mathord{\text{T.G}}\right)
$$

**Lean declaration (line 29)**

```lean
noncomputable def weylRatio j p q := (weylElem j q)⁻¹ * (weylElem j p : T.G)
```

## `coe_weylRatio`

**Lemma**

$\left(\mathord{\text{weylRatio}}\left(j, p, q\right) : \mathord{\text{T.G}}\right).1.1$ equals $\mathord{\text{diagonal}}\left(i \mapsto \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < j \sqcap \mathord{\text{𝔰.ϱ}}, \mathord{\text{ite}}\left(\mathord{\text{level}}\left(i\right) < \mathord{\text{𝔰.ϱ}}, \frac{p\left(\mathord{\text{floorOf}}\left(i\right)\right)}{q\left(\mathord{\text{floorOf}}\left(i\right)\right)}.1, \mathord{\text{star}}\left(\frac{q\left(\mathord{\text{floorOf}}\left(i\right)\right)}{p\left(\mathord{\text{floorOf}}\left(i\right)\right)}.1\right)\right), 1\right)\right)$.

$$
\left(\mathord{\text{weylRatio}}\left(j, p, q\right) : \mathord{\text{T.G}}\right).1.1 = \mathord{\text{diagonal}}\left(i \mapsto \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < j \sqcap \mathord{\text{𝔰.ϱ}}, \mathord{\text{ite}}\left(\mathord{\text{level}}\left(i\right) < \mathord{\text{𝔰.ϱ}}, \frac{p\left(\mathord{\text{floorOf}}\left(i\right)\right)}{q\left(\mathord{\text{floorOf}}\left(i\right)\right)}.1, \mathord{\text{star}}\left(\frac{q\left(\mathord{\text{floorOf}}\left(i\right)\right)}{p\left(\mathord{\text{floorOf}}\left(i\right)\right)}.1\right)\right), 1\right)\right)
$$

**Lean declaration (line 31)**

```lean
lemma coe_weylRatio : (weylRatio j p q : T.G).1.1 = diagonal fun i ↦ ite (floorOf i < j ⊓ 𝔰.ϱ) (ite
    (level i < 𝔰.ϱ) (p (floorOf i) / q (floorOf i)).1 (star (q (floorOf i) / p (floorOf i)).1))
  1
```

## `weylRatio_inv`

**Lemma**

$\left(\mathord{\text{weylRatio}}\left(j, p, q\right) : \mathord{\text{T.G}}\right)^{-1}$ equals $\mathord{\text{weylRatio}}\left(j, q, p\right)$.

$$
\left(\mathord{\text{weylRatio}}\left(j, p, q\right) : \mathord{\text{T.G}}\right)^{-1} = \mathord{\text{weylRatio}}\left(j, q, p\right)
$$

**Lean declaration (line 36)**

```lean
lemma weylRatio_inv : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p
```

## `card_succ_le_floorOf`

> For a < ϱ, the number of basis indices of floor (`floorOf`) at least a + 1 is k + 1
> + 2(ϱ − (a + 1)), the rank of the orthogonal complement of the first a + 1 hyperbolic
> planes.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 41)**

```lean
lemma card_succ_le_floorOf : card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} = 𝔰.k + 1 + 2 *
  (𝔰.ϱ - (a + 1)) := by simp [card_congr .subtypeSum, Fintype.card_subtype, filter_lt_eq_Ioi]; lia
```

## `vecsOfSize`

> The vector v has size i: all its entries lie in B_i.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 47)**

```lean
def vecsOfSize i := {v : n → A | ∀ a, v a ∈ S.ofSize i}
```

## `HasMatSize`

> The matrix X has size i: all its entries lie in B_i.

**Definition of the proposition**

For any parameter $i$, parameter of type $\mathord{\text{Matrix}}\left(l, n, A\right)$ $X$, For any parameter $a$, $b$, $X\left(a, b\right)$ belongs to $\mathord{\text{S.ofSize}}\left(i\right)$.

$$
\begin{gathered}
\forall\, i,\; X : \mathord{\text{Matrix}}\left(l, n, A\right), \\
\forall\, a, b, \\
X\left(a, b\right) \in \mathord{\text{S.ofSize}}\left(i\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
def HasMatSize i (X : Matrix l n A) := ∀ a b, X a b ∈ S.ofSize i
```

## `IsHead`

> The units p form a head of length j for the size S: the inverse of every product D_l =
> p₁⋯p_l, l ≤ j, has size 1.

**Definition of the proposition**

For any parameter $j$, parameter of type $\mathbb{N} \to \mathord{\text{Aˣ}}$ $p$, For any parameter $l$, if $l$ is less than or equal to $j$, then $\left(\prod_{a \in \mathord{\text{.range}}\left(l\right)} p\left(a\right)\right)^{-1}.1$ belongs to $\mathord{\text{S.ofSize}}\left(1\right)$.

$$
\begin{gathered}
\forall\, j,\; p : \mathbb{N} \to \mathord{\text{Aˣ}}, \\
\forall\, l, \\
l \le j\;\Longrightarrow \\
\left(\prod_{a \in \mathord{\text{.range}}\left(l\right)} p\left(a\right)\right)^{-1}.1 \in \mathord{\text{S.ofSize}}\left(1\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
def IsHead j (p : ℕ → Aˣ) := ∀ l ≤ j, (∏ a ∈ .range l, p a)⁻¹.1 ∈ S.ofSize 1
```

## `IsHead.star_head`

**Lemma**

if $\mathord{\text{S.IsHead}}\left(j, p\right)$ holds, then $\mathord{\text{S.IsHead}}\left(j, \mathord{\text{star}}\left(p\right)\right)$ holds.

$$
\begin{gathered}
\mathord{\text{S.IsHead}}\left(j, p\right)\;\Longrightarrow \\
\mathord{\text{S.IsHead}}\left(j, \mathord{\text{star}}\left(p\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma IsHead.star_head : S.IsHead j p → S.IsHead j (star p)
```

## `mem_ofSize_mono`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 61)**

```lean
lemma mem_ofSize_mono (h : α ∈ S.ofSize i) (e : i ≤ j := by lia) :
  α ∈ S.ofSize j := by grind [S.mul_mem_ofSize h (S.zero_one_mem_ofSize (j - i)).2]
```

## `sub_mem_ofSize`

**Lemma**

if $\alpha$ belongs to $\mathord{\text{S.ofSize}}\left(i\right)$ and $\beta$ belongs to $\mathord{\text{S.ofSize}}\left(i\right)$, then $\alpha - \beta$ belongs to $\mathord{\text{S.ofSize}}\left(i + 1\right)$.

$$
\begin{gathered}
\alpha \in \mathord{\text{S.ofSize}}\left(i\right)\;\Longrightarrow \\
\beta \in \mathord{\text{S.ofSize}}\left(i\right)\;\Longrightarrow \\
\alpha - \beta \in \mathord{\text{S.ofSize}}\left(i + 1\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma sub_mem_ofSize : α ∈ S.ofSize i → β ∈ S.ofSize i → α - β ∈ S.ofSize (i + 1)
```

## `HasMatSize.mono`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 67)**

```lean
lemma HasMatSize.mono (h : S.HasMatSize i X) (e : i ≤ j := by lia) : S.HasMatSize j X :=
  (S.mem_ofSize_mono <| h · ·)
```

## `HasMatSize.one`

**Lemma**

$\mathord{\text{S.HasMatSize}}\left(i, \left(1 : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{𝔰.BesselIndex}}, A\right)\right)\right)$ holds.

$$
\mathord{\text{S.HasMatSize}}\left(i, \left(1 : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{𝔰.BesselIndex}}, A\right)\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma HasMatSize.one : S.HasMatSize i (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)
```

## `HasMatSize.sub`

**Lemma**

if $\mathord{\text{S.HasMatSize}}\left(i, X\right)$ holds and $\mathord{\text{S.HasMatSize}}\left(i, Z\right)$ holds, then $\mathord{\text{S.HasMatSize}}\left(i + 1, X - Z\right)$ holds.

$$
\begin{gathered}
\mathord{\text{S.HasMatSize}}\left(i, X\right)\;\Longrightarrow \\
\mathord{\text{S.HasMatSize}}\left(i, Z\right)\;\Longrightarrow \\
\mathord{\text{S.HasMatSize}}\left(i + 1, X - Z\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma HasMatSize.sub : S.HasMatSize i X → S.HasMatSize i Z →
  S.HasMatSize (i + 1) (X - Z)
```

## `dotProduct_mem_ofSize`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 75)**

```lean
lemma dotProduct_mem_ofSize (h : ∀ a, v a ≠ 0 → w a ∈ S.ofSize i) (k : v ∈ S.vecsOfSize j) :
  w ⬝ᵥ v ∈ S.ofSize (i + j + 1) :=
  S.sum_mem_ofSize le_self_add (by grind [mul_mem_ofSize, zero_one_mem_ofSize, vecsOfSize])
```

## `HasMatSize.mulVec`

**Lemma**

if $\mathord{\text{S.HasMatSize}}\left(i, X\right)$ holds and $v$ belongs to $\mathord{\text{S.vecsOfSize}}\left(j\right)$, then $X \cdot \mathord{\text{ᵥ}}\left(v\right)$ belongs to $\mathord{\text{S.vecsOfSize}}\left(i + j + 1\right)$.

$$
\begin{gathered}
\mathord{\text{S.HasMatSize}}\left(i, X\right)\;\Longrightarrow \\
v \in \mathord{\text{S.vecsOfSize}}\left(j\right)\;\Longrightarrow \\
X \cdot \mathord{\text{ᵥ}}\left(v\right) \in \mathord{\text{S.vecsOfSize}}\left(i + j + 1\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma HasMatSize.mulVec : S.HasMatSize i X → v ∈ S.vecsOfSize j →
  X *ᵥ v ∈ S.vecsOfSize (i + j + 1)
```

## `HasMatSize.mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, n, A\right)$ $Y$, if $\mathord{\text{S.HasMatSize}}\left(i, X\right)$ holds and $\mathord{\text{S.HasMatSize}}\left(j, Y\right)$ holds, then $\mathord{\text{S.HasMatSize}}\left(i + j + 1, X \cdot Y\right)$ holds.

$$
\begin{gathered}
\forall\, Y : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, n, A\right), \\
\mathord{\text{S.HasMatSize}}\left(i, X\right)\;\Longrightarrow \\
\mathord{\text{S.HasMatSize}}\left(j, Y\right)\;\Longrightarrow \\
\mathord{\text{S.HasMatSize}}\left(i + j + 1, X \cdot Y\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma HasMatSize.mul {Y : Matrix 𝔰.BesselIndex n A} : S.HasMatSize i X → S.HasMatSize j Y →
  S.HasMatSize (i + j + 1) (X * Y)
```

## `det_mem_ofSize`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(j\right), \mathord{\text{\_}}, A\right)$ $Z$, if $j$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$ and $\mathord{\text{S.HasMatSize}}\left(7, Z\right)$ holds, then $\mathord{\text{Z.det}}$ belongs to $\mathord{\text{S.ofSize}}\left(8 \cdot j\right)$.

$$
\begin{gathered}
\forall\, Z : \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(j\right), \mathord{\text{\_}}, A\right), \\
j \le \mathord{\text{𝔰.ϱ}}\;\Longrightarrow \\
\mathord{\text{S.HasMatSize}}\left(7, Z\right)\;\Longrightarrow \\
\mathord{\text{Z.det}} \in \mathord{\text{S.ofSize}}\left(8 \cdot j\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma det_mem_ofSize : ∀ Z : Matrix (Fin j) _ A, j ≤ 𝔰.ϱ → S.HasMatSize 7 Z →
  Z.det ∈ S.ofSize (8 * j)
```

## `adjoint_apply_mem_ofSize`

> Let JX = YᴴJ, J the Gram matrix of V. If every row n of Y with J_{nb} ≠ 0 has size i, then
> the entry X_{ab} has size i + 4.

**Lemma**

For any parameter $X$, $Y$, parameter $a$, $b$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $\mathord{\text{T.splitGram}} \cdot X$ equals $\mathord{\text{Yᴴ}} \cdot \mathord{\text{T.splitGram}}$ (denoted by $e$) and For any parameter $n$, if $\mathord{\text{T.splitGram}}\left(n, b\right)$ does not equal $0$, then $Y\left(n\right)$ belongs to $\mathord{\text{S.vecsOfSize}}\left(i\right)$ (denoted by $h$), $X\left(a, b\right)$ belongs to $\mathord{\text{S.ofSize}}\left(i + 4\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; X, Y,\; e : \mathord{\text{T.splitGram}} \cdot X = \mathord{\text{Yᴴ}} \cdot \mathord{\text{T.splitGram}},\; a, b,\; h : \forall\, n,\quad \mathord{\text{T.splitGram}}\left(n, b\right) \ne 0 \Longrightarrow Y\left(n\right) \in \mathord{\text{S.vecsOfSize}}\left(i\right), \\
X\left(a, b\right) \in \mathord{\text{S.ofSize}}\left(i + 4\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma adjoint_apply_mem_ofSize [IsHermUnit T.splitGram]
    {X Y} (e : T.splitGram * X = Yᴴ * T.splitGram) a b (h : ∀ n,
  T.splitGram n b ≠ 0 → Y n ∈ S.vecsOfSize i) : X a b ∈ S.ofSize (i + 4)
```

## `HasMatSize.inv`

**Lemma**

For any parameter of type $\mathord{\text{S.HasMatSize}}\left(i, \mathord{\text{x.1.1}}\right)$ $h$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, $\mathord{\text{S.HasMatSize}}\left(i + 4, x^{-1}.1.1\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; h : \mathord{\text{S.HasMatSize}}\left(i, \mathord{\text{x.1.1}}\right), \\
\mathord{\text{S.HasMatSize}}\left(i + 4, x^{-1}.1.1\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma HasMatSize.inv [IsHermUnit T.splitGram]
    (h : S.HasMatSize i x.1.1) : S.HasMatSize (i + 4) x⁻¹.1.1
```

## `row_mem_ofSize_of_dual_frame`

**Lemma**

For any parameter $m$, parameter $i$, assuming For any parameter $a$, if $\mathord{\text{a.1}}$ is less than $j$, then There exists parameter $w$ such that (For any parameter $b$, if $b$ is less than or equal to $a$, then $w\left(\mathord{\text{eStar}}\left(b\right)\right)$ equals $\mathord{\text{ite}}\left(b = a, 1, 0\right)$) and ($w$ belongs to $\mathord{\text{S.vecsOfSize}}\left(c\right)$ and $X \cdot \mathord{\text{ᵥ}}\left(w\right)$ belongs to $\mathord{\text{S.vecsOfSize}}\left(d\right)$) (denoted by $h$) and For any parameter $k$, if ($j$ is less than or equal to $\mathord{\text{floorOf}}\left(k\right)$ or $\mathord{\text{level}}\left(k\right)$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$), then $X\left(m, k\right)$ belongs to $\mathord{\text{S.ofSize}}\left(d\right)$ (denoted by $z$), For any parameter $k$, if ($j$ is less than or equal to $\mathord{\text{floorOf}}\left(k\right) + i$ or $\mathord{\text{level}}\left(k\right)$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$), then $X\left(m, k\right)$ belongs to $\mathord{\text{S.ofSize}}\left(d + \left(c + 3\right) \cdot i\right)$.

$$
\begin{gathered}
\forall\, m,\; h : \forall\, a,\quad \mathord{\text{a.1}} < j \Longrightarrow \left(\exists\, w,\quad \left(\forall\, b,\quad b \le a \Longrightarrow w\left(\mathord{\text{eStar}}\left(b\right)\right) = \mathord{\text{ite}}\left(b = a, 1, 0\right)\right) \land w \in \mathord{\text{S.vecsOfSize}}\left(c\right) \land X \cdot \mathord{\text{ᵥ}}\left(w\right) \in \mathord{\text{S.vecsOfSize}}\left(d\right)\right),\; z : \forall\, k,\quad j \le \mathord{\text{floorOf}}\left(k\right) \lor \mathord{\text{level}}\left(k\right) \le \mathord{\text{𝔰.ϱ}} \Longrightarrow X\left(m, k\right) \in \mathord{\text{S.ofSize}}\left(d\right),\; i, \\
\forall\, k, \\
j \le \mathord{\text{floorOf}}\left(k\right) + i \lor \mathord{\text{level}}\left(k\right) \le \mathord{\text{𝔰.ϱ}}\;\Longrightarrow \\
X\left(m, k\right) \in \mathord{\text{S.ofSize}}\left(d + \left(c + 3\right) \cdot i\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma row_mem_ofSize_of_dual_frame m (h : ∀ a, a.1 < j → ∃ w,
  (∀ b ≤ a, w (eStar b) = ite (b = a) 1 0) ∧ w ∈ S.vecsOfSize c ∧ X *ᵥ w ∈ S.vecsOfSize d) (z : ∀ k,
  j ≤ floorOf k ∨ level k ≤ 𝔰.ϱ → X m k ∈ S.ofSize d) i : ∀ k, j ≤ floorOf k + i ∨ level k ≤ 𝔰.ϱ →
  X m k ∈ S.ofSize (d + (c + 3) * i)
```

## `hasMatSize_one_sub_inv`

> Back substitution. Let u ∈ 𝒩_{<j} and r = r̄ be a unit of size 1. If for each a ≤ min(j, ϱ)
> some w ∈ e*_a + ⟨e₁, …, e_a⟩^⊥ has w and (w − uw)/r of size c, then (1 − u⁻¹)/r has size c +
> 4 + (2c + 8)j.

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $u$ belongs to $\mathord{\text{unipotentBelow}}\left(j\right)$ (denoted by $\mathord{\text{hu}}$) and $\mathord{\text{star}}\left(\mathord{\text{r.1}}\right)$ equals $r$ and $\uparrow r$ belongs to $\mathord{\text{S.ofSize}}\left(1\right)$ (denoted by $\mathord{\text{hr}}$) and For any parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right)$ $a$, if $\mathord{\text{a.1}}$ is less than $j$, then There exists parameter $w$ such that (For any parameter $b$, if $b$ is less than or equal to $a$, then $w\left(\mathord{\text{eStar}}\left(b\right)\right)$ equals $\mathord{\text{ite}}\left(b = a, 1, 0\right)$) and ($w$ belongs to $\mathord{\text{S.vecsOfSize}}\left(c\right)$ and $r^{-1}.1 \cdot \left(1 - \mathord{\text{u.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(w\right)$ belongs to $\mathord{\text{S.vecsOfSize}}\left(c\right)$) (denoted by $h$), $\mathord{\text{S.HasMatSize}}\left(c + 4 + \left(2 \cdot c + 8\right) \cdot j, r^{-1}.1 \cdot \left(1 - u^{-1}.1.1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; \mathord{\text{hu}} : u \in \mathord{\text{unipotentBelow}}\left(j\right),\; \mathord{\text{hr}} : \mathord{\text{star}}\left(\mathord{\text{r.1}}\right) = r \land \uparrow r \in \mathord{\text{S.ofSize}}\left(1\right),\; h : \forall\, a : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right),\quad \mathord{\text{a.1}} < j \Longrightarrow \left(\exists\, w,\quad \left(\forall\, b,\quad b \le a \Longrightarrow w\left(\mathord{\text{eStar}}\left(b\right)\right) = \mathord{\text{ite}}\left(b = a, 1, 0\right)\right) \land w \in \mathord{\text{S.vecsOfSize}}\left(c\right) \land r^{-1}.1 \cdot \left(1 - \mathord{\text{u.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(w\right) \in \mathord{\text{S.vecsOfSize}}\left(c\right)\right), \\
\mathord{\text{S.HasMatSize}}\left(c + 4 + \left(2 \cdot c + 8\right) \cdot j, r^{-1}.1 \cdot \left(1 - u^{-1}.1.1\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma hasMatSize_one_sub_inv [IsHermUnit T.splitGram]
    (hu : u ∈ unipotentBelow j) (hr : star r.1 = r ∧ ↑r ∈ S.ofSize 1) (h :
  ∀ a : Fin 𝔰.ϱ, a.1 < j → ∃ w, (∀ b ≤ a, w (eStar b) = ite (b = a) 1 0) ∧ w ∈ S.vecsOfSize c ∧
  (r⁻¹.1 • (1 - u.1.1)) *ᵥ w ∈ S.vecsOfSize c) : S.HasMatSize (c + 4 + (2 * c + 8) * j) (r⁻¹.1 •
  (1 - u⁻¹.1.1))
```

## `minor_mul_dual_mem_ofSize`

> Let K consist of elements of size 1, j ≤ ϱ, s ∈ Q_j, sg ∈ K, and let Q_j w_p⁻¹g meet K. For
> a ≤ j, every entry of the column D_a·s e*_a, D_a = p₁⋯p_a, has size 9(ϱ+1).

**Lemma**

For any parameter $i$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $a$ is less than $j$ (denoted by $\mathord{\text{ha}}$), $\left(\prod_{b \in \mathord{\text{.range}}\left(a + 1\right)} p\left(b\right)\right).1 \cdot \mathord{\text{s.1.1}}\left(i, \mathord{\text{eStar}}\left(a\right)\right)$ belongs to $\mathord{\text{S.ofSize}}\left(9 \cdot \mathord{\text{𝔰.n}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; \mathord{\text{ha}} : a < j,\; i, \\
\left(\prod_{b \in \mathord{\text{.range}}\left(a + 1\right)} p\left(b\right)\right).1 \cdot \mathord{\text{s.1.1}}\left(i, \mathord{\text{eStar}}\left(a\right)\right) \in \mathord{\text{S.ofSize}}\left(9 \cdot \mathord{\text{𝔰.n}}\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma minor_mul_dual_mem_ofSize [IsHermUnit T.splitGram]
    (ha : a < j) i : (∏ b ∈ .range (a + 1), p b).1 * s.1.1 i (eStar a) ∈
    S.ofSize (9 * 𝔰.n)
```

## `minors_mem_ofSize`

> Let K consist of elements of size 1 and j ≤ ϱ. If sg ∈ K for an s in Q_j and Q_j w_p⁻¹g
> meets K, then every product D_l = p₁⋯p_l, l ≤ j, has size 9(ϱ+1).

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, For any parameter $l$, if $l$ is less than or equal to $j$, then $\left(\prod_{a \in \mathord{\text{.range}}\left(l\right)} p\left(a\right)\right).1$ belongs to $\mathord{\text{S.ofSize}}\left(9 \cdot \mathord{\text{𝔰.n}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right], \\
\forall\, l, \\
l \le j\;\Longrightarrow \\
\left(\prod_{a \in \mathord{\text{.range}}\left(l\right)} p\left(a\right)\right).1 \in \mathord{\text{S.ofSize}}\left(9 \cdot \mathord{\text{𝔰.n}}\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma minors_mem_ofSize [IsHermUnit T.splitGram] :
    ∀ l ≤ j, (∏ a ∈ .range l, p a).1 ∈ S.ofSize (9 * 𝔰.n)
```

## `head_entries_mem_ofSize`

> Let K consist of elements of size 1, j ≤ ϱ, s ∈ Q_j, sg ∈ K, and let Q_j w_p⁻¹g meet K. If p
> is a head, then p_a, p_a⁻¹ and the column s e*_a, a ≤ j, have size 10(ϱ+1).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 158)**

```lean
lemma head_entries_mem_ofSize [IsHermUnit T.splitGram]
    (hp : S.IsHead j p) (ha : a < j) : let N := S.ofSize (10 * 𝔰.n)
  (p a).1 ∈ N ∧ (p a)⁻¹.1 ∈ N ∧ ∀ i, s.1.1 i (eStar a) ∈ N := by
  obtain _ := S.mul_mem_ofSize (hp _ ha.le) (minors_mem_ofSize o hj h' h _ ha),
    S.mul_mem_ofSize (hp _ ha) (minors_mem_ofSize o hj h' h _ ha.le),
    (S.mul_mem_ofSize (hp _ ha) <| minor_mul_dual_mem_ofSize o hj h' h ha ·)
  simp [prod_range_succ, mul_assoc, -Units.coe_prod] at *; grind [mem_ofSize_mono]
```

## `hasMatSize_of_isHead`

> Let K consist of elements of size 1, j ≤ ϱ, s ∈ 𝒩_{<j}, sg ∈ K, and let Q_j w_p⁻¹g meet K.
> If p is a head, then g has size 60(ϱ+1)² and w_p⁻¹g has size 99(ϱ+1)².

**Lemma**

For any parameter of type $\mathord{\text{S.IsHead}}\left(j, p\right)$ $\mathord{\text{hp}}$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $s$ belongs to $\mathord{\text{unipotentBelow}}\left(j\right)$ (denoted by $\mathord{\text{hν}}$), $\mathord{\text{S.HasMatSize}}\left(60 \cdot \mathord{\text{𝔰.n}}^{2}, \mathord{\text{g.1.1}}\right)$ holds and $\mathord{\text{S.HasMatSize}}\left(99 \cdot \mathord{\text{𝔰.n}}^{2}, \left(\mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot g\right).1.1\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; \mathord{\text{hp}} : \mathord{\text{S.IsHead}}\left(j, p\right),\; \mathord{\text{hν}} : s \in \mathord{\text{unipotentBelow}}\left(j\right), \\
\mathord{\text{S.HasMatSize}}\left(60 \cdot \mathord{\text{𝔰.n}}^{2}, \mathord{\text{g.1.1}}\right) \land \mathord{\text{S.HasMatSize}}\left(99 \cdot \mathord{\text{𝔰.n}}^{2}, \left(\mathord{\text{weylElem}}\left(j, p\right)^{-1} \cdot g\right).1.1\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma hasMatSize_of_isHead [IsHermUnit T.splitGram]
    (hp : S.IsHead j p) (hν : s ∈ unipotentBelow j) :
  S.HasMatSize (60 * 𝔰.n ^ 2) g.1.1 ∧ S.HasMatSize (99 * 𝔰.n ^ 2) ((weylElem j p)⁻¹ * g).1.1
```

## Lean context

```lean
open Matrix FI Sum Fintype MatMul Finset Fin

variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}

variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}

namespace Size

attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le

variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.1.1) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)

include o hj h' h
```
