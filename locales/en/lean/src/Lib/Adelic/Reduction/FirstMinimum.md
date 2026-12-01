# Mathematical notes on `FirstMinimum.lean`

Source file `src/Lib/Adelic/Reduction/FirstMinimum.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
> theorems (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: First minimum of hermitian lattices: positivity, comparison, short vectors are
> orthogonal.

## `stdForm_dotProduct_fst`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 18)**

```lean
lemma stdForm_dotProduct_fst a b w : (star a ⬝ᵥ stdForm E s *ᵥ b).1 w =
    star (a · |>.1 w) ⬝ᵥ signMatrix s *ᵥ (b · |>.1 w) := by simp
```

## `eq_zero_of_vecAtPoint_fst`

**Lemma**

For any parameter $a$, $w$, assuming $\left(\mathord{\text{V.vecAtPoint}}\left(a, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\left(w\right)\right)$ equals $0$ (denoted by $h$), $a$ equals $0$.

$$
\begin{gathered}
\forall\, a, w,\; h : \left(\mathord{\text{V.vecAtPoint}}\left(a, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\left(w\right)\right) = 0, \\
a = 0
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma eq_zero_of_vecAtPoint_fst {a w} (h : (V.vecAtPoint a · |>.1 w) = 0) : a = 0
```

## `move_vecAtPoint`

**Lemma**

For any parameter $g$, $\xi$, $\mathord{\text{V.move}}\left(g\right).\mathord{\text{vecAtPoint}}\left(\xi\right)$ equals $g^{-1}.\mathord{\text{mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{V.vecAtPoint}}, \xi\right)$.

$$
\begin{gathered}
\forall\, g, \xi, \\
\mathord{\text{V.move}}\left(g\right).\mathord{\text{vecAtPoint}}\left(\xi\right) = g^{-1}.\mathord{\text{mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{V.vecAtPoint}}, \xi\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma move_vecAtPoint g ξ : (V.move g).vecAtPoint ξ = g⁻¹.mat *ᵥ V.vecAtPoint ξ
```

## `exists_smul_mem_baseLattice`

**Lemma**

For any parameter $\xi$, There exists parameter $N$ such that $N$ does not equal $0$ and $N \cdot \xi$ belongs to $\mathord{\text{V.baseLattice}}$.

$$
\begin{gathered}
\forall\, \xi, \\
\exists\, N,\quad N \ne 0 \land N \cdot \xi \in \mathord{\text{V.baseLattice}}
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma exists_smul_mem_baseLattice ξ : ∃ N ≠ 0, N • ξ ∈ V.baseLattice
```

## `le_firstMinimum_iff`

**Lemma**

For any parameter $l$, $l$ is less than or equal to $\mathord{\text{V.firstMinimum}}$ if and only if ($l$ is less than or equal to $1$ and (For any parameter $y$, if $y$ belongs to $\mathord{\text{V.baseLattice}}$ and $y$ does not equal $0$, then $l$ is less than or equal to $\left\lVert \mathord{\text{V.archCoords}}\left(y\right) \right\rVert$)).

$$
\begin{gathered}
\forall\, l, \\
l \le \mathord{\text{V.firstMinimum}} \iff l \le 1 \land \left(\forall\, y,\quad y \in \mathord{\text{V.baseLattice}} \Longrightarrow y \ne 0 \Longrightarrow l \le \left\lVert \mathord{\text{V.archCoords}}\left(y\right) \right\rVert\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma le_firstMinimum_iff {l} : l ≤ V.firstMinimum ↔ l ≤ 1 ∧ ∀ y ∈ V.baseLattice, y ≠ 0 →
  l ≤ ‖V.archCoords y‖
```

## `firstMinimum_le`

**Lemma**

For any parameter $y$, if $y$ belongs to $\mathord{\text{V.baseLattice}}$ and $y$ does not equal $0$, then $\mathord{\text{V.firstMinimum}}$ is less than or equal to $\left\lVert \mathord{\text{V.archCoords}}\left(y\right) \right\rVert$.

$$
\begin{gathered}
\forall\, y, \\
y \in \mathord{\text{V.baseLattice}}\;\Longrightarrow \\
y \ne 0\;\Longrightarrow \\
\mathord{\text{V.firstMinimum}} \le \left\lVert \mathord{\text{V.archCoords}}\left(y\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma firstMinimum_le {y} : y ∈ V.baseLattice → y ≠ 0 → V.firstMinimum ≤ ‖V.archCoords y‖
```

## `firstMinimum_le_one`

> The first minimum λ of the lattice of V, cut off at 1, is at most 1.

**Lemma**

$\mathord{\text{V.firstMinimum}}$ is less than or equal to $1$.

$$
\mathord{\text{V.firstMinimum}} \le 1
$$

**Lean declaration (line 37)**

```lean
@[simp] lemma firstMinimum_le_one : V.firstMinimum ≤ 1
```

## `mem_and_norm_le_of_vecAtPoint`

> Suppose the adelic coordinates of ξ for V are N·k times those of η for W, with k of operator
> norm ≤ c at each infinite place. Then ‖ξ‖ ≤ Nc‖η‖; ξ is in V's lattice if η is in W's and N·k_f is
> integral.

**Lemma**

For any parameter $\xi$, parameter $t$, parameter of type $\mathord{\text{Space}}\left(E, m, t\right)$ $W$, parameter $\eta$, $k$, natural number $N$, parameter $c$, assuming For any parameter $w$, $\left\lVert \mathord{\text{k.map}}\left(\left(\mathord{\cdot}.1\left(w\right)\right)\right) \right\rVert$ is less than or equal to $c$ (denoted by $h'$) and $\mathord{\text{V.vecAtPoint}}\left(\xi\right)$ equals $N \cdot k \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{W.vecAtPoint}}, \eta\right)$ (denoted by $e$), (if (For any parameter $i$, $j$, $N \cdot k\left(i, j\right).2$ belongs to $\mathord{\text{Ô}}\left(E\right)$) and $\eta$ belongs to $\mathord{\text{W.baseLattice}}$, then $\xi$ belongs to $\mathord{\text{V.baseLattice}}$) and $\left\lVert \mathord{\text{V.archCoords}}\left(\xi\right) \right\rVert$ is less than or equal to $N \cdot c \cdot \left\lVert \mathord{\text{W.archCoords}}\left(\eta\right) \right\rVert$.

$$
\begin{gathered}
\forall\, \xi,\; t,\; W : \mathord{\text{Space}}\left(E, m, t\right),\; \eta, k,\; N\in \mathbb{N},\; c,\; h' : \forall\, w,\quad \left\lVert \mathord{\text{k.map}}\left(\left(\mathord{\cdot}.1\left(w\right)\right)\right) \right\rVert \le c,\; e : \mathord{\text{V.vecAtPoint}}\left(\xi\right) = N \cdot k \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{W.vecAtPoint}}, \eta\right), \\
\left(\left(\forall\, i, j,\quad N \cdot k\left(i, j\right).2 \in \mathord{\text{Ô}}\left(E\right)\right) \Longrightarrow \eta \in \mathord{\text{W.baseLattice}} \Longrightarrow \xi \in \mathord{\text{V.baseLattice}}\right) \land \left\lVert \mathord{\text{V.archCoords}}\left(\xi\right) \right\rVert \le N \cdot c \cdot \left\lVert \mathord{\text{W.archCoords}}\left(\eta\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma mem_and_norm_le_of_vecAtPoint ξ {t} (W : Space E m t) η k (N : ℕ) {c} (h' :
  ∀ w, ‖k.map (·.1 w)‖ ≤ c) (e : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
  ((∀ i j, N * (k i j).2 ∈ Ô E) → η ∈ W.baseLattice → ξ ∈ V.baseLattice) ∧ ‖V.archCoords ξ‖ ≤
  N * c * ‖W.archCoords η‖
```

## `exists_smul_mulVec_mem_latticeBall`

> For compact Ω ⊆ G_f there is an integer c ≥ 1 such that, with L_g and ‖·‖_g the lattice and
> norm of V moved by g, if g⁻¹γg' (γ rational) has finite
> part in Ω and operator norm ≤ R at infinity, then y ∈ L_{g'} implies cγy ∈ L_g and ‖cγy‖_g ≤
> cR‖y‖_{g'}.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 54)**

```lean
lemma exists_smul_mulVec_mem_latticeBall {Ω} (hΩ : IsCompact Ω) : ∃ c ≠ (0 : ℕ), ∀ {γ g g' R},
  let x := g⁻¹ * V.ratEmbed γ * g'; x.2 ∈ Ω → (∀ w, ‖(x.1 w).1.1‖ ≤ R) →
    ∀ y ∈ (V.move g').baseLattice,
  (c : E) • γ *ᵥ y ∈ (V.move g).latticeBall (c * R * ‖(V.move g').archCoords y‖) := by
  peel exists_natCast_smul_mem_of_isCompact E (hΩ.image_auto (·.1.1))
    (isOpen_Ô.matrix.mem_nhds (Ô E).matrix.zero_mem)
  use fun h r _ k ↦ (mem_and_norm_le_of_vecAtPoint _ _ _ (G.mat (_ * _)) _ r
    (by simp [move_vecAtPoint, ← ratEmbed_mulVec_vecAtPoint, ← G.mat_mul])).imp_left
    (· (this _ ⟨_, h, rfl⟩) k)
```

## `form_eq_zero_of_norm_mul_lt_one`

> If a, b lie in the lattice of V and ‖a‖‖b‖ < 1, then h(a,b) = aᴴJb = 0.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 65)**

```lean
lemma form_eq_zero_of_norm_mul_lt_one {a b} (ha : a ∈ V.baseLattice) (hb :
  b ∈ V.baseLattice) (h : ‖V.archCoords a‖ * ‖V.archCoords b‖ < 1) : star a ⬝ᵥ V.J *ᵥ b = 0 :=
  eq_zero_of_norm_Φ (by simp_all [↓← stdForm_vecAtPoint, ↓← algebraMap_mem_Ô,
  ↓← toAdele_apply_snd, mul_mem (star_mem_Ô _)]) fun w ↦ by
  grw [← h, norm_eq, norm_eq, ← Real.sum_mul_le_sqrt_mul_sqrt, ← subset_univ ({w} ×ˢ ⊤)]
  simp [↓← toAdele_apply_fst, ↓← stdForm_vecAtPoint, norm_sum_le_of_le, abs_unit_intCast]
```

## `eq_zero_of_isotropic_of_definite`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 72)**

```lean
lemma eq_zero_of_isotropic_of_definite (hs : ∀ i j, s i = s j) ξ (e : star ξ ⬝ᵥ V.J *ᵥ ξ = 0) :
  ξ = 0 := by ext i; simp [eq_zero_of_vecAtPoint_fst (by
  simpa [e, ↓stdForm_dotProduct_fst,
    hs _ i, -dotProduct] using congr($(V.stdForm_vecAtPoint ξ ξ).1 ofNonempty))]
```

## `one_le_firstMinimum`

> If all signs of V agree, then `Space.firstMinimum` V ≥ 1: every nonzero vector of the lattice of
> V has length at least 1.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 79)**

```lean
lemma one_le_firstMinimum (h : ∀ i j, s i = s j := by simp) : 1 ≤ V.firstMinimum := by
  simpa [le_firstMinimum_iff, ← sq] using fun _ a ↦
    (V.eq_zero_of_isotropic_of_definite h _ ∘ form_eq_zero_of_norm_mul_lt_one a a).mt
```

## `firstMinimum_pos`

> For every space V, λ > 0, where λ is the first minimum of the lattice of V cut off at 1
> (`Space.firstMinimum`).

**Lemma**

$0$ is less than $\mathord{\text{V.firstMinimum}}$.

$$
0 < \mathord{\text{V.firstMinimum}}
$$

**Lean declaration (line 85)**

```lean
lemma firstMinimum_pos : 0 <
  V.firstMinimum
```

## Lean context

```lean
open EuclideanSpace Matrix Finset ComplexOrder Norms.L2Operator Classical Prod

namespace Space

variable {E : Type*} [Field E] [CMType E] {n} [Fintype n] {s} {V : Space E n s} {m} [Fintype m]

attribute [local simp] signMatrix dotProduct fst_sum snd_sum funext_iff sum_mem archCoords stdForm
  baseLattice
```
