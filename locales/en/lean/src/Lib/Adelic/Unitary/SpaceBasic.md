# Mathematical notes on `SpaceBasic.lean`

Source file `src/Lib/Adelic/Unitary/SpaceBasic.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Supporting lemmas (textbook or folklore).
> 
> Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
> Lib.Adelic.Reduction.MinkowskiSecond).
> 
> This file: Basic API for rational points, block embeddings and vectors of framed hermitian
> spaces.

## `U.mem_range_sum`

> Let J'' = diag(J,J') and g ∈ U(J''). For J' invertible, g = diag(a,1) with a ∈ U(J) iff its
> second block of columns is that of 1; for J invertible, symmetrically for diag(1,a) and the
> first block.

**Lemma**

For any parameter $R$, parameter $J$, $J'$, $J''$, parameter $g$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available and $\mathord{@}\mathord{\text{fromBlocks}}\left(n, m, n, m, R, J, 0, 0, J'\right)$ equals $J''$ (denoted by $h$), (if $\mathord{\text{IsUnit}}\left(J'\right)$ holds, then (There exists parameter $a$ such that $\mathord{\text{sum}}\left(h, \left(a, 1\right)\right)$ equals $g$) if and only if $\mathord{\text{g.1.1.toCols₂}}$ equals $\mathord{\text{fromRows}}\left(0, 1\right)$) and (if $\mathord{\text{IsUnit}}\left(J\right)$ holds, then (There exists parameter $a$ such that $\mathord{\text{sum}}\left(h, \left(1, a\right)\right)$ equals $g$) if and only if $\mathord{\text{g.1.1.toCols₁}}$ equals $\mathord{\text{fromRows}}\left(1, 0\right)$).

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{StarRing}}\left(R\right)\right],\; J, J', J'',\; h : \mathord{@}\mathord{\text{fromBlocks}}\left(n, m, n, m, R, J, 0, 0, J'\right) = J'',\; g, \\
\left(\mathord{\text{IsUnit}}\left(J'\right) \Longrightarrow \left(\left(\exists\, a,\quad \mathord{\text{sum}}\left(h, \left(a, 1\right)\right) = g\right) \iff \mathord{\text{g.1.1.toCols₂}} = \mathord{\text{fromRows}}\left(0, 1\right)\right)\right) \land \left(\mathord{\text{IsUnit}}\left(J\right) \Longrightarrow \left(\left(\exists\, a,\quad \mathord{\text{sum}}\left(h, \left(1, a\right)\right) = g\right) \iff \mathord{\text{g.1.1.toCols₁}} = \mathord{\text{fromRows}}\left(1, 0\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma U.mem_range_sum {R} [CommRing R] [StarRing R] {J J' J''} (h : @fromBlocks n m n m R J 0 0 J' =
  J'') {g} : (IsUnit J' → ((∃ a, sum h (a, 1) = g) ↔ g.1.1.toCols₂ = fromRows 0 1)) ∧ (IsUnit J →
  ((∃ a, sum h (1, a) = g) ↔ g.1.1.toCols₁ = fromRows 1 0))
```

## `G.isClosedEmbedding_sum`

> The block diagonal map from the product of the adelic unitary groups of signs s and t to
> that of the concatenated signs is a closed embedding.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 32)**

```lean
@[fun_prop] lemma G.isClosedEmbedding_sum : IsClosedEmbedding (sum : _ → G E (s ⊕ᵥ t)) := by
  simp [← isClosedEmbedding_mat.of_comp_iff]
  apply ((by tauto : (fromBlocks · 0 0 ·).uncurry.RightInverse fun M ↦ (M.onFun .inl, M.onFun .inr)
    ).isClosedEmbedding ..).comp (isClosedEmbedding_mat.prodMap isClosedEmbedding_mat) <;> fun_prop
```

## `G.continuous_reindex`

**Lemma**

For any parameter $e$, $h$, $\mathord{\text{Continuous}}\left(\left(\mathord{\text{reindex}}\left(e, h\right) : G\left(E, s\right) \to G\left(E, t\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e, h, \\
\mathord{\text{Continuous}}\left(\left(\mathord{\text{reindex}}\left(e, h\right) : G\left(E, s\right) \to G\left(E, t\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
@[fun_prop] lemma G.continuous_reindex e h : Continuous (reindex e h : G E s → G E t)
```

## `G.continuous_neg`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{neg}} : G\left(E, s\right) \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{neg}} : G\left(E, s\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 40)**

```lean
@[fun_prop] lemma G.continuous_neg : Continuous (neg : G E s → _)
```

## `ext`

**Lemma**

For any parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, $V'$, assuming $\mathord{\text{V.x}}$ equals $\mathord{\text{V'.x}}$ (denoted by $h$), $V$ equals $V'$.

$$
\begin{gathered}
\forall\, V, V' : \mathord{\text{Space}}\left(E, n, s\right),\; h : \mathord{\text{V.x}} = \mathord{\text{V'.x}}, \\
V = V'
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
@[ext] lemma ext {V V' : Space E n s} (h : V.x = V'.x) : V = V'
```

## `mem_Γ_iff_range`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{V.Γ}}$ if and only if (For any parameter $i$, $j$, $\left(\mathord{\text{V.x}} \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{V.x}}^{-1}\right)\left(i, j\right)$ belongs to $\mathord{\text{toAdele.range}}$).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{V.Γ}} \iff \left(\forall\, i, j,\quad \left(\mathord{\text{V.x}} \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{V.x}}^{-1}\right)\left(i, j\right) \in \mathord{\text{toAdele.range}}\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
@[local simp] lemma mem_Γ_iff_range {g} : g ∈ V.Γ ↔ ∀ i j, (V.x * g.mat * V.x⁻¹) i j ∈
  toAdele.range
```

## `witt`

> Witt's theorem for a hermitian space V: if X, Y are left invertible n × m matrices over E
> with XᴴJX = YᴴJY, J the matrix of V, then gX = Y for some g in U(J)(E).

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, m, E\right)$ $X$, $Y$, if $\mathord{\text{HasLeftInv}}\left(X\right)$ holds and $\mathord{\text{HasLeftInv}}\left(Y\right)$ holds and $\mathord{\text{Xᴴ}} \cdot \mathord{\text{V.J}} \cdot X$ equals $\mathord{\text{Yᴴ}} \cdot \mathord{\text{V.J}} \cdot Y$, then There exists parameter of type $U\left(\mathord{\text{V.J}}\right)$ $g$ such that $\mathord{\text{g.1.1}} \cdot X$ equals $Y$.

$$
\begin{gathered}
\forall\, X, Y : \mathord{\text{Matrix}}\left(n, m, E\right), \\
\mathord{\text{HasLeftInv}}\left(X\right)\;\Longrightarrow \\
\mathord{\text{HasLeftInv}}\left(Y\right)\;\Longrightarrow \\
\mathord{\text{Xᴴ}} \cdot \mathord{\text{V.J}} \cdot X = \mathord{\text{Yᴴ}} \cdot \mathord{\text{V.J}} \cdot Y\;\Longrightarrow \\
\exists\, g : U\left(\mathord{\text{V.J}}\right),\quad \mathord{\text{g.1.1}} \cdot X = Y
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
protected lemma witt {X Y : Matrix n m E} : HasLeftInv X → HasLeftInv Y → Xᴴ * V.J * X = Yᴴ * V.J *
  Y → ∃ g : U V.J, g.1.1 * X = Y
```

## `ratEmbed_mulVec_vecAtPoint`

**Lemma**

For any parameter $\gamma$, $y$, $\mathord{\text{V.ratEmbed}}\left(\gamma\right).\mathord{\text{mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{V.vecAtPoint}}, y\right)$ equals $\mathord{\text{V.vecAtPoint}}\left(\gamma \cdot \mathord{\text{ᵥ}}\left(y\right)\right)$.

$$
\begin{gathered}
\forall\, \gamma, y, \\
\mathord{\text{V.ratEmbed}}\left(\gamma\right).\mathord{\text{mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{V.vecAtPoint}}, y\right) = \mathord{\text{V.vecAtPoint}}\left(\gamma \cdot \mathord{\text{ᵥ}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma ratEmbed_mulVec_vecAtPoint γ y : (V.ratEmbed γ).mat *ᵥ V.vecAtPoint y =
  V.vecAtPoint (γ *ᵥ y)
```

## `stdForm_vecAtPoint`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 64)**

```lean
lemma stdForm_vecAtPoint y z : star (V.vecAtPoint y) ⬝ᵥ stdForm E s *ᵥ V.vecAtPoint z =
  star y ⬝ᵥ V.J *ᵥ z := by simp [star_mulVec_dotProduct]; simp [dotProduct]
```

## `vecAtPoint_injective`

**Lemma**

$\Uparrow \mathord{\text{V.vecAtPoint}}.\mathord{\text{Injective}}$ holds.

$$
\Uparrow \mathord{\text{V.vecAtPoint}}.\mathord{\text{Injective}}
$$

**Lean declaration (line 67)**

```lean
lemma vecAtPoint_injective : (⇑V.vecAtPoint).Injective
```

## `sum_ratEmbed`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{V.sum}}\left(W\right).\mathord{\text{ratEmbed}}\left(\mathord{\text{U.sum}}\left(\mathord{\text{rfl}}, \gamma\right)\right)$ equals $\mathord{\text{G.sum}}\left(\left(\mathord{\text{V.ratEmbed}}\left(\mathord{\text{γ.1}}\right), \mathord{\text{W.ratEmbed}}\left(\mathord{\text{γ.2}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{V.sum}}\left(W\right).\mathord{\text{ratEmbed}}\left(\mathord{\text{U.sum}}\left(\mathord{\text{rfl}}, \gamma\right)\right) = \mathord{\text{G.sum}}\left(\left(\mathord{\text{V.ratEmbed}}\left(\mathord{\text{γ.1}}\right), \mathord{\text{W.ratEmbed}}\left(\mathord{\text{γ.2}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma sum_ratEmbed γ : (V.sum W).ratEmbed (U.sum rfl γ) = G.sum (V.ratEmbed γ.1, W.ratEmbed γ.2)
```

## `sum_vecAtPoint`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 73)**

```lean
lemma sum_vecAtPoint y z : (V.sum W).vecAtPoint (y ⊕ᵥ z) =
  V.vecAtPoint y ⊕ᵥ W.vecAtPoint z := by simp
```

## `sum_mem_Γ`

**Lemma**

For any parameter $g$, $\mathord{\text{G.sum}}\left(g\right)$ belongs to $\mathord{\text{V.sum}}\left(W\right).\Gamma$ if and only if ($\mathord{\text{g.1}}$ belongs to $\mathord{\text{V.Γ}}$ and $\mathord{\text{g.2}}$ belongs to $\mathord{\text{W.Γ}}$).

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{G.sum}}\left(g\right) \in \mathord{\text{V.sum}}\left(W\right).\Gamma \iff \mathord{\text{g.1}} \in \mathord{\text{V.Γ}} \land \mathord{\text{g.2}} \in \mathord{\text{W.Γ}}
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma sum_mem_Γ {g} : G.sum g ∈ (V.sum W).Γ ↔ g.1 ∈ V.Γ ∧ g.2 ∈ W.Γ
```

## `signedSpace_eq_reindex`

**Lemma**

For any parameter $e$, $h$, assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and $\mathord{\text{V.x}}$ equals $\mathord{\text{signedSpace}}\left(E, s\right).x$ (denoted by $\mathord{\text{hV}}$), $\mathord{\text{signedSpace}}\left(\mathord{\text{\_}}, t\right)$ equals $\mathord{\text{V.reindex}}\left(e, h\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; e, h,\; \mathord{\text{hV}} : \mathord{\text{V.x}} = \mathord{\text{signedSpace}}\left(E, s\right).x, \\
\mathord{\text{signedSpace}}\left(\mathord{\text{\_}}, t\right) = \mathord{\text{V.reindex}}\left(e, h\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma signedSpace_eq_reindex [StablyUnram E] {e h} (hV : V.x = (signedSpace E s).x) :
  signedSpace _ t = V.reindex e h
```

## `mem_move_Γ`

**Lemma**

For any parameter $a$, parameter $g$, $g$ belongs to $\mathord{\text{V.move}}\left(a\right).\Gamma$ if and only if $a \cdot g \cdot a^{-1}$ belongs to $\mathord{\text{V.Γ}}$.

$$
\begin{gathered}
\forall\, a,\; g, \\
g \in \mathord{\text{V.move}}\left(a\right).\Gamma \iff a \cdot g \cdot a^{-1} \in \mathord{\text{V.Γ}}
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma mem_move_Γ a {g} : g ∈ (V.move a).Γ ↔ a * g * a⁻¹ ∈ V.Γ
```

## Lean context

```lean
open Matrix Topology

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] {n m : Type _} [Fintype n]
  [Fintype m] {s : n → _} {t : m → _}

attribute [local simp] blockGL U.sum Function.comp_def

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

attribute [local simp] fromBlocks_mulVec sum vecAtPoint mat_ratEmbed mul_assoc RingHom.map_mulVec
  map_J
```
