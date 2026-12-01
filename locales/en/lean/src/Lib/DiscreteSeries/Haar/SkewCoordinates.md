# Mathematical notes on `SkewCoordinates.lean`

Source file `src/Lib/DiscreteSeries/Haar/SkewCoordinates.lean`

Declarations identified: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
> (known result; see Lib.DiscreteSeries.Haar.RegularRepL2).
> 
> This file: Real determinant of two-sided multiplication; basic API for U(J) and skew coordinates.

## `det_mulLeft_mulRight_real`

> For complex square matrices P of size m and Q of size n, the real-linear map X ↦ PXQ on
> complex m×n matrices has determinant |det P|^(2n)·|det Q|^(2m).

**Lemma**

For any parameter $m$, parameter $P$, $Q$, assuming $m$ is a finite type, $\left(\mathord{\text{mulRightLinearMap}}\left(m, \mathbb{R}, Q\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeftLinearMap}}, n, \mathbb{R}, P\right)\right).\mathord{\text{det}}$ equals $\left\lVert \mathord{\text{det}}\left(P\right) \right\rVert^{2 \cdot \mathord{\text{card}}\left(n\right)} \cdot \left\lVert \left(\mathord{\text{det}}\left(Q\right) : \mathbb{C}\right) \right\rVert^{2 \cdot \mathord{\text{card}}\left(m\right)}$.

$$
\begin{gathered}
\forall\, m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; P, Q, \\
\left(\mathord{\text{mulRightLinearMap}}\left(m, \mathbb{R}, Q\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mulLeftLinearMap}}, n, \mathbb{R}, P\right)\right).\mathord{\text{det}} = \left\lVert \mathord{\text{det}}\left(P\right) \right\rVert^{2 \cdot \mathord{\text{card}}\left(n\right)} \cdot \left\lVert \left(\mathord{\text{det}}\left(Q\right) : \mathbb{C}\right) \right\rVert^{2 \cdot \mathord{\text{card}}\left(m\right)}
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma det_mulLeft_mulRight_real {m} [Fintype m] P Q : (mulRightLinearMap m ℝ Q ∘ₗ mulLeftLinearMap n
  ℝ P).det = ‖det P‖ ^ (2 * card n) * ‖(det Q : ℂ)‖ ^ (2 * card m)
```

## `exists_U_coe_eq`

**Lemma**

if $\mathord{\text{xᴴ}} \cdot J \cdot x$ equals $J$, then There exists parameter of type $U\left(J\right)$ $g$ such that $g$ equals $x$.

$$
\begin{gathered}
\mathord{\text{xᴴ}} \cdot J \cdot x = J\;\Longrightarrow \\
\exists\, g : U\left(J\right),\quad g = x
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma exists_U_coe_eq : xᴴ * J * x = J → ∃ g : U J, g = x
```

## `isClosedEmbedding_U`

**Lemma**

$\mathord{\text{IsClosedEmbedding}}\left(\left(\left(\mathord{\cdot}.1.1 : U\left(J\right) \to \mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\mathord{\text{IsClosedEmbedding}}\left(\left(\left(\mathord{\cdot}.1.1 : U\left(J\right) \to \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
lemma isClosedEmbedding_U : IsClosedEmbedding (·.1.1 : U J → _)
```

## `continuous_U_iff_matrix`

**Lemma**

For any parameter $X$, parameter of type $X \to U\left(J\right)$ $f$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(X\right)$ is available, $\mathord{\text{Continuous}}\left(f\right)$ holds if and only if $\mathord{\text{Continuous}}\left(\left(f\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X,\; \left[\mathord{\text{TopologicalSpace}}\left(X\right)\right],\; f : X \to U\left(J\right), \\
\mathord{\text{Continuous}}\left(f\right) \iff \mathord{\text{Continuous}}\left(\left(f\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma continuous_U_iff_matrix {X} [TopologicalSpace X] {f : X → U J} : Continuous f ↔
  Continuous (f · |>.1.1)
```

## `skewCoords_skewOfReal`

**Lemma**

$\mathord{\text{skewCoords}}\left(\mathord{\text{skewOfReal}}\left(y\right)\right)$ equals $y$.

$$
\mathord{\text{skewCoords}}\left(\mathord{\text{skewOfReal}}\left(y\right)\right) = y
$$

**Lean declaration (line 31)**

```lean
@[simp] lemma skewCoords_skewOfReal : skewCoords (skewOfReal y) = y
```

## `conjTranspose_skewOfReal`

**Lemma**

$\mathord{\text{skewOfReal}}\left(y, \mathord{\text{ᴴ}}\right)$ equals $-\mathord{\text{skewOfReal}}\left(y\right)$.

$$
\mathord{\text{skewOfReal}}\left(y, \mathord{\text{ᴴ}}\right) = -\mathord{\text{skewOfReal}}\left(y\right)
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma conjTranspose_skewOfReal : (skewOfReal y)ᴴ = -skewOfReal y
```

## `skewOfReal_skewCoords`

**Lemma**

if $\mathord{\text{xᴴ}}$ equals $-x$, then $\mathord{\text{skewOfReal}}\left(\mathord{\text{skewCoords}}\left(x\right)\right)$ equals $x$.

$$
\begin{gathered}
\mathord{\text{xᴴ}} = -x\;\Longrightarrow \\
\mathord{\text{skewOfReal}}\left(\mathord{\text{skewCoords}}\left(x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
@[simp] lemma skewOfReal_skewCoords : xᴴ = -x → skewOfReal (skewCoords x) =
  x
```

## Lean context

```lean
open Matrix LinearMap Algebra Fintype IsHermInvolution Topology

variable {n} [Fintype n] {J x : Matrix n n ℂ} [IsHermInvolution J] (y : Matrix n n ℝ)

section

omit [Fintype n]

end
```
