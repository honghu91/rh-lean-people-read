# Mathematical notes on `GramSectionBounds.lean`

Source file `src/New/RealPlace/GramSectionBounds.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
> New.Filling.FillingData).
> 
> This file: Definition of open-cell section, its domain, differentiability, norm and derivative
> bounds.

## `invCorner`

> For a complex n×n matrix Z, n = ϱ + 1 the length of the frame, the last diagonal entry ξ of
> Z⁻¹.

**Definition**

define $\mathord{\text{invCorner}}$ as $Z^{-1}\left(\mathord{\text{𝔰.top}}, \mathord{\text{𝔰.top}}\right)$.

$$
\mathord{\text{invCorner}} = Z^{-1}\left(\mathord{\text{𝔰.top}}, \mathord{\text{𝔰.top}}\right)
$$

**Lean declaration (line 18)**

```lean
def invCorner := Z⁻¹ 𝔰.top 𝔰.top
```

## `Shape.openCell`

> The set Ω of invertible complex (ϱ+1)×(ϱ+1) matrices Z such that the last diagonal entry ξ
> of Z⁻¹ satisfies |ξ| < 1.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 22)**

```lean
def Shape.openCell := {Z : 𝔰.FrameMat | det Z ≠ 0 ∧ ‖invCorner Z‖ < 1}
```

## `cornerDefect`

> For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number 1 − |ξ|², ξ the last diagonal entry of
> Z⁻¹.

**Definition**

define $\mathord{\text{cornerDefect}}$ as $1 - \left\lVert \mathord{\text{invCorner}}\left(Z\right) \right\rVert^{2}$.

$$
\mathord{\text{cornerDefect}} = 1 - \left\lVert \mathord{\text{invCorner}}\left(Z\right) \right\rVert^{2}
$$

**Lean declaration (line 26)**

```lean
def cornerDefect := 1 - ‖invCorner Z‖ ^ 2
```

## `IsBoundedInCell`

> Z lies in Ω (`Shape.openCell`), and ‖Z‖, ‖Z⁻¹‖ (operator norms) and δ^{−1/2} are at most P,
> where δ = 1 − |ξ|², ξ the last diagonal entry of Z⁻¹.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 30)**

```lean
def IsBoundedInCell P := Z ∈ openCell ∧ ‖Z⁻¹‖ ≤ P ∧ ‖Z‖ ≤ P ∧ (√(cornerDefect Z))⁻¹ ≤ P
```

## `diagLast`

> For a complex number x, the (ϱ+1)×(ϱ+1) diagonal matrix diag(1, …, 1, x).

**Definition**

define $\mathord{\text{diagLast}}$ as $\mathord{\text{diagonal}}\left(\mathord{\text{snoc}}\left(1, x\right)\right)$ with values of type $\mathord{\text{𝔰.FrameMat}}$.

$$
\mathord{\text{diagLast}} = \mathord{\text{diagonal}}\left(\mathord{\text{snoc}}\left(1, x\right)\right)
$$

**Lean declaration (line 33)**

```lean
def diagLast : 𝔰.FrameMat := diagonal (snoc 1 x)
```

## `sectionCoeff`

> For Z and W (by default Zᴴ), the matrix with last row (0, …, 0, −1) and other entries
> −(W⁻¹)_{a,last}(Z⁻¹)_{last,b}, halved unless b is last.

**Definition**

define $\mathord{\text{sectionCoeff}}$ as $\mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 0\right) - 1 - \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 0\right) \cdot W^{-1} \cdot \left(1 - \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 2^{-1}\right)\right) \cdot Z^{-1} \cdot \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 2\right)$.

$$
\mathord{\text{sectionCoeff}} = \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 0\right) - 1 - \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 0\right) \cdot W^{-1} \cdot \left(1 - \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 2^{-1}\right)\right) \cdot Z^{-1} \cdot \mathord{\text{diagLast}}\left(\left(\mathord{\text{𝔰}} := \mathord{\text{𝔰}}\right), 2\right)
$$

**Lean declaration (line 39)**

```lean
def sectionCoeff := diagLast (𝔰 := 𝔰) 0 - 1 - diagLast (𝔰 :=
  𝔰) 0 * W⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹ * diagLast (𝔰 := 𝔰) 2
```

## `sectionFrame`

> The matrix (F·Y + F'·diag(1, …, 1, s))·Z, with F the frame, F' = (e*₁, …, e*_ϱ, x_{k₀}), Y =
> `sectionCoeff`; its columns are the images of the frame under γ_Z.

**Definition**

define $\mathord{\text{sectionFrame}}$ as $\left(\mathord{\text{𝔰.frameCols}} \cdot \mathord{\text{sectionCoeff}}\left(Z, W\right) + \mathord{\text{𝔰.dualFrameCols}} \cdot \mathord{@}\mathord{\text{diagLast}}\left(\mathord{\text{𝔰}}, s\right)\right) \cdot Z$.

$$
\mathord{\text{sectionFrame}} = \left(\mathord{\text{𝔰.frameCols}} \cdot \mathord{\text{sectionCoeff}}\left(Z, W\right) + \mathord{\text{𝔰.dualFrameCols}} \cdot \mathord{@}\mathord{\text{diagLast}}\left(\mathord{\text{𝔰}}, s\right)\right) \cdot Z
$$

**Lean declaration (line 44)**

```lean
def sectionFrame := (𝔰.frameCols * sectionCoeff Z W + 𝔰.dualFrameCols * @diagLast 𝔰 s) * Z
```

## `sectionMatrix`

> The matrix 1 − FFᴴ − F'F'ᴴ + SFᴴ + (FW⁻¹ − S·Y(W, Z))·diag(1, …, 1, s⁻¹)·F'ᴴ, with S =
> `sectionFrame`, Y = `sectionCoeff`; by default W = Zᴴ, s = √δ.

**Definition**

define $\mathord{\text{sectionMatrix}}$ as $1 + \left(\mathord{\text{sectionFrame}}\left(Z, W\right) - \mathord{\text{𝔰.frameCols}}\right) \cdot \mathord{\text{𝔰.frameColsᴴ}} + \left(\left(\mathord{\text{𝔰.frameCols}} \cdot W^{-1} - \mathord{\text{sectionFrame}}\left(Z, W\right) \cdot \mathord{\text{sectionCoeff}}\left(W, Z\right)\right) \cdot \mathord{@}\mathord{\text{diagLast}}\left(\mathord{\text{𝔰}}, s^{-1}\right) - \mathord{\text{𝔰.dualFrameCols}}\right) \cdot \mathord{\text{𝔰.dualFrameColsᴴ}}$.

$$
\mathord{\text{sectionMatrix}} = 1 + \left(\mathord{\text{sectionFrame}}\left(Z, W\right) - \mathord{\text{𝔰.frameCols}}\right) \cdot \mathord{\text{𝔰.frameColsᴴ}} + \left(\left(\mathord{\text{𝔰.frameCols}} \cdot W^{-1} - \mathord{\text{sectionFrame}}\left(Z, W\right) \cdot \mathord{\text{sectionCoeff}}\left(W, Z\right)\right) \cdot \mathord{@}\mathord{\text{diagLast}}\left(\mathord{\text{𝔰}}, s^{-1}\right) - \mathord{\text{𝔰.dualFrameCols}}\right) \cdot \mathord{\text{𝔰.dualFrameColsᴴ}}
$$

**Lean declaration (line 48)**

```lean
def sectionMatrix := 1 + (sectionFrame Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ + ((𝔰.frameCols * W⁻¹ -
  sectionFrame Z W * sectionCoeff W Z) * @diagLast 𝔰 s⁻¹ - 𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ
```

## `gramDiscReal_eq`

**Lemma**

assuming $\mathord{\text{det}}\left(Z\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{gramDiscReal}}\left(Z\right)$ equals $\left\lVert \mathord{\text{det}}\left(Z\right) \right\rVert^{2} \cdot \mathord{\text{cornerDefect}}\left(Z\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{det}}\left(Z\right) \ne 0, \\
\mathord{\text{gramDiscReal}}\left(Z\right) = \left\lVert \mathord{\text{det}}\left(Z\right) \right\rVert^{2} \cdot \mathord{\text{cornerDefect}}\left(Z\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma gramDiscReal_eq (h : det Z ≠ 0) : gramDiscReal Z = ‖det Z‖ ^ 2 * cornerDefect Z
```

## `mem_openCell_iff`

**Lemma**

$Z$ belongs to $\mathord{\text{openCell}}$ if and only if $0$ is less than $\mathord{\text{gramDiscReal}}\left(Z\right)$.

$$
Z \in \mathord{\text{openCell}} \iff 0 < \mathord{\text{gramDiscReal}}\left(Z\right)
$$

**Lean declaration (line 60)**

```lean
lemma mem_openCell_iff :
  Z ∈ openCell ↔ 0 < gramDiscReal Z
```

## `continuous_gramDiscReal`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{gramDiscReal}}\left(\mathord{\text{𝔰}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{gramDiscReal}}\left(\mathord{\text{𝔰}}\right)\right)
$$

**Lean declaration (line 63)**

```lean
@[fun_prop] lemma continuous_gramDiscReal :
  Continuous (@gramDiscReal 𝔰)
```

## `isOpen_openCell`

> The open cell, the domain of the double coset section, is an open set.

**Lemma**

$\mathord{\text{IsOpen}}\left(\mathord{\text{𝔰.openCell}}\right)$ holds.

$$
\mathord{\text{IsOpen}}\left(\mathord{\text{𝔰.openCell}}\right)
$$

**Lean declaration (line 67)**

```lean
lemma isOpen_openCell : IsOpen 𝔰.openCell
```

## `differentiableAt_sectionMatrix_uncurry`

**Lemma**

assuming $W$ belongs to $\mathord{\text{openCell}}$ (denoted by $o$), $\mathord{\text{DifferentiableAt}}\left(\mathbb{C}, \left(\mathord{\text{sectionMatrix}}\left(\mathord{\cdot}, \mathord{\cdot}\right)\right).\mathord{\text{uncurry}}, \left(Z, W\right)\right)$ holds.

$$
\begin{gathered}
\forall\, o : W \in \mathord{\text{openCell}}, \\
\mathord{\text{DifferentiableAt}}\left(\mathbb{C}, \left(\mathord{\text{sectionMatrix}}\left(\mathord{\cdot}, \mathord{\cdot}\right)\right).\mathord{\text{uncurry}}, \left(Z, W\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma differentiableAt_sectionMatrix_uncurry (o : W ∈ openCell) :
  DifferentiableAt ℂ (sectionMatrix · ·).uncurry (Z, W)
```

## `cornerDefect_pos`

**Lemma**

$0$ is less than $\mathord{\text{cornerDefect}}\left(Z\right)$.

$$
0 < \mathord{\text{cornerDefect}}\left(Z\right)
$$

**Lean declaration (line 81)**

```lean
lemma cornerDefect_pos : 0 < cornerDefect Z
```

## `sqrt_eq_sqrt_cornerDefect`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 83)**

```lean
@[simp] lemma sqrt_eq_sqrt_cornerDefect : (1 - invCorner Z * invCorner Zᴴ).sqrt = √(cornerDefect
  Z) := by simp_all [sqrt_eq_rpow, ofReal_cpow, le_of_lt]
```

## `differentiableAt_sectionMatrix`

> For Z in the open set Ω (Z invertible, with last diagonal entry of Z⁻¹ of absolute value
> less than 1), the matrix-valued map `sectionMatrix`, as a function of its matrix argument,
> is real-differentiable at Z.

**Lemma**

$\mathord{\text{DifferentiableAt}}\left(\mathbb{R}, \mathord{\text{sectionMatrix}}, Z\right)$ holds.

$$
\mathord{\text{DifferentiableAt}}\left(\mathbb{R}, \mathord{\text{sectionMatrix}}, Z\right)
$$

**Lean declaration (line 89)**

```lean
lemma differentiableAt_sectionMatrix : DifferentiableAt ℝ sectionMatrix Z
```

## `norm_sectionMatrix_le`

> Let r > 0, P ≥ 8, and let every y within r of Z lie in Ω with ‖y⁻¹‖, ‖y‖, δ(y)^{−1/2} ≤ P.
> Then the matrix of γ_Z has norm ≤ P¹², and its real derivative in Z has norm ≤ 2P¹²/r.

**Lemma**

For any parameter $P$, $r$, parameter of type $\forall\, y,\quad y \in \mathord{\text{ball}}\left(Z, r\right) \Longrightarrow \mathord{\text{IsBoundedInCell}}\left(y, P\right)$ $H$, assuming $Z$ belongs to $\mathord{\text{𝔰.openCell}}$ (denoted by $\mathord{\text{\_}}$) and $0$ is less than $r$ (denoted by $\mathord{\text{hr}}$) and $8$ is less than or equal to $P$ (denoted by $\mathord{\text{hP}}$), $\left\lVert \mathord{\text{sectionMatrix}}\left(Z\right) \right\rVert$ is less than or equal to $P^{12}$ and $\left\lVert \mathord{\text{fderiv}}\left(\mathbb{R}, \mathord{\text{sectionMatrix}}, Z\right) \right\rVert$ is less than or equal to $\frac{2 \cdot P^{12}}{r}$.

$$
\begin{gathered}
\forall\, \mathord{\text{\_}} : Z \in \mathord{\text{𝔰.openCell}},\; P, r,\; \mathord{\text{hr}} : 0 < r,\; \mathord{\text{hP}} : 8 \le P,\; H : \forall\, y,\quad y \in \mathord{\text{ball}}\left(Z, r\right) \Longrightarrow \mathord{\text{IsBoundedInCell}}\left(y, P\right), \\
\left\lVert \mathord{\text{sectionMatrix}}\left(Z\right) \right\rVert \le P^{12} \land \left\lVert \mathord{\text{fderiv}}\left(\mathbb{R}, \mathord{\text{sectionMatrix}}, Z\right) \right\rVert \le \frac{2 \cdot P^{12}}{r}
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma norm_sectionMatrix_le (_ : Z ∈ 𝔰.openCell) {P r} (hr : 0 < r) (hP : 8 ≤ P)
  (H : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
  ‖sectionMatrix Z‖ ≤ P ^ 12 ∧ ‖fderiv ℝ sectionMatrix Z‖ ≤ 2 * P ^ 12 / r
```

## Lean context

```lean
noncomputable section

open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape

variable {𝔰 : Shape} (x) (Z : 𝔰.FrameMat)

variable (W := Zᴴ) (s := (1 - invCorner Z * invCorner W).sqrt)

variable {Z} (h : Z ∈ 𝔰.openCell)

attribute [local simp] gramDiscReal frameDisc cornerDefect mul_conj' forall_fin_succ' diagLast
  l2_opNorm_conjTranspose openCell invCorner
  dist_eq_norm isUnit_iff_isUnit_det slitPlane_ne_zero mem_slitPlane_of_norm_lt_one Complex.sqrt

attribute [local simp ←] conjTranspose_nonsing_inv ofReal_pow

include h

omit h in
```
