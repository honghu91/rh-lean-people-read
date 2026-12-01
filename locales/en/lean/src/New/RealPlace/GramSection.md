# Mathematical notes on `GramSection.lean`

Source file `src/New/RealPlace/GramSection.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
> New.Filling.FillingData).
> 
> This file: Explicit section is unitary and represents every double coset of the open cell.

## `sectionMatrix_mul_frameCols`

**Lemma**

$\mathord{\text{sectionMatrix}}\left(Z\right) \cdot \mathord{\text{𝔰.frameCols}}$ equals $\mathord{\text{sectionFrame}}\left(Z\right)$.

$$
\mathord{\text{sectionMatrix}}\left(Z\right) \cdot \mathord{\text{𝔰.frameCols}} = \mathord{\text{sectionFrame}}\left(Z\right)
$$

**Lean declaration (line 17)**

```lean
lemma sectionMatrix_mul_frameCols : sectionMatrix Z * 𝔰.frameCols =
  sectionFrame Z
```

## `frameCols_gram_sectionMatrix`

**Lemma**

$\mathord{\text{𝔰.frameColsᴴ}} \cdot \mathord{\text{𝔰.J₁}} \cdot \left(\mathord{\text{sectionMatrix}}\left(Z\right) \cdot \mathord{\text{𝔰.frameCols}}\right)$ equals $Z$.

$$
\mathord{\text{𝔰.frameColsᴴ}} \cdot \mathord{\text{𝔰.J₁}} \cdot \left(\mathord{\text{sectionMatrix}}\left(Z\right) \cdot \mathord{\text{𝔰.frameCols}}\right) = Z
$$

**Lean declaration (line 20)**

```lean
lemma frameCols_gram_sectionMatrix : 𝔰.frameColsᴴ * 𝔰.J₁ * (sectionMatrix Z * 𝔰.frameCols) =
  Z
```

## `gramSection`

> The section γ_Z: the element of G₁ with matrix `sectionMatrix` at Z if Z lies in
> `Shape.openCell` (det Z ≠ 0, |ξ| < 1), and the identity otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 25)**

```lean
noncomputable def gramSection (Z : 𝔰.FrameMat) : 𝔰.G₁ :=
  U.of isUnit (if Z ∈ 𝔰.openCell then sectionMatrix Z else 1) (by
  split_ifs with h; swap; simp
  let C := fromCols 𝔰.frameCols 𝔰.dualFrameCols; let J := Cᴴ * 𝔰.J₁ * C; let Δ :=
    @diagLast 𝔰 (√(cornerDefect Z))⁻¹
  obtain ⟨d, a, b⟩ := cornerDefect_pos h, (by simp [C, J]; lia : Cᴴ * C = 1 ∧ 𝔰.J₁ = actOnCols C J)
  let x := fromBlocks Z⁻¹ (sectionCoeff Zᴴ Z * Δ) 0 (1 : 𝔰.FrameMat)
  let y := fromBlocks (sectionCoeff Z) (Zᴴ⁻¹ * Δ) (diagLast √(cornerDefect Z)) 0; have e :
    yᴴ * J * y = xᴴ * J * x := by
                           simp +zetaDelta [sectionCoeff, map_ofNat, ← ofReal_pow, d.le, d.ne',
                             ← conjTranspose_nonsing_inv, field]
                           simp [cornerDefect, invCorner]; grind [conj_mul']
  rw [(by simp [x, y, C, Δ, inv_fromBlocks_zero₂₁_of_isUnit_iff', h, h.1, -ext_iff, sectionMatrix,
    sectionFrame, conjTranspose_fromCols_eq_fromRows_conjTranspose]; abel : sectionMatrix _ =
    actOnCols C (y * x⁻¹))]
  simpa [↓b, mul_mul_eq_of_mul_eq a, x, h.1, -ext_iff] using congr(actOnCols C (x⁻¹ᴴ * $e * x⁻¹)))
```

## `measurable_gramSection`

**Lemma**

$\mathord{\text{Measurable}}\left(\mathord{@}\mathord{\text{gramSection}}\left(\mathord{\text{𝔰}}\right)\right)$ holds.

$$
\mathord{\text{Measurable}}\left(\mathord{@}\mathord{\text{gramSection}}\left(\mathord{\text{𝔰}}\right)\right)
$$

**Lean declaration (line 42)**

```lean
@[fun_prop] lemma measurable_gramSection : Measurable (@gramSection 𝔰)
```

## `diagLast_sqrt_mul_inv`

This declaration is shown in the original Lean. Unsupported symbol √.

**Lean declaration (line 49)**

```lean
lemma diagLast_sqrt_mul_inv :
  @diagLast 𝔰 √(cornerDefect Z) * diagLast (√(cornerDefect Z))⁻¹ = 1 := by aesop
```

## `coe_gramSection`

> For Z in the open set Ω (Z invertible, with last diagonal entry of Z⁻¹ of absolute value
> less than 1), the matrix underlying the section γ_Z ∈ G₁ equals the explicit matrix
> `sectionMatrix` at Z.

**Lemma**

$\mathord{\text{gramSection}}\left(Z\right).1.1$ equals $\mathord{\text{sectionMatrix}}\left(Z\right)$.

$$
\mathord{\text{gramSection}}\left(Z\right).1.1 = \mathord{\text{sectionMatrix}}\left(Z\right)
$$

**Lean declaration (line 55)**

```lean
lemma coe_gramSection : (gramSection Z).1.1 = sectionMatrix Z
```

## `gramSection_eventuallyEq`

**Lemma**

$\left(\mathord{\text{gramSection}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)$ equals $\mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(Z\right)\right]\left(\mathord{\text{sectionMatrix}}\right)$.

$$
\left(\mathord{\text{gramSection}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right) = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(Z\right)\right]\left(\mathord{\text{sectionMatrix}}\right)
$$

**Lean declaration (line 57)**

```lean
lemma gramSection_eventuallyEq : (gramSection ·|>.1.1) =ᶠ[nhds Z] sectionMatrix
```

## `realFrameGram_gramSection`

> For Z in Ω, the element γ_Z of G₁ has frame matrix Z(γ_Z) = Z.

**Lemma**

$\mathord{\text{realFrameGram}}\left(\mathord{\text{gramSection}}\left(Z\right)\right)$ equals $Z$.

$$
\mathord{\text{realFrameGram}}\left(\mathord{\text{gramSection}}\left(Z\right)\right) = Z
$$

**Lean declaration (line 61)**

```lean
lemma realFrameGram_gramSection : realFrameGram (gramSection Z) =
  Z
```

## `exists_eq_mul_gramSection_mul`

> If γ ∈ G₁ has Z(γ) in Ω, then γ = u h γ_{Z(γ)} h' u' with u, u' in the frame-fixing
> unipotent group U⁰ and h, h' in the image of U(κ).

**Lemma**

For any parameter $\gamma$, assuming $\mathord{\text{realFrameGram}}\left(\gamma\right)$ equals $Z$ (denoted by $y$), There exists parameter $q$, $k$, $r$, $l$ such that $\gamma$ equals $\mathord{\text{unipotentOf}}\left(q\right) \cdot \mathord{\text{embedH}}\left(k\right) \cdot \mathord{\text{gramSection}}\left(Z\right) \cdot \left(\mathord{\text{unipotentOf}}\left(r\right) \cdot \mathord{\text{embedH}}\left(l\right)\right)^{-1}$.

$$
\begin{gathered}
\forall\, \gamma,\; y : \mathord{\text{realFrameGram}}\left(\gamma\right) = Z, \\
\exists\, q, k, r, l,\quad \gamma = \mathord{\text{unipotentOf}}\left(q\right) \cdot \mathord{\text{embedH}}\left(k\right) \cdot \mathord{\text{gramSection}}\left(Z\right) \cdot \left(\mathord{\text{unipotentOf}}\left(r\right) \cdot \mathord{\text{embedH}}\left(l\right)\right)^{-1}
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma exists_eq_mul_gramSection_mul {γ} (y : realFrameGram γ = Z) :
    ∃ q k r l, γ = unipotentOf q * embedH k * gramSection Z * (unipotentOf r * embedH l)⁻¹
```

## Lean context

```lean
open Matrix Complex Fin IsHermInvolution MatMul

variable {𝔰 : Shape} {Z : 𝔰.FrameMat} (h : Z ∈ 𝔰.openCell)

attribute [local simp] sum_univ_castSucc diagonal_apply Matrix.mul_apply actOnCols diagLast
  splitGram middleGram inclMatrix cornerDefect_pos Real.sqrt_eq_zero' frameGram prod_univ_castSucc
  conjTranspose_nonsing_inv Fin.ne_of_gt isUnit_iff_isUnit_det forall_fin_succ'

attribute [local simp ←] ext_iff

attribute [-simp] fromCols_mul_fromBlocks conjTranspose_fromCols_eq_fromRows_conjTranspose

include h
```
