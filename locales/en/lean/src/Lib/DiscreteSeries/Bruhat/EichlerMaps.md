# Mathematical notes on `EichlerMaps.lean`

Source file `src/Lib/DiscreteSeries/Bruhat/EichlerMaps.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
> (known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).
> 
> Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
> (known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).
> 
> This file: Hermitian form, Eichler transformations are isometries; leading minors invariant under
> unitriangular groups.

## `eichlerMap`

> The matrix of the Eichler map v ↦ v + h(u, v)x − h(x, v)(u + ςx), where h is the form of J.

**Definition**

define $\mathord{\text{eichlerMap}}$ as $1 + \mathord{\text{vecMulVec}}\left(x, \mathord{\text{star}}\left(u, \mathord{\text{ᵥ}}\right) \cdot J\right) - \mathord{\text{vecMulVec}}\left(u + \mathord{\text{ς}} \cdot x, \mathord{\text{star}}\left(x, \mathord{\text{ᵥ}}\right) \cdot J\right)$.

$$
\mathord{\text{eichlerMap}} = 1 + \mathord{\text{vecMulVec}}\left(x, \mathord{\text{star}}\left(u, \mathord{\text{ᵥ}}\right) \cdot J\right) - \mathord{\text{vecMulVec}}\left(u + \mathord{\text{ς}} \cdot x, \mathord{\text{star}}\left(x, \mathord{\text{ᵥ}}\right) \cdot J\right)
$$

**Lean declaration (line 19)**

```lean
noncomputable def eichlerMap := 1 + vecMulVec x (star u ᵥ* J) - vecMulVec (u + ς • x) (star x ᵥ* J)
```

## `eichlerMap_mulVec`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 26)**

```lean
lemma eichlerMap_mulVec v :
  eichlerMap J x u ς *ᵥ v = v + (star u ⬝ᵥ J *ᵥ v) • x - (star x ⬝ᵥ J *ᵥ v) • (u + ς • x) := by simp
```

## `exists_unitary_eq_eichlerMap`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 29)**

```lean
lemma exists_unitary_eq_eichlerMap : Jᴴ = J → star x ⬝ᵥ J *ᵥ x = 0 → star u ⬝ᵥ J *ᵥ x = 0 →
  ς + star ς = star u ⬝ᵥ J *ᵥ u → ∃ e : U J, e =
  eichlerMap J x u ς := by intros; use! eichlerMap J x u ς, eichlerMap J x (-u) (star ς) <;>
  simp [U, ← mulVec_mulVec, ← dotProduct_mulVec] <;> grind [star_form]
```

## `Filling.leadingMinor_frameGram_besselU_mul`

**Lemma**

For any parameter $u$, $u'$, parameter $l$, assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu}}$) and $u'$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu'}}$), $\mathord{\text{leadingMinor}}\left(\mathord{\text{T.frameGram}}\left(\left(u^{-1} \cdot \gamma \cdot u'\right).1\right), l\right)$ equals $\mathord{\text{leadingMinor}}\left(\mathord{\text{T.frameGram}}\left(\gamma\right), l\right)$.

$$
\begin{gathered}
\forall\, u, u',\; \mathord{\text{hu}} : u \in \mathord{\text{besselU}},\; \mathord{\text{hu'}} : u' \in \mathord{\text{besselU}},\; l, \\
\mathord{\text{leadingMinor}}\left(\mathord{\text{T.frameGram}}\left(\left(u^{-1} \cdot \gamma \cdot u'\right).1\right), l\right) = \mathord{\text{leadingMinor}}\left(\mathord{\text{T.frameGram}}\left(\gamma\right), l\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma Filling.leadingMinor_frameGram_besselU_mul {u u'} (hu : u ∈ besselU) (hu' : u' ∈ besselU) l :
    leadingMinor (T.frameGram (u⁻¹ * γ * u').1) l = leadingMinor (T.frameGram γ) l
```

## `Filling.frameGram_eq_frameImage`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{T.frameGram}}\left(\gamma\right)$ equals $\mathord{@}\mathord{\text{frameImage}}\left(A, \mathord{\text{𝔰}}, 1, \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{T.splitGram}} \cdot \mathord{\text{frameImage}}\left(\gamma\right)\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{T.frameGram}}\left(\gamma\right) = \mathord{@}\mathord{\text{frameImage}}\left(A, \mathord{\text{𝔰}}, 1, \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{T.splitGram}} \cdot \mathord{\text{frameImage}}\left(\gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma Filling.frameGram_eq_frameImage γ : T.frameGram γ =
  (@frameImage A 𝔰 1)ᴴ * (T.splitGram * frameImage γ)
```

## `Filling.frameGram_inv`

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, $\mathord{\text{T.frameGram}}\left(\uparrow \gamma^{-1}\right)$ equals $\mathord{\text{T.frameGram}}\left(\gamma, \mathord{\text{ᴴ}}\right)$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right], \\
\mathord{\text{T.frameGram}}\left(\uparrow \gamma^{-1}\right) = \mathord{\text{T.frameGram}}\left(\gamma, \mathord{\text{ᴴ}}\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
@[simp] lemma Filling.frameGram_inv [h : IsHermUnit T.splitGram] : T.frameGram ↑γ⁻¹ =
  (T.frameGram γ)ᴴ
```

## `exists_mulVec_eq_single_det`

**Lemma**

For any parameter $Z$, There exists parameter $y$ such that $Z \cdot \mathord{\text{ᵥ}}\left(y\right)$ equals $\mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.top}}, \left(\mathord{\text{Z.det}} : A\right)\right)$ and $y\left(\mathord{\text{𝔰.top}}\right)$ equals $\mathord{\text{leadingMinor}}\left(Z, \mathord{\text{𝔰.top.castSucc}}\right)$.

$$
\begin{gathered}
\forall\, Z, \\
\exists\, y,\quad Z \cdot \mathord{\text{ᵥ}}\left(y\right) = \mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.top}}, \left(\mathord{\text{Z.det}} : A\right)\right) \land y\left(\mathord{\text{𝔰.top}}\right) = \mathord{\text{leadingMinor}}\left(Z, \mathord{\text{𝔰.top.castSucc}}\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma exists_mulVec_eq_single_det Z : ∃ y, Z *ᵥ y = Pi.single 𝔰.top (Z.det : A) ∧ y 𝔰.top =
  leadingMinor Z 𝔰.top.castSucc
```

## Lean context

```lean
open Fin Fintype Matrix

variable {A} [CommRing A] [StarRing A] {n} [Fintype n] (J : Matrix n n A) (x u : n → A) (ς : A)

attribute [local simp] dotProduct_mulVec ext_iff_mulVec mulVec_sub star_vecMul vecMulVec_mulVec
  frameGram eichlerMap funext_iff

variable {J : Matrix n n A} {x u : n → A} {ς : A} {𝔰} {T : Shape.Form 𝔰 A} {γ : T.G}

omit [StarRing A] in
```
