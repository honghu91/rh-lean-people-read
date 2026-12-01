# Mathematical notes on `StableCells.lean`

Source file `src/New/Filling/StableCells.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).
> 
> This file: Invariance of link, level and discriminant under unipotent groups; link is Lagrangian
> (`link`: classes of the pairs (y, γ⁻¹y), y orthogonal to X and γX, X spanned by e₁, …, e_ϱ).

## `splitGram_mulVec`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 15)**

```lean
lemma splitGram_mulVec v : T.splitGram *ᵥ v =
  (v <| eStar ·) ⊕ᵥ (T *ᵥ (v <| inr <| inl ·) ⊕ᵥ (v <| inl ·)) := funext (by simp [splitGram])
```

## `linkMatrix_mulVec`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 18)**

```lean
@[simp ↓] lemma linkMatrix_mulVec t : linkMatrix γ *ᵥ t = (t <| inr <| inl ·) ⊕ᵥ
    (γ⁻¹.1.1 *ᵥ t <| inr <| inl ·) := funext (by simp [mulVec_eq_sum, linkMatrix])
```

## `isotropicFramePair_mulVec_eq_zero_iff`

**Lemma**

For any parameter $t$, $t$ belongs to $\left(\mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}}\right).\mathord{\text{mulVecLin.ker}}$ if and only if ((For any parameter $a$, $t\left(\mathord{\text{eStar}}\left(a\right)\right)$ equals $0$) and (For any parameter $a$, $\left(\gamma^{-1}.1.1 \cdot \mathord{\text{ᵥ}}\left(t\right)\right)\left(\mathord{\text{eStar}}\left(a\right)\right)$ equals $0$)).

$$
\begin{gathered}
\forall\, t, \\
t \in \left(\mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}}\right).\mathord{\text{mulVecLin.ker}} \iff \left(\forall\, a,\quad t\left(\mathord{\text{eStar}}\left(a\right)\right) = 0\right) \land \left(\forall\, a,\quad \left(\gamma^{-1}.1.1 \cdot \mathord{\text{ᵥ}}\left(t\right)\right)\left(\mathord{\text{eStar}}\left(a\right)\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
@[simp ↓] lemma isotropicFramePair_mulVec_eq_zero_iff {t} :
  t ∈ ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker ↔ (∀ a, t (eStar a) = 0) ∧
  ∀ a, (γ⁻¹.1.1 *ᵥ t) (eStar a) = 0
```

## `mem_link`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 28)**

```lean
lemma mem_link {p} : p ∈ link γ ↔ ∃ a, (γ.1.1 *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0))) ∘ inr = p ∘ inl ⊕ᵥ 0 :=
  (mulVec_surjective_of_invertible γ).exists.trans (by
    simp [funext_iff, @exists_sum (Fin _), @exists_sum 𝔰.MiddleIndex,
      @Sum.forall 𝔰.MiddleIndex, -Sum.forall]
    simp [← funext_iff]; tauto)
```

## `IsNormalForm.inv`

**Lemma**

if $\mathord{\text{IsNormalForm}}\left(j, \gamma\right)$ holds, then $\mathord{\text{IsNormalForm}}\left(j, \gamma^{-1}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsNormalForm}}\left(j, \gamma\right)\;\Longrightarrow \\
\mathord{\text{IsNormalForm}}\left(j, \gamma^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma IsNormalForm.inv : IsNormalForm j γ → IsNormalForm j γ⁻¹
```

## `Filling.exists_frameImage_eq_of_isNormalForm`

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 2\right)$ $j$, parameter of type $\mathord{\text{IsNormalForm}}\left(j, \gamma\right)$ $h$, parameter of type $\mathord{\text{\_}} \to F$ $y$, There exists parameter $x$, $y'$ such that (For any parameter $a$, if $\uparrow j$ is less than or equal to $\mathord{\text{a.1}}$, then $y'\left(a\right)$ equals $y\left(a\right)$) and $\mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y'\right)$.

$$
\begin{gathered}
\forall\, j : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 2\right),\; h : \mathord{\text{IsNormalForm}}\left(j, \gamma\right),\; y : \mathord{\text{\_}} \to F, \\
\exists\, x, y',\quad \left(\forall\, a,\quad \uparrow j \le \mathord{\text{a.1}} \Longrightarrow y'\left(a\right) = y\left(a\right)\right) \land \mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right) = \mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y'\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma Filling.exists_frameImage_eq_of_isNormalForm {j : Fin (𝔰.ϱ + 2)} (h : IsNormalForm j γ) (y :
  _ → F) : ∃ x y', (∀ a, ↑j ≤ a.1 → y' a = y a) ∧ frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y'
```

## `IsNormalForm.besselU_mul`

**Lemma**

assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $h$), if $\mathord{\text{IsNormalForm}}\left(j, \gamma\right)$ holds, then $\mathord{\text{IsNormalForm}}\left(j, u \cdot \gamma\right)$ holds.

$$
\begin{gathered}
\forall\, h : u \in \mathord{\text{besselU}}, \\
\mathord{\text{IsNormalForm}}\left(j, \gamma\right)\;\Longrightarrow \\
\mathord{\text{IsNormalForm}}\left(j, u \cdot \gamma\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma IsNormalForm.besselU_mul (h : u ∈ besselU) : IsNormalForm j γ → IsNormalForm j (u * γ)
```

## `Filling.link_besselU_mul`

**Lemma**

assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $a$) and $u'$ belongs to $\mathord{\text{besselU}}$ (denoted by $b$), $\mathord{\text{link}}\left(u^{-1} \cdot \gamma \cdot u'\right)$ equals $\mathord{\text{link}}\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, a : u \in \mathord{\text{besselU}},\; b : u' \in \mathord{\text{besselU}}, \\
\mathord{\text{link}}\left(u^{-1} \cdot \gamma \cdot u'\right) = \mathord{\text{link}}\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma Filling.link_besselU_mul (a : u ∈ besselU) (b : u' ∈ besselU) : link (u⁻¹ * γ * u') = link
  γ
```

## `Filling.frameDisc_frameGram_besselU_mul`

**Lemma**

For any parameter $N$, assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $a$) and $u'$ belongs to $\mathord{\text{besselU}}$ (denoted by $b$), $\mathord{\text{frameDisc}}\left(N, \mathord{\text{T.frameGram}}\left(\left(u^{-1} \cdot \gamma \cdot u'\right).1.1\right)\right)$ equals $\mathord{\text{frameDisc}}\left(N, \mathord{\text{T.frameGram}}\left(\gamma\right)\right)$.

$$
\begin{gathered}
\forall\, a : u \in \mathord{\text{besselU}},\; b : u' \in \mathord{\text{besselU}},\; N, \\
\mathord{\text{frameDisc}}\left(N, \mathord{\text{T.frameGram}}\left(\left(u^{-1} \cdot \gamma \cdot u'\right).1.1\right)\right) = \mathord{\text{frameDisc}}\left(N, \mathord{\text{T.frameGram}}\left(\gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Filling.frameDisc_frameGram_besselU_mul (a : u ∈ besselU) (b : u' ∈ besselU) N :
  frameDisc N (T.frameGram (u⁻¹ * γ * u').1.1) = frameDisc
  N (T.frameGram γ)
```

## `Filling.isStable_hasLevel`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 64)**

```lean
lemma Filling.isStable_hasLevel j : S.IsStable {γ | S.HasLevel j γ} := fun _ a _ b _ ↦ .and ⟨(by
  simpa [mul_assoc] using ·.besselU_mul a |>.inv.besselU_mul b |>.inv),
  (·.besselU_mul (inv_mem a) |>.inv.besselU_mul (inv_mem b)
  |>.inv)⟩ (by simp [leadingMinor_frameGram_besselU_mul, frameDisc_frameGram_besselU_mul, *])
```

## `mem_link_iff_orthogonal`

> The link of a rational γ in the unitary group of the filling data is Lagrangian: with T =
> diag(1, …, 1, −N), p lies in it iff p is orthogonal for T ⊕ (−T) to every q in the link.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 71)**

```lean
lemma mem_link_iff_orthogonal {γ : S.G E} {p} : p ∈ link γ ↔ ∀ q ∈ link γ,
  star q ⬝ᵥ S.linkForm *ᵥ p = 0 := ⟨by
  rintro ⟨t, _, rfl⟩ _ ⟨s, _, rfl⟩; have := U.form_mulVec_mulVec γ⁻¹ s t
  simp_all [↓splitGram_mulVec, dotProduct], fun h ↦
  (exists_mulVec_eq_of_annihilator 1 γ (.range inl) (.range inl) (0 ⊕ᵥ (p ∘ inl ⊕ᵥ 0))
  (0 ⊕ᵥ (p ∘ inr ⊕ᵥ 0)) ((Surjective.forall (exists_star_vecMul_eq S.ratGram)).2 fun t a b ↦ by
  erw [vecMul_vecMul _ _ γ.1.1, U.form_mul_inv_eq γ⁻¹, ← vecMul_vecMul, ← star_mulVec] at *
  simpa [↓← dotProduct_mulVec, splitGram_mulVec, dotProduct, add_eq_zero_iff_eq_neg] using h _
    ⟨t, by aesop, rfl⟩)).imp (by aesop)⟩
```

## `Filling.frameDisc_weylElem_mul`

> For σ in the unitary group of the middle space, t = h(z, σz) and d the product of the first
> ϱ units of p, `frameDisc` N of Z(w_p σ) is d d̄ (t t̄ − N²); Z = `Shape.Form.frameGram`,
> w_p = `weylElem` ϱ p.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 87)**

```lean
lemma Filling.frameDisc_weylElem_mul (hσ : σ ∈ GT 𝔰.ϱ) N :
    let t := T.frameGram σ 𝔰.top 𝔰.top; let d := ∏ a : Fin 𝔰.ϱ, (p a).1
      frameDisc N (T.frameGram (weylElem 𝔰.ϱ p * σ).1.1) =
        d * star d * (t * star t - N ^ 2) := by simp [field, ↓frameGram_weylElem_mul hσ, frameDisc,
  leadingMinor, submatrix_diagonal, castLE_injective, prod_univ_castSucc, snoc]
```

## `Filling.link_big_cell_eq_iff`

> Over a field with involution, let σ, τ fix all e_a, e*_a,
> and let w_p, w_q be Weyl elements of length ϱ. Then w_pσ and w_qτ have the same link if and
> only if σ = τ.

**Lemma**

assuming $\sigma$ belongs to $\mathord{\text{GT}}\left(\mathord{\text{𝔰.ϱ}}\right)$ (denoted by $\mathord{\text{hσ}}$) and $\tau$ belongs to $\mathord{\text{GT}}\left(\mathord{\text{𝔰.ϱ}}\right)$ (denoted by $\mathord{\text{hτ}}$), $\mathord{\text{link}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right)$ equals $\mathord{\text{link}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, q\right) \cdot \tau\right)$ if and only if $\sigma$ equals $\tau$.

$$
\begin{gathered}
\forall\, \mathord{\text{hσ}} : \sigma \in \mathord{\text{GT}}\left(\mathord{\text{𝔰.ϱ}}\right),\; \mathord{\text{hτ}} : \tau \in \mathord{\text{GT}}\left(\mathord{\text{𝔰.ϱ}}\right), \\
\mathord{\text{link}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right) = \mathord{\text{link}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, q\right) \cdot \tau\right) \iff \sigma = \tau
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma Filling.link_big_cell_eq_iff (hσ : σ ∈ GT 𝔰.ϱ) (hτ : τ ∈ GT 𝔰.ϱ) :
    link (weylElem 𝔰.ϱ p * σ) = link (weylElem 𝔰.ϱ q * τ) ↔ σ = τ
```

## Lean context

```lean
open Matrix Fin Fintype Sum Function

attribute [local simp] fromBlocks_mulVec neg_mulVec comp_def

variable {F} [CommRing F] [StarRing F] {𝔰} {T : Shape.Form 𝔰 F} {j} {γ u u' : T.G}

omit [StarRing F] in

attribute [local simp ↓] SetLike.mem_coe

variable {E} [Field E] [CMType E] {S : Filling E 𝔰}

variable {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A} {σ τ :
  T.G} {p q : ℕ → Aˣ}
```
