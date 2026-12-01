# Mathematical notes on `FrameAction.lean`

Source file `src/Lib/Adelic/Witt/FrameAction.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
> (known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).
> 
> This file: Left invertible and primitive matrices, hermitian symmetry, quasi-reflections. Hermite
> normal form over valuation-like pairs of rings; primitive bases of flags. Witt's extension theorem
> for hermitian forms over a field, by quasi-reflections. Action of the unipotent subgroups on the
> frame; transformation of the Gram matrix.

## `HasLeftInv`

> The n × k matrix X over R has a left inverse over R.

**Definition of the proposition**

There exists parameter of type $\mathord{\text{Matrix}}\left(k, n, R\right)$ $L$ such that $L \cdot X$ equals $1$.

$$
\exists\, L : \mathord{\text{Matrix}}\left(k, n, R\right),\quad L \cdot X = 1
$$

**Lean declaration (line 23)**

```lean
abbrev HasLeftInv := ∃ L : Matrix k n R, L * X = 1
```

## `colSpan`

> The submodule of R^n spanned by the columns of the matrix X.

**Abbreviation**

Given $k$ is a finite type, define $\mathord{\text{colSpan}}$ as $\mathord{\text{X.mulVecLin.range}}$.

$$
\mathord{\text{colSpan}} = \mathord{\text{X.mulVecLin.range}}
$$

**Lean declaration (line 26)**

```lean
abbrev colSpan [Fintype k] := X.mulVecLin.range
```

## `IsPrimitiveMatrix`

> The matrix X has entries in the subring O and a left inverse with entries in O.

**Definition of the proposition**

$\mathord{\text{IsIntMatrix}}\left(O, X\right)$ holds and (There exists parameter of type $\mathord{\text{Matrix}}\left(k, n, R\right)$ $L$ such that $\mathord{\text{IsIntMatrix}}\left(O, L\right)$ holds and $L \cdot X$ equals $1$).

$$
\mathord{\text{IsIntMatrix}}\left(O, X\right) \land \left(\exists\, L : \mathord{\text{Matrix}}\left(k, n, R\right),\quad \mathord{\text{IsIntMatrix}}\left(O, L\right) \land L \cdot X = 1\right)
$$

**Lean declaration (line 29)**

```lean
def IsPrimitiveMatrix := IsIntMatrix O X ∧ ∃ L : Matrix k n R, IsIntMatrix O L ∧ L * X = 1
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{IsLocalRing}}\left(R\right)$ is available, provide an instance of $\mathord{\text{StarRing}}\left(\mathord{\text{ResidueField}}\left(R\right)\right)$.

$$
\mathord{\text{StarRing}}\left(\mathord{\text{ResidueField}}\left(R\right)\right)
$$

**Lean declaration (line 31)**

```lean
noncomputable instance [IsLocalRing R] : StarRing (ResidueField R)
```

## `star_form`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 34)**

```lean
lemma star_form (hJ : Jᴴ = J) u v : star (star u ⬝ᵥ J *ᵥ v) = star v ⬝ᵥ J *ᵥ u := by
  grind [star_dotProduct, star_mulVec_dotProduct]
```

## `quasiReflection`

> The quasi-reflection x ↦ x − v σ⁻¹ h(v, x) in U(J), where h(v, x) = vᴴJx, J is hermitian,
> and σ is a unit with σ + σ̄ = h(v, v).

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 39)**

```lean
noncomputable def quasiReflection (hJ' : IsUnit J) v (σ : Rˣ) (h : σ + star ↑σ =
  star v ⬝ᵥ J *ᵥ v) := U.of hJ' (1 - σ⁻¹.1 • vecMulVec v (star v ᵥ* J)) (by
  simp [sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, star_vecMul, vecMulVec_mulVec, ← ext_iff]
  grind [Units.mul_inv, star_mul, star_one, dotProduct_mulVec])
```

## `transvectionGL_mem_intGL`

**Lemma**

For any parameter $i$, $j$, $a$, assuming $i$ does not equal $j$ (denoted by $h$), if $a$ belongs to $R$, then $\mathord{\text{transvectionGL}}\left(h, a\right)$ belongs to $\mathord{\text{intGL}}\left(n, R\right)$.

$$
\begin{gathered}
\forall\, i, j, a,\; h : i \ne j, \\
a \in R\;\Longrightarrow \\
\mathord{\text{transvectionGL}}\left(h, a\right) \in \mathord{\text{intGL}}\left(n, R\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma transvectionGL_mem_intGL {i j a} (h : i ≠ j) : a ∈ R → transvectionGL h a ∈ intGL n R
```

## `isValuationPair_top`

**Lemma**

assuming an instance of $\mathord{\text{IsDomain}}\left(A\right)$ is available and an instance of $\mathord{\text{ValuationRing}}\left(A\right)$ is available, $\mathord{@}\mathord{\text{IsValuationPair}}\left(A, \mathord{\text{\_}}, \top\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(A\right)\right],\; \left[\mathord{\text{ValuationRing}}\left(A\right)\right], \\
\mathord{@}\mathord{\text{IsValuationPair}}\left(A, \mathord{\text{\_}}, \top\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma isValuationPair_top [IsDomain A] [ValuationRing A] : @IsValuationPair A _ ⊤
```

## `IsValuationPair.hermite`

> Hermite form: if (A, R) satisfies `IsValuationPair` and ι embeds k in n, an n × k matrix y over
> A is U_ι D with U ∈ GL_n(R), U_ι its columns at ι, and D = (rows ι of U⁻¹)·y block upper
> triangular for wt.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 58)**

```lean
lemma IsValuationPair.hermite y (wt : k → ℕ := 0) : ∃ᵉ (U ∈ intGL n R) (D : Matrix k k A),
    D.BlockTriangular wt ∧ y = U.1.submatrix id ι * D ∧ U⁻¹.1.submatrix ι id * y = D :=
  let P s U := U ∈ intGL .. ∧ ∀ j ∈ s, ∀ i ∉ (filter (wt · ≤ wt j) s).map ι, (U.1 * y) i j = 0
  have ⟨U, u, e⟩ : Exists (P univ) := univ.induction_on_max_value wt (by aesop) fun a s _ _ h ↦
    (((insert a s).map ι)ᶜ.induction_on' (motive := (∃ U, P s U ∧ ∀ i ∈ ·, (U.1 * y) i a = 0))
    (by simpa) fun i _ _ _ _ ⟨U, ⟨u, h⟩, _⟩ ↦ by
  obtain ⟨_, _, ⟨_, x, _⟩, _, _, z, _⟩ := by simpa using val ((-U.1 * y) (ι a) a) ((-U.1 * y) i a)
  exists _, ⟨mul_mem (transvectionGL_mem_intGL (.symm ?x) z) (mul_mem (transvectionGL_mem_intGL
    (?x : ι a ≠ i) (add_mem R.one_mem x)) u), ?_⟩ <;> simp at h ⊢ <;> grind +splitImp
    [mem_compl, transvection_mul_apply_same, transvection_mul_apply_of_ne]).imp (by aesop)
  ⟨_, inv_mem u, _, fun _ _ _ ↦ by apply e <;> simp [*], .symm (.trans (ext fun _ _ ↦ by
    apply sum_of_injOn _ ι.2.injOn <;> aesop) (U.1.invOf_mul_cancel_left y)), rfl⟩
```

## `IsValuationPair.exists_isPrimitiveMatrix_mul`

> If (A, R) satisfies `IsValuationPair` and the n × k matrix X over A has a left inverse, there is
> an invertible b, block upper triangular for wt, such that X b has entries in R and a left
> inverse with entries in R.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 74)**

```lean
lemma IsValuationPair.exists_isPrimitiveMatrix_mul {X : Matrix n k A} (h : HasLeftInv X) (wt :
  k → ℕ := 0) : ∃ b : GL k A, b.1.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.1) := by
  obtain ⟨⟨L, _⟩, U, _, D, _, e, f⟩ := h, val.hermite .inr (X.fromRows 0) wt
  cases (congr(toRows₁ $e) : X = U.1.toBlocks₁₂ * D)
  obtain ⟨b, ⟨⟩⟩ := IsUnit.of_mul_eq_one_right _ (by rwa [L.mul_assoc])
  refine ⟨b⁻¹, ?_, ?_, _, ?_, by simpa [← ext_iff, mul_apply] using congr($f * b⁻¹)⟩
    <;> simp_all [IsIntMatrix, mem_intGL, toBlocks₁₂, blockTriangular_inv_of_blockTriangular]
```

## `IsValuationPair.exists_mul_clear_cols`

> Hermite form: if the subring R of A satisfies `IsValuationPair`, then for a k×n matrix M over A
> and an injection ι: k → n, some V in GL_n(R) makes the columns of MV outside the image of ι
> vanish.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 85)**

```lean
lemma IsValuationPair.exists_mul_clear_cols : ∃ V ∈ intGL n R, ∀ᵉ (a) (j ∉ Set.range ι),
  (M * V.1) a j = 0 := have ⟨k, _, D, _, h, _⟩ := val.hermite ι Mᵀ
  have := h ▸ (k.2.mul_assoc ..).symm.trans congr(submatrix $k.inv_mul _ ι * D)
  ⟨transposeGL k⁻¹, by simp_all [← ext_iff, mul_apply, ne_comm, mul_comm, mem_intGL, transposeGL]⟩
```

## `HasLeftInv.mulVec_injective`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 94)**

```lean
lemma HasLeftInv.mulVec_injective : HasLeftInv X →
  X.mulVec.Injective | ⟨l, _⟩ => .of_comp (f := l.mulVec) (by aesop_cat)
```

## `HasLeftInv.of_ker_le_bot`

**Lemma**

if $\mathord{\text{X.mulVecLin.ker}}$ is less than or equal to $\bot$, then $\mathord{\text{HasLeftInv}}\left(X\right)$ holds.

$$
\begin{gathered}
\mathord{\text{X.mulVecLin.ker}} \le \bot\;\Longrightarrow \\
\mathord{\text{HasLeftInv}}\left(X\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma HasLeftInv.of_ker_le_bot : X.mulVecLin.ker ≤ ⊥ → HasLeftInv X
```

## `HasLeftInv.of_ne_zero`

**Lemma**

For any parameter of type $n \to R$ $x$, assuming $x$ does not equal $0$ (denoted by $h$), $\mathord{\text{HasLeftInv}}\left(\mathord{\text{replicateCol}}\left(\mathord{\text{Unit}}, x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, x : n \to R,\; h : x \ne 0, \\
\mathord{\text{HasLeftInv}}\left(\mathord{\text{replicateCol}}\left(\mathord{\text{Unit}}, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma HasLeftInv.of_ne_zero {x : n → R} (h : x ≠ 0) : HasLeftInv (replicateCol Unit x)
```

## `Filling.exists_basis_matrix`

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(R, \mathord{\text{\_}}\right)$ $L$, There exists parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{Fin}}\left(\mathord{\text{Module.finrank}}\left(R, L\right)\right), R\right)$ $x$ such that $\mathord{\text{HasLeftInv}}\left(x\right)$ holds and $\mathord{\text{colSpan}}\left(x\right)$ equals $L$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{Submodule}}\left(R, \mathord{\text{\_}}\right), \\
\exists\, x : \mathord{\text{Matrix}}\left(n, \mathord{\text{Fin}}\left(\mathord{\text{Module.finrank}}\left(R, L\right)\right), R\right),\quad \mathord{\text{HasLeftInv}}\left(x\right) \land \mathord{\text{colSpan}}\left(x\right) = L
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma Filling.exists_basis_matrix (L : Submodule R _) : ∃ x : Matrix n (Fin (Module.finrank R L)) R,
  HasLeftInv x ∧ colSpan x = L
```

## `HasLeftInv.of_isUnit_gram`

**Lemma**

if $\mathord{\text{IsUnit}}\left(\mathord{\text{Xᴴ}} \cdot J \cdot X\right)$ holds, then $\mathord{\text{HasLeftInv}}\left(X\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsUnit}}\left(\mathord{\text{Xᴴ}} \cdot J \cdot X\right)\;\Longrightarrow \\
\mathord{\text{HasLeftInv}}\left(X\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma HasLeftInv.of_isUnit_gram : IsUnit (Xᴴ * J * X) → HasLeftInv X
```

## `witt_of_quasiReflection_mem`

> Witt's theorem by quasi-reflections: over a field with involution having some z ≠ z̄, for
> invertible hermitian J and a subgroup H of U(J) containing all quasi-reflections, left
> invertible X, Y with XᴴJX = YᴴJY satisfy gX = Y for some g in H.

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right)$ $H$, assuming For any parameter $v$, $\sigma$, $h$, $\mathord{\text{quasiReflection}}\left(\mathord{\text{hJ}}, \mathord{\text{hJ'}}, v, \sigma, h\right)$ belongs to $H$ (denoted by $\mathord{\text{hH}}$), There exists parameter $g$ such that $g$ belongs to $H$ and $\mathord{\text{g.1.1}} \cdot X$ equals $Y$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right),\; \mathord{\text{hH}} : \forall\, v, \sigma, h,\quad \mathord{\text{quasiReflection}}\left(\mathord{\text{hJ}}, \mathord{\text{hJ'}}, v, \sigma, h\right) \in H, \\
\exists\, g,\quad g \in H \land \mathord{\text{g.1.1}} \cdot X = Y
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma witt_of_quasiReflection_mem (H : Subgroup _) (hH : ∀ v σ h,
  quasiReflection hJ hJ' v σ h ∈ H) : ∃ g ∈ H,
  g.1.1 * X = Y
```

## `witt`

> Witt's theorem: over a field with involution having some z − z̄ ≠ 0, for invertible
> hermitian J, left invertible X, Y with XᴴJX = YᴴJY satisfy g X = Y for some g in U(J).
> 
> Known result: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa
> decomposition.

**Lemma**

There exists parameter of type $U\left(J\right)$ $g$ such that $\mathord{\text{g.1.1}} \cdot X$ equals $Y$.

$$
\exists\, g : U\left(J\right),\quad \mathord{\text{g.1.1}} \cdot X = Y
$$

**Lean declaration (line 140)**

```lean
lemma witt : ∃ g : U J, g.1.1 * X =
  Y
```

## `besselFrame_castSucc`

**Lemma**

For any parameter $a$, $\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right)$ equals $\mathord{\text{inl}}\left(a\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right) = \mathord{\text{inl}}\left(a\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
@[simp] lemma besselFrame_castSucc a : 𝔰.besselFrame a.castSucc = inl a
```

## `besselFrame_last`

**Lemma**

$\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{𝔰.top}}\right)$ equals $\mathord{\text{𝔰.z}}$.

$$
\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{𝔰.top}}\right) = \mathord{\text{𝔰.z}}
$$

**Lean declaration (line 153)**

```lean
@[simp] lemma besselFrame_last : 𝔰.besselFrame 𝔰.top = 𝔰.z
```

## `level_besselFrame`

**Lemma**

For any parameter $a$, $\mathord{\text{level}}\left(\mathord{\text{𝔰.besselFrame}}\left(a\right)\right)$ equals $a$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{level}}\left(\mathord{\text{𝔰.besselFrame}}\left(a\right)\right) = a
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma level_besselFrame : ∀ a, level (𝔰.besselFrame a) = a
```

## `besselFrame_injective`

**Lemma**

$\mathord{\text{𝔰.besselFrame.Injective}}$ holds.

$$
\mathord{\text{𝔰.besselFrame.Injective}}
$$

**Lean declaration (line 157)**

```lean
lemma besselFrame_injective : 𝔰.besselFrame.Injective
```

## `frameMatrix_unitriangular`

**Lemma**

if $x$ belongs to $\mathord{\text{besselU}}$, then For any parameter $a$, For any parameter $b$, if $b$ is less than or equal to $a$, then $\mathord{\text{frameMatrix}}\left(x, a, b\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right)$.

$$
\begin{gathered}
x \in \mathord{\text{besselU}}\;\Longrightarrow \\
\forall\, a, \\
\forall\, b, \\
b \le a\;\Longrightarrow \\
\mathord{\text{frameMatrix}}\left(x, a, b\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma frameMatrix_unitriangular : x ∈ besselU → ∀ a, ∀ b ≤ a, frameMatrix x a b =
  (1 : Matrix ..) a b
```

## `mem_besselU0_iff`

**Lemma**

$x$ belongs to $\mathord{\text{besselU0}}$ if and only if ($x$ belongs to $\mathord{\text{besselU}}$ and $\mathord{\text{frameMatrix}}\left(x\right)$ equals $1$).

$$
x \in \mathord{\text{besselU0}} \iff x \in \mathord{\text{besselU}} \land \mathord{\text{frameMatrix}}\left(x\right) = 1
$$

**Lean declaration (line 162)**

```lean
lemma mem_besselU0_iff : x ∈ besselU0 ↔ x ∈ besselU ∧
  frameMatrix x = 1
```

## `apply_inr_of_mem_besselU`

> For x' in 𝖴, the entries in rows outside the first block and columns outside the last block
> are those of the identity: x' keeps the span X of the e_a and is trivial on X^⊥/X.

**Lemma**

For any parameter $i$, $j$, if (For any parameter $a$, $j$ does not equal $\mathord{\text{eStar}}\left(a\right)$), then $\mathord{\text{x'.1}}\left(\mathord{\text{inr}}\left(i\right), j\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{inr}}\left(i\right) = j, 1, 0\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\left(\forall\, a,\quad j \ne \mathord{\text{eStar}}\left(a\right)\right)\;\Longrightarrow \\
\mathord{\text{x'.1}}\left(\mathord{\text{inr}}\left(i\right), j\right) = \mathord{\text{ite}}\left(\mathord{\text{inr}}\left(i\right) = j, 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma apply_inr_of_mem_besselU i j : (∀ a, j ≠ eStar a) → x'.1 (inr i) j = ite (inr i = j) 1 0
```

## `eq_one_of_mem_besselU_of_fix`

> An element of the unipotent group 𝖴 that fixes ϱ vectors whose coordinates at e*₁, …, e*_ϱ
> form the identity matrix is 1.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), A\right)$ $B$, assuming $\mathord{\text{x'.1.1}} \cdot B$ equals $B$ (denoted by $h$) and $\mathord{\text{B.toRows₂.toRows₂}}$ equals $1$ (denoted by $e$), $x'$ equals $1$.

$$
\begin{gathered}
\forall\, B : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), A\right),\; h : \mathord{\text{x'.1.1}} \cdot B = B,\; e : \mathord{\text{B.toRows₂.toRows₂}} = 1, \\
x' = 1
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
lemma eq_one_of_mem_besselU_of_fix {B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) A} (h : x'.1.1 * B = B)
    (e : B.toRows₂.toRows₂ = 1) : x' = 1
```

## `submatrix_mul_besselFrame`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(m, \mathord{\text{\_}}, A\right)$ $M$, parameter of type $n \to m$ $e$, $\left(M \cdot \mathord{\text{x'.1.1}}\right).\mathord{\text{submatrix}}\left(e, \mathord{\text{𝔰.besselFrame}}\right)$ equals $\mathord{\text{M.submatrix}}\left(e, \mathord{\text{𝔰.besselFrame}}\right) \cdot \mathord{\text{frameMatrix}}\left(x'\right)$.

$$
\begin{gathered}
\forall\, M : \mathord{\text{Matrix}}\left(m, \mathord{\text{\_}}, A\right),\; e : n \to m, \\
\left(M \cdot \mathord{\text{x'.1.1}}\right).\mathord{\text{submatrix}}\left(e, \mathord{\text{𝔰.besselFrame}}\right) = \mathord{\text{M.submatrix}}\left(e, \mathord{\text{𝔰.besselFrame}}\right) \cdot \mathord{\text{frameMatrix}}\left(x'\right)
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma submatrix_mul_besselFrame (M : Matrix m _ A) (e : n → m) :
  (M * x'.1.1).submatrix e 𝔰.besselFrame = M.submatrix e 𝔰.besselFrame * frameMatrix x'
```

## `frameMatrix_mul`

**Lemma**

$\mathord{\text{frameMatrix}}\left(x \cdot x'\right)$ equals $\mathord{\text{frameMatrix}}\left(x\right) \cdot \mathord{\text{frameMatrix}}\left(x'\right)$.

$$
\mathord{\text{frameMatrix}}\left(x \cdot x'\right) = \mathord{\text{frameMatrix}}\left(x\right) \cdot \mathord{\text{frameMatrix}}\left(x'\right)
$$

**Lean declaration (line 184)**

```lean
lemma frameMatrix_mul : frameMatrix (x * x') = frameMatrix x * frameMatrix x'
```

## `frameGram_inv_mul_mul`

**Lemma**

assuming $x$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{T.frameGram}}\left(\left(x'^{-1} \cdot \gamma \cdot x\right).1\right)$ equals $\mathord{\text{frameMatrix}}\left(x', \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.frameGram}}\left(\gamma\right) \cdot \mathord{\text{frameMatrix}}\left(x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{besselU}}, \\
\mathord{\text{T.frameGram}}\left(\left(x'^{-1} \cdot \gamma \cdot x\right).1\right) = \mathord{\text{frameMatrix}}\left(x', \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.frameGram}}\left(\gamma\right) \cdot \mathord{\text{frameMatrix}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma frameGram_inv_mul_mul (hx : x ∈ besselU) : T.frameGram (x'⁻¹ * γ * x).1 =
  (frameMatrix x')ᴴ * T.frameGram γ * frameMatrix x
```

## Lean context

```lean
section

open IsLocalRing Matrix Finset ValuationRing MatMul

section

variable {R n k} [CommRing R] [Fintype n] (O : Subring R) (X : Matrix n k R) [StarRing R]
  {J : Matrix n n R} (hJ : Jᴴ = J)

variable {A} {n k : _} [CommRing A] {R : _} [Fintype n] [Fintype k] (val :
  @IsValuationPair A _ R) (M : Matrix k n A) (ι : k ↪ n)

include val

end

variable {R n k} [Field R] [Fintype n] [Fintype k] {X Y : Matrix n k R}

variable [StarRing R] (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R} (hJ : Jᴴ = J)
  (hJ' : IsUnit J) (hX : HasLeftInv X) (hY : HasLeftInv Y) (h : Xᴴ * J * X = Yᴴ * J * Y)

include hz hJ hJ' hX hY h

end

open Matrix Fin Sum Function FI

variable {A} [CommRing A] {𝔰 : Shape} {T : 𝔰.Form A} [StarRing A] {x x' γ : T.G} {m n}
  (hx' : x' ∈ besselU)

attribute [local simp] forall_fin_succ' level frameMatrix mem_besselU Matrix.mul_apply frameGram

include hx'
```
