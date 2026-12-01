# Mathematical notes on `SpaceOperations.lean`

Source file `src/Lib/Adelic/Witt/SpaceOperations.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 18.

See the Lean context at the end for file-level parameters and notation.

> Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa
> decomposition (known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).
> 
> Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
> Lib.Adelic.Reduction.MinkowskiSecond).
> 
> This file: Witt's extension theorem for primitive frames over integral finite adeles, unramified CM
> case. Unimodular hermitian forms over integral adeles have orthonormal bases; real units are norms.
> Orthogonal sums, negatives, reindexing, moving of framed hermitian spaces and their adelic
> groups.

## `IsPrimitiveMatrix.exists_map_subtype_eq`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 24)**

```lean
lemma IsPrimitiveMatrix.exists_map_subtype_eq : IsPrimitiveMatrix O X → ∃ Y, HasLeftInv Y ∧
  .map Y O.subtype = X | ⟨a, _, b, e⟩ => ⟨(⟨_, a · ·⟩),
  ⟨(⟨_, b · ·⟩), map_injective O.subtype_injective (Matrix.map_mul.trans (by simpa))⟩, rfl⟩
```

## `isPrimitiveMatrix_iff`

**Lemma**

For any parameter $g$, $\mathord{\text{IsPrimitiveMatrix}}\left(O, g\right)$ holds if and only if (There exists parameter $x$ such that $x$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ and $\mathord{\text{x.1}}$ equals $g$).

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{IsPrimitiveMatrix}}\left(O, g\right) \iff \left(\exists\, x,\quad x \in \mathord{\text{intGL}}\left(n, O\right) \land \mathord{\text{x.1}} = g\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma isPrimitiveMatrix_iff {g} : IsPrimitiveMatrix O g ↔ ∃ x ∈ intGL n O, x.1 = g
```

## `exists_isUnit_sub_star_Ohat`

**Lemma**

There exists parameter of type $\mathord{\text{Ô}}\left(E\right)$ $z$ such that $\mathord{\text{IsUnit}}\left(z - \mathord{\text{star}}\left(z\right)\right)$ holds.

$$
\exists\, z : \mathord{\text{Ô}}\left(E\right),\quad \mathord{\text{IsUnit}}\left(z - \mathord{\text{star}}\left(z\right)\right)
$$

**Lean declaration (line 34)**

```lean
lemma exists_isUnit_sub_star_Ohat : ∃ z : Ô E, IsUnit (z - star z)
```

## `witt_Ô`

> Witt's theorem over Ô, for stably unramified CM E: two n × k matrices X, Y over Ô with left
> inverses over Ô and XᴴX = YᴴY satisfy g X = Y for some g in GL_n(Ô) with gᴴg = 1.
> 
> Known result: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa
> decomposition.

**Lemma**

For any parameter of type $\mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{Ô}}\left(E\right), X\right)$ $\mathord{\text{hX}}$, parameter of type $\mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{Ô}}\left(E\right), Y\right)$ $\mathord{\text{hY}}$, assuming $\mathord{\text{Xᴴ}} \cdot X$ equals $\mathord{\text{Yᴴ}} \cdot Y$ (denoted by $h$), There exists parameter $g$ such that $g$ belongs to $\mathord{\text{Kf}}\left(E, n\right)$ and $\mathord{\text{g.1.1}} \cdot X$ equals $Y$.

$$
\begin{gathered}
\forall\, \mathord{\text{hX}} : \mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{Ô}}\left(E\right), X\right),\; \mathord{\text{hY}} : \mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{Ô}}\left(E\right), Y\right),\; h : \mathord{\text{Xᴴ}} \cdot X = \mathord{\text{Yᴴ}} \cdot Y, \\
\exists\, g,\quad g \in \mathord{\text{Kf}}\left(E, n\right) \land \mathord{\text{g.1.1}} \cdot X = Y
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma witt_Ô (hX : IsPrimitiveMatrix (Ô E) X) (hY : IsPrimitiveMatrix (Ô E) Y) (h : Xᴴ * X =
  Yᴴ * Y) : ∃ g ∈ Kf E n, g.1.1 * X = Y
```

## `witt_Ohat_of_orthonormal`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), X\right)$ $\mathord{\text{hX}}$, parameter of type $\mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), Y\right)$ $\mathord{\text{hY}}$, assuming $\mathord{\text{Xᴴ}} \cdot \left(1 : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{𝔸f}}\left(E\right)\right)\right) \cdot X$ equals $1$ (denoted by $h$) and $\mathord{\text{Yᴴ}} \cdot \left(1 : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{𝔸f}}\left(E\right)\right)\right) \cdot Y$ equals $1$ (denoted by $h'$), There exists parameter $g$ such that $g$ belongs to $\mathord{\text{Kf}}\left(E, n\right)$ and $\mathord{\text{g.1.1}} \cdot X$ equals $Y$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Xᴴ}} \cdot \left(1 : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{𝔸f}}\left(E\right)\right)\right) \cdot X = 1,\; h' : \mathord{\text{Yᴴ}} \cdot \left(1 : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{𝔸f}}\left(E\right)\right)\right) \cdot Y = 1,\; \mathord{\text{hX}} : \mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), X\right),\; \mathord{\text{hY}} : \mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), Y\right), \\
\exists\, g,\quad g \in \mathord{\text{Kf}}\left(E, n\right) \land \mathord{\text{g.1.1}} \cdot X = Y
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma witt_Ohat_of_orthonormal (h : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 1) (h' : Yᴴ * (1 :
  Matrix n n (𝔸f E)) * Y = 1) (hX : IsIntMatrix (Ô E) X) (hY : IsIntMatrix (Ô E) Y) : ∃ g ∈ Kf E n,
  g.1.1 * X = Y
```

## `exists_orthonormal_mul`

> Gram–Schmidt: for a complex n × k matrix X with a left inverse there is an invertible b,
> block upper triangular for wt, such that X b has orthonormal columns.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 67)**

```lean
lemma exists_orthonormal_mul {n k α} [Fintype n] [Fintype k] [LinearOrder α]
    (wt : k → α) {X : Matrix n k ℂ} : HasLeftInv X → ∃ b : GL k ℂ, b.1.BlockTriangular wt ∧
      (X * b.1)ᴴ * (X * b.1) = 1 | ⟨L, _⟩ => let B := PiLp.basisFun 2 ℂ k
  let := LinearOrder.lift' (toLex ∘ Function.prod wt embeddingToCardinal) (by aesop_cat)
  let := (monoEquivOfFin k rfl).symm.locallyFiniteOrderBot
  let := NormedAddCommGroup.induced _ _ X.toEuclideanLin (.of_comp (f := (L *ᵥ ·.1)) (by aesop_cat))
  let := induced X.toEuclideanLin
  have := (transpose_mul ..).symm.trans (gram_eq_one_iff_orthonormal.2
    (gramSchmidtNormed_orthonormal B.linearIndependent))
  ⟨(.mkOfMulEqOne _ _ ((Matrix.mul_assoc ..).trans this))⁻¹, fun _ _ _ ↦
    mul_eq_zero_of_right _ (gramSchmidt_triangular (by tauto) B), this⟩
```

## `exists_orthonormal_Ô`

> For stably unramified CM E, a hermitian square matrix b with entries in Ô and a left inverse
> over Ô satisfies kᴴ b k = 1 for some k in GL_n(Ô).

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 83)**

```lean
lemma exists_orthonormal_Ô {b} : IsUnimodular (Ô E) b → ∃ k ∈ intGL n (Ô E), k.1ᴴ * b * k.1 = 1
  | ⟨h, _, ⟨x, rfl⟩, c⟩ => c ▸ (exists_fixed_orthonormal_frame isProfiniteRing_intAdeles
    isTameAtLevel_one rfl exists_isUnit_sub_star_Ohat.choose_spec (by
    simp) x.isUnit (by ext; simp_all [← ext_iff]) rfl).elim fun _ ⟨_, _, _, e⟩ ↦ ⟨_, ⟨
    (.mkOfMulEqOne _ _ e)⁻¹, rfl⟩, by erw [← map_conjTranspose_mul_mul, e] <;> simp⟩
```

## `exists_norm_eq_Ô`

> For stably unramified CM E, every conjugation-invariant finite adele u that is a local unit
> at every finite place is the norm x̄ x of a unit x of Ô.

**Lemma**

For any parameter $u$, assuming $\mathord{\text{star}}\left(u\right)$ equals $u$ (denoted by $\mathord{\text{hu}}$) and For any parameter $w$, $\mathord{\text{Valued.v}}\left(u\left(w\right)\right)$ equals $1$ (denoted by $h$), There exists parameter of type $\mathord{\text{Ô}}\left(E, \mathord{\text{ˣ}}\right)$ $x$ such that $\mathord{\text{star}}\left(\mathord{\text{x.1.1}}\right) \cdot x$ equals $u$.

$$
\begin{gathered}
\forall\, u,\; \mathord{\text{hu}} : \mathord{\text{star}}\left(u\right) = u,\; h : \forall\, w,\quad \mathord{\text{Valued.v}}\left(u\left(w\right)\right) = 1, \\
\exists\, x : \mathord{\text{Ô}}\left(E, \mathord{\text{ˣ}}\right),\quad \mathord{\text{star}}\left(\mathord{\text{x.1.1}}\right) \cdot x = u
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma exists_norm_eq_Ô {u} (hu : star u = u) (h : ∀ w, Valued.v (u w) = 1) : ∃ x : (Ô E)ˣ,
  star x.1.1 * x = u
```

## `blockGL`

> The homomorphism GL_m(R) × GL_n(R) → GL_{m+n}(R) sending (g, h) to the block diagonal matrix
> diag(g, h).

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 110)**

```lean
@[simps! apply_val] def blockGL : GL m R × GL n R →* GL (m ⊕ n) R := by use! fun g ↦
  ⟨fromBlocks g.1 0 0 g.2, fromBlocks ↑g.1⁻¹ 0 0 ↑g.2⁻¹, ?_, ?_⟩ <;> aesop
```

## `signMatrix_sum`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 114)**

```lean
lemma signMatrix_sum s t : fromBlocks (signMatrix s) 0 0 (signMatrix t) =
  signMatrix (n := m ⊕ n) (s ⊕ᵥ t) := by simp
```

## `signMatrix_neg`

**Lemma**

$\mathord{\text{signMatrix}}\left(-s\right)$ equals $-\mathord{\text{signMatrix}}\left(s\right)$.

$$
\mathord{\text{signMatrix}}\left(-s\right) = -\mathord{\text{signMatrix}}\left(s\right)
$$

**Lean declaration (line 118)**

```lean
@[simp] lemma signMatrix_neg : signMatrix (-s) = -signMatrix s
```

## `reindexGL`

> For a bijection e of index sets, the isomorphism GL_m(R) ≅ GL_n(R) relabelling rows and
> columns along e.

**Definition**

Given parameter of type $m \simeq n$ $e$, define $\mathord{\text{reindexGL}}\left(e\right)$ as $\mathord{\text{Units.mapEquiv}}\left(\mathord{\text{reindexRingEquiv}}\left(R, e\right).\mathord{\text{toMulEquiv}}\right)$ with values of type $\mathord{\text{GL}}\left(m, R\right) \mathbin{\text{≃*}} \mathord{\text{GL}}\left(n, R\right)$.

$$
\mathord{\text{reindexGL}}\left(e\right) = \mathord{\text{Units.mapEquiv}}\left(\mathord{\text{reindexRingEquiv}}\left(R, e\right).\mathord{\text{toMulEquiv}}\right)
$$

**Lean declaration (line 122)**

```lean
@[simps! apply_val] def reindexGL (e : m ≃ n) :
    GL m R ≃* GL n R := Units.mapEquiv (reindexRingEquiv R e).toMulEquiv
```

## `U.sum`

> For matrices J, J' with block diagonal sum J'', the homomorphism U(J) × U(J') → U(J'')
> sending (g,h) to the block diagonal matrix diag(g,h).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 127)**

```lean
def U.sum {J : Matrix m m R} {J' J''} (h : fromBlocks J 0 0 J' = J'') : U J × U (n := n) J' →* U
    J'' := (blockGL.comp ((U J).subtype.prodMap (U J').subtype)).codRestrict _ (by aesop)
```

## `U.blockSumOne`

> The block diagonal homomorphism U_m(R) × U_n(R) → U_{m+n}(R), (g, h) ↦ diag(g, h), between
> the unitary groups of identity matrices.

**Abbreviation**

define $\mathord{\text{U.blockSumOne}}$ as $\mathord{\text{sum}}\left(\mathord{@}\mathord{\text{fromBlocks\_one'}}\left(m, n, R, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{U.blockSumOne}} = \mathord{\text{sum}}\left(\mathord{@}\mathord{\text{fromBlocks\_one'}}\left(m, n, R, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 132)**

```lean
abbrev U.blockSumOne := sum (@fromBlocks_one' m n R _ _)
```

## `U.reindex`

> For a bijection e of index sets carrying the matrix J to J', the group isomorphism U(J) ≅
> U(J') relabelling rows and columns along e.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 136)**

```lean
def U.reindex (e : m ≃ n) {J : Matrix m m R} {J'} (h : J.submatrix e.symm e.symm = J' := by simp) :
    U J ≃* U J' := ⟨(reindexGL e).subtypeEquiv (h ▸ by simp [← ext_iff, reindex_equiv e]), by simp⟩
```

## `U.block`

> The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
> matrices, along a bijection of the disjoint union of m and l with n.

**Definition**

define $\mathord{\text{U.block}}$ as $\mathord{\text{reindex}}\left(\left(J' := 1\right), e\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{blockSumOne}}\left(\left(R := R\right)\right)\right)$.

$$
\mathord{\text{U.block}} = \mathord{\text{reindex}}\left(\left(J' := 1\right), e\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{blockSumOne}}\left(\left(R := R\right)\right)\right)
$$

**Lean declaration (line 141)**

```lean
def U.block := (reindex (J' := 1) e).toMonoidHom.comp (blockSumOne (R := R))
```

## `U.block_val`

**Lemma**

For any parameter $h$, $\mathord{\text{block}}\left(\left(R := R\right), e, h\right).1.1$ equals $\mathord{\text{fromBlocks}}\left(\mathord{\text{h.1}}, 0, 0, \mathord{\text{h.2}}\right).\mathord{\text{submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{e.symm}}\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{block}}\left(\left(R := R\right), e, h\right).1.1 = \mathord{\text{fromBlocks}}\left(\mathord{\text{h.1}}, 0, 0, \mathord{\text{h.2}}\right).\mathord{\text{submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{e.symm}}\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
@[simp] lemma U.block_val h :
    (block (R := R) e h).1.1 = (fromBlocks h.1 0 0 h.2).submatrix e.symm e.symm
```

## `G.sum`

> The block diagonal embedding of the product of the adelic unitary groups for signs s and t
> into the one for the concatenated signs.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 151)**

```lean
def G.sum : G E s × G E t →* G E (s ⊕ᵥ t) :=
  .prod (.mk' (fun g w ↦ U.sum (signMatrix_sum ..) (g.1.1 w, g.2.1 w))
  (by simp [← map_mul, -signMatrix])) ((U.sum (by simp)).comp (.prodMap (.snd ..) (.snd ..)))
```

## `G.mat_sum`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 155)**

```lean
@[simp] lemma G.mat_sum g : (sum g : G E (s ⊕ᵥ t)).mat = g.1.mat.fromBlocks 0 0 g.2.mat := by bound
```

## `G.neg`

> The isomorphism between the adelic unitary groups for signs s and −s that is the identity on
> matrices, since U(J) = U(−J) at each infinite place.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 159)**

```lean
def G.neg : G E s ≃* G E (-s) := .prodCongr
    (.piCongrRight fun _ ↦ .subgroupCongr (by simp [U, -signMatrix])) (.refl _)
```

## `stdForm_sum`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 163)**

```lean
lemma stdForm_sum : fromBlocks (stdForm E s) 0 0 (stdForm E t) = stdForm E (s ⊕ᵥ t) := by simp
```

## `gram_mkAdelicGL`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 165)**

```lean
lemma gram_mkAdelicGL {E : Type*} [Field E] [CMType E]
    {J a b} (ha : ∀ w, (a w).1ᴴ * map J (Φ w) * (a w).1 = signMatrix s)
    (hb : b.1ᴴ * J.map (↑) * b.1 = 1) : (mkAdelicGL (a, b)).1ᴴ * J.map toAdele * (mkAdelicGL (a,
  b)).1 = stdForm E s := by apply matrix_ext_𝔸 <;> simpa [↓Matrix.map_mul]
```

## `G.mat_neg`

**Lemma**

$\mathord{\text{neg}}\left(g\right).\mathord{\text{mat}}$ equals $\mathord{\text{g.mat}}$.

$$
\mathord{\text{neg}}\left(g\right).\mathord{\text{mat}} = \mathord{\text{g.mat}}
$$

**Lean declaration (line 170)**

```lean
@[simp] lemma G.mat_neg : (neg g).mat = g.mat
```

## `G.reindex`

> For a bijection of index sets carrying signs s to signs t, the isomorphism of the
> corresponding adelic unitary groups relabelling rows and columns in every component.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 174)**

```lean
def G.reindex : G E s ≃* G E t := toUnitary.trans ((U.reindex e (h ▸ by simp)).trans toUnitary.symm)
```

## `G.mat_reindex`

**Lemma**

$\mathord{\text{reindex}}\left(e, h, g\right).\mathord{\text{mat}}$ equals $\mathord{\text{g.mat.submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{e.symm}}\right)$.

$$
\mathord{\text{reindex}}\left(e, h, g\right).\mathord{\text{mat}} = \mathord{\text{g.mat.submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{e.symm}}\right)
$$

**Lean declaration (line 176)**

```lean
@[simp] lemma G.mat_reindex : (reindex e h g).mat = g.mat.submatrix e.symm e.symm
```

## `Weil.normNegOne`

> The chosen element of norm −1 of Ô, the finite part of `normNegOneIdele`, as a unit with inverse
> minus its conjugate.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 180)**

```lean
def Weil.normNegOne [StablyUnram E] :
  (Ô E)ˣ := have e := exists_norm_eq_Ô (u := -1) (by simp) (by simp)
  .mkOfMulEqOne e.choose (-star e.choose.1) (by ext1; simp; grind)
```

## `star_normNegOne_mul_self`

> For stably unramified E, the chosen unit ε = `Weil.normNegOne` of Ô satisfies ε̄ε = −1 in the
> finite adeles of E.

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\mathord{\text{star}}\left(\mathord{\text{Weil.normNegOne.1.1}}\right) \cdot \mathord{\text{Weil.normNegOne.1.1}}$ equals $\left(-1 : \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right], \\
\mathord{\text{star}}\left(\mathord{\text{Weil.normNegOne.1.1}}\right) \cdot \mathord{\text{Weil.normNegOne.1.1}} = \left(-1 : \mathord{\text{𝔸f}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 186)**

```lean
@[simp] lemma star_normNegOne_mul_self [StablyUnram E] :
    star Weil.normNegOne.1.1 * Weil.normNegOne.1.1 = (-1 : 𝔸f E)
```

## `normNegOneIdele`

> For stably unramified E, a chosen idele that is 1 at the infinite places and whose finite
> part is an integral ε with ε̄ε = −1.

**Definition**

define $\mathord{\text{normNegOneIdele}}$ as $\mathord{\text{Weil.normNegOne.map}}\left(\mathord{\text{.prod}}\left(1, \mathord{\text{Ô}}\left(E\right).\mathord{\text{subtype.1}}\right)\right)$ with values of type $\mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{normNegOneIdele}} = \mathord{\text{Weil.normNegOne.map}}\left(\mathord{\text{.prod}}\left(1, \mathord{\text{Ô}}\left(E\right).\mathord{\text{subtype.1}}\right)\right)
$$

**Lean declaration (line 193)**

```lean
def normNegOneIdele : (𝔸 E)ˣ := Weil.normNegOne.map (.prod 1 (Ô E).subtype.1)
```

## `signedSpace`

> For stably unramified E, the space I_{p,q} with matrix diag(s); its point is diagonal, with
> entry 1 where s_i = 1 and `normNegOneIdele` where s_i = −1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 203)**

```lean
def signedSpace s : Space E n s := ⟨diagonal (s ·), diagGL fun i ↦
  ite (s i = 1) 1 (normNegOneIdele E), by simp_all [apply_ite, ite_apply, normNegOneIdele]⟩
```

## `sum`

> For spaces V, W with signs s, t, the space with concatenated signs whose matrix and point
> are the block diagonal sums of those of V and W.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 212)**

```lean
def sum : Space E _ (s ⊕ᵥ t) := ⟨V.J.fromBlocks 0 0 W.J, blockGL (V.x, W.x), by simp⟩
```

## `reindex`

> For a space V with signs s and an index bijection carrying s to t, the space with signs t
> obtained by relabelling its matrix and point.

This declaration is shown in the original Lean. Expected ,, found ▸.

**Lean declaration (line 216)**

```lean
def reindex : Space E m t := ⟨V.J.reindex e e, reindexGL e V.x, h ▸ by simp [← submatrix_map]⟩
```

## `neg`

> For stably unramified E and a space (J, x) with signs s, the space with signs −s, matrix −J
> and point x multiplied by the scalar `normNegOneIdele`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 220)**

```lean
def neg : Space E n (-s) := ⟨-V.J, normNegOneIdele E • V.x, by
  simp [Matrix.map_neg, normNegOneIdele, Units.smul_def,
    ← diagonal_smul]; grind [star_normNegOne_mul_self]⟩
```

## `move`

> For a space (J, x) and g in G, the space (J, xg): the same matrix with the point moved by g.

**Definition**

Given parameter of type $G\left(E, s\right)$ $g$, define $\mathord{\text{move}}\left(g\right)$ as $\left\langle \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{gram\_mul\_of\_gram\_eq}}\left(\mathord{\text{V.3}}, \mathord{\text{g.toUnitary.2}}\right) \right\rangle$ with values of type $\mathord{\text{Space}}\left(E, n, s\right)$.

$$
\mathord{\text{move}}\left(g\right) = \left\langle \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{gram\_mul\_of\_gram\_eq}}\left(\mathord{\text{V.3}}, \mathord{\text{g.toUnitary.2}}\right) \right\rangle
$$

**Lean declaration (line 225)**

```lean
def move (g : G E s) : Space E n s := ⟨_, _, gram_mul_of_gram_eq V.3 g.toUnitary.2⟩
```

## Lean context

```lean
noncomputable section

section

open Matrix NumberField MatMul InnerProductSpace

variable {E n k : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n]
  {R : Type _} [CommRing R] {O : Subring R} {X : Matrix n k R}

variable [Fintype k] [StablyUnram E] {X Y : Matrix n k (𝔸f E)}

variable {E n : Type _} [Field E] [NumberField E] [Fintype n] [IsCMField E] [StablyUnram E]

end

open Matrix Sgn

attribute [local simp] Prod.ext_iff Space.gram_point funext_iff mem_U signMatrix stdForm

section

variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [StarRing R] {l : Type _} [Fintype l]
  (e : m ⊕ l ≃ n) (s : n → ℤˣ) {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {t : m → ℤˣ}

omit [Fintype m] [Fintype n] in

omit [Fintype n] in

variable {m n : Type*} [Fintype m] [Fintype n] {s : n → _} {t : m → ℤˣ} (e : n ≃ m)
  (h : s ∘ e.symm = t) (g : G E s)

omit [NumberField.IsCMField E] [Fintype m] [Fintype n] in

variable (E) [StablyUnram E]

end

variable (E : Type*) [Field E] [CMType E] {m n : Type*} [Fintype m] [Fintype n] {s : n → _}
  {t : m → ℤˣ} (e : n ≃ m) (h : s ∘ e.symm = t) (g : G E s) (V : Space E n s)
  (e : n ≃ m) (h : s ∘ e.symm = t) [StablyUnram E] (W : Space E m t)

namespace Space

variable {E}

attribute [simps J] signedSpace sum reindex neg move
```
