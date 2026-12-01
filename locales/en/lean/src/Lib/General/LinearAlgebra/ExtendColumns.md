# Mathematical notes on `ExtendColumns.lean`

Source file `src/Lib/General/LinearAlgebra/ExtendColumns.lean`

Declarations identified: 42.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation (known
> result; see Lib.Adelic.Poincare.BesselSubgroup).
> 
> This file: Kronecker products, parabolic, unitriangular, Levi, parahoric subgroups; Bessel subgroups
> and frame of the space. Independent columns extend to an invertible matrix; standard inclusion is
> injective.

## `Shape`

> The shape of a hermitian space with ϱ hyperbolic planes, a summand X₀ and a vector z: the
> number ϱ, a finite index set κ for X₀, and one index k₀ in κ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 18)**

```lean
structure Shape where (ϱ : ℕ) (κ : Type) [fintypeIndex : Fintype κ] (k₀ : κ)
```

## `kroneckerPi`

> The Kronecker product of a finite family of matrices A s: the entry at (β, α) is the product
> over s of the entries of A s at (β s, α s).

**Definition**

define $\mathord{\text{kroneckerPi}}$ as $\mathord{\text{of}}\left(\beta, \alpha : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \mapsto \prod_{s} A\left(s, \beta\left(s\right), \alpha\left(s\right)\right)\right)$.

$$
\mathord{\text{kroneckerPi}} = \mathord{\text{of}}\left(\beta, \alpha : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \mapsto \prod_{s} A\left(s, \beta\left(s\right), \alpha\left(s\right)\right)\right)
$$

**Lean declaration (line 27)**

```lean
def kroneckerPi := of fun β α : ∀ _, _ ↦ ∏ s, A s (β s) (α s)
```

## `kroneckerPi_mul`

**Lemma**

For any parameter of type $\forall\, s,\quad \mathord{\text{Matrix}}\left(b\left(s\right), c\left(s\right), R\right)$ $B$, assuming an instance of $\forall\, s,\quad \mathord{\text{Fintype}}\left(b\left(s\right)\right)$ is available, $\mathord{\text{kroneckerPi}}\left(s \mapsto A\left(s\right) \cdot B\left(s\right)\right)$ equals $\mathord{\text{kroneckerPi}}\left(A\right) \cdot \mathord{\text{kroneckerPi}}\left(B\right)$.

$$
\begin{gathered}
\forall\, \left[\forall\, s,\quad \mathord{\text{Fintype}}\left(b\left(s\right)\right)\right],\; B : \forall\, s,\quad \mathord{\text{Matrix}}\left(b\left(s\right), c\left(s\right), R\right), \\
\mathord{\text{kroneckerPi}}\left(s \mapsto A\left(s\right) \cdot B\left(s\right)\right) = \mathord{\text{kroneckerPi}}\left(A\right) \cdot \mathord{\text{kroneckerPi}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma kroneckerPi_mul [∀ s, Fintype (b s)] (B : ∀ s, Matrix (b s) (c s) R) : kroneckerPi (fun s ↦
  A s * B s) = kroneckerPi A * kroneckerPi B
```

## `kroneckerPi_one`

**Lemma**

$\mathord{@}\mathord{\text{kroneckerPi}}\left(R, \mathord{\text{\_}}, S, \mathord{\text{\_}}, a, a, \mathord{\text{\_}} \mapsto 1\right)$ equals $1$.

$$
\mathord{@}\mathord{\text{kroneckerPi}}\left(R, \mathord{\text{\_}}, S, \mathord{\text{\_}}, a, a, \mathord{\text{\_}} \mapsto 1\right) = 1
$$

**Lean declaration (line 32)**

```lean
@[simp] lemma kroneckerPi_one : @kroneckerPi R _ S _ a a (fun _ ↦ 1) = 1
```

## `kroneckerPi_map`

**Lemma**

$\mathord{\text{kroneckerPi}}\left(\left(A\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right)$ equals $\mathord{\text{kroneckerPi}}\left(A\right).\mathord{\text{map}}\left(\varphi\right)$.

$$
\mathord{\text{kroneckerPi}}\left(\left(A\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right) = \mathord{\text{kroneckerPi}}\left(A\right).\mathord{\text{map}}\left(\varphi\right)
$$

**Lean declaration (line 35)**

```lean
lemma kroneckerPi_map : kroneckerPi (A · |>.map φ) = (kroneckerPi A).map φ
```

## `wave`

> The additive character c ↦ exp(c − c̄) of ℂ, as a function.

**Definition**

Given parameter $c$, define $\mathord{\text{wave}}\left(c\right)$ as $\left(c - \mathord{\text{starRingEnd}}\left(\mathbb{C}, c\right)\right).\mathord{\text{exp}}$.

$$
\mathord{\text{wave}}\left(c\right) = \left(c - \mathord{\text{starRingEnd}}\left(\mathbb{C}, c\right)\right).\mathord{\text{exp}}
$$

**Lean declaration (line 39)**

```lean
def wave c := (c - starRingEnd ℂ c).exp
```

## `norm_wave`

**Lemma**

For any parameter $c$, $\left\lVert \mathord{\text{wave}}\left(c\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, c, \\
\left\lVert \mathord{\text{wave}}\left(c\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma norm_wave c : ‖wave c‖ = 1
```

## `SplitIndex`

> The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a disjoint union.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 44)**

```lean
abbrev SplitIndex ϱ (μ : Type) := Fin ϱ ⊕ μ ⊕ Fin ϱ
```

## `Shape.MiddleIndex`

> The basis index set of V_ϱ = X₀ ⊕ ⟨z⟩: the indices κ of X₀ and one more for z.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 47)**

```lean
abbrev Shape.MiddleIndex := 𝔰.κ ⊕ Unit
```

## `Shape.BesselIndex`

> The index set of the basis of the whole space: ϱ indices for the e_j, the basis indices of
> V_ϱ, and ϱ indices for the e*_j.

**Abbreviation**

define $\mathord{\text{Shape.BesselIndex}}$ as $\mathord{\text{SplitIndex}}\left(\mathord{\text{𝔰.ϱ}}, \mathord{\text{𝔰.MiddleIndex}}\right)$.

$$
\mathord{\text{Shape.BesselIndex}} = \mathord{\text{SplitIndex}}\left(\mathord{\text{𝔰.ϱ}}, \mathord{\text{𝔰.MiddleIndex}}\right)
$$

**Lean declaration (line 51)**

```lean
abbrev Shape.BesselIndex := SplitIndex 𝔰.ϱ 𝔰.MiddleIndex
```

## `Shape.n`

> The number n = ϱ + 1 of vectors in the frame (e_1, …, e_ϱ, z).

**Abbreviation**

define $\mathord{\text{Shape.n}}$ as $\mathord{\text{𝔰.ϱ}} + 1$.

$$
\mathord{\text{Shape.n}} = \mathord{\text{𝔰.ϱ}} + 1
$$

**Lean declaration (line 54)**

```lean
abbrev Shape.n := 𝔰.ϱ + 1
```

## `Shape.indexX₀`

> The index, in the basis of the whole space, of the basis vector j of X₀.

**Abbreviation**

Given parameter of type $\mathord{\text{𝔰.κ}}$ $j$, define $\mathord{\text{Shape.indexX₀}}\left(j\right)$ as $\mathord{\text{.inr}}\left(\mathord{\text{.inl}}\left(\mathord{\text{.inl}}\left(j\right)\right)\right)$ with values of type $\mathord{\text{𝔰.BesselIndex}}$.

$$
\mathord{\text{Shape.indexX₀}}\left(j\right) = \mathord{\text{.inr}}\left(\mathord{\text{.inl}}\left(\mathord{\text{.inl}}\left(j\right)\right)\right)
$$

**Lean declaration (line 57)**

```lean
abbrev Shape.indexX₀ (j : 𝔰.κ) : 𝔰.BesselIndex := .inr (.inl (.inl j))
```

## `Shape.z`

> The index of z in the basis of the whole space.

**Abbreviation**

define $\mathord{\text{Shape.z}}$ as $\mathord{\text{.inr}}\left(\mathord{\text{.inl}}\left(\mathord{\text{.inr}}\left(\left(\right)\right)\right)\right)$ with values of type $\mathord{\text{𝔰.BesselIndex}}$.

$$
\mathord{\text{Shape.z}} = \mathord{\text{.inr}}\left(\mathord{\text{.inl}}\left(\mathord{\text{.inr}}\left(\left(\right)\right)\right)\right)
$$

**Lean declaration (line 60)**

```lean
abbrev Shape.z : 𝔰.BesselIndex := .inr (.inl (.inr ()))
```

## `Shape.top`

> The last position in the frame (e_1, …, e_ϱ, z), that of z.

**Abbreviation**

define $\mathord{\text{Shape.top}}$ as $\mathord{\text{last}}\left(\mathord{\text{𝔰.ϱ}}\right)$.

$$
\mathord{\text{Shape.top}} = \mathord{\text{last}}\left(\mathord{\text{𝔰.ϱ}}\right)
$$

**Lean declaration (line 63)**

```lean
abbrev Shape.top := last 𝔰.ϱ
```

## `Shape.Form`

> The square matrices over R indexed by the basis of V_ϱ, serving as Gram matrices on V_ϱ.

**Abbreviation**

Given parameter $R$, define $\mathord{\text{Shape.Form}}\left(R\right)$ as $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.MiddleIndex}}, \mathord{\text{𝔰.MiddleIndex}}, R\right)$.

$$
\mathord{\text{Shape.Form}}\left(R\right) = \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.MiddleIndex}}, \mathord{\text{𝔰.MiddleIndex}}, R\right)
$$

**Lean declaration (line 66)**

```lean
abbrev Shape.Form R := Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R
```

## `Shape.k`

> The rank k of X₀: the number of elements of κ.

**Abbreviation**

define $\mathord{\text{Shape.k}}$ as $\mathord{\text{Fintype.card}}\left(\mathord{\text{𝔰.κ}}\right)$.

$$
\mathord{\text{Shape.k}} = \mathord{\text{Fintype.card}}\left(\mathord{\text{𝔰.κ}}\right)
$$

**Lean declaration (line 69)**

```lean
abbrev Shape.k := Fintype.card 𝔰.κ
```

## `Shape.r`

> The rank r of the whole space: the number of elements of the basis index set
> `Shape.BesselIndex`.

**Abbreviation**

define $\mathord{\text{Shape.r}}$ as $\mathord{\text{Fintype.card}}\left(\mathord{\text{𝔰.BesselIndex}}\right)$.

$$
\mathord{\text{Shape.r}} = \mathord{\text{Fintype.card}}\left(\mathord{\text{𝔰.BesselIndex}}\right)
$$

**Lean declaration (line 73)**

```lean
abbrev Shape.r := Fintype.card 𝔰.BesselIndex
```

## `FI.level`

> The natural-number level of a basis index: i for index i of the first block, ϱ on the middle
> block, 2ϱ−i for index i of the last block.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 77)**

```lean
def FI.level {ϱ μ} : SplitIndex ϱ μ → ℕ := (↑) ⊕ᵥ ((fun _ ↦ ϱ) ⊕ᵥ (2 * ϱ - ·))
```

## `eStar`

> The index of the basis vector e*_a, in the last of the three blocks.

**Abbreviation**

Given parameter $\mathord{\text{ϱ}}$, parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{ϱ}}\right)$ $a$, define $\mathord{\text{eStar}}\left(\mathord{\text{ϱ}}, a\right)$ as $\mathord{\text{.inr}}\left(\mathord{\text{.inr}}\left(a\right)\right)$ with values of type $\mathord{\text{SplitIndex}}\left(\mathord{\text{ϱ}}, \mu\right)$.

$$
\mathord{\text{eStar}}\left(\mathord{\text{ϱ}}, a\right) = \mathord{\text{.inr}}\left(\mathord{\text{.inr}}\left(a\right)\right)
$$

**Lean declaration (line 80)**

```lean
@[match_pattern] abbrev eStar {ϱ} (a : Fin ϱ) : SplitIndex ϱ μ := .inr (.inr a)
```

## `hyperbolicGram`

> The Gram matrix of hyperbolic planes indexed by σ plus the form T: identity blocks pair the
> two copies of σ, and T is the middle block.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 84)**

```lean
abbrev hyperbolicGram σ (T : Matrix μ μ R) : Matrix (σ ⊕ μ ⊕ σ) (σ ⊕ μ ⊕ σ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (T.fromBlocks 0 0 0)
```

## `Shape.besselFrame`

> The indices of the frame (f_1, …, f_n) = (e_1, …, e_ϱ, z) in the basis of the whole space.

**Definition**

define $\mathord{\text{Shape.besselFrame}}$ as $\mathord{\text{snoc}}\left(\mathord{\text{.inl}}, \mathord{\text{𝔰.z}}\right)$ with values of type $\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right) \to \mathord{\text{𝔰.BesselIndex}}$.

$$
\mathord{\text{Shape.besselFrame}} = \mathord{\text{snoc}}\left(\mathord{\text{.inl}}, \mathord{\text{𝔰.z}}\right)
$$

**Lean declaration (line 88)**

```lean
def Shape.besselFrame : Fin (𝔰.ϱ + 1) → 𝔰.BesselIndex := snoc .inl 𝔰.z
```

## `Shape.middleGram`

> For N in R, the block diagonal Gram matrix on V_ϱ that is the identity on X₀ and −N at z.

**Definition**

Given parameter of type $R$ $N$, define $\mathord{\text{Shape.middleGram}}\left(N\right)$ as $\mathord{\text{fromBlocks}}\left(1, 0, 0, \mathord{\text{of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mapsto -N\right)\right)$ with values of type $\mathord{\text{𝔰.Form}}\left(R\right)$.

$$
\mathord{\text{Shape.middleGram}}\left(N\right) = \mathord{\text{fromBlocks}}\left(1, 0, 0, \mathord{\text{of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mapsto -N\right)\right)
$$

**Lean declaration (line 93)**

```lean
def Shape.middleGram (N : R) : 𝔰.Form R := fromBlocks 1 0 0 (of fun _ _ ↦ -N)
```

## `Shape.Form.splitGram`

> The Gram matrix of the whole space: ϱ hyperbolic planes, pairing e_j with e*_j by identity
> blocks, together with T as the middle block on V_ϱ.

**Definition**

Given parameter of type $\mathord{\text{Shape}}$ $\mathord{\text{𝔰}}$, parameter of type $\mathord{\text{𝔰.Form}}\left(R\right)$ $T$, define $\mathord{\text{Shape.Form.splitGram}}\left(\mathord{\text{𝔰}}, T\right)$ as $\mathord{\text{hyperbolicGram}}\left(\mathord{\text{\_}}, T\right)$ with values of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{𝔰.BesselIndex}}, R\right)$.

$$
\mathord{\text{Shape.Form.splitGram}}\left(\mathord{\text{𝔰}}, T\right) = \mathord{\text{hyperbolicGram}}\left(\mathord{\text{\_}}, T\right)
$$

**Lean declaration (line 97)**

```lean
def Shape.Form.splitGram {𝔰 : Shape} (T : 𝔰.Form R) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R :=
  hyperbolicGram _ T
```

## `parabolic`

> The subgroup of GL_n(R) of matrices that are block upper triangular for the level function
> lev.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 102)**

```lean
def parabolic : Subgroup (GL n R) := ⟨⟨⟨{g | g.1.BlockTriangular lev}, .mul⟩,
  blockTriangular_one⟩, by simp_all [blockTriangular_inv_of_blockTriangular]⟩
```

## `blockHom`

> The homomorphism sending a block upper triangular invertible matrix to its diagonal block of
> level a.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 107)**

```lean
def blockHom a : parabolic (R := R) lev →* GL {i // lev i = a} R := .toHomUnits
    ⟨⟨(·.1.1.toSquareBlock _ a), (toBlock_one_self _).trans one_classical⟩, fun g h ↦ Matrix.ext
    fun i j ↦ sum_congr_set {x | _} _ _ (by tauto) (by grind [@g.2 i, @h.2 ·, not_lt])⟩
```

## `agreeWithOneOn`

> For a relation r on indices with r i j implying r i k or r k j, the group of u in GL_n(R)
> with u_ij = δ_ij whenever r i j.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 116)**

```lean
def agreeWithOneOn (r : n → n → Prop) R [CommRing R] (h : ∀ i k j, r i j → r i k ∨ r k j := by
  grind) := Subgroup.ofDiv {u : GL n R | ∀ i j, r i j → u i j = (1 : Matrix ..) i j} ⟨1, by simp⟩
  fun x a y b i j e ↦ have := (parabolic (if r i · then 0 else 1)).2 (x := y) fun _ ↦ (by grind
    [one_apply_ne]); (sum_congr rfl fun k _ ↦ by grind [@this k j]).trans congr($y.mul_inv i j)
```

## `unitriangular`

> The group of block upper triangular matrices all of whose diagonal blocks are the identity.

**Abbreviation**

Given parameter of type $n \to \alpha$ $\mathord{\text{lev}}$, parameter $R$, $R$ is a commutative ring, define $\mathord{\text{unitriangular}}\left(\mathord{\text{lev}}, R\right)$ as $\mathord{\text{agreeWithOneOn}}\left(\left(\mathord{\text{lev}}\left(\mathord{\cdot}\right) \ge \mathord{\text{lev}}\left(\mathord{\cdot}\right)\right), R\right)$.

$$
\mathord{\text{unitriangular}}\left(\mathord{\text{lev}}, R\right) = \mathord{\text{agreeWithOneOn}}\left(\left(\mathord{\text{lev}}\left(\mathord{\cdot}\right) \ge \mathord{\text{lev}}\left(\mathord{\cdot}\right)\right), R\right)
$$

**Lean declaration (line 122)**

```lean
abbrev unitriangular (lev : n → α) R [CommRing R] := agreeWithOneOn (lev · ≥ lev ·) R
```

## `mem_agreeWithOneOn`

**Lemma**

For any parameter $h$, $x$, $x$ belongs to $\mathord{\text{agreeWithOneOn}}\left(r, R, h\right)$ if and only if (For any parameter of type $n$ $a$, $b$, if $r\left(a, b\right)$ holds, then $x\left(a, b\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right)$).

$$
\begin{gathered}
\forall\, h, x, \\
x \in \mathord{\text{agreeWithOneOn}}\left(r, R, h\right) \iff \left(\forall\, a, b : n,\quad r\left(a, b\right) \Longrightarrow x\left(a, b\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right)\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma mem_agreeWithOneOn {h x} : x ∈ agreeWithOneOn r R h ↔ ∀ a b : n, r a b → x a b =
  (1 : Matrix ..) a b
```

## `conj_mem_unitriangular`

> If d in GL_n(R), R a commutative ring, is block upper triangular for the levels lev and u is
> block upper triangular with identity diagonal blocks, then d⁻¹ud also has identity diagonal
> blocks and is block upper triangular.

**Lemma**

For any parameter $u$, $d$, parameter of type $\mathord{\text{d.1.BlockTriangular}}\left(\mathord{\text{lev}}\right)$ $t$, assuming $u$ belongs to $\mathord{\text{unitriangular}}\left(\mathord{\text{lev}}, R\right)$ (denoted by $a$), $d^{-1} \cdot u \cdot d$ belongs to $\mathord{\text{unitriangular}}\left(\mathord{\text{lev}}, R\right)$.

$$
\begin{gathered}
\forall\, u, d,\; t : \mathord{\text{d.1.BlockTriangular}}\left(\mathord{\text{lev}}\right),\; a : u \in \mathord{\text{unitriangular}}\left(\mathord{\text{lev}}, R\right), \\
d^{-1} \cdot u \cdot d \in \mathord{\text{unitriangular}}\left(\mathord{\text{lev}}, R\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma conj_mem_unitriangular {u d} (t : d.1.BlockTriangular lev) (a : u ∈ unitriangular lev R) :
    d⁻¹ * u * d ∈ unitriangular lev R
```

## `det_eq_one_of_unitriangular`

**Lemma**

assuming For any parameter $a$, $b$, if $\mathord{\text{lev}}\left(b\right)$ is less than or equal to $\mathord{\text{lev}}\left(a\right)$, then $Z\left(a, b\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right)$ (denoted by $h$), $\mathord{\text{Z.det}}$ equals $1$.

$$
\begin{gathered}
\forall\, h : \forall\, a, b,\quad \mathord{\text{lev}}\left(b\right) \le \mathord{\text{lev}}\left(a\right) \Longrightarrow Z\left(a, b\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right), \\
\mathord{\text{Z.det}} = 1
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma det_eq_one_of_unitriangular (h : ∀ a b, lev b ≤ lev a → Z a b = (1 : Matrix ..) a b) :
  Z.det = 1
```

## `leadingMinor`

> The leading principal minor D_l of Z: the determinant of its upper-left l × l submatrix.

**Definition**

Given parameter $i$, parameter $Z$, $l$, define $\mathord{\text{leadingMinor}}\left(i, Z, l\right)$ as $\left(\mathord{\text{submatrix}}\left(Z, \mathord{\text{castLE}}\left(\mathord{@}\mathord{\text{is\_le}}\left(i, l\right)\right), \mathord{\text{castLE}}\left(\mathord{\text{l.is\_le}}\right)\right).\mathord{\text{det}} : R\right)$.

$$
\mathord{\text{leadingMinor}}\left(i, Z, l\right) = \left(\mathord{\text{submatrix}}\left(Z, \mathord{\text{castLE}}\left(\mathord{@}\mathord{\text{is\_le}}\left(i, l\right)\right), \mathord{\text{castLE}}\left(\mathord{\text{l.is\_le}}\right)\right).\mathord{\text{det}} : R\right)
$$

**Lean declaration (line 142)**

```lean
def leadingMinor {i} Z l := ((submatrix Z (castLE (@is_le i l)) (castLE l.is_le)).det : R)
```

## `Filling.scaleAt`

> The diagonal matrix over R with entry p at the index k₀ and 1 at every other index.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 145)**

```lean
abbrev Filling.scaleAt (p : R) (k₀ : μ) := diagonal (if · = k₀ then p else 1)
```

## `frameImage`

> The columns of γ at the frame indices, that is the image γf of the frame f = (e₁,…,e_ϱ,z).

**Abbreviation**

Given parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{\_}}, R\right)$ $\gamma$, define $\mathord{\text{frameImage}}\left(\gamma\right)$ as $\mathord{\text{γ.submatrix}}\left(\mathord{\text{id}}, \mathord{\text{𝔰.besselFrame}}\right)$.

$$
\mathord{\text{frameImage}}\left(\gamma\right) = \mathord{\text{γ.submatrix}}\left(\mathord{\text{id}}, \mathord{\text{𝔰.besselFrame}}\right)
$$

**Lean declaration (line 148)**

```lean
abbrev frameImage (γ : Matrix 𝔰.BesselIndex _ R) := γ.submatrix id 𝔰.besselFrame
```

## `Shape.Form.frameGram`

> For a square matrix γ on the whole space with Gram matrix J, the submatrix of Jγ on the
> frame indices: Z(γ) = (h(f_j, γf_l)).

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{\_}}, R\right)$ $\gamma$, define $\mathord{\text{Shape.Form.frameGram}}\left(\gamma\right)$ as $\left(\mathord{\text{T.splitGram}} \cdot \gamma\right).\mathord{\text{submatrix}}\left(\mathord{\text{𝔰.besselFrame}}, \mathord{\text{𝔰.besselFrame}}\right)$.

$$
\mathord{\text{Shape.Form.frameGram}}\left(\gamma\right) = \left(\mathord{\text{T.splitGram}} \cdot \gamma\right).\mathord{\text{submatrix}}\left(\mathord{\text{𝔰.besselFrame}}, \mathord{\text{𝔰.besselFrame}}\right)
$$

**Lean declaration (line 152)**

```lean
def Shape.Form.frameGram (γ : Matrix 𝔰.BesselIndex _ R) :=
  (T.splitGram * γ).submatrix 𝔰.besselFrame 𝔰.besselFrame
```

## `Shape.Form.G`

> The unitary group of the whole space.

**Abbreviation**

Given an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available, define $\mathord{\text{Shape.Form.G}}$ as $U\left(\mathord{\text{T.splitGram}}\right)$.

$$
\mathord{\text{Shape.Form.G}} = U\left(\mathord{\text{T.splitGram}}\right)
$$

**Lean declaration (line 156)**

```lean
abbrev Shape.Form.G [StarRing R] := U T.splitGram
```

## `frameMatrix`

> The square submatrix of γ on the rows and columns of the frame (e₁, …, e_ϱ, z).

**Definition**

Given parameter of type $\mathord{\text{T'.G}}$ $\gamma$, define $\mathord{\text{frameMatrix}}\left(\gamma\right)$ as $\mathord{\text{γ.1.1.submatrix}}\left(\mathord{\text{𝔰.besselFrame}}, \mathord{\text{𝔰.besselFrame}}\right)$.

$$
\mathord{\text{frameMatrix}}\left(\gamma\right) = \mathord{\text{γ.1.1.submatrix}}\left(\mathord{\text{𝔰.besselFrame}}, \mathord{\text{𝔰.besselFrame}}\right)
$$

**Lean declaration (line 159)**

```lean
def frameMatrix (γ : T'.G) := γ.1.1.submatrix 𝔰.besselFrame 𝔰.besselFrame
```

## `Shape.Form.besselU`

> The unipotent group 𝖴: the elements of the unitary group of the whole space that are block
> upper triangular for the levels `FI.level`, with identity diagonal blocks.

**Definition**

define $\mathord{\text{Shape.Form.besselU}}$ as $\mathord{\text{unitriangular}}\left(\mathord{\text{FI.level}}, R'\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T'.G}}\right)$.

$$
\mathord{\text{Shape.Form.besselU}} = \mathord{\text{unitriangular}}\left(\mathord{\text{FI.level}}, R'\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T'.G}}\right)
$$

**Lean declaration (line 163)**

```lean
def Shape.Form.besselU := (unitriangular FI.level R').subgroupOf T'.G
```

## `Shape.Form.besselU0`

> The subgroup 𝖴⁰ of the elements of 𝖴 that fix every vector of the frame (e_1, …, e_ϱ, z).

**Definition**

define $\mathord{\text{Shape.Form.besselU0}}$ as $\mathord{\text{T'.besselU}} \sqcap \mathord{\text{agreeWithOneOn}}\left(\mathord{\text{\_}}, j \mapsto j \in \mathord{\text{Set.range}}\left(\mathord{\text{𝔰.besselFrame}}\right), R'\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{Shape.Form.besselU0}} = \mathord{\text{T'.besselU}} \sqcap \mathord{\text{agreeWithOneOn}}\left(\mathord{\text{\_}}, j \mapsto j \in \mathord{\text{Set.range}}\left(\mathord{\text{𝔰.besselFrame}}\right), R'\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 166)**

```lean
def Shape.Form.besselU0 :=
  T'.besselU ⊓ (agreeWithOneOn (fun _ j ↦ j ∈ Set.range 𝔰.besselFrame) R').subgroupOf _
```

## `levi`

> The Levi subgroup of a labelling τ of the indices: matrices in GL_k(W) whose (i,j) entry
> vanishes whenever τ(i) ≠ τ(j).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 175)**

```lean
def levi :=
  (agreeWithOneOn (τ · ≠ τ ·) W).copy {g | ∀ i j, τ i ≠ τ j → g i j = 0} (by ext; simp; grind)
```

## `parahoric`

> The parahoric subgroup of a labelling τ: matrices in GL_k(W), W local, whose (i,j) entry
> lies in the maximal ideal whenever τ(i) < τ(j).

**Definition**

define $\mathord{\text{parahoric}}$ as $\mathord{\text{parabolic}}\left(\mathord{\text{OrderDual.toDual}} \circ \tau\right).\mathord{\text{comap}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{IsLocalRing.residue}}\left(W\right)\right)\right)$.

$$
\mathord{\text{parahoric}} = \mathord{\text{parabolic}}\left(\mathord{\text{OrderDual.toDual}} \circ \tau\right).\mathord{\text{comap}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{IsLocalRing.residue}}\left(W\right)\right)\right)
$$

**Lean declaration (line 180)**

```lean
def parahoric :=
  (parabolic (OrderDual.toDual ∘ τ)).comap (GeneralLinearGroup.map (IsLocalRing.residue W))
```

## `inclMatrix_mulVecLin_injective`

**Lemma**

For any parameter $k$, assuming $k$ is a field, $\Uparrow \mathord{\text{inclMatrix}}\left(k, \iota\right).\mathord{\text{mulVecLin}}.\mathord{\text{Injective}}$ holds.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right], \\
\Uparrow \mathord{\text{inclMatrix}}\left(k, \iota\right).\mathord{\text{mulVecLin}}.\mathord{\text{Injective}}
\end{gathered}
$$

**Lean declaration (line 183)**

```lean
lemma inclMatrix_mulVecLin_injective k [Field k] : (⇑(inclMatrix k ι).mulVecLin).Injective
```

## `exists_GL_mul_inclMatrix`

> A matrix b over a field with linearly independent columns extends to an invertible matrix u:
> column ι(j) of u is column j of b.

**Lemma**

For any parameter $k$, parameter $b$, parameter of type $\Uparrow \mathord{\text{b.mulVecLin}}.\mathord{\text{Injective}}$ $h$, assuming $k$ is a field, There exists parameter of type $\mathord{\text{GL}}\left(n, k\right)$ $u$ such that $\mathord{\text{u.1}} \cdot \mathord{\text{inclMatrix}}\left(k, \iota\right)$ equals $b$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; b,\; h : \Uparrow \mathord{\text{b.mulVecLin}}.\mathord{\text{Injective}}, \\
\exists\, u : \mathord{\text{GL}}\left(n, k\right),\quad \mathord{\text{u.1}} \cdot \mathord{\text{inclMatrix}}\left(k, \iota\right) = b
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma exists_GL_mul_inclMatrix {k} [Field k] {b} (h : (⇑b.mulVecLin).Injective) : ∃ u : GL n k,
  u.1 * inclMatrix k ι = b
```

## Lean context

```lean
noncomputable section

open Fin Finset LinearEquiv Matrix

attribute [instance] Shape.fintypeIndex

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S} [Fintype S] {a b c : S → Type}
  (A : ∀ s, Matrix (a s) (b s) R) {R'} [CommRing R'] (φ : R →+* R') {μ}

variable {n : Type*} [Fintype n] {α : Type*} [LinearOrder α] (lev : n → α) {r : n → n → Prop}

variable {lev : n → α} {𝔰 : Shape} {Z : Matrix n n R} (T : 𝔰.Form R) {T' : 𝔰.Form R'} [StarRing R']
  {k} (W : Type) [CommRing W] [IsLocalRing W] (τ : Fin k → ℕ) (ι : S ↪ n)

attribute [simp] Subgroup.copy mem_agreeWithOneOn
```
