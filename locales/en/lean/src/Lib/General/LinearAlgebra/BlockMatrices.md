# Mathematical notes on `BlockMatrices.lean`

Source file `src/Lib/General/LinearAlgebra/BlockMatrices.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Set-up used by: Schrödinger and mixed models of the Weil representation; action of parabolic
> subgroups.
> 
> This file: Two-block matrices: inclusion matrices, block embedding of GL_r, block-triangular
> criteria.

## `map_inclMatrix`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} \iota$ $f$, parameter of type $r' \to n'$ $u$, assuming $\iota$ is a commutative ring, $\mathord{\text{inclMatrix}}\left(R, u\right).\mathord{\text{map}}\left(f\right)$ equals $\mathord{\text{inclMatrix}}\left(\iota, u\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CommRing}}\left(\iota\right)\right],\; f : R \mathbin{\text{→+*}} \iota,\; u : r' \to n', \\
\mathord{\text{inclMatrix}}\left(R, u\right).\mathord{\text{map}}\left(f\right) = \mathord{\text{inclMatrix}}\left(\iota, u\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma map_inclMatrix [CommRing ι] (f : R →+* ι) (u : r' → n') : (inclMatrix R u).map f =
  inclMatrix ι u
```

## `inclMatrix_transpose_mul`

**Lemma**

$\mathord{\text{inclMatrix}}\left(R, u, \mathord{\text{ᵀ}}\right) \cdot T$ equals $\mathord{\text{T.submatrix}}\left(u, \mathord{\text{id}}\right)$.

$$
\mathord{\text{inclMatrix}}\left(R, u, \mathord{\text{ᵀ}}\right) \cdot T = \mathord{\text{T.submatrix}}\left(u, \mathord{\text{id}}\right)
$$

**Lean declaration (line 24)**

```lean
lemma inclMatrix_transpose_mul : (inclMatrix R u)ᵀ * T = T.submatrix u id
```

## `inclMatrix_transpose_mul_self`

**Lemma**

$\mathord{\text{inclMatrix}}\left(R, u, \mathord{\text{ᵀ}}\right) \cdot \mathord{\text{inclMatrix}}\left(R, u\right)$ equals $1$.

$$
\mathord{\text{inclMatrix}}\left(R, u, \mathord{\text{ᵀ}}\right) \cdot \mathord{\text{inclMatrix}}\left(R, u\right) = 1
$$

**Lean declaration (line 27)**

```lean
@[simp] lemma inclMatrix_transpose_mul_self : (inclMatrix R u)ᵀ * inclMatrix R u = 1
```

## `residueDatum`

> The function on adelic matrices x equal to f of the family of reductions modulo the places w
> i if x is integral at all of them, and 0 otherwise.

**Definition**

Given parameter of type $\iota \to \mathord{\text{FinPlace}}\left(E\right)$ $w$, parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $f$, parameter $x$, define $\mathord{\text{residueDatum}}\left(w, f, x\right)$ as $\mathord{\text{ite}}\left(\forall\, i, p,\quad x\left(p, w\left(i\right)\right) \in \mathord{\text{LocInt}}\left(\mathord{\text{\_}}\right), f\left(i \mapsto \mathord{@}\mathord{\text{vecToMat}}\left(n, n', \mathord{\text{\_}}, x\right).\mathord{\text{map}}\left(\mathord{\text{residueOrZero}} \circ \mathord{\text{evalAt}}\left(w\left(i\right)\right)\right)\right), 0\right)$.

$$
\mathord{\text{residueDatum}}\left(w, f, x\right) = \mathord{\text{ite}}\left(\forall\, i, p,\quad x\left(p, w\left(i\right)\right) \in \mathord{\text{LocInt}}\left(\mathord{\text{\_}}\right), f\left(i \mapsto \mathord{@}\mathord{\text{vecToMat}}\left(n, n', \mathord{\text{\_}}, x\right).\mathord{\text{map}}\left(\mathord{\text{residueOrZero}} \circ \mathord{\text{evalAt}}\left(w\left(i\right)\right)\right)\right), 0\right)
$$

**Lean declaration (line 31)**

```lean
noncomputable def residueDatum (w : ι → FinPlace E) (f : _ → ℂ) x := ite (∀ i p,
  x p (w i) ∈ LocInt _) (f fun i ↦ (@vecToMat n n' _ x).map (residueOrZero ∘ evalAt (w i))) 0
```

## `extendGL`

> For an embedding u of index sets, the homomorphism GL_r(R) → GL_n(R), g ↦ diag(g, 1), with g
> acting on the indices in the image of u.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 36)**

```lean
@[local simp] noncomputable def extendGL : GL r R →* GL n R := Units.map ⟨⟨fun g ↦ 1 + inclMatrix R
  u * (g - 1) * (inclMatrix R u)ᵀ, by simp⟩, by simp [-inclMatrix, add_assoc, ← _ᵀ.mul_assoc]⟩
```

## `extendGL_mul_inclMatrix`

**Lemma**

$\mathord{\text{extendGL}}\left(u, g\right).1 \cdot \mathord{\text{inclMatrix}}\left(R, u\right)$ equals $\mathord{\text{inclMatrix}}\left(R, u\right) \cdot \mathord{\text{g.1}}$.

$$
\mathord{\text{extendGL}}\left(u, g\right).1 \cdot \mathord{\text{inclMatrix}}\left(R, u\right) = \mathord{\text{inclMatrix}}\left(R, u\right) \cdot \mathord{\text{g.1}}
$$

**Lean declaration (line 39)**

```lean
@[simp] lemma extendGL_mul_inclMatrix : (extendGL u g).1 * inclMatrix R u =
  inclMatrix R u * g.1
```

## `extendGL_spec`

**Lemma**

$\mathord{\text{extendGL}}\left(u, g\right).1.\mathord{\text{submatrix}}\left(u, u\right)$ equals $g$ and (For any parameter $i$, if $i$ does not belong to $\mathord{\text{range}}\left(u\right)$, then For any parameter $j$, $\mathord{\text{extendGL}}\left(u, g, i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$).

$$
\mathord{\text{extendGL}}\left(u, g\right).1.\mathord{\text{submatrix}}\left(u, u\right) = g \land \left(\forall\, i,\quad i \notin \mathord{\text{range}}\left(u\right) \Longrightarrow \left(\forall\, j,\quad \mathord{\text{extendGL}}\left(u, g, i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right)\right)
$$

**Lean declaration (line 42)**

```lean
lemma extendGL_spec : (extendGL u g).1.submatrix u u = g ∧ ∀ i ∉ range u, ∀ j, extendGL u g i j =
    (1 : Matrix ..) i j
```

## `mem_stabilizer_col_iff`

**Lemma**

$x$ belongs to $\mathord{\text{MulAction.stabilizer}}\left(\mathord{\text{\_}}, \mathord{\text{T.col}}\right)$ if and only if $\mathord{\text{x.1}} \cdot T$ equals $T$.

$$
x \in \mathord{\text{MulAction.stabilizer}}\left(\mathord{\text{\_}}, \mathord{\text{T.col}}\right) \iff \mathord{\text{x.1}} \cdot T = T
$$

**Lean declaration (line 45)**

```lean
lemma mem_stabilizer_col_iff : x ∈ MulAction.stabilizer _ T.col ↔ x.1 * T = T
```

## `eq_inclMatrix_mul_iff`

**Lemma**

$T$ equals $\mathord{\text{inclMatrix}}\left(R, u\right) \cdot \mathord{\text{T.submatrix}}\left(u, \mathord{\text{id}}\right)$ if and only if (For any parameter $i$, if $i$ does not belong to $\mathord{\text{range}}\left(u\right)$, then For any parameter $j$, $T\left(i, j\right)$ equals $0$).

$$
T = \mathord{\text{inclMatrix}}\left(R, u\right) \cdot \mathord{\text{T.submatrix}}\left(u, \mathord{\text{id}}\right) \iff \left(\forall\, i,\quad i \notin \mathord{\text{range}}\left(u\right) \Longrightarrow \left(\forall\, j,\quad T\left(i, j\right) = 0\right)\right)
$$

**Lean declaration (line 48)**

```lean
lemma eq_inclMatrix_mul_iff : T = inclMatrix R u * T.submatrix u id ↔ ∀ i ∉ range u, ∀ j,
  T i j = 0
```

## `rangeParabolic`

> The parabolic subgroup of GL_n(R) of matrices whose rows with index in the image of u vanish
> in the columns with index outside that image.

**Definition**

define $\mathord{\text{rangeParabolic}}$ as $\left(\mathord{\text{parabolic}}\left(\left(\mathord{\cdot} \notin \mathord{\text{range}}\left(u\right)\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{invTransposeGL.toMonoidHom}}\right)$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, R\right)\right)$.

$$
\mathord{\text{rangeParabolic}} = \left(\mathord{\text{parabolic}}\left(\left(\mathord{\cdot} \notin \mathord{\text{range}}\left(u\right)\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{invTransposeGL.toMonoidHom}}\right)
$$

**Lean declaration (line 55)**

```lean
noncomputable def rangeParabolic : Subgroup (GL n R) :=
  (parabolic (· ∉ range u)).map invTransposeGL.toMonoidHom
```

## `mem_rangeParabolic_iff`

**Lemma**

$x$ belongs to $\mathord{\text{rangeParabolic}}\left(u\right)$ if and only if (For any parameter $i$, For any parameter $j$, if $j$ does not belong to $\mathord{\text{range}}\left(u\right)$, then $x\left(u\left(i\right), j\right)$ equals $0$).

$$
x \in \mathord{\text{rangeParabolic}}\left(u\right) \iff \left(\forall\, i,\quad \forall\, j,\quad j \notin \mathord{\text{range}}\left(u\right) \Longrightarrow x\left(u\left(i\right), j\right) = 0\right)
$$

**Lean declaration (line 59)**

```lean
lemma mem_rangeParabolic_iff : x ∈ rangeParabolic u ↔ ∀ i, ∀ j ∉ range u, x (u i) j = 0
```

## `submatrix_mul_of_mem_rangeParabolic`

**Lemma**

assuming $x$ belongs to $\mathord{\text{rangeParabolic}}\left(u\right)$ (denoted by $h$), $\left(\mathord{\text{x.1}} \cdot T\right).\mathord{\text{submatrix}}\left(u, f\right)$ equals $\mathord{\text{x.1.submatrix}}\left(u, u\right) \cdot \mathord{\text{T.submatrix}}\left(u, f\right)$.

$$
\begin{gathered}
\forall\, h : x \in \mathord{\text{rangeParabolic}}\left(u\right), \\
\left(\mathord{\text{x.1}} \cdot T\right).\mathord{\text{submatrix}}\left(u, f\right) = \mathord{\text{x.1.submatrix}}\left(u, u\right) \cdot \mathord{\text{T.submatrix}}\left(u, f\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma submatrix_mul_of_mem_rangeParabolic (h : x ∈ rangeParabolic u) : (x.1 * T).submatrix u f =
  x.1.submatrix u u * T.submatrix u f
```

## `index_rangeParabolic`

**Lemma**

$\mathord{\text{rangeParabolic}}\left(\left(R := R\right), u\right).\mathord{\text{index}}$ equals $\left(\mathord{\text{parabolic}}\left(\left(R := R\right), \left(\mathord{\cdot} \notin \mathord{\text{range}}\left(u\right)\right)\right)\right).\mathord{\text{index}}$.

$$
\mathord{\text{rangeParabolic}}\left(\left(R := R\right), u\right).\mathord{\text{index}} = \left(\mathord{\text{parabolic}}\left(\left(R := R\right), \left(\mathord{\cdot} \notin \mathord{\text{range}}\left(u\right)\right)\right)\right).\mathord{\text{index}}
$$

**Lean declaration (line 67)**

```lean
lemma index_rangeParabolic : (rangeParabolic (R := R) u).index =
  (parabolic (R := R) (· ∉ range u)).index
```

## Lean context

```lean
open MatMul Matrix Set

attribute [local simp] BlockTriangular Matrix.mul_apply invTransposeGL inclMatrix lt_iff_le_not_ge
  parabolic

variable {r n n' R ι : Type*} [CommRing R] {E} [Field E] [NumberField E] {T : Matrix n n' R}
  [Fintype r] [Fintype n] (u : r ↪ n) (g : GL r R) {x : GL n R} {f : ι → n'} {r' : Type*}

omit [Fintype r] in

omit [Fintype r] in

omit [Fintype n] in

attribute [local instance] Prop.linearOrder

omit [Fintype r] in

omit [Fintype r] in
```
