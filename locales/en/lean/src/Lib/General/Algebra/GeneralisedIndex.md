# Mathematical notes on `GeneralisedIndex.lean`

Source file `src/Lib/General/Algebra/GeneralisedIndex.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Generalised index is invariant under the involution; lattice index is index of the
> determinant.

## `IsIntMatrix.det_mem`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ $h$, $\mathord{\text{M.det}}$ belongs to $R$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsIntMatrix}}\left(R, M\right), \\
\mathord{\text{M.det}} \in R
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
lemma IsIntMatrix.det_mem (h : IsIntMatrix R M) : M.det ∈ R
```

## `IsIntMatrix.adjugate`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ $h$, $\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{M.adjugate}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsIntMatrix}}\left(R, M\right), \\
\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{M.adjugate}}\right)
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma IsIntMatrix.adjugate (h : IsIntMatrix R M) :
    IsIntMatrix R M.adjugate
```

## `one_le_genIndex`

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{IsUnit}}\left(u\right)$ $i$, assuming $u$ belongs to $R$ (denoted by $h$), $1$ is less than or equal to $\mathord{\text{genIndex}}\left(u\right)$.

$$
\begin{gathered}
\forall\, u,\; h : u \in R,\; i : \mathord{\text{IsUnit}}\left(u\right), \\
1 \le \mathord{\text{genIndex}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma one_le_genIndex {u} (h : u ∈ R) (i : IsUnit u) : 1 ≤ genIndex u
```

## `genIndex_star`

**Lemma**

$\mathord{\text{genIndex}}\left(\mathord{\text{star}}\left(a\right)\right)$ equals $\mathord{\text{genIndex}}\left(a\right)$.

$$
\mathord{\text{genIndex}}\left(\mathord{\text{star}}\left(a\right)\right) = \mathord{\text{genIndex}}\left(a\right)
$$

**Lean declaration (line 24)**

```lean
@[simp] lemma genIndex_star : genIndex (star a) = genIndex a
```

## `submoduleIndex_colLattice_div`

> For M in GL_n(A) and L = MRⁿ the lattice spanned by its columns, [Rⁿ : Rⁿ ∩ L]/[L : Rⁿ ∩ L]
> equals the generalised index [R : (det M)R], when R ⊂ A satisfies `IsAdelic`.

**Lemma**

$\frac{\mathord{\text{submoduleIndex}}\left(\mathord{\text{colLattice}}\left(R, \mathord{\text{M.1}}\right), \mathord{\text{intVectors}}\left(R, n\right)\right)}{\mathord{\text{submoduleIndex}}\left(\mathord{\text{intVectors}}\left(R, n\right), \mathord{\text{colLattice}}\left(R, \mathord{\text{M.1}}\right)\right)}$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{M.1.det}}\right)$.

$$
\frac{\mathord{\text{submoduleIndex}}\left(\mathord{\text{colLattice}}\left(R, \mathord{\text{M.1}}\right), \mathord{\text{intVectors}}\left(R, n\right)\right)}{\mathord{\text{submoduleIndex}}\left(\mathord{\text{intVectors}}\left(R, n\right), \mathord{\text{colLattice}}\left(R, \mathord{\text{M.1}}\right)\right)} = \mathord{\text{genIndex}}\left(\mathord{\text{M.1.det}}\right)
$$

**Lean declaration (line 33)**

```lean
lemma submoduleIndex_colLattice_div : submoduleIndex (colLattice R M.1) (intVectors R n) /
  submoduleIndex (intVectors R n) (colLattice R M.1) = genIndex M.1.det
```

## `submoduleIndex_colLattice_intVectors`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{M.1}}\right)$ $h$, $\mathord{\text{submoduleIndex}}\left(\mathord{\text{colLattice}}\left(R, \mathord{\text{M.1}}\right), \mathord{\text{intVectors}}\left(R, n\right)\right)$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{M.1.det}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{M.1}}\right), \\
\mathord{\text{submoduleIndex}}\left(\mathord{\text{colLattice}}\left(R, \mathord{\text{M.1}}\right), \mathord{\text{intVectors}}\left(R, n\right)\right) = \mathord{\text{genIndex}}\left(\mathord{\text{M.1.det}}\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma submoduleIndex_colLattice_intVectors (h : IsIntMatrix R M.1) :
  submoduleIndex (colLattice R M.1) (intVectors R n) = genIndex M.1.det
```

## Lean context

```lean
variable {A} [CommRing A] {R : Subring A} {n} [Fintype n] {M : Matrix n n A}

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] [H : IsAdelic R] (a : A) {M : GL n A}

include R
```
