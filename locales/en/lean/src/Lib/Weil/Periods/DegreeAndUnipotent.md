# Mathematical notes on `DegreeAndUnipotent.lean`

Source file `src/Lib/Weil/Periods/DegreeAndUnipotent.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
> (known result; see Lib.Weil.Periods.UnfoldingStep).
> 
> This file: Graded hermitian spaces: definite part plus string, unipotent and Bessel subgroups.
> Degree of graded matrices, adjoints, basic facts on the Bessel subgroup.

## `gradedBlocks`

> The block diagonal matrix with block A from X to X' and block B from string to string,
> reindexed along e and e'.

**Abbreviation**

Given parameter $A$, $B$, define $\mathord{\text{gradedBlocks}}\left(A, B\right)$ as $\mathord{\text{fromBlocks}}\left(\left(\alpha := R\right), A, 0, 0, B\right).\mathord{\text{submatrix}}\left(\mathord{\text{e'.symm}}, \mathord{\text{e.symm}}\right)$.

$$
\mathord{\text{gradedBlocks}}\left(A, B\right) = \mathord{\text{fromBlocks}}\left(\left(\alpha := R\right), A, 0, 0, B\right).\mathord{\text{submatrix}}\left(\mathord{\text{e'.symm}}, \mathord{\text{e.symm}}\right)
$$

**Lean declaration (line 18)**

```lean
abbrev gradedBlocks A B := (fromBlocks (α := R) A 0 0 B).submatrix e'.symm e.symm
```

## `gradedGram`

> The Gram matrix of X plus a string of length s: identity on X; string vectors a, b with a +
> b = s − 1 pair to 1, or to −N if a = b.

**Definition**

Given parameter of type $R$ $N$, define $\mathord{\text{gradedGram}}\left(N\right)$ as $\mathord{\text{gradedBlocks}}\left(e, e, 1, \mathord{\text{of}}\left(a, b \mapsto \mathord{\text{ite}}\left(a = \mathord{\text{b.rev}}, \mathord{\text{ite}}\left(a = b, -N, 1\right), 0\right)\right)\right)$.

$$
\mathord{\text{gradedGram}}\left(N\right) = \mathord{\text{gradedBlocks}}\left(e, e, 1, \mathord{\text{of}}\left(a, b \mapsto \mathord{\text{ite}}\left(a = \mathord{\text{b.rev}}, \mathord{\text{ite}}\left(a = b, -N, 1\right), 0\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
def gradedGram (N : R) := gradedBlocks e e 1 (of fun a b ↦ ite (a = b.rev) (ite (a = b) (-N) 1) 0)
```

## `Space.ratCoordMatrix`

> For a space (J, x) and g in G, the adelic matrix x g x⁻¹ of g in rational coordinates, an
> element of U(J)(𝔸).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 28)**

```lean
def Space.ratCoordMatrix : G E ε →* Matrix ι ι (𝔸 E) := by use! (V.toRatCoords ·) <;> simp
```

## `Grading`

> A presentation of V as X plus a string of length s: an indexing of its basis with Gram
> matrix `gradedGram`, N = N̄ ≠ 0, and a constant c = c̄ ≠ 0 in E.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 32)**

```lean
structure Grading N X s where
  indexEquiv : X ⊕ Fin s ≃ ι
  gram_eq : V.J = gradedGram indexEquiv N
  N_spec : N ≠ 0 ∧ star N = N
  c : {c : E // c ≠ 0 ∧ star c = c}
```

## `gradeOf`

> The grade of a basis index of V: 0 on the indices of X, and s − 1 − 2i on the i-th vector of
> the string (0 ≤ i < s).

**Definition**

Given parameter $i$, define $\mathord{\text{gradeOf}}\left(i\right)$ as $\left(\left(\mathord{\text{Y.indexEquiv.symm}}\left(i\right).\mathord{\text{elim}}\left(0, \left(s - 1 - 2 \cdot \mathord{\cdot}.1\right)\right) : \mathbb{Z}\right)\right)$.

$$
\mathord{\text{gradeOf}}\left(i\right) = \left(\left(\mathord{\text{Y.indexEquiv.symm}}\left(i\right).\mathord{\text{elim}}\left(0, \left(s - 1 - 2 \cdot \mathord{\cdot}.1\right)\right) : \mathbb{Z}\right)\right)
$$

**Lean declaration (line 44)**

```lean
@[local simp] def gradeOf i := ((Y.indexEquiv.symm i).elim 0 (s - 1 - 2 * ·.1) : ℤ)
```

## `gradeOf_inl`

**Lemma**

For any parameter $a$, parameter of type $\mathord{\text{Grading}}\left(V, N, X, s\right)$ $Y$, $\mathord{\text{Y.gradeOf}}\left(\mathord{\text{Y.indexEquiv}}\left(\mathord{\text{.inl}}\left(a\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, a,\; Y : \mathord{\text{Grading}}\left(V, N, X, s\right), \\
\mathord{\text{Y.gradeOf}}\left(\mathord{\text{Y.indexEquiv}}\left(\mathord{\text{.inl}}\left(a\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
@[simp] lemma gradeOf_inl a (Y : Grading V N X s) :
    Y.gradeOf (Y.indexEquiv (.inl a)) = 0
```

## `gradeOf_inr`

**Lemma**

For any parameter $a$, parameter of type $\mathord{\text{Grading}}\left(V, N, X, s\right)$ $Y$, $\mathord{\text{Y.gradeOf}}\left(\mathord{\text{Y.indexEquiv}}\left(\mathord{\text{.inr}}\left(a\right)\right)\right)$ equals $s - 1 - 2 \cdot a$.

$$
\begin{gathered}
\forall\, a,\; Y : \mathord{\text{Grading}}\left(V, N, X, s\right), \\
\mathord{\text{Y.gradeOf}}\left(\mathord{\text{Y.indexEquiv}}\left(\mathord{\text{.inr}}\left(a\right)\right)\right) = s - 1 - 2 \cdot a
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
@[simp] lemma gradeOf_inr a (Y : Grading V N X s) :
    Y.gradeOf (Y.indexEquiv (.inr a)) = s - 1 - 2 * a
```

## `unipotent`

> The unipotent subgroup of the g in G whose matrix in rational coordinates, minus 1, strictly
> raises grades.

**Definition**

define $\mathord{\text{unipotent}}$ as $\left(\mathord{\text{unitriangular}}\left(\left(-\mathord{\text{Y.gradeOf}}\left(\mathord{\cdot}\right)\right), \mathord{\text{\_}}\right)\right).\mathord{\text{comap}}\left(\mathord{\text{V.ratCoordMatrix.toHomUnits}}\right)$.

$$
\mathord{\text{unipotent}} = \left(\mathord{\text{unitriangular}}\left(\left(-\mathord{\text{Y.gradeOf}}\left(\mathord{\cdot}\right)\right), \mathord{\text{\_}}\right)\right).\mathord{\text{comap}}\left(\mathord{\text{V.ratCoordMatrix.toHomUnits}}\right)
$$

**Lean declaration (line 56)**

```lean
def unipotent := (unitriangular (-Y.gradeOf ·) _).comap V.ratCoordMatrix.toHomUnits
```

## `inclX`

> The homomorphism from the adelic unitary group of the standard definite space on X to that
> of V, acting on X and fixing the string vectors.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 60)**

```lean
def inclX := ((U.reindex Y.indexEquiv (by erw [Y.2, ← submatrix_map]; aesop)).trans
  V.toRatCoords.symm).toMonoidHom.comp ((U.sum rfl).comp (G.toUnitary (s := 1).toMonoidHom.prod 1))
```

## `ratCoordMatrix_inclX`

**Lemma**

For any parameter $h$, $\mathord{\text{V.ratCoordMatrix}}\left(\mathord{\text{Y.inclX}}\left(h\right)\right)$ equals $\mathord{\text{gradedBlocks}}\left(\mathord{\text{Y.indexEquiv}}, \mathord{\text{Y.indexEquiv}}, \mathord{\text{h.mat}}, 1\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{V.ratCoordMatrix}}\left(\mathord{\text{Y.inclX}}\left(h\right)\right) = \mathord{\text{gradedBlocks}}\left(\mathord{\text{Y.indexEquiv}}, \mathord{\text{Y.indexEquiv}}, \mathord{\text{h.mat}}, 1\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma ratCoordMatrix_inclX h : V.ratCoordMatrix (Y.inclX h) =
  gradedBlocks Y.indexEquiv Y.indexEquiv h.mat 1
```

## `besselGroup`

> The subgroup of the g in G whose matrix in rational coordinates fixes each string vector of
> grade ≥ 0 up to string vectors of higher grade.

**Definition**

define $\mathord{\text{besselGroup}}$ as $\mathord{\text{agreeWithOneOn}}\left(i, k \mapsto \mathord{\text{ite}}\left(\mathord{\text{Y.indexEquiv.symm}}\left(k\right).\mathord{\text{isRight}}, 0, 1\right) \le \mathord{\text{Y.gradeOf}}\left(k\right) \land \mathord{\text{Y.gradeOf}}\left(i\right) \le \mathord{\text{Y.gradeOf}}\left(k\right), \mathord{\text{\_}}\right).\mathord{\text{comap}}\left(\mathord{\text{V.ratCoordMatrix.toHomUnits}}\right)$.

$$
\mathord{\text{besselGroup}} = \mathord{\text{agreeWithOneOn}}\left(i, k \mapsto \mathord{\text{ite}}\left(\mathord{\text{Y.indexEquiv.symm}}\left(k\right).\mathord{\text{isRight}}, 0, 1\right) \le \mathord{\text{Y.gradeOf}}\left(k\right) \land \mathord{\text{Y.gradeOf}}\left(i\right) \le \mathord{\text{Y.gradeOf}}\left(k\right), \mathord{\text{\_}}\right).\mathord{\text{comap}}\left(\mathord{\text{V.ratCoordMatrix.toHomUnits}}\right)
$$

**Lean declaration (line 68)**

```lean
def besselGroup := (agreeWithOneOn (fun i k ↦ ite (Y.indexEquiv.symm k).isRight 0 1 ≤ Y.gradeOf k ∧
  Y.gradeOf i ≤ Y.gradeOf k) _).comap V.ratCoordMatrix.toHomUnits
```

## `ratBessel`

> The rational points of U(V) that lie in the Bessel (Fourier–Jacobi) subgroup
> `Grading.besselGroup` of the grading Y, as a subgroup of the adelic group G.

**Abbreviation**

define $\mathord{\text{ratBessel}}$ as $\mathord{\text{V.Γ}} \sqcap \mathord{\text{Y.besselGroup}}$.

$$
\mathord{\text{ratBessel}} = \mathord{\text{V.Γ}} \sqcap \mathord{\text{Y.besselGroup}}
$$

**Lean declaration (line 73)**

```lean
abbrev ratBessel := V.Γ ⊓ Y.besselGroup
```

## `HasDegreeGe`

> The matrix x raises weights by at least d: x_{ba} = 0 whenever w'(b) < w(a) + d.

**Definition of the proposition**

For any parameter $R$, $\iota$, $\mathord{\text{ι'}}$, parameter of type $\mathord{\text{\_}} \to \mathbb{Z}$ $w'$, $w$, parameter $d$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{ι'}}, \iota, R\right)$ $x$, assuming an instance of $\mathord{\text{Zero}}\left(R\right)$ is available, For any parameter $b$, $a$, if $w'\left(b\right)$ is less than $w\left(a\right) + d$, then $x\left(b, a\right)$ equals $0$.

$$
\begin{gathered}
\forall\, R, \iota, \mathord{\text{ι'}},\; \left[\mathord{\text{Zero}}\left(R\right)\right],\; w', w : \mathord{\text{\_}} \to \mathbb{Z},\; d,\; x : \mathord{\text{Matrix}}\left(\mathord{\text{ι'}}, \iota, R\right), \\
\forall\, b, a, \\
w'\left(b\right) < w\left(a\right) + d\;\Longrightarrow \\
x\left(b, a\right) = 0
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
def HasDegreeGe {R ι ι'} [Zero R] (w' w : _ → ℤ) d (x : Matrix ι' ι R) := ∀ b a, w' b < w a + d →
  x b a = 0
```

## `HasDegreeGe.mul`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 85)**

```lean
lemma HasDegreeGe.mul {R ι κ} [CommRing R] {w'' w' w d d' y x} (h : @HasDegreeGe R ι' κ _ w'' w' d
  x) (h' : @HasDegreeGe R ι ι' _ w' w d' y) {e} (he : e ≤ d + d' := by omega) :
  HasDegreeGe w'' w e (x * y) := by grind [HasDegreeGe, Matrix.mul_apply, Finset.sum_eq_zero]
```

## `Space.isEmbedding_ratCoordMatrix`

**Lemma**

$\mathord{\text{Topology.IsEmbedding}}\left(\mathord{\text{V.ratCoordMatrix}}\right)$ holds.

$$
\mathord{\text{Topology.IsEmbedding}}\left(\mathord{\text{V.ratCoordMatrix}}\right)
$$

**Lean declaration (line 89)**

```lean
@[fun_prop] lemma Space.isEmbedding_ratCoordMatrix : Topology.IsEmbedding V.ratCoordMatrix
```

## `Space.mem_Gamma_iff_ratCoordMatrix`

**Lemma**

$g$ belongs to $\mathord{\text{V.Γ}}$ if and only if (For any parameter $i$, $k$, $\mathord{\text{V.ratCoordMatrix}}\left(g, i, k\right)$ belongs to $\mathord{\text{toAdele.range}}$).

$$
g \in \mathord{\text{V.Γ}} \iff \left(\forall\, i, k,\quad \mathord{\text{V.ratCoordMatrix}}\left(g, i, k\right) \in \mathord{\text{toAdele.range}}\right)
$$

**Lean declaration (line 92)**

```lean
lemma Space.mem_Gamma_iff_ratCoordMatrix : g ∈ V.Γ ↔ ∀ i k,
  V.ratCoordMatrix g i k ∈ toAdele.range
```

## `ratCoordMatrix_stdSpace`

**Lemma**

For any parameter $g$, $\mathord{\text{stdSpace}}\left(E, X\right).\mathord{\text{ratCoordMatrix}}\left(g\right)$ equals $\mathord{\text{g.mat}}$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{stdSpace}}\left(E, X\right).\mathord{\text{ratCoordMatrix}}\left(g\right) = \mathord{\text{g.mat}}
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
@[simp] lemma ratCoordMatrix_stdSpace g : (stdSpace E X).ratCoordMatrix g = g.mat
```

## `mem_unipotent`

> g lies in the unipotent group `Grading.unipotent` if and only if its matrix in rational
> coordinates, minus 1, has degree at least 1: the entry (i, k) vanishes whenever grade(i) ≤
> grade(k).

**Lemma**

$g$ belongs to $\mathord{\text{Y.unipotent}}$ if and only if $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y.gradeOf}}, \mathord{\text{Y.gradeOf}}, 1, \mathord{\text{V.ratCoordMatrix}}\left(g\right) - 1\right)$ holds.

$$
g \in \mathord{\text{Y.unipotent}} \iff \mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y.gradeOf}}, \mathord{\text{Y.gradeOf}}, 1, \mathord{\text{V.ratCoordMatrix}}\left(g\right) - 1\right)
$$

**Lean declaration (line 106)**

```lean
@[simp] lemma mem_unipotent : g ∈ Y.unipotent ↔
  HasDegreeGe Y.gradeOf Y.gradeOf 1 (V.ratCoordMatrix g - 1)
```

## `hasDegreeGe_two_of_odd`

**Lemma**

if $\mathord{\text{Odd}}\left(s\right)$ holds and $g$ belongs to $\mathord{\text{Y.unipotent}}$, then $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y.gradeOf}}, \mathord{\text{Y.gradeOf}}, 2, \mathord{\text{V.ratCoordMatrix}}\left(g\right) - 1\right)$ holds.

$$
\begin{gathered}
\mathord{\text{Odd}}\left(s\right)\;\Longrightarrow \\
g \in \mathord{\text{Y.unipotent}}\;\Longrightarrow \\
\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y.gradeOf}}, \mathord{\text{Y.gradeOf}}, 2, \mathord{\text{V.ratCoordMatrix}}\left(g\right) - 1\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma hasDegreeGe_two_of_odd : Odd s → g ∈ Y.unipotent → HasDegreeGe Y.gradeOf Y.gradeOf 2
  (V.ratCoordMatrix g - 1)
```

## `mem_besselGroup_iff_sub_one`

> g lies in `Grading.besselGroup` if and only if it fixes each string vector of grade ≥ 0 up to
> higher grades: for such an index k, the entry (i, k) of its matrix minus 1 vanishes whenever
> grade(i) ≤ grade(k).

**Lemma**

$g$ belongs to $\mathord{\text{Y.besselGroup}}$ if and only if (For any parameter $i$, $k$, if $\mathord{\text{ite}}\left(\mathord{\text{Y.indexEquiv.symm}}\left(k\right).\mathord{\text{isRight}}, 0, 1\right)$ is less than or equal to $\mathord{\text{Y.gradeOf}}\left(k\right)$ and $\mathord{\text{Y.gradeOf}}\left(i\right)$ is less than or equal to $\mathord{\text{Y.gradeOf}}\left(k\right)$, then $\left(\mathord{\text{V.ratCoordMatrix}}\left(g\right) - 1\right)\left(i, k\right)$ equals $0$).

$$
g \in \mathord{\text{Y.besselGroup}} \iff \left(\forall\, i, k,\quad \mathord{\text{ite}}\left(\mathord{\text{Y.indexEquiv.symm}}\left(k\right).\mathord{\text{isRight}}, 0, 1\right) \le \mathord{\text{Y.gradeOf}}\left(k\right) \Longrightarrow \mathord{\text{Y.gradeOf}}\left(i\right) \le \mathord{\text{Y.gradeOf}}\left(k\right) \Longrightarrow \left(\mathord{\text{V.ratCoordMatrix}}\left(g\right) - 1\right)\left(i, k\right) = 0\right)
$$

**Lean declaration (line 117)**

```lean
@[local simp] lemma mem_besselGroup_iff_sub_one : g ∈ Y.besselGroup ↔ ∀ i k,
  ite (Y.indexEquiv.symm k).isRight 0 1 ≤ Y.gradeOf k → Y.gradeOf i ≤
  Y.gradeOf k → (V.ratCoordMatrix g - 1) i k = 0
```

## `inclX_mem_besselGroup`

**Lemma**

For any parameter $a$, $\mathord{\text{Y.inclX}}\left(a\right)$ belongs to $\mathord{\text{Y.besselGroup}}$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{Y.inclX}}\left(a\right) \in \mathord{\text{Y.besselGroup}}
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma inclX_mem_besselGroup a : Y.inclX a ∈ Y.besselGroup
```

## `unipotent_le_besselGroup`

**Lemma**

$\mathord{\text{Y.unipotent}}$ is less than or equal to $\mathord{\text{Y.besselGroup}}$.

$$
\mathord{\text{Y.unipotent}} \le \mathord{\text{Y.besselGroup}}
$$

**Lean declaration (line 124)**

```lean
lemma unipotent_le_besselGroup : Y.unipotent ≤ Y.besselGroup
```

## `instIsClosedGCoeSubgroupRg`

**Typeclass instance**

provide an instance of $\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Y.besselGroup}}\right)\right)$.

$$
\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Y.besselGroup}}\right)\right)
$$

**Lean declaration (line 126)**

```lean
instance instIsClosedGCoeSubgroupRg : IsClosed (SetLike.coe Y.besselGroup)
```

## `continuous_inclX`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{Y.inclX}}\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{Y.inclX}}\right)
$$

**Lean declaration (line 130)**

```lean
@[fun_prop] lemma continuous_inclX : Continuous Y.inclX
```

## `inclX_mem_ratBessel`

**Lemma**

For any parameter $a$, if $a$ belongs to $\mathord{\text{stdSpace}}\,\ldots.\Gamma$, then $\mathord{\text{Y.inclX}}\left(a\right)$ belongs to $\mathord{\text{Y.ratBessel}}$.

$$
\begin{gathered}
\forall\, a, \\
a \in \mathord{\text{stdSpace}}\,\ldots.\Gamma\;\Longrightarrow \\
\mathord{\text{Y.inclX}}\left(a\right) \in \mathord{\text{Y.ratBessel}}
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma inclX_mem_ratBessel {a} : a ∈ (stdSpace ..).Γ →
  Y.inclX a ∈ Y.ratBessel
```

## Lean context

```lean
noncomputable section

open Matrix

variable {R X X' ι ι' : Type _} {s : ℕ} {s' : ℕ} (a) [CommRing R] {E : Type*} [Field E] [CMType E]
  [Fintype ι] [Fintype X] (e' : X' ⊕ Fin s' ≃ ι') (e : X ⊕ Fin s ≃ ι) {ε : ι → ℤˣ} {N : E}
  (V : Space E ι ε)

attribute [simp] stdForm_one

namespace Grading

variable {V} (Y : Grading V N X s)

omit [Fintype X] in

omit [Fintype X] in

end Grading

variable {E : Type*} [Field E] [CMType E] {ι X : Type _} [Fintype ι] [Fintype X] {s : ℕ}
  {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s) {g : G E ε} {ι' : Type _}
  [Fintype ι']

namespace Grading

attribute [local simp] HasDegreeGe ratCoordMatrix_inclX Space.mem_Gamma_iff_ratCoordMatrix

omit [Fintype X] in

omit [Fintype X] in

omit [Fintype X] in

omit [Fintype X] in
```
