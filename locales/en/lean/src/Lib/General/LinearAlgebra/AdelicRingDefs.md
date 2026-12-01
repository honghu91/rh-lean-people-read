# Mathematical notes on `AdelicRingDefs.lean`

Source file `src/Lib/General/LinearAlgebra/AdelicRingDefs.lean`

Declarations identified: 23.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Set-up used by: Gauss sums of a character of the determinant over matrix rings.
> 
> This file: Generalised inverses, factorisation through a column space, ye + bx = 1 over a field.
> Linear duality: vectors agreeing under all annihilating functionals agree modulo two subspaces.
> Integral vectors and matrices over a subring, generalised index, lattices, congruence levels.

## `exists_generalized_inverse`

**Lemma**

For any parameter $M$, $N$, parameter of type $M \mathbin{\text{→ₗ}_{k}} N$ $f$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(M\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(N\right)$ is available and an instance of $\mathord{\text{Module}}\left(k, M\right)$ is available and an instance of $\mathord{\text{Module}}\left(k, N\right)$ is available, There exists parameter of type $N \mathbin{\text{→ₗ}_{k}} M$ $s$ such that For any parameter $x$, $f\left(s\left(f\left(x\right)\right)\right)$ equals $f\left(x\right)$.

$$
\begin{gathered}
\forall\, M, N,\; \left[\mathord{\text{AddCommGroup}}\left(M\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(N\right)\right],\; \left[\mathord{\text{Module}}\left(k, M\right)\right],\; \left[\mathord{\text{Module}}\left(k, N\right)\right],\; f : M \mathbin{\text{→ₗ}_{k}} N, \\
\exists\, s : N \mathbin{\text{→ₗ}_{k}} M,\quad \forall\, x,\quad f\left(s\left(f\left(x\right)\right)\right) = f\left(x\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma exists_generalized_inverse {M N} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  (f : M →ₗ[k]
  N) : ∃ s : N →ₗ[k] M, ∀ x, f (s (f x)) = f x
```

## `Filling.exists_mul_eq_of_col_mem_range`

**Lemma**

For any parameter $y$, assuming For any parameter $b$, $\mathord{\text{y.col}}\left(b\right)$ belongs to $\mathord{\text{x.mulVecLin.range}}$ (denoted by $h$), There exists parameter of type $\mathord{\text{Matrix}}\left(n, l, k\right)$ $s$ such that $x \cdot s$ equals $y$.

$$
\begin{gathered}
\forall\, y,\; h : \forall\, b,\quad \mathord{\text{y.col}}\left(b\right) \in \mathord{\text{x.mulVecLin.range}}, \\
\exists\, s : \mathord{\text{Matrix}}\left(n, l, k\right),\quad x \cdot s = y
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma Filling.exists_mul_eq_of_col_mem_range {y} (h : ∀ b, y.col b ∈ x.mulVecLin.range) : ∃ s :
    Matrix n l k, x * s = y
```

## `exists_mul_add_mul_eq`

> Over a field, if the kernel of the matrix x lies in the column space of the matrix y, then
> ye + bx = 1 for some matrices e and b.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, l, k\right)$ $y$, assuming $\mathord{\text{x.mulVecLin.ker}}$ is less than or equal to $\mathord{\text{y.mulVecLin.range}}$ (denoted by $h$), There exists parameter of type $\mathord{\text{Matrix}}\left(l, n, k\right)$ $e$, parameter of type $\mathord{\text{Matrix}}\left(n, m, k\right)$ $b$ such that $y \cdot e + b \cdot x$ equals $1$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{Matrix}}\left(n, l, k\right),\; h : \mathord{\text{x.mulVecLin.ker}} \le \mathord{\text{y.mulVecLin.range}}, \\
\exists\, e : \mathord{\text{Matrix}}\left(l, n, k\right),\;b : \mathord{\text{Matrix}}\left(n, m, k\right),\quad y \cdot e + b \cdot x = 1
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma exists_mul_add_mul_eq {y : Matrix n l k} (h : x.mulVecLin.ker ≤ y.mulVecLin.range) : ∃ (e :
  Matrix l n k) (b : Matrix n m k), y * e + b * x = 1
```

## `exists_mulVec_eq_of_annihilator`

> Let s, s' be sets of column indices. If every linear form l killing the columns of P in s
> and those of P' in s' has l(PX) = l(P'Y), then Px = P'y for some x equal to X off s and y
> equal to Y off s'.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 37)**

```lean
lemma exists_mulVec_eq_of_annihilator {F ι α} [Field F] [Fintype ι] [Fintype α] (P P' : Matrix ι α
  F) (s s' : Set α) X Y (H : ∀ l, (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ*
  P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) : ∃ x y, P *ᵥ x = P' *ᵥ y ∧ (∀ b ∉ s, x b = X b) ∧ ∀ b ∉ s', y b = Y b :=
  have ⟨(u, v), _⟩ : P *ᵥ X - P' *ᵥ Y ∈ map (P'.toLin'.coprod (-P).toLin') ((spanSubset F s').prod
    (spanSubset F s)) := Not.imp_symm exists_le_ker_of_notMem (by simp [(dotProductEquiv
    ..).surjective.forall, map_span_le, spanSubset, dotProduct_mulVec]; grind [vecMul_apply])
  ⟨v + X, u + Y, by simp_all [mem_spanSubset_iff]; grind⟩
```

## `intVectors`

> The R-module R^n of vectors in A^n with all entries in R.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 49)**

```lean
def intVectors n : Submodule R' (n → A) :=
    ⟨⟨⟨{v | ∀ i, v i ∈ R'}, by aesop⟩, by simp⟩, by simp_all [mul_mem, R'.smul_def]⟩
```

## `IsIntMatrix`

> All entries of the matrix M lie in R.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Subring}}\left(A\right)$ $R$, parameter $m$, $n$, parameter of type $\mathord{\text{Matrix}}\left(m, n, A\right)$ $M$, For any parameter $i$, $j$, $M\left(i, j\right)$ belongs to $R$.

$$
\begin{gathered}
\forall\, R : \mathord{\text{Subring}}\left(A\right),\; m, n,\; M : \mathord{\text{Matrix}}\left(m, n, A\right), \\
\forall\, i, j, \\
M\left(i, j\right) \in R
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
def IsIntMatrix (R : Subring A) {m n} (M : Matrix m n A) := ∀ i j, M i j ∈ R
```

## `submoduleIndex`

> The index of M ∩ M' in M', as additive groups (0 if infinite).

**Abbreviation**

Given parameter of type $\mathord{\text{Submodule}}\left(R, m \to A\right)$ $M$, $M'$, define $\mathord{\text{submoduleIndex}}\left(M, M'\right)$ as $\mathord{\text{M.toAddSubgroup.relIndex}}\left(\mathord{\text{M'.toAddSubgroup}}\right)$.

$$
\mathord{\text{submoduleIndex}}\left(M, M'\right) = \mathord{\text{M.toAddSubgroup.relIndex}}\left(\mathord{\text{M'.toAddSubgroup}}\right)
$$

**Lean declaration (line 56)**

```lean
noncomputable abbrev submoduleIndex (M M' : Submodule R (m → A)) :=
  M.toAddSubgroup.relIndex M'.toAddSubgroup
```

## `IsIntMatrix.add`

**Lemma**

if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds and $\mathord{\text{IsIntMatrix}}\left(R, N\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, M + N\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, N\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, M + N\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma IsIntMatrix.add : IsIntMatrix R M → IsIntMatrix R N → IsIntMatrix R (M + N)
```

## `IsIntMatrix.sub`

**Lemma**

if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds and $\mathord{\text{IsIntMatrix}}\left(R, N\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, M - N\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, N\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, M - N\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma IsIntMatrix.sub : IsIntMatrix R M → IsIntMatrix R N → IsIntMatrix R (M - N)
```

## `IsIntMatrix.smul`

**Lemma**

For any parameter $a$, if $a$ belongs to $R$ and $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, a \cdot M\right)$ holds.

$$
\begin{gathered}
\forall\, a, \\
a \in R\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, a \cdot M\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma IsIntMatrix.smul {a} : a ∈ R → IsIntMatrix R M → IsIntMatrix R (a • M)
```

## `IsIntMatrix.isInt_transpose`

**Lemma**

if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{Mᵀ}}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{Mᵀ}}\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma IsIntMatrix.isInt_transpose : IsIntMatrix R M → IsIntMatrix R Mᵀ
```

## `IsIntMatrix.one`

**Lemma**

$\mathord{@}\mathord{\text{IsIntMatrix}}\left(A, \mathord{\text{\_}}, R, n, n, 1\right)$ holds.

$$
\mathord{@}\mathord{\text{IsIntMatrix}}\left(A, \mathord{\text{\_}}, R, n, n, 1\right)
$$

**Lean declaration (line 69)**

```lean
lemma IsIntMatrix.one : @IsIntMatrix A _ R n n 1
```

## `Filling.mem_span_unit_iff`

This declaration is shown in the original Lean. Unsupported symbol ∙.

**Lean declaration (line 71)**

```lean
lemma Filling.mem_span_unit_iff {x} : x ∈ R ∙ g.1 ↔ g⁻¹ * x ∈ R := by aesop
```

## `IsIntMatrix.mulVec`

**Lemma**

For any parameter $v$, assuming $n$ is a finite type, if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds and $v$ belongs to $\mathord{\text{intVectors}}\left(R, n\right)$, then $M \cdot \mathord{\text{ᵥ}}\left(v\right)$ belongs to $\mathord{\text{intVectors}}\left(R, m\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(n\right)\right],\; v, \\
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
v \in \mathord{\text{intVectors}}\left(R, n\right)\;\Longrightarrow \\
M \cdot \mathord{\text{ᵥ}}\left(v\right) \in \mathord{\text{intVectors}}\left(R, m\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma IsIntMatrix.mulVec [Fintype n] {v} : IsIntMatrix R M → v ∈ intVectors R n →
  M *ᵥ v ∈ intVectors R m
```

## `IsIntMatrix.mul`

**Lemma**

For any parameter $N$, assuming $n$ is a finite type, if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds and $\mathord{@}\mathord{\text{IsIntMatrix}}\left(A, \mathord{\text{\_}}, R, n, l, N\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, M \cdot N\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(n\right)\right],\; N, \\
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{@}\mathord{\text{IsIntMatrix}}\left(A, \mathord{\text{\_}}, R, n, l, N\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, M \cdot N\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma IsIntMatrix.mul [Fintype n] {N} : IsIntMatrix R M → @IsIntMatrix A _ R n l N →
  IsIntMatrix R (M * N)
```

## `IsStarStable`

> The subring R is stable under the involution of A.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 80)**

```lean
class IsStarStable (R : Subring A) [StarRing A] where star_mem {a} : a ∈ R → star a ∈ R
```

## `IsAdelic`

> Properties of Ô ⊂ 𝔸_f abstracted to R ⊂ A: R is compact open, conjugation-stable, satisfies
> `IsValuationPair`, and contains i, τ, c with i² = −1, ī = −i, τ + τ̄ = 1, c̄c = −1.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 86)**

```lean
class IsAdelic [TopologicalSpace A] (R : outParam (Subring A)) extends IsStarStable R where
  exists_topology : @IsOpen A _ R ∧ @IsCompact A _ R
  isValuationPair : IsValuationPair R
  exists_skew_unit : ∃ i ∈ R, ∃ τ ∈ R, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1
  exists_norm_neg_one : ∃ c ∈ R, star c * c = -1
```

## `denomIndex`

> The denominator of a: the index [R : R ∩ a⁻¹R] in R of the additive group of the r ∈ R with
> ar ∈ R.

**Definition**

Given parameter $a$, define $\mathord{\text{denomIndex}}\left(a\right)$ as $\mathord{\text{R'.toAddSubgroup.comap}}\left(\mathord{\text{.mulLeft}}\left(a\right)\right).\mathord{\text{relIndex}}\left(\mathord{\text{R'.toAddSubgroup}}\right)$.

$$
\mathord{\text{denomIndex}}\left(a\right) = \mathord{\text{R'.toAddSubgroup.comap}}\left(\mathord{\text{.mulLeft}}\left(a\right)\right).\mathord{\text{relIndex}}\left(\mathord{\text{R'.toAddSubgroup}}\right)
$$

**Lean declaration (line 94)**

```lean
noncomputable def denomIndex a := (R'.toAddSubgroup.comap (.mulLeft a)).relIndex R'.toAddSubgroup
```

## `colLattice`

> The R-module spanned by the columns of M.

**Definition**

define $\mathord{\text{colLattice}}$ as $\mathord{\text{intVectors}}\,\ldots.\mathord{\text{map}}\left(\mathord{\text{M.mulVecLin.restrictScalars}}\left(R'\right)\right)$.

$$
\mathord{\text{colLattice}} = \mathord{\text{intVectors}}\,\ldots.\mathord{\text{map}}\left(\mathord{\text{M.mulVecLin.restrictScalars}}\left(R'\right)\right)
$$

**Lean declaration (line 97)**

```lean
def colLattice := (intVectors ..).map (M.mulVecLin.restrictScalars R')
```

## `preimageLattice`

> The R-module of vectors v over A such that Mv has entries in R.

**Definition**

define $\mathord{\text{preimageLattice}}$ as $\mathord{\text{intVectors}}\,\ldots.\mathord{\text{comap}}\left(\mathord{\text{M.mulVecLin.restrictScalars}}\left(R'\right)\right)$.

$$
\mathord{\text{preimageLattice}} = \mathord{\text{intVectors}}\,\ldots.\mathord{\text{comap}}\left(\mathord{\text{M.mulVecLin.restrictScalars}}\left(R'\right)\right)
$$

**Lean declaration (line 100)**

```lean
def preimageLattice := (intVectors ..).comap (M.mulVecLin.restrictScalars R')
```

## `unitaryLevel`

> The subgroup of the unitary group U(J) over A of elements lying in GL_n(R) and congruent to
> 1 modulo g.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 104)**

```lean
noncomputable def unitaryLevel (g : Aˣ) J :=
  ((congruenceGL (R' ∙ ↑g) id).subgroupOf (U J)).copy {k | k.1 ∈ intGL n R' ∧
  IsIntMatrix R' (g⁻¹ • (k.1.1 - 1))} (by simp [congruenceGL, ↓Filling.mem_span_unit_iff]; rfl)
```

## `IsUnimodular`

> The property of a square matrix T over A that it is hermitian and lies in GL_n(R).

**Definition of the proposition**

For any parameter $T$, $\mathord{\text{Tᴴ}}$ equals $T$ and (There exists parameter $u$ such that $u$ belongs to $\mathord{\text{intGL}}\left(n, R'\right)$ and $\mathord{\text{u.1}}$ equals $T$).

$$
\begin{gathered}
\forall\, T, \\
\mathord{\text{Tᴴ}} = T \land \left(\exists\, u,\quad u \in \mathord{\text{intGL}}\left(n, R'\right) \land \mathord{\text{u.1}} = T\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
def IsUnimodular T := Tᴴ = T ∧ ∃ u ∈ intGL n R', u.1 = T
```

## `IsHermUnit`

> The matrix J is hermitian and invertible.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 112)**

```lean
class IsHermUnit (J : Matrix n n A) where (conjTranspose_eq : Jᴴ = J) (isUnit : IsUnit J)
```

## Lean context

```lean
open Matrix Pi Submodule

variable {k l m n} [Field k] [Fintype l] [Fintype m] [Fintype n] {x : Matrix m n k}

omit [Fintype l] [Fintype m] in

variable {A} [CommRing A] {R : Subring A} {l : _} {m n : Type*} {M N : Matrix m n A}
  (R' : Subring A) {g : Aˣ}

attribute [local simp] IsIntMatrix mulVec_eq_sum Matrix.mul_apply mul_mem intVectors sum_mem

variable {m n : Type*} (M : Matrix m n A) [Fintype n] [StarRing A]
```
