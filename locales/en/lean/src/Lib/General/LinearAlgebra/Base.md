# Mathematical notes on `Base.lean`

Source file `src/Lib/General/LinearAlgebra/Base.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> This file: Instance priorities, shortcut instances, simp set-up; Mathlib matrix lemmas restated with
> classical decidability.

## `IsVoid`

> The proposition that α is empty, that is, has no elements; a synonym for `IsEmpty α`.

**Definition**

define $\mathord{\text{IsVoid}}$ as $\mathord{\text{IsEmpty}}$.

$$
\mathord{\text{IsVoid}} = \mathord{\text{IsEmpty}}
$$

**Lean declaration (line 9)**

```lean
def IsVoid := IsEmpty
```

## `isEmpty_iff_isVoid`

**Lemma**

For any parameter $\alpha$, $\mathord{\text{IsEmpty}}\left(\alpha\right)$ holds if and only if $\mathord{\text{IsVoid}}\left(\alpha\right)$ holds.

$$
\begin{gathered}
\forall\, \alpha, \\
\mathord{\text{IsEmpty}}\left(\alpha\right) \iff \mathord{\text{IsVoid}}\left(\alpha\right)
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
@[simp 1001] lemma isEmpty_iff_isVoid α : IsEmpty α ↔ IsVoid α
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SecondCountableTopology}}\left(\mathbb{C}\right)$.

$$
\mathord{\text{SecondCountableTopology}}\left(\mathbb{C}\right)
$$

**Lean declaration (line 50)**

```lean
instance : SecondCountableTopology ℂ
```

## `Instance 2`

**Typeclass instance**

Given parameter $n$, $n$ is a finite type, provide an instance of $\mathord{\text{BorelSpace}}\left(n \to \mathbb{C}\right)$.

$$
\mathord{\text{BorelSpace}}\left(n \to \mathbb{C}\right)
$$

**Lean declaration (line 51)**

```lean
instance {n} [Fintype n] : BorelSpace (n → ℂ)
```

## `Instance 3`

**Typeclass instance**

Given parameter $n$, $n$ is a finite type, provide an instance of $\mathord{\text{SecondCountableTopology}}\left(n \to \mathbb{C}\right)$.

$$
\mathord{\text{SecondCountableTopology}}\left(n \to \mathbb{C}\right)
$$

**Lean declaration (line 52)**

```lean
instance {n} [Fintype n] : SecondCountableTopology (n → ℂ)
```

## `Instance 4`

**Typeclass instance**

Given parameter $n$, $R$, $R$ is a ring, $n$ is a finite type, an instance of $\mathord{\text{DecidableEq}}\left(n\right)$ is available, provide an instance of $\mathord{\text{Lean.Grind.IsCharP}}\left(\mathord{\text{Matrix}}\left(n, n, R\right), \mathord{\text{ringChar}}\left(\mathord{\text{Matrix}}\left(n, n, R\right)\right)\right)$.

$$
\mathord{\text{Lean.Grind.IsCharP}}\left(\mathord{\text{Matrix}}\left(n, n, R\right), \mathord{\text{ringChar}}\left(\mathord{\text{Matrix}}\left(n, n, R\right)\right)\right)
$$

**Lean declaration (line 53)**

```lean
instance {n R} [Ring R] [Fintype n] [DecidableEq n] :
  Lean.Grind.IsCharP (Matrix n n R) (ringChar (Matrix n n R))
```

## `SubmoduleElem`

> The type of elements of a submodule S of a module M over a semiring A.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 57)**

```lean
abbrev SubmoduleElem (S : Submodule A M) := ↥S
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeSort}}\left(\mathord{\text{Submodule}}\left(A, M\right), \mathord{\text{Type}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{CoeSort}}\left(\mathord{\text{Submodule}}\left(A, M\right), \mathord{\text{Type}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 58)**

```lean
instance : CoeSort (Submodule A M) (Type _)
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{MulOneClass}}\left(H\right)$.

$$
\mathord{\text{MulOneClass}}\left(H\right)
$$

**Lean declaration (line 59)**

```lean
@[to_additive] instance : MulOneClass H
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{Monoid}}\left(H\right)$.

$$
\mathord{\text{Monoid}}\left(H\right)
$$

**Lean declaration (line 60)**

```lean
@[to_additive] instance : Monoid H
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{DivisionMonoid}}\left(H\right)$.

$$
\mathord{\text{DivisionMonoid}}\left(H\right)
$$

**Lean declaration (line 61)**

```lean
@[to_additive] instance : DivisionMonoid H
```

## `diagonal_classical`

**Lemma**

For any parameter $i$, parameter $d$, assuming an instance of $\mathord{\text{Zero}}\left(R\right)$ is available, $\mathord{@}\mathord{\text{diagonal}}\left(n, R, i, \mathord{\text{\_}}, d\right)$ equals $\mathord{\text{diagonal}}\left(d\right)$.

$$
\begin{gathered}
\forall\, i,\; \left[\mathord{\text{Zero}}\left(R\right)\right],\; d, \\
\mathord{@}\mathord{\text{diagonal}}\left(n, R, i, \mathord{\text{\_}}, d\right) = \mathord{\text{diagonal}}\left(d\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
@[simp] lemma diagonal_classical {i} [Zero R] d : @diagonal n R i _ d = diagonal d
```

## `one_classical`

**Lemma**

For any parameter $i$, assuming an instance of $\mathord{\text{Zero}}\left(R\right)$ is available and an instance of $\mathord{\text{One}}\left(R\right)$ is available, $\mathord{@}\mathord{\text{OfNat.ofNat}}\left(\mathord{\text{\_}}, 1, \mathord{@}\mathord{\text{One.toOfNat1}}\left(\mathord{\text{\_}}, \mathord{@}\mathord{\text{one}}\left(n, R, i, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, i,\; \left[\mathord{\text{Zero}}\left(R\right)\right],\; \left[\mathord{\text{One}}\left(R\right)\right], \\
\mathord{@}\mathord{\text{OfNat.ofNat}}\left(\mathord{\text{\_}}, 1, \mathord{@}\mathord{\text{One.toOfNat1}}\left(\mathord{\text{\_}}, \mathord{@}\mathord{\text{one}}\left(n, R, i, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
@[simp] lemma one_classical {i} [Zero R] [One R] :
  @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@one n R i _ _)) = 1
```

## `fromBlocks_one'`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 116)**

```lean
@[simp] lemma fromBlocks_one' [Zero R] [One R] :
  fromBlocks 1 0 0 1 = (1 : Matrix (m ⊕ n) (m ⊕ n) R) := by simp [← ext_iff, one_apply]
```

## `det_classical`

**Lemma**

For any parameter $i$, $\mathord{@}\mathord{\text{det}}\left(m, i, \mathord{\text{\_}}, R, \mathord{\text{\_}}, A\right)$ equals $\mathord{\text{A.det}}$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{@}\mathord{\text{det}}\left(m, i, \mathord{\text{\_}}, R, \mathord{\text{\_}}, A\right) = \mathord{\text{A.det}}
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
@[simp] lemma det_classical {i} : @det m i _ R _ A = A.det
```

## `det_fromBlocks_zero₁₂'`

**Lemma**

For any parameter $C$, $\mathord{\text{fromBlocks}}\left(A, 0, C, D\right).\mathord{\text{det}}$ equals $\mathord{\text{A.det}} \cdot \mathord{\text{D.det}}$.

$$
\begin{gathered}
\forall\, C, \\
\mathord{\text{fromBlocks}}\left(A, 0, C, D\right).\mathord{\text{det}} = \mathord{\text{A.det}} \cdot \mathord{\text{D.det}}
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
@[simp] lemma det_fromBlocks_zero₁₂' C : (fromBlocks A 0 C D).det = A.det * D.det
```

## `det_fromBlocks_zero₂₁'`

**Lemma**

For any parameter $B$, $\mathord{\text{fromBlocks}}\left(A, B, 0, D\right).\mathord{\text{det}}$ equals $\mathord{\text{A.det}} \cdot \mathord{\text{D.det}}$.

$$
\begin{gathered}
\forall\, B, \\
\mathord{\text{fromBlocks}}\left(A, B, 0, D\right).\mathord{\text{det}} = \mathord{\text{A.det}} \cdot \mathord{\text{D.det}}
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
@[simp] lemma det_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).det = A.det * D.det
```

## `det_fromBlocks_one₁₁'`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(m, n, R\right)$ $B$, parameter $C$, $\mathord{\text{fromBlocks}}\left(1, B, C, D\right).\mathord{\text{det}}$ equals $\left(D - C \cdot B\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, B : \mathord{\text{Matrix}}\left(m, n, R\right),\; C, \\
\mathord{\text{fromBlocks}}\left(1, B, C, D\right).\mathord{\text{det}} = \left(D - C \cdot B\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
@[simp] lemma det_fromBlocks_one₁₁' (B : Matrix m n R) C : (fromBlocks 1 B C D).det =
  (D - C * B).det
```

## `det_fromBlocks_one₂₂'`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(m, n, R\right)$ $B$, parameter $C$, $\mathord{\text{fromBlocks}}\left(A, B, C, 1\right).\mathord{\text{det}}$ equals $\left(A - B \cdot C\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, B : \mathord{\text{Matrix}}\left(m, n, R\right),\; C, \\
\mathord{\text{fromBlocks}}\left(A, B, C, 1\right).\mathord{\text{det}} = \left(A - B \cdot C\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 126)**

```lean
@[simp] lemma det_fromBlocks_one₂₂' (B : Matrix m n R) C : (fromBlocks A B C 1).det =
  (A - B * C).det
```

## `charpoly_fromBlocks_zero₂₁'`

**Lemma**

For any parameter $B$, $\mathord{\text{fromBlocks}}\left(A, B, 0, D\right).\mathord{\text{charpoly}}$ equals $\mathord{\text{A.charpoly}} \cdot \mathord{\text{D.charpoly}}$.

$$
\begin{gathered}
\forall\, B, \\
\mathord{\text{fromBlocks}}\left(A, B, 0, D\right).\mathord{\text{charpoly}} = \mathord{\text{A.charpoly}} \cdot \mathord{\text{D.charpoly}}
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
@[simp] lemma charpoly_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).charpoly =
  A.charpoly * D.charpoly
```

## `inv_fromBlocks_zero₂₁_of_isUnit_iff'`

**Lemma**

For any parameter $B$, assuming $\mathord{\text{IsUnit}}\left(A\right)$ holds if and only if $\mathord{\text{IsUnit}}\left(D\right)$ holds (denoted by $h$), $\mathord{\text{fromBlocks}}\left(A, B, 0, D\right)^{-1}$ equals $\mathord{\text{fromBlocks}}\left(A^{-1}, -\left(A^{-1} \cdot B \cdot D^{-1}\right), 0, D^{-1}\right)$.

$$
\begin{gathered}
\forall\, B,\; h : \mathord{\text{IsUnit}}\left(A\right) \iff \mathord{\text{IsUnit}}\left(D\right), \\
\mathord{\text{fromBlocks}}\left(A, B, 0, D\right)^{-1} = \mathord{\text{fromBlocks}}\left(A^{-1}, -\left(A^{-1} \cdot B \cdot D^{-1}\right), 0, D^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma inv_fromBlocks_zero₂₁_of_isUnit_iff' B (h : IsUnit A ↔ IsUnit D) : (fromBlocks A B 0 D)⁻¹ =
  fromBlocks A⁻¹ (-(A⁻¹ * B * D⁻¹)) 0 D⁻¹
```

## `det_kronecker'`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 132)**

```lean
lemma det_kronecker' : (A ⊗ₖ D).det = A.det ^ Fintype.card n * D.det ^ Fintype.card m := by
  convert A.det_kronecker D
```

## `twoBlockTriangular_det₀`

**Lemma**

For any parameter $p$, assuming an instance of $\mathord{\text{DecidablePred}}\left(p\right)$ is available and For any parameter $i$, if it is not the case that $p\left(i\right)$ holds, then For any parameter $j$, if $p\left(j\right)$ holds, then $A\left(i, j\right)$ equals $0$ (denoted by $h$), $\mathord{\text{A.det}}$ equals $\mathord{\text{A.toSquareBlockProp}}\left(p\right).\mathord{\text{det}} \cdot \left(\mathord{\text{A.toSquareBlockProp}}\left(\left(\neg p\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{DecidablePred}}\left(p\right)\right],\; h : \forall\, i,\quad \neg p\left(i\right) \Longrightarrow \left(\forall\, j,\quad p\left(j\right) \Longrightarrow A\left(i, j\right) = 0\right), \\
\mathord{\text{A.det}} = \mathord{\text{A.toSquareBlockProp}}\left(p\right).\mathord{\text{det}} \cdot \left(\mathord{\text{A.toSquareBlockProp}}\left(\left(\neg p\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma twoBlockTriangular_det₀ p [DecidablePred p] (h : ∀ i, ¬p i → ∀ j, p j → A i j = 0) :
    A.det = (A.toSquareBlockProp p).det * (A.toSquareBlockProp (¬p ·)).det
```

## `isUnit_fromBlocks_zero₂₁'`

**Lemma**

For any parameter $B$, $\mathord{\text{IsUnit}}\left(\mathord{\text{fromBlocks}}\left(A, B, 0, D\right)\right)$ holds if and only if ($\mathord{\text{IsUnit}}\left(A\right)$ holds and $\mathord{\text{IsUnit}}\left(D\right)$ holds).

$$
\begin{gathered}
\forall\, B, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{fromBlocks}}\left(A, B, 0, D\right)\right) \iff \mathord{\text{IsUnit}}\left(A\right) \land \mathord{\text{IsUnit}}\left(D\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
@[simp] lemma isUnit_fromBlocks_zero₂₁' {B} : IsUnit (fromBlocks A B 0 D) ↔ IsUnit A ∧ IsUnit D
```

## `isUnit_fromBlocks_zero₁₂'`

**Lemma**

For any parameter $C$, $\mathord{\text{IsUnit}}\left(\mathord{\text{fromBlocks}}\left(A, 0, C, D\right)\right)$ holds if and only if ($\mathord{\text{IsUnit}}\left(A\right)$ holds and $\mathord{\text{IsUnit}}\left(D\right)$ holds).

$$
\begin{gathered}
\forall\, C, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{fromBlocks}}\left(A, 0, C, D\right)\right) \iff \mathord{\text{IsUnit}}\left(A\right) \land \mathord{\text{IsUnit}}\left(D\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
@[simp] lemma isUnit_fromBlocks_zero₁₂' {C} : IsUnit (fromBlocks A 0 C D) ↔ IsUnit A ∧ IsUnit D
```

## `det_succ_row'`

**Lemma**

For any parameter $i$, $\mathord{\text{A.det}}$ equals $\sum_{j} \left(-1\right)^{\mathord{\text{i.1}} + \mathord{\text{j.1}}} \cdot A\left(i, j\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{i.succAbove}}, \mathord{\text{j.succAbove}}\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{A.det}} = \sum_{j} \left(-1\right)^{\mathord{\text{i.1}} + \mathord{\text{j.1}}} \cdot A\left(i, j\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{i.succAbove}}, \mathord{\text{j.succAbove}}\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma det_succ_row' i : A.det = ∑ j, (-1) ^ (i.1 + j.1) * A i j *
  (A.submatrix i.succAbove j.succAbove).det
```

## `det_succ_column'`

**Lemma**

For any parameter $j$, $\mathord{\text{A.det}}$ equals $\sum_{i} \left(-1\right)^{\mathord{\text{i.1}} + \mathord{\text{j.1}}} \cdot A\left(i, j\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{i.succAbove}}, \mathord{\text{j.succAbove}}\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{A.det}} = \sum_{i} \left(-1\right)^{\mathord{\text{i.1}} + \mathord{\text{j.1}}} \cdot A\left(i, j\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{i.succAbove}}, \mathord{\text{j.succAbove}}\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma det_succ_column' j : A.det = ∑ i, (-1) ^ (i.1 + j.1) * A i j *
  (A.submatrix i.succAbove j.succAbove).det
```

## `det_succ_row_zero'`

**Lemma**

$\mathord{\text{A.det}}$ equals $\sum_{j} \left(-1\right)^{\mathord{\text{j.1}}} \cdot A\left(0, j\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{.succ}}, \mathord{\text{j.succAbove}}\right).\mathord{\text{det}}$.

$$
\mathord{\text{A.det}} = \sum_{j} \left(-1\right)^{\mathord{\text{j.1}}} \cdot A\left(0, j\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{.succ}}, \mathord{\text{j.succAbove}}\right).\mathord{\text{det}}
$$

**Lean declaration (line 147)**

```lean
lemma det_succ_row_zero' : A.det = ∑ j, (-1) ^ j.1 * A 0 j *
  (A.submatrix .succ j.succAbove).det
```

## `det_succ_column_zero'`

**Lemma**

$\mathord{\text{A.det}}$ equals $\sum_{i} \left(-1\right)^{\mathord{\text{i.1}}} \cdot A\left(i, 0\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{i.succAbove}}, \mathord{\text{.succ}}\right).\mathord{\text{det}}$.

$$
\mathord{\text{A.det}} = \sum_{i} \left(-1\right)^{\mathord{\text{i.1}}} \cdot A\left(i, 0\right) \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{i.succAbove}}, \mathord{\text{.succ}}\right).\mathord{\text{det}}
$$

**Lean declaration (line 149)**

```lean
lemma det_succ_column_zero' : A.det = ∑ i, (-1) ^ i.1 * A i 0 *
  (A.submatrix i.succAbove .succ).det
```

## `adjugate_fin_succ_eq_det_submatrix'`

**Lemma**

For any parameter $i$, $j$, $\mathord{\text{A.adjugate}}\left(i, j\right)$ equals $\left(-1\right)^{\mathord{\text{j.1}} + i} \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{j.succAbove}}, \mathord{\text{i.succAbove}}\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, i, j, \\
\mathord{\text{A.adjugate}}\left(i, j\right) = \left(-1\right)^{\mathord{\text{j.1}} + i} \cdot \mathord{\text{A.submatrix}}\left(\mathord{\text{j.succAbove}}, \mathord{\text{i.succAbove}}\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma adjugate_fin_succ_eq_det_submatrix' i j : A.adjugate i j = (-1) ^ (j.1 + i) * (A.submatrix
  j.succAbove i.succAbove).det
```

## `det_vandermonde_ne_zero_iff'`

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(k\right) \to R$ $v$, assuming an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available, $\mathord{\text{vandermonde}}\left(v\right).\mathord{\text{det}}$ does not equal $0$ if and only if $\mathord{\text{v.Injective}}$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; v : \mathord{\text{Fin}}\left(k\right) \to R, \\
\mathord{\text{vandermonde}}\left(v\right).\mathord{\text{det}} \ne 0 \iff \mathord{\text{v.Injective}}
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma det_vandermonde_ne_zero_iff' [IsDomain R] {v : Fin k → R} : (vandermonde v).det ≠ 0 ↔
  v.Injective
```

## Lean context

```lean
attribute [instance 20] MonTypeEquivalenceMon.monMonoid
  CommMonTypeEquivalenceCommMon.commMonCommMonoid GrpTypeEquivalenceGrp.grpGroup
  IsPurelyInseparable.isIntegral NonUnitalNonAssocSemiring.toAddCommMonoid
  IsDedekindDomain.toIsDomain SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instMonoid
  SetLike.GradeZero.instSemiring SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing
  SetLike.GradeZero.instCommMonoid MulSemiringAction.toDistribMulAction AddQuantale.instAddLeftMono
  AddQuantale.instAddRightMono LieAdmissibleAlgebra.toModule RightPreLieAlgebra.toModule
  LeftPreLieAlgebra.toModule LieAlgebra.toModule LieRing.toAddCommGroup
  Action.FintypeCat.instMulActionObjFiniteOf NonarchimedeanRing.toIsTopologicalRing
  NonarchimedeanAddGroup.toIsTopologicalAddGroup LieRinehartAlgebra.toIsScalarTower
  GroupConeClass.toSubmonoidClass IsAffineAddMonoid.toHasUniqueDiv IsAffineAddMonoid.toIsAddFG
  instNontrivialOfCharZero MeasureTheory.instSFiniteOfCountable
  CategoryTheory.Limits.instHasProductsOfShapeOfHasCountableProductsOfCountable
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable
  Torsor.toMulAction GradedMonoid.GradeZero.smul Prod.distribMulAction Prod.instStarModule
  PerfectField.ofFinite littleWedderburn BooleanRing.toRing BooleanRing.toCommRing
  FunLike.toDecidableEq
  Module.free_of_finite_type_torsion_free' IsOrderedCancelAddMonoid.toIsCancelAdd
  instIsLeftCancelAddOfAddLeftReflectLE instSMulZeroClass NonUnitalAlgSemiHomClass.toMulHomClass
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass CoalgHomClass.toSemilinearMapClass
  RingHomClass.toLinearMapClassNNRat RingHomClass.toLinearMapClassRat
  SemilinearMapClass.toAddHomClass CentroidHomClass.toAddMonoidHomClass BialgHomClass.toAlgHomClass
  MonoidWithZeroHomClass.toZeroHomClass Function.locallyCompactSpace IsAlgClosure.isAlgebraic
  IsPurelyInseparable.normal Quantale.instMulRightMono Quantale.instMulLeftMono
  NonUnitalNonAssocRing.toAddCommGroup CategoryTheory.CountableCategory.countableObj
  CStarAlgebra.instPosPart AddCommMonoidWithOne.toAddCommMonoid BialgHomClass.toMonoidHomClass
  ProperSMul.toContinuousSMul LieAdmissibleRing.toNonUnitalNonAssocRing
  IsValuativeTopology.instIsTopologicalAddGroup SemilinearIsometryClass.toSemilinearMapClass
  AlexandrovDiscrete.toLocallyCompactSpace Valuation.HasExtension.instIsScalarTower_valuationSubring
  OreLocalization.instDistribMulActionOfIsScalarTower Pi.starRing'
  CompletePartialOrder.toPartialOrder Valued.toUniformSpace TotallySeparatedSpace.t2Space
  Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT Prod.continuousSMul Prod.isCentralScalar
  Prod.distribSMul Prod.smulZeroClass Prod.continuousConstSMul
  IsSemitopologicalSemiring.toContinuousAdd IsSemitopologicalSemiring.toSeparatelyContinuousMul
  CategoryTheory.Limits.hasColimitsOfShape_discrete Algebra.IsAlgebraic.isIntegral

attribute [instance 1100] MonoidHomClass.toMulHomClass RingHomClass.toAddMonoidHomClass

attribute [instance 900] DivisionRing.toRing AddMonoidWithOne.toAddMonoid AddGroupWithOne.toAddGroup

attribute [instance high] Pi.locallyCompactSpace_of_finite Pi.borelSpace
  AddEquivClass.instAddMonoidHomClass secondCountableTopologyEither_of_left

variable {G A M} [Group G] (H : Subgroup G) [Semiring A] [AddCommMonoid M] [Module A M]

attribute [instance low] Classical.propDecidable

attribute [instance 101] Classical.decEq

attribute [instance 20] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit FinEnum.decEq
  instDecidableEqFin instDecidableEqSigma Sigma.instDecidableEqSigma Subtype.instDecidableEq
  instDecidableEqEmpty Fintype.decidablePiFintype LinearOrder.toDecidableEq ZMod.decidableEq
  Matrix.decidableEq
scoped[Calc] attribute [instance] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  instDecidableEqFin Sigma.instDecidableEqSigma Subtype.instDecidableEq Fintype.decidablePiFintype
  ZMod.decidableEq
scoped[Fint] attribute [instance low] Fintype.ofFinite

set_option warning.simp.varHead false in

attribute [simp ←, simp] Matrix.conjTranspose_eq_transpose_of_trivial MonoidHom.CompTriple.comp_eq
  LinearMap.identityMapOfZeroModuleIsZero LowerAdjoint.closure_le_closed_iff_le smul_left_cancel_iff
  PartialOrder.mkOfAddGroupCone_le_iff mul_cancel_left_mem_nonZeroDivisors IsAddKleinFour.card_four'
  MeasureTheory.lintegral_of_isEmpty PartialOrder.mkOfGroupCone_le_iff Nat.card_eq_zero_of_infinite
  IsRegular.smul_eq_zero_iff_right
  Unitary.star_mul_self_of_mem Representation.isTrivial_def inv_mul_cancel_of_invertible bot_eq_one'
  EmbeddingLike.map_eq_one_iff Submodule.smul_coe_torsionBy Valuation.IsUniformizer.val star_trivial
  SetLike.GradeZero.coe_ofNat Associates.coe_unit_eq_one inv_mul_cancel_comm_assoc nsmul_eq_zero_iff
  SetLike.GradeZero.coe_mul RingHomCompTriple.comp_eq Finset.Ioc_eq_empty_of_le Finset.univ_eq_empty
  IsRegular.smul_right_inj IsAddKleinFour.card_four RootPairing.indexNeg_neg BooleanRing.mul_add_mul
  Submodule.smul_mem_iff' IsKleinFour.card_four' Nat.sub_eq_zero_of_le IsUnit.inv_mul_cancel
  IsUnit.mul_inv_cancel GroupWithZero.dvd_iff Ring.inverse_non_unit ciSup_of_not_bddAbove tsum_empty
  inv_mul_cancel_comm mul_inv_cancel_comm Set.iInter_of_empty CharP.cast_eq_zero IsEmpty.exists_iff
  IsMin.finsetIio_eq Set.Icc_eq_empty RCLike.star_def map_one_eq_zero inf_of_le_right inf_of_le_left
  FunLike.coe_mul Nat.card_unique map_inv_eq_map map_neg_eq_map nhds_discrete smul_left_inj norm_map
  RKHS.coe_smul tsum_comp_neg Nat.sub_self conj_trivial bot_eq_zero'

attribute [simp] ZMod.natCast_self Finset.prod_mul_distrib Finset.sum_add_distrib
  MeasureTheory.integral_const_mul Matrix.mulVec_diagonal Matrix.mul_inv_rev
  MeasureTheory.integral_mul_const Ideal.map_span Complex.norm_exp Set.range_subset_iff
  Nat.factorial_ne_zero finrank_real_of_complex Subgroup.mem_subgroupOf Matrix.sub_mulVec
  Matrix.add_mulVec Matrix.blockTriangular_diagonal Matrix.mulVec_smul Matrix.smul_mulVec
  Module.finrank_pi_fintype Matrix.mulVec_add Pi.single_apply sub_eq_zero
  Subgroup.index_ne_zero_of_finite
-- directions of library equivalences, for dot notation; the adjoint of a matrix
alias ⟨_, Function.Injective.of_ker⟩ := injective_iff_map_eq_zero
alias ⟨_, Function.Bijective.of_existsUnique⟩ := Function.bijective_iff_existsUnique
alias ⟨IsCompact.compactSpace, _⟩ := isCompact_iff_compactSpace
alias ⟨_, Continuous.of_at⟩ := continuous_iff_continuousAt
alias ⟨_, Filter.Eventually.all⟩ := Filter.eventually_all
alias ⟨_, CharP.of_eq_zero⟩ := CharP.charP_iff_prime_eq_zero

open Matrix in lemma star_mulVec_dotProduct {m n} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m
  n A) x y : star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by rw [star_mulVec, dotProduct_mulVec]

attribute [simp ←, simp] Matrix.fromBlocks_one

open Matrix Kronecker

variable {m n R : Type*}

variable [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (D : Matrix n n R)

variable {A D}

variable {k : ℕ} (A : Matrix (Fin k.succ) (Fin k.succ) R)
```
