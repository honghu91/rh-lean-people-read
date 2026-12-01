# Mathematical notes on `LabelIdempotents.lean`

Source file `src/Lib/LocalGL/Green/LabelIdempotents.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Twisting a Green character by a determinant character scales the label's roots. Label
> idempotents are orthogonal projections; they kill twisted sums over hyperplane-fixing elements.

## `scaleRootsEquiv`

> For nonzero a in k, the multiplicative bijection of k[X] to itself scaling the roots of a
> polynomial by a, with inverse scaling by a⁻¹.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 13)**

```lean
noncomputable def scaleRootsEquiv {k} [Field k] (a : kˣ) : k[X] ≃* k[X] := by
  use! (·.scaleRoots a), (·.scaleRoots a⁻¹) <;>
    simp_intro _ [← scaleRoots_mul, mul_scaleRoots_of_noZeroDivisors]
```

## `IsLabel.scaleRoots`

**Lemma**

For any parameter of type $\mathord{\text{kˣ}}$ $a$, parameter of type $\mathord{\text{IsLabel}}\left(r, c\right)$ $\mathord{\text{hc}}$, $\mathord{\text{IsLabel}}\left(r, \mathord{\text{c.scaleRoots}}\left(a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a : \mathord{\text{kˣ}},\; \mathord{\text{hc}} : \mathord{\text{IsLabel}}\left(r, c\right), \\
\mathord{\text{IsLabel}}\left(r, \mathord{\text{c.scaleRoots}}\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma IsLabel.scaleRoots (a : kˣ) (hc : IsLabel r c) :
    IsLabel r (c.scaleRoots a)
```

## `frobenius_conj_pow_injOn`

> Let q = |k| ≡ 1 mod 9, r = 3^{e+1}, ξ a primitive (q^r − 1)-th root of unity and l prime.
> Then ξ^{l^a} has r distinct conjugates: its q^i-th powers, 0 ≤ i < r, are distinct.

**Lemma**

For any parameter of type $K$ $\xi$, parameter $e$, $l$, parameter $a$, parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(\xi, \mathord{\text{.card}}\left(k\right)^{3^{e + 1}} - 1\right)$ $h$, parameter of type $\mathord{\text{Nat.Prime}}\left(l\right)$ $\mathord{\text{hl}}$, assuming $9$ divides $\mathord{\text{.card}}\left(k\right) - 1$ (denoted by $\mathord{\text{h3}}$), $\mathord{\text{Set.Iio}}\left(3^{e + 1}\right).\mathord{\text{InjOn}}\left(\left(\left(\xi^{l^{a}}\right)^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \xi : K,\; e, l,\; a,\; \mathord{\text{h3}} : 9 \mid \mathord{\text{.card}}\left(k\right) - 1,\; h : \mathord{\text{IsPrimitiveRoot}}\left(\xi, \mathord{\text{.card}}\left(k\right)^{3^{e + 1}} - 1\right),\; \mathord{\text{hl}} : \mathord{\text{Nat.Prime}}\left(l\right), \\
\mathord{\text{Set.Iio}}\left(3^{e + 1}\right).\mathord{\text{InjOn}}\left(\left(\left(\xi^{l^{a}}\right)^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma frobenius_conj_pow_injOn {ξ : K} {e l} a (h3 : 9 ∣ .card k - 1) (h :
  IsPrimitiveRoot ξ (.card k ^ 3 ^ (e +
  1) - 1)) (hl : Nat.Prime l) : (Set.Iio (3 ^ (e + 1))).InjOn ((ξ ^ l ^ a) ^ .card k ^ ·)
```

## `labelChar_mul_det`

> For T injective, a label c (of any degree r, not tied to n) and a multiplicative character χ of
> k, Ξ_c(g)·χ(det g) = Ξ_{c'}(g) on GL_n(k), where the roots of c' are x_χ times those of c.

**Lemma**

For any parameter $n$, parameter $T$, parameter of type $\mathord{\text{IsLabel}}\left(r, c\right)$ $\mathord{\text{hc}}$, parameter $\chi$, parameter of type $\mathord{\text{GL}}\left(n, k\right)$ $g$, assuming an instance of $\mathord{\text{Algebra}}\left(k, K\right)$ is available and $n$ is a finite type and an instance of $\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)$ is available, $\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{evalGL}}\left(g\right) \cdot \chi\left(\mathord{\text{g.1.det}}\right)$ equals $\mathord{\text{labelChar}}\left(T, \mathord{\text{c.scaleRoots}}\left(\mathord{\text{charName}}\left(T, \chi\right)\right)\right).\mathord{\text{evalGL}}\left(g\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(k, K\right)\right],\; n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; T,\; \left[\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)\right],\; \mathord{\text{hc}} : \mathord{\text{IsLabel}}\left(r, c\right),\; \chi,\; g : \mathord{\text{GL}}\left(n, k\right), \\
\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{evalGL}}\left(g\right) \cdot \chi\left(\mathord{\text{g.1.det}}\right) = \mathord{\text{labelChar}}\left(T, \mathord{\text{c.scaleRoots}}\left(\mathord{\text{charName}}\left(T, \chi\right)\right)\right).\mathord{\text{evalGL}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma labelChar_mul_det [Algebra k K] {n} [Fintype n] {T} [IsFaithfulMulChar K T] (hc :
  IsLabel r c) χ (g : GL n k) :
  (labelChar T c).evalGL g * χ g.1.det = (labelChar T (c.scaleRoots (charName T χ))).evalGL g
```

## `labelIdem_orthogonal`

**Lemma**

$\mathord{\text{OrthogonalIdempotents}}\left(\mathord{\text{labelIdem}}\left(\left(k := k\right), n\right)\right)$ holds.

$$
\mathord{\text{OrthogonalIdempotents}}\left(\mathord{\text{labelIdem}}\left(\left(k := k\right), n\right)\right)
$$

**Lean declaration (line 66)**

```lean
lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n)
```

## `reflectionSum_mul_labelIdem`

> For any polynomial c, if the element x_χ naming χ is not a root of c, and l ≠ 0, then e_c kills
> the sum of χ(det h)⁻¹ h over the invertible h = 1 + u lᵀ.

**Lemma**

For any parameter of type $\mathord{\text{Polynomial}}\left(k\right)$ $c$, parameter $\chi$, parameter $l$, assuming it is not the case that $\mathord{\text{c.IsRoot}}\left(\mathord{\text{charName}}\left(\mathord{\text{faithfulChar}}\left(k\right), \chi\right)\right)$ holds (denoted by $\mathord{\text{hχ}}$) and $l$ does not equal $0$ (denoted by $\mathord{\text{hl}}$), $\mathord{\text{reflectionSum}}\left(\chi, l\right) \cdot \mathord{\text{labelIdem}}\left(n, c\right)$ equals $0$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{Polynomial}}\left(k\right),\; \chi,\; \mathord{\text{hχ}} : \neg \mathord{\text{c.IsRoot}}\left(\mathord{\text{charName}}\left(\mathord{\text{faithfulChar}}\left(k\right), \chi\right)\right),\; l,\; \mathord{\text{hl}} : l \ne 0, \\
\mathord{\text{reflectionSum}}\left(\chi, l\right) \cdot \mathord{\text{labelIdem}}\left(n, c\right) = 0
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma reflectionSum_mul_labelIdem {c : Polynomial k} {χ} (hχ : ¬c.IsRoot
  (charName (faithfulChar k) χ)) {l} (hl : l ≠ 0) : reflectionSum χ l * labelIdem n c = 0
```

## `tupleIdem`

> For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the label
> idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w).

**Definition**

define $\mathord{\text{tupleIdem}}$ as $\mathord{\text{piTensorElem}}\left(\left(\mathord{\text{labelIdem}}\left(n\right) \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{tupleIdem}} = \mathord{\text{piTensorElem}}\left(\left(\mathord{\text{labelIdem}}\left(n\right) \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 108)**

```lean
noncomputable def tupleIdem := piTensorElem (labelIdem n <| c ·)
```

## `isCentralProj_tupleIdem`

> For every tuple (c_w) of polynomials, the element ⊗_w e_{c_w} is a central idempotent of the
> group algebra of ∏_w GL_n(k_w).

**Lemma**

$\mathord{\text{IsCentralProj}}\left(\mathord{\text{tupleIdem}}\left(n, c\right)\right)$ holds.

$$
\mathord{\text{IsCentralProj}}\left(\mathord{\text{tupleIdem}}\left(n, c\right)\right)
$$

**Lean declaration (line 112)**

```lean
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c)
```

## `tupleIdem_orthogonal`

> The elements ⊗_w e_{c_w} of the group algebra of ∏_w GL_n(k_w), indexed by all tuples (c_w)
> of polynomials, are idempotents, and those of distinct tuples have product zero.

**Lemma**

$\mathord{\text{OrthogonalIdempotents}}\left(\mathord{\text{tupleIdem}}\left(\left(k := k\right), n\right)\right)$ holds.

$$
\mathord{\text{OrthogonalIdempotents}}\left(\mathord{\text{tupleIdem}}\left(\left(k := k\right), n\right)\right)
$$

**Lean declaration (line 117)**

```lean
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n)
```

## `isCentralProj_sum_tupleIdem`

> For every finite set s of tuples (c_w) of polynomials over the finite fields k_w, the sum
> over s of the idempotents ⨂_w e_{c_w} is a central idempotent of the complex group algebra
> of ∏_w GL_n(k_w).

**Lemma**

For any parameter $s$, $\mathord{\text{IsCentralProj}}\left(\sum_{c \in s} \mathord{\text{tupleIdem}}\left(\left(k := k\right), n, c\right)\right)$ holds.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{IsCentralProj}}\left(\sum_{c \in s} \mathord{\text{tupleIdem}}\left(\left(k := k\right), n, c\right)\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma isCentralProj_sum_tupleIdem {s} : IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c)
```

## Lean context

```lean
open Nat Finite Function Hall Matrix Polynomial

variable {k K : Type _} {r : ℕ} [Field k] [Finite k] [Field K] {c : k[X]}

omit [Finite k] in

open Finset LinearMap Fint Submodule MonoidAlgebra Representation

variable {n ι : Type _} [Fintype n] [Fintype ι] {k : Type _} [Field k] [Finite k]

attribute [local simp] labelIdem coeff_mul_apply_right Finsupp.sum_fintype finMean_prod
  Units.smul_def evalGL_conj reflectionSum asAlgebraHom_eq_sum LinearMap.ext_ring_iff character skew
  detChar Units.ext_iff

variable {k : ι → _} [∀ w, Field (k w)] [∀ w, Finite (k w)] (c : ∀ w, Polynomial (k w))

variable (n) in
```
