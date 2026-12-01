# Mathematical notes on `InductionMean.lean`

Source file `src/Lib/LocalGL/Green/InductionMean.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Frobenius reciprocity between parabolic induction and block means on GL_n(F_q).

## `Hall.simClassOf_out_eq_one_iff`

**Lemma**

For any parameter of type $\mathord{\text{End}}\left(k, V\right)$ $a$, (For any parameter $x$, $\mathord{\text{simClassOf}}\left(a\right).\mathord{\text{out.2}}\left(x\right)$ equals $x$) if and only if $a$ equals $1$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{End}}\left(k, V\right), \\
\left(\forall\, x,\quad \mathord{\text{simClassOf}}\left(a\right).\mathord{\text{out.2}}\left(x\right) = x\right) \iff a = 1
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma Hall.simClassOf_out_eq_one_iff {a : End k V} : (∀ x, (simClassOf a).out.2 x = x) ↔ a = 1
```

## `Hall.rankInner_eq_classInner_simClassOf`

**Lemma**

$\mathord{\text{rankInner}}\left(\mathord{\text{finrank}}\left(k, V\right), F, H\right)$ equals $\mathord{@}\mathord{\text{classInner}}\left(\mathord{\text{End}}\left(k, V\right), \mathord{\text{ˣ}}, \left(F \mathbin{<\!|} \mathord{\text{simClassOf}}\left(\mathord{\cdot}.1\right)\right), \left(H \mathbin{<\!|} \mathord{\text{simClassOf}}\left(\mathord{\cdot}.1\right)\right)\right)$.

$$
\mathord{\text{rankInner}}\left(\mathord{\text{finrank}}\left(k, V\right), F, H\right) = \mathord{@}\mathord{\text{classInner}}\left(\mathord{\text{End}}\left(k, V\right), \mathord{\text{ˣ}}, \left(F \mathbin{<\!|} \mathord{\text{simClassOf}}\left(\mathord{\cdot}.1\right)\right), \left(H \mathbin{<\!|} \mathord{\text{simClassOf}}\left(\mathord{\cdot}.1\right)\right)\right)
$$

**Lean declaration (line 18)**

```lean
lemma Hall.rankInner_eq_classInner_simClassOf : rankInner (finrank k V) F H =
  @classInner (End k V)ˣ (F <| simClassOf ·.1) (H <| simClassOf ·.1)
```

## `Hall.classInner_evalGL`

> For class functions F, H on matrices over the finite field k, the average over GL_ι(k) of
> conj F(g) · H(g) is the inner product `Hall.rankInner` of F and H in rank |ι|.

**Lemma**

For any parameter $\iota$, assuming $\iota$ is a finite type, $\mathord{@}\mathord{\text{classInner}}\left(\mathord{\text{GL}}\left(\iota, k\right), \mathord{\text{F.evalGL}}, \mathord{\text{H.evalGL}}\right)$ equals $\mathord{\text{rankInner}}\left(\mathord{\text{Fintype.card}}\left(\iota\right), F, H\right)$.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right], \\
\mathord{@}\mathord{\text{classInner}}\left(\mathord{\text{GL}}\left(\iota, k\right), \mathord{\text{F.evalGL}}, \mathord{\text{H.evalGL}}\right) = \mathord{\text{rankInner}}\left(\mathord{\text{Fintype.card}}\left(\iota\right), F, H\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma Hall.classInner_evalGL {ι} [Fintype ι] : @classInner (GL ι k) F.evalGL H.evalGL =
  rankInner (Fintype.card ι) F H
```

## `Hall.rankInner_mul_eq_sum_skew`

> Frobenius reciprocity for the induction product over a finite field k: the rank n pairing
> ⟨A∗B, X⟩ equals the sum over i + j = n of the rank i pairings of A with `Hall.skew` j B
> X.

**Lemma**

For any parameter of type $\mathord{\text{Hall}}\left(k\right)$ $X$, $A$, $B$, $\mathord{\text{rankInner}}\left(n, A \cdot B, X\right)$ equals $\sum_{p \in \mathord{\text{antidiagonal}}\left(n\right)} \mathord{\text{rankInner}}\left(\mathord{\text{p.1}}, A, \mathord{\text{skew}}\left(\mathord{\text{p.2}}, B, X\right)\right)$.

$$
\begin{gathered}
\forall\, X, A, B : \mathord{\text{Hall}}\left(k\right), \\
\mathord{\text{rankInner}}\left(n, A \cdot B, X\right) = \sum_{p \in \mathord{\text{antidiagonal}}\left(n\right)} \mathord{\text{rankInner}}\left(\mathord{\text{p.1}}, A, \mathord{\text{skew}}\left(\mathord{\text{p.2}}, B, X\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma Hall.rankInner_mul_eq_sum_skew (X A B : Hall k) :
    rankInner n (A * B) X = ∑ p ∈ antidiagonal n, rankInner p.1 A (skew p.2 B X)
```

## Lean context

```lean
open Finset Fint LinearMap Module MulAction Pointwise Submodule GeneralLinearGroup

attribute [local simp] LinearMap.ext_iff

variable {k V} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] {F H} (n)

omit [Finite k] in
```
