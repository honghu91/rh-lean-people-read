# Mathematical notes on `SumOfTwoSquares.lean`

Source file `src/Lib/Adelic/Landherr/SumOfTwoSquares.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
> (known result; see Lib.Adelic.Landherr.Landherr).
> 
> This file: A totally positive element is a sum of two squares in a quadratic algebra, via
> Hasse's norm theorem.

## `exists_sq_add_sq_quadraticAlgebra`

> Let E satisfy `StablyUnram`, S be a set of finite places of E, and p, q, B ∈ E⁺, p ≠ 0 totally
> positive, p a unit outside S, q a unit on S ∪ S̄. Then p = x² + y² is solvable in E⁺[X]/(X²
> − (qp − B²)).

**Lemma**

For any parameter $E$, parameter of type $\mathord{\text{maximalRealSubfield}}\left(E\right)$ $p$, $q$, $B$, parameter of type $\mathord{\text{Set}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $S$, parameter of type $\mathord{\text{IsTotallyPositive}}\left(p\right)$ $t$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and For any parameter $w$, if $w$ does not belong to $S$, then $\mathord{\text{w.valuation}}\left(E, p\right)$ equals $1$ (denoted by $a$) and For any parameter $w$, if $w$ belongs to $\mathord{\text{S.conjClosure}}$, then $\mathord{\text{w.valuation}}\left(E, q\right)$ equals $1$ (denoted by $c$), There exists parameter of type $\mathord{\text{QuadraticAlgebra}}\left(\mathord{\text{QuadraticAlgebra}}\left(\mathord{\text{\_}}, q \cdot p - B^{2}, 0\right), -1, 0\right)$ $z$ such that $\mathord{\text{z.norm}}$ equals $\left\langle p, 0 \right\rangle$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}.\{\text{0}\}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; p, q, B : \mathord{\text{maximalRealSubfield}}\left(E\right),\; S : \mathord{\text{Set}}\left(\mathord{\text{FinPlace}}\left(E\right)\right),\; t : \mathord{\text{IsTotallyPositive}}\left(p\right),\; a : \forall\, w,\quad w \notin S \Longrightarrow \mathord{\text{w.valuation}}\left(E, p\right) = 1,\; c : \forall\, w,\quad w \in \mathord{\text{S.conjClosure}} \Longrightarrow \mathord{\text{w.valuation}}\left(E, q\right) = 1, \\
\exists\, z : \mathord{\text{QuadraticAlgebra}}\left(\mathord{\text{QuadraticAlgebra}}\left(\mathord{\text{\_}}, q \cdot p - B^{2}, 0\right), -1, 0\right),\quad \mathord{\text{z.norm}} = \left\langle p, 0 \right\rangle
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma exists_sq_add_sq_quadraticAlgebra {E} [Field.{0} E] [CMType E] [StablyUnram E] (p q B :
  maximalRealSubfield E) {S : Set (FinPlace E)} (t : IsTotallyPositive p) (a : ∀ w ∉ S,
  w.valuation E p = 1) (c : ∀ w ∈ S.conjClosure, w.valuation E q =
  1) : ∃ z : QuadraticAlgebra (QuadraticAlgebra _ (q * p - B ^ 2) 0) (-1) 0, z.norm = ⟨p, 0⟩
```

## Lean context

```lean
open Algebra QuadraticAlgebra Set NumberField
```
