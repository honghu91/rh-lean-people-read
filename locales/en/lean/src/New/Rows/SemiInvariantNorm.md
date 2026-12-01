# Mathematical notes on `SemiInvariantNorm.lean`

Source file `src/New/Rows/SemiInvariantNorm.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).
> 
> This file: for products of polynomials, weights add and norm bounds multiply.

## `HasWeightNormLe`

> F is the polynomial of some coordinate vector ξ of weight κ, and, if p holds, ξ has squared
> norm at most b.

**Definition of the proposition**

For any proposition $p$, parameter $\kappa$, $F$, $b$, There exists parameter $\xi$ such that $\mathord{\text{toPoly}}\left(\left(\Phi := \Phi\right), n, \kappa, \xi\right)$ equals $F$ and (if $p$ holds, then $\mathord{\text{weylNormSq}}\left(\xi\right)$ is less than or equal to $b$).

$$
\begin{gathered}
\forall\, p : \mathord{\text{Prop}},\; \kappa, F, b, \\
\exists\, \xi,\quad \mathord{\text{toPoly}}\left(\left(\Phi := \Phi\right), n, \kappa, \xi\right) = F \land \left(p \Longrightarrow \mathord{\text{weylNormSq}}\left(\xi\right) \le b\right)
\end{gathered}
$$

**Lean declaration (line 11)**

```lean
def HasWeightNormLe (p : Prop) κ F b := ∃ ξ, toPoly (Φ := Φ) n κ ξ = F ∧ (p → weylNormSq ξ ≤ b)
```

## `HasWeightNormLe.prod`

**Lemma**

For any parameter $p$, $\iota$, parameter of type $\mathord{\text{Finset}}\left(\iota\right)$ $s$, parameter $\kappa$, $F$, $b$, if (For any parameter $i$, if $i$ belongs to $s$, then $\mathord{@}\mathord{\text{HasWeightNormLe}}\left(\Phi, n, \mathord{\text{\_}}, \mathord{\text{\_}}, p, \kappa\left(i\right), F\left(i\right), b\left(i\right)\right)$ holds), then $\mathord{\text{HasWeightNormLe}}\left(p, \mathord{\text{s.sum}}\left(\kappa\right), \mathord{\text{s.prod}}\left(F\right), \mathord{\text{s.prod}}\left(b\right)\right)$ holds.

$$
\begin{gathered}
\forall\, p, \iota,\; s : \mathord{\text{Finset}}\left(\iota\right),\; \kappa, F, b, \\
\left(\forall\, i,\quad i \in s \Longrightarrow \mathord{@}\mathord{\text{HasWeightNormLe}}\left(\Phi, n, \mathord{\text{\_}}, \mathord{\text{\_}}, p, \kappa\left(i\right), F\left(i\right), b\left(i\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{HasWeightNormLe}}\left(p, \mathord{\text{s.sum}}\left(\kappa\right), \mathord{\text{s.prod}}\left(F\right), \mathord{\text{s.prod}}\left(b\right)\right)
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma HasWeightNormLe.prod {p ι} {s : Finset ι} {κ F b} :
  (∀ i ∈ s, @HasWeightNormLe Φ n _ _ p (κ i) (F i) (b i)) →
  HasWeightNormLe p (s.sum κ) (s.prod F) (s.prod b)
```

## Lean context

```lean
variable {Φ n : Type} [Fintype Φ] [Fintype n]
```
