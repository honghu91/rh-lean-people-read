# Mathematical notes on `MovedVacuumComb.lean`

Source file `src/New/Seesaw/MovedVacuumComb.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: A moved translate of the vacuum is an admissible average of vacuum translates.

## `isAdmissibleComb_weil_vacElem`

> Let g be finite, cC = Δ_f(g), and g(x + Ô^n) ⊂ A. If dc/|Δ_f(g)|² is integral away from q
> and, under p, all |σc| ≤ 1, then ω(g)ϱ_f(x)vac is an admissible combination of the
> Cϱ_f(z)vac, z ∈ A, of denominator d and size 1.

**Lemma**

For any type $E$, $n$, parameter $s$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, parameter $q$, $g$, $x$, $A$, $p$, $d$, $C$, $c$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $n$ is a finite type and $c \cdot C$ equals $\mathord{\text{finMultiplier}}\left(g\right)$ (denoted by $e$) and For any parameter $y$, if $y$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$, then $g \cdot \mathord{\text{ᵥ}}\left(x + y\right)$ belongs to $A$ (denoted by $I$) and $\left(d : \mathbb{N}\right) \cdot \frac{c}{\left\lVert \mathord{\text{finMultiplier}}\left(g\right) \right\rVert^{2}}$ belongs to $\mathord{\text{integralAway}}\left(q\right)$ (denoted by $\mathord{\text{hc}}$) and if $p$ holds, then For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, $\left\lVert \sigma\left(c\right) \right\rVert$ is less than or equal to $1$ (denoted by $\mathord{\text{hp}}$), $\mathord{\text{IsAdmissibleComb}}\left(\left(C \cdot \mathord{\text{V.finHeisOp}}\left(\mathord{\cdot}, \mathord{\text{V.vacElem}}\right)\right), A, q, d, p, 1, \mathord{\text{V.ω}}\left(\left(1, g\right), \mathord{\text{V.finHeisOp}}\left(x, \mathord{\text{V.vacElem}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E, n : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; s,\; V : \mathord{\text{Space}}\left(E, n, s\right),\; q, g, x, A, p, d, C, c,\; e : c \cdot C = \mathord{\text{finMultiplier}}\left(g\right),\; I : \forall\, y,\quad y \in \mathord{\text{stdLattice}}\left(E, n\right) \Longrightarrow g \cdot \mathord{\text{ᵥ}}\left(x + y\right) \in A,\; \mathord{\text{hc}} : \left(d : \mathbb{N}\right) \cdot \frac{c}{\left\lVert \mathord{\text{finMultiplier}}\left(g\right) \right\rVert^{2}} \in \mathord{\text{integralAway}}\left(q\right),\; \mathord{\text{hp}} : p \to \left(\forall\, \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\quad \left\lVert \sigma\left(c\right) \right\rVert \le 1\right), \\
\mathord{\text{IsAdmissibleComb}}\left(\left(C \cdot \mathord{\text{V.finHeisOp}}\left(\mathord{\cdot}, \mathord{\text{V.vacElem}}\right)\right), A, q, d, p, 1, \mathord{\text{V.ω}}\left(\left(1, g\right), \mathord{\text{V.finHeisOp}}\left(x, \mathord{\text{V.vacElem}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma isAdmissibleComb_weil_vacElem {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  {s} (V : Space E n s) {q g x A p d C c} (e : c * C = finMultiplier g) (I : ∀ y ∈ stdLattice E n,
  g *ᵥ (x + y) ∈ A) (hc : (d : ℕ) * (c / ‖finMultiplier g‖ ^ 2) ∈ integralAway q) (hp : p →
  ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleComb (C • V.finHeisOp
  · V.vacElem) A q d p 1 (V.ω (1, g) (V.finHeisOp x V.vacElem))
```

## Lean context

```lean
open Matrix Complex AddSubgroup Finset
```
