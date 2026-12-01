# Mathematical notes on `MarkedPrimeType.lean`

Source file `src/New/Columns/MarkedPrimeType.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
> New.Columns.LocalStatement).
> 
> This file: Scaled Hecke operator at a marked prime has image of small index on columns.

## `IsMarked.hasType_markOperator`

> For Λ marked at p, l in Λ and any s, the operator p^{A_l}T_{l,𝔯} (`Data.IsMarked.markOperator`)
> keeps the integral columns and is onto modulo p^s up to an index of exponent at most (128A_l log
> b/(mp) + s/x^14 + x^40)·dim(columns) (`HasType`).

**Theorem**

For any parameter $P$, $p$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\Lambda$, parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $\mathord{\text{hΛ}}$, parameter $s$, parameter $l$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available and $l$ belongs to $\Lambda$ (denoted by $\mathord{\text{hl}}$), $\mathord{\text{HasType}}\left(\uparrow p, \mathord{\text{D.integralColumns}}, s, \mathord{\text{hΛ.markOperator}}\left(\left\langle l, \mathord{\text{hl}} \right\rangle\right), \left(128 \cdot \mathord{\text{D.markExponent}}\left(l\right) \cdot \frac{\mathord{\text{D.logB}}}{\mathord{\text{D.m}} \cdot p} + \frac{1}{\mathord{\text{D.x}}^{14}} \cdot s + \mathord{\text{D.x}}^{40}\right) \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, P, p,\; D : \mathord{\text{Data}}\left(P\right),\; \left[\mathord{\text{h₀}} : \mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \left[\mathord{\text{PadicPlace}}\left(p\right)\right],\; \Lambda,\; \mathord{\text{hΛ}} : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; s,\; l,\; \mathord{\text{hl}} : l \in \Lambda, \\
\mathord{\text{HasType}}\left(\uparrow p, \mathord{\text{D.integralColumns}}, s, \mathord{\text{hΛ.markOperator}}\left(\left\langle l, \mathord{\text{hl}} \right\rangle\right), \left(128 \cdot \mathord{\text{D.markExponent}}\left(l\right) \cdot \frac{\mathord{\text{D.logB}}}{\mathord{\text{D.m}} \cdot p} + \frac{1}{\mathord{\text{D.x}}^{14}} \cdot s + \mathord{\text{D.x}}^{40}\right) \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
theorem IsMarked.hasType_markOperator {P p} {D : Data P} [h₀ : Fact p.Prime] [PadicPlace p] {Λ}
    (hΛ : D.IsMarked Λ) s {l} (hl : l ∈ Λ) :
  HasType ↑p D.integralColumns s (hΛ.markOperator ⟨l, hl⟩) ((128 * D.markExponent l *
  (D.logB / (D.m * p)) + 1 / D.x ^ 14 * s + D.x ^ 40) * finrank ℂ D.Column)
```

## Lean context

```lean
namespace Data

open Finset ZMod Nat Columns Parameters RingHom Module Real IsLocalization AtPrime
```
