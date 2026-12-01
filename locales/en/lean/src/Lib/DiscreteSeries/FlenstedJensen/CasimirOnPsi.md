# Mathematical notes on `CasimirOnPsi.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/CasimirOnPsi.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
> (known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> This file: Flensted-Jensen's function is a Casimir eigenfunction with value |λ|²−|ρ|².

## `exists_equiv_fin_lt_iff`

**Lemma**

For any parameter of type $\mathord{\text{l.Injective}}$ $\mathord{\text{hl}}$, There exists parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{Fintype.card}}\left(n\right)\right) \simeq n$ $e$ such that For any parameter $a$, $b$, $l\left(e\left(a\right)\right)$ is less than $l\left(e\left(b\right)\right)$ if and only if $a$ is less than $b$.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : \mathord{\text{l.Injective}}, \\
\exists\, e : \mathord{\text{Fin}}\left(\mathord{\text{Fintype.card}}\left(n\right)\right) \simeq n,\quad \forall\, a, b,\quad l\left(e\left(a\right)\right) < l\left(e\left(b\right)\right) \iff a < b
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma exists_equiv_fin_lt_iff (hl : l.Injective) : ∃ e : Fin (Fintype.card n) ≃ n, ∀ a b,
  l (e a) < l (e b)
  ↔ a < b
```

## `casimir_dsCoeffSmooth`

> For a parameter λ of gap h, the Casimir operator Ω = Σ E_ab E_ba, acting by right
> derivatives, satisfies Ωψ_λ = (|λ|² − |ρ|²) ψ_λ.
> 
> Known result: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series.

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{HCParam}}\left(n, \varepsilon\right)$ $l$, assuming an instance of $\mathord{\text{l.HasGap}}\left(h\right)$ is available, $\mathord{\text{rightDeriv}}\left(\varepsilon, \mathbb{C}\right).\mathord{\text{casimirK}}\left(1, \mathord{\text{l.dsCoeffSmooth}}\right)$ equals $\left(\mathord{\text{l.casimirValue}} : \mathbb{C}\right) \cdot \mathord{\text{l.dsCoeffSmooth}}$.

$$
\begin{gathered}
\forall\, l : \mathord{@}\mathord{\text{HCParam}}\left(n, \varepsilon\right),\; \left[\mathord{\text{hg}} : \mathord{\text{l.HasGap}}\left(h\right)\right], \\
\mathord{\text{rightDeriv}}\left(\varepsilon, \mathbb{C}\right).\mathord{\text{casimirK}}\left(1, \mathord{\text{l.dsCoeffSmooth}}\right) = \left(\mathord{\text{l.casimirValue}} : \mathbb{C}\right) \cdot \mathord{\text{l.dsCoeffSmooth}}
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma casimir_dsCoeffSmooth {l : @HCParam n ε} [hg : l.HasGap h] :
  (rightDeriv ε ℂ).casimirK 1 l.dsCoeffSmooth = (l.casimirValue : ℂ) • l.dsCoeffSmooth
```

## Lean context

```lean
open Matrix Filter Norms.L2Operator ContinuousMap GlModule U HCParam

variable {n} [Fintype n] {ε h} {l : n → ℤ}
```
