# Mathematical notes on `FitTwistsExist.lean`

Source file `src/New/Selmer/FitTwistsExist.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> A twist with few congruences for each prime. For each prime ℓ and each identification of the
> complex numbers with the algebraic closure of the ℓ-adic numbers there is a twist whose first m
> powers have few congruences, and the denominators of projections to theta lifts and the divisibility
> of ratios of Hecke values sum over all ℓ to at most `Data.B₀` per rank and dimension, resp. x^999
> (`Data.IsFitFamily`). It is known that
> denominators of projections to lifts give Selmer classes and that twisting lowers Selmer ranks.
> Related work: Prasanna, Integrality of a ratio of Petersson norms, 2006 (after Ribet, 1976; Wiles);
> Klosin, Congruences among modular forms on U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin,
> Ranks of twists of elliptic curves, 2010.
> 
> This file: Existence of twists, one per embedding, whose first m powers have few congruences.

## `exists_isFitFamily`

> All data D have m-fold twists ϑ_ι, one for each prime ℓ and isomorphism ι: ℂ ≅ ℚ̄_ℓ, such that
> the family (ϑ_ι^n) is fit (`Data.IsFitFamily`) for 1 ≤ n ≤ m.
> 
> A twist with few congruences for each prime.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, There exists parameter $\theta$ such that $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right), \\
\exists\, \theta,\quad \mathord{\text{D.IsFitFamily}}\left(\theta\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma exists_isFitFamily {P} (D : Data P) : ∃ θ, D.IsFitFamily θ
```

## Lean context

```lean
open Submodule Data Polynomial Multiset Finset Real
```
