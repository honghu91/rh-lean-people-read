# Mathematical notes on `MultivariateHensel.lean`

Source file `src/Lib/General/Algebra/MultivariateHensel.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Multivariable Hensel lemma over an absolutely integrally closed local domain.

## `IsAICLocal.multivariate_hensel`

> Hensel's lemma in several variables: over an absolutely integrally closed local domain `A`,
> a system `X = p(X)` whose right sides vanish modulo the maximal ideal has a solution in `A`.

**Lemma**

For any parameter $A$, parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $p$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{IsAICLocal}}\left(A\right)$ is available and an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(\iota\right)$ is available and For any parameter $i$, $m$, $p\left(i\right).\mathord{\text{coeff}}\left(m\right)$ belongs to $\mathord{\text{maximalIdeal}}\left(A\right)$ (denoted by $\mathord{\text{hp}}$), There exists parameter of type $\iota \to A$ $x$ such that For any parameter $i$, $x\left(i\right)$ equals $\mathord{\text{aeval}}\left(x, p\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{IsAICLocal}}\left(A\right)\right],\; \iota,\; \left[\mathord{\text{Fintype}}.\{\text{0}\}\left(\iota\right)\right],\; p : \iota \to \mathord{\text{\_}},\; \mathord{\text{hp}} : \forall\, i, m,\quad p\left(i\right).\mathord{\text{coeff}}\left(m\right) \in \mathord{\text{maximalIdeal}}\left(A\right), \\
\exists\, x : \iota \to A,\quad \forall\, i,\quad x\left(i\right) = \mathord{\text{aeval}}\left(x, p\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 11)**

```lean
lemma IsAICLocal.multivariate_hensel {A} [CommRing A] [IsAICLocal A] {ι} [Fintype.{0} ι] {p : ι → _}
    (hp : ∀ i m, (p i).coeff m ∈ maximalIdeal A) : ∃ x : ι → A, ∀ i, x i = aeval x (p i)
```

## Lean context

```lean
open IsLocalization.Away IsLocalRing MvPolynomial Algebra Localization PreSubmersivePresentation
```
