# Mathematical notes on `ZeroSymmetry.lean`

Source file `src/Lib/General/NumberTheory/ZeroSymmetry.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Symmetry of zeros of Dirichlet L-functions from the functional equation, imprimitive
> characters included.

## `prod_euler_factor_ne_zero`

> For a Dirichlet character χ, a natural number M and Re s ≠ 0, the product of the Euler
> factors 1 − χ(p)p^{−s} over the primes p dividing M is not zero.

**Lemma**

For any natural number $M$, complex number $s$, assuming the real part of $s$ does not equal $0$ (denoted by $\mathord{\text{h0}}$), $\prod_{p \in \mathord{\text{M.primeFactors}}} \left(1 - \chi\left(p\right) \cdot p^{-s}\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, M\in \mathbb{N},\; s\in \mathbb{C},\; \mathord{\text{h0}} : \operatorname{Re}\left(s\right) \ne 0, \\
\prod_{p \in \mathord{\text{M.primeFactors}}} \left(1 - \chi\left(p\right) \cdot p^{-s}\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h0 : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * p ^ (-s)) ≠ 0
```

## `exists_isPrimitive_changeLevel_eq`

> Every complex Dirichlet character χ mod N, with N ≥ 1, is induced by a primitive character ψ
> mod M for some divisor M ≥ 1 of N.

**Lemma**

There exists parameter $M$, $f$, $\psi$ such that $M$ is nonzero and ($\mathord{\text{IsPrimitive}}\left(\psi\right)$ holds and $\mathord{\text{changeLevel}}\left(\left(f : M \mid N\right), \psi\right)$ equals $\chi$).

$$
\exists\, M, f, \psi,\quad M\ne 0 \land \mathord{\text{IsPrimitive}}\left(\psi\right) \land \mathord{\text{changeLevel}}\left(\left(f : M \mid N\right), \psi\right) = \chi
$$

**Lean declaration (line 21)**

```lean
lemma exists_isPrimitive_changeLevel_eq : ∃ M f ψ, NeZero M ∧ IsPrimitive ψ ∧
  changeLevel (f : M ∣ N) ψ = χ
```

## `LFunction_one_sub_eq_zero`

> Symmetry of the zeros: if L(s, χ) = 0, re s ≠ 0 and s ≠ 1, then either s is a pole of the
> gamma factor of χ (where Mathlib gives it the value 0), or L(1 − s, χ⁻¹) = 0.

**Lemma**

For any parameter $s$, assuming $\mathord{\text{s.re}}$ does not equal $0$ (denoted by $\mathord{\text{h0}}$) and $s$ does not equal $1$ (denoted by $\mathord{\text{h1}}$) and $\mathord{\text{LFunction}}\left(\chi, s\right)$ equals $0$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{χ.gammaFactor}}\left(s\right)$ equals $0$ or $\mathord{\text{LFunction}}\left(\chi^{-1}, 1 - s\right)$ equals $0$.

$$
\begin{gathered}
\forall\, s,\; \mathord{\text{h0}} : \mathord{\text{s.re}} \ne 0,\; \mathord{\text{h1}} : s \ne 1,\; \mathord{\text{hs}} : \mathord{\text{LFunction}}\left(\chi, s\right) = 0, \\
\mathord{\text{χ.gammaFactor}}\left(s\right) = 0 \lor \mathord{\text{LFunction}}\left(\chi^{-1}, 1 - s\right) = 0
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma LFunction_one_sub_eq_zero s (h0 : s.re ≠ 0) (h1 : s ≠ 1)
    (hs : LFunction χ s = 0) : χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0
```

## Lean context

```lean
open Complex DirichletCharacter CharZero Nat.Prime

variable {N} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
```
