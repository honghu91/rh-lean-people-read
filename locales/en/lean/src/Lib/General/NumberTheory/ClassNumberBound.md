# Mathematical notes on `ClassNumberBound.lean`

Source file `src/Lib/General/NumberTheory/ClassNumberBound.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Crude bound for the class number by degree and discriminant.

## `classNumber_le`

> The class number of a number field F of degree n over ℚ is at most (2ⁿ |disc F|)^{n+1}.

**Lemma**

For any parameter $F$, assuming $F$ is a field and an instance of $\mathord{\text{NumberField}}\left(F\right)$ is available, $\mathord{\text{classNumber}}\left(F\right)$ is less than or equal to $\left(2^{\mathord{\text{finrank}}\left(\mathbb{Q}, F\right)} \cdot \mathord{\text{discr}}\left(F\right).\mathord{\text{natAbs}}\right)^{\mathord{\text{finrank}}\left(\mathbb{Q}, F\right) + 1}$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{NumberField}}\left(F\right)\right], \\
\mathord{\text{classNumber}}\left(F\right) \le \left(2^{\mathord{\text{finrank}}\left(\mathbb{Q}, F\right)} \cdot \mathord{\text{discr}}\left(F\right).\mathord{\text{natAbs}}\right)^{\mathord{\text{finrank}}\left(\mathbb{Q}, F\right) + 1}
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
lemma classNumber_le F [Field F] [NumberField F] :
    classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1)
```

## Lean context

```lean
open NumberField Ideal Module Set Real Nat
```
