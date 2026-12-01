# Mathematical notes on `FaithfulChar.lean`

Source file `src/Lib/General/Algebra/FaithfulChar.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: A faithful complex character of the units of the algebraic closure of F_q exists.

## `faithfulChar_injective`

**Typeclass instance**

Given parameter $k$, $k$ is a field, an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, provide an instance of $\mathord{\text{IsFaithfulMulChar}}\left(\mathord{\text{\_}}, \mathord{\text{faithfulChar}}\left(k\right)\right)$.

$$
\mathord{\text{IsFaithfulMulChar}}\left(\mathord{\text{\_}}, \mathord{\text{faithfulChar}}\left(k\right)\right)
$$

**Lean declaration (line 9)**

```lean
instance faithfulChar_injective {k} [Field k] [Finite k] : IsFaithfulMulChar _ (faithfulChar k)
```

## Lean context

```lean
open WittVector Algebra IsIntegral Function RingHom
```
