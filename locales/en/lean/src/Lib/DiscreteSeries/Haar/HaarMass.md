# Mathematical notes on `HaarMass.lean`

Source file `src/Lib/DiscreteSeries/Haar/HaarMass.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
> (known result; see Lib.DiscreteSeries.Haar.RegularRepL2).
> 
> This file: U(n) has total mass one; the measure on U(J) is right invariant.

## `isProbabilityMeasure_haarU`

> U(n) has mass 1 (the Cayley density has integral `volU n`): one column at a time.
> 
> Known result: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume
> growth.

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsProbabilityMeasure}}\left(U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)\right)\right), \mathord{\text{\_}}, \mathord{\text{volume}}\right)$.

$$
\mathord{@}\mathord{\text{IsProbabilityMeasure}}\left(U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)\right)\right), \mathord{\text{\_}}, \mathord{\text{volume}}\right)
$$

**Lean declaration (line 18)**

```lean
instance isProbabilityMeasure_haarU : @IsProbabilityMeasure (U (1 : Matrix n n ℂ)) _ volume
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsProbabilityMeasure}}\left(U\left(\mathord{@}\mathord{\text{signMatrix}}\left(n, 1\right)\right), \mathord{\text{\_}}, \mathord{\text{volume}}\right)$.

$$
\mathord{@}\mathord{\text{IsProbabilityMeasure}}\left(U\left(\mathord{@}\mathord{\text{signMatrix}}\left(n, 1\right)\right), \mathord{\text{\_}}, \mathord{\text{volume}}\right)
$$

**Lean declaration (line 26)**

```lean
instance :
  @IsProbabilityMeasure (U (@signMatrix n 1)) _ volume
```

## `Instance 2`

**Typeclass instance**

Given parameter $J$, an instance of $\mathord{@}\mathord{\text{IsHermInvolution}}\left(n, \mathord{\text{\_}}, J\right)$ is available, provide an instance of $\mathord{@}\mathord{\text{volume}}\left(U\left(J\right), \mathord{\text{\_}}\right).\mathord{\text{IsMulRightInvariant}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(U\left(J\right), \mathord{\text{\_}}\right).\mathord{\text{IsMulRightInvariant}}
$$

**Lean declaration (line 29)**

```lean
instance {J} [@IsHermInvolution n _ J] : (@volume (U J) _).IsMulRightInvariant
```

## Lean context

```lean
open MeasureTheory Measure Fintype

variable {n} [Fintype.{0} n]
```
