# Mathematical notes on `Challenge.lean`

Declarations identified: 5.

> The five theorems of `src/Main.lean`, with `sorry` in place of their proofs, for the tool
> Comparator. This file imports only `src/Statements.lean`, which imports only Mathlib. Nothing
> imports this file.

## `riemannHypothesis`

**Theorem**

$\mathord{\text{RiemannHypothesis}}$ holds.

$$
\mathord{\text{RiemannHypothesis}}
$$

The source proof contains `sorry`.

**Lean declaration (line 7)**

```lean
theorem riemannHypothesis : RiemannHypothesis
```

## `riemannZeta_eq_zero_re`

**Theorem**

$\mathord{\text{RiemannZetaZerosOnLine}}$ holds.

$$
\mathord{\text{RiemannZetaZerosOnLine}}
$$

The source proof contains `sorry`.

**Lean declaration (line 10)**

```lean
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine
```

## `LFunction_ne_zero_of_half_lt_re`

**Theorem**

$\mathord{\text{DirichletLNonvanishingRightOfHalf}}$ holds.

$$
\mathord{\text{DirichletLNonvanishingRightOfHalf}}
$$

The source proof contains `sorry`.

**Lean declaration (line 13)**

```lean
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
```

## `LFunction_eq_zero_re`

**Theorem**

$\mathord{\text{DirichletLZerosOnLine}}$ holds.

$$
\mathord{\text{DirichletLZerosOnLine}}
$$

The source proof contains `sorry`.

**Lean declaration (line 16)**

```lean
theorem LFunction_eq_zero_re : DirichletLZerosOnLine
```

## `LFunction_eq_zero_re_of_isPrimitive`

**Theorem**

$\mathord{\text{PrimitiveDirichletLZerosOnLine}}$ holds.

$$
\mathord{\text{PrimitiveDirichletLZerosOnLine}}
$$

The source proof contains `sorry`.

**Lean declaration (line 19)**

```lean
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine
```
