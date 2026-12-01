# Mathematical notes on `Weights.lean`

Source file `src/New/Data/Weights.lean`

Declarations identified: 10.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> This file: Size comparisons among nominal weights and weights of the lifts.

## `nominalWeight_mem_Icc`

**Lemma**

$\mathord{\text{D.nominalWeight}}\left(\sigma\right)$ belongs to $\mathord{\text{Icc}}\left(\frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}}, \frac{\mathord{\text{D.a}}}{\mathord{\text{D.x}}}\right)$.

$$
\mathord{\text{D.nominalWeight}}\left(\sigma\right) \in \mathord{\text{Icc}}\left(\frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}}, \frac{\mathord{\text{D.a}}}{\mathord{\text{D.x}}}\right)
$$

**Lean declaration (line 14)**

```lean
lemma nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x)
```

## `Instance 1`

**Typeclass instance**

Given parameter $u$, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.nominalWeight}}\left(\sigma\right), \mathord{\text{D.logB}} + \mathord{\text{ite}}\left(u, 1, -\mathord{\text{D.logX₁}}\right)\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.nominalWeight}}\left(\sigma\right), \mathord{\text{D.logB}} + \mathord{\text{ite}}\left(u, 1, -\mathord{\text{D.logX₁}}\right)\right)
$$

**Lean declaration (line 18)**

```lean
instance {u} : D.HasLogBound u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁))
```

## `nominalWeight_nonneg`

**Lemma**

$0$ is less than or equal to $\mathord{\text{D.nominalWeight}}\left(\sigma\right)$.

$$
0 \le \mathord{\text{D.nominalWeight}}\left(\sigma\right)
$$

**Lean declaration (line 21)**

```lean
@[simp, bound] lemma nominalWeight_nonneg : 0 ≤ D.nominalWeight σ
```

## `nominalWeight_add_le`

> At every infinite place σ of E, the nominal weight w(σ) = `Data.nominalWeight` σ satisfies w(σ)
> + x⁴² ≤ 2b.

**Lemma**

$\mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{42}$ is less than or equal to $2 \cdot \mathord{\text{D.b}}$.

$$
\mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{42} \le 2 \cdot \mathord{\text{D.b}}
$$

**Lean declaration (line 25)**

```lean
lemma nominalWeight_add_le : D.nominalWeight σ + D.x ^ 42 ≤ 2 * D.b
```

## `nominalWeight_le_w_sub`

**Lemma**

For any parameter $j$, $\sigma$, $\mathord{\text{D.nominalWeight}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{D.w}}\left(j, \sigma\right) - \mathord{\text{D.h₂}}$.

$$
\begin{gathered}
\forall\, j, \sigma, \\
\mathord{\text{D.nominalWeight}}\left(\sigma\right) \le \mathord{\text{D.w}}\left(j, \sigma\right) - \mathord{\text{D.h₂}}
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂
```

## `w_le_nominalWeight_add`

> For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) exceeds the nominal weight
> w(σ) by at most x^42.

**Lemma**

$\mathord{\text{D.w}}\left(j, \sigma\right)$ is less than or equal to $\mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{42}$.

$$
\mathord{\text{D.w}}\left(j, \sigma\right) \le \mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{42}
$$

**Lean declaration (line 36)**

```lean
lemma w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.x ^ 42
```

## `w_le_two_mul_b`

> For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) is at most 2b.

**Lemma**

$\mathord{\text{D.w}}\left(j, \sigma\right)$ is less than or equal to $2 \cdot \mathord{\text{D.b}}$.

$$
\mathord{\text{D.w}}\left(j, \sigma\right) \le 2 \cdot \mathord{\text{D.b}}
$$

**Lean declaration (line 40)**

```lean
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.w}}\left(0, \sigma\right), 2 + \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.w}}\left(0, \sigma\right), 2 + \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 43)**

```lean
instance : D.HasLogUpper (D.w 0 σ) (2 + D.logB)
```

## `Instance 3`

**Typeclass instance**

Given parameter $l$, an instance of $\mathord{\text{D.HasLogLower}}\left(\mathord{\text{D.nominalWeight}}\left(\sigma\right), l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogLower}}\left(\mathord{\text{D.w}}\left(j, \sigma\right), l\right)$.

$$
\mathord{\text{D.HasLogLower}}\left(\mathord{\text{D.w}}\left(j, \sigma\right), l\right)
$$

**Lean declaration (line 46)**

```lean
instance {l} [D.HasLogLower (D.nominalWeight σ) l] :
  D.HasLogLower (D.w j σ) l
```

## `log_w_le`

> For j ≤ 2m and every infinite place σ of E, log w_j(σ) ≤ log w(σ) + 1/x, where w_j is the j-th
> weight and w = `Data.nominalWeight` is the nominal weight.

**Lemma**

$\mathord{\text{log}}\left(\mathord{\text{D.w}}\left(j, \sigma\right)\right)$ is less than or equal to $\mathord{\text{log}}\left(\mathord{\text{D.nominalWeight}}\left(\sigma\right)\right) + \mathord{\text{D.x}}^{-1}$.

$$
\mathord{\text{log}}\left(\mathord{\text{D.w}}\left(j, \sigma\right)\right) \le \mathord{\text{log}}\left(\mathord{\text{D.nominalWeight}}\left(\sigma\right)\right) + \mathord{\text{D.x}}^{-1}
$$

**Lean declaration (line 51)**

```lean
lemma log_w_le : log (D.w j σ) ≤ log (D.nominalWeight σ) + D.x⁻¹
```

## Lean context

```lean
open Real Set

namespace Data

variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)

attribute [local simp] w nominalWeight b₁ b₂

include hj
```
