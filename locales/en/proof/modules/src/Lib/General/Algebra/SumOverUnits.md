# Splitting a sum over a prime residue field

## The zero term and the units

### L7 sum_eq_add_sum_units

Let $p$ be prime, let $V$ be an additive commutative monoid, and let $f:\mathbb Z/p\mathbb Z\to V$. Separate the contribution of $0$ from the finite sum. Since $\mathbb Z/p\mathbb Z$ is a field, taking the underlying element identifies its unit group with the nonzero elements. Reindex the remaining sum by this bijection to obtain

$$
\sum_{a\bmod p}f(a)=f(0)+\sum_{u\in(\mathbb Z/p\mathbb Z)^\times} f(u).
$$

[Lean source · Split off zero and reindex by the unit group](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSumOverUnits.lean&view=source&end=9#L7)
