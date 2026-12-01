# Mathematical notes on `SumOverUnits.lean`

Source file `src/Lib/General/Algebra/SumOverUnits.lean`

Declarations identified: 1.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Sum over Z/N, N prime, splits as zero term plus sum over units.

## `sum_eq_add_sum_units`

**Lemma**

For any parameter $N$, parameter $V$, parameter of type $\mathord{\text{ZMod}}\left(N\right) \to V$ $f$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{N.Prime}}\right)$ is available and $V$ is an additive commutative monoid, $\sum_{c} f\left(c\right)$ equals $f\left(0\right) + \sum_{c : \mathord{\text{\_ˣ}}} f\left(\mathord{\text{c.1}}\right)$.

$$
\begin{gathered}
\forall\, N,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{N.Prime}}\right)\right],\; V,\; \left[\mathord{\text{AddCommMonoid}}\left(V\right)\right],\; f : \mathord{\text{ZMod}}\left(N\right) \to V, \\
\sum_{c} f\left(c\right) = f\left(0\right) + \sum_{c : \mathord{\text{\_ˣ}}} f\left(\mathord{\text{c.1}}\right)
\end{gathered}
$$

**Lean declaration (line 7)**

```lean
lemma sum_eq_add_sum_units {N} [Fact N.Prime] {V} [AddCommMonoid V] (f : ZMod N → V) : ∑ c, f c =
  f 0 +
  ∑ c : _ˣ, f c.1
```
