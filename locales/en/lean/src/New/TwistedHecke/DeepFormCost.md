# Mathematical notes on `DeepFormCost.lean`

Source file `src/New/TwistedHecke/DeepFormCost.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Dimension bounds mod p from flags and a cone volume (see New.TwistedHecke.Counting).
> 
> This file: A form deep in every frame has a monomial of large cost.

## `TwistingData.sum_deepIndicator`

> For every r and every index b, the variable (b,s) is deep for exactly half of the letters s
> in ℤ/N: the sum over s of `TwistingData.deepIndicator` at (b,s) is N/2.

**Lemma**

For any parameter $r$, parameter of type $\mathord{\text{Fin}}\left(k\right)$ $b$, $\sum_{s} \mathord{\text{T.deepIndicator}}\left(r, \left(b, s\right)\right)$ equals $\frac{N}{2}$.

$$
\begin{gathered}
\forall\, r,\; b : \mathord{\text{Fin}}\left(k\right), \\
\sum_{s} \mathord{\text{T.deepIndicator}}\left(r, \left(b, s\right)\right) = \frac{N}{2}
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma TwistingData.sum_deepIndicator r (b : Fin k) : ∑ s, T.deepIndicator r (b, s) = N / 2
```

## `TwistingData.exists_le_weight_of_mem_deepForms`

> Let char K = p, 2r ≤ k, 2r < N. A non-zero F in `TwistingData.deepForms` has a monomial of
> weight ≥ τ, deep variables (b,s) weighing P^{−2r} if b ≥ 2r (b from 0), 1/P otherwise, the others
> 0.

**Lemma**

For any parameter $n$, $r$, $\tau$, $F$, assuming an instance of $\mathord{\text{CharP}}\left(K, \mathord{\text{T.p}}\right)$ is available and $2 \cdot r$ is less than or equal to $k$ (denoted by $\mathord{\text{hk}}$) and $2 \cdot r$ is less than $N$ (denoted by $\mathord{\text{hN}}$) and $F$ belongs to $\mathord{\text{T.deepForms}}\left(k, n, r, \tau\right)$ (denoted by $\mathord{\text{hF}}$) and $F$ does not equal $0$ (denoted by $\mathord{\text{F0}}$), There exists parameter $\beta$ such that $F\left(\beta\right)$ does not equal $0$ and $\tau$ is less than or equal to $\mathord{\text{exponentOf}}\left(\beta\right).\mathord{\text{weight}}\left(x \mapsto \left(\frac{\mathord{\text{T.deepIndicator}}\left(r, x\right)}{\mathord{\text{T.P}}^{\mathord{\text{ite}}\left(2 \cdot r \le \mathord{\text{x.1}}, 2 \cdot r, 1\right)}} : \mathbb{R}\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CharP}}\left(K, \mathord{\text{T.p}}\right)\right],\; n, r, \tau, F,\; \mathord{\text{hk}} : 2 \cdot r \le k,\; \mathord{\text{hN}} : 2 \cdot r < N,\; \mathord{\text{hF}} : F \in \mathord{\text{T.deepForms}}\left(k, n, r, \tau\right),\; \mathord{\text{F0}} : F \ne 0, \\
\exists\, \beta,\quad F\left(\beta\right) \ne 0 \land \tau \le \mathord{\text{exponentOf}}\left(\beta\right).\mathord{\text{weight}}\left(x \mapsto \left(\frac{\mathord{\text{T.deepIndicator}}\left(r, x\right)}{\mathord{\text{T.P}}^{\mathord{\text{ite}}\left(2 \cdot r \le \mathord{\text{x.1}}, 2 \cdot r, 1\right)}} : \mathbb{R}\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma TwistingData.exists_le_weight_of_mem_deepForms [CharP K T.p] {n r τ F} (hk : 2 * r ≤
  k) (hN : 2 * r < N) (hF : F ∈ T.deepForms k n r τ) (F0 : F ≠ 0) : ∃ β, F β ≠ 0 ∧ τ ≤
  (exponentOf β).weight fun x ↦ (T.deepIndicator r x / T.P ^ ite (2 * r ≤ x.1) (2 * r) 1 : ℝ)
```

## Lean context

```lean
open Finset Finsupp Fintype Ideal MatMul Matrix MvPolynomial

variable {N k W K} [NeZero N] [CommRing W] [IsLocalRing W] [Field K] (T : TwistingData N W K)
```
