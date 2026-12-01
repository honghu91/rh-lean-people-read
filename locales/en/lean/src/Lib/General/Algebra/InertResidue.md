# Mathematical notes on `InertResidue.lean`

Source file `src/Lib/General/Algebra/InertResidue.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> A general count of the fixed points of an involution on a finite field, applied to finite places
> of a stably unramified CM field: a place with w̄ = w has norm r ^ 2 with r ≡ 3 mod 4, so a place of
> prime norm is split.

## `card_selfAdjoint`

> A finite field with an involution that moves a square root of `-1` has `r ^ 2` elements,
> where `r`, the number of fixed points, is `3` modulo `4`.

**Lemma**

For any parameter $k$, parameter of type $k$ $i$, assuming $k$ is a field and an instance of $\mathord{\text{StarRing}}\left(k\right)$ is available and an instance of $\mathord{\text{Finite}}\left(k\right)$ is available and $i \cdot i$ equals $-1$ (denoted by $a$) and $\mathord{\text{star}}\left(i\right)$ does not equal $i$ (denoted by $h$), $\mathord{\text{.card}}\left(\mathord{\text{selfAdjoint}}\left(k\right)\right)^{2}$ equals $\mathord{\text{Nat.card}}\left(k\right)$ and $\mathord{\text{.card}}\left(\mathord{\text{selfAdjoint}}\left(k\right)\right) \bmod 4$ equals $3$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{StarRing}}\left(k\right)\right],\; \left[\mathord{\text{Finite}}\left(k\right)\right],\; i : k,\; a : i \cdot i = -1,\; h : \mathord{\text{star}}\left(i\right) \ne i, \\
\mathord{\text{.card}}\left(\mathord{\text{selfAdjoint}}\left(k\right)\right)^{2} = \mathord{\text{Nat.card}}\left(k\right) \land \mathord{\text{.card}}\left(\mathord{\text{selfAdjoint}}\left(k\right)\right) \bmod 4 = 3
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma card_selfAdjoint {k} [Field k] [StarRing k] [Finite k] {i : k} (a : i * i = -1) (h :
    star i ≠ i) : .card (selfAdjoint k) ^ 2 = Nat.card k ∧ .card (selfAdjoint k) % 4 = 3
```

## `StablyUnram.exists_sq_eq_q_of_inert`

> For stably unramified E and a finite place w with w = w̄, the norm of w is r² for a natural
> number r ≡ 3 mod 4.

**Lemma**

assuming $\mathord{\text{star}}\left(w\right)$ equals $w$ (denoted by $h$), There exists parameter $r$ such that $r^{2}$ equals $\mathord{\text{w.q}}$ and $r \bmod 4$ equals $3$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{star}}\left(w\right) = w, \\
\exists\, r,\quad r^{2} = \mathord{\text{w.q}} \land r \bmod 4 = 3
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma StablyUnram.exists_sq_eq_q_of_inert (h : star w = w) : ∃ r, r ^ 2 = w.q ∧ r % 4 = 3
```

## `isSplit_of_q_prime`

**Lemma**

For any parameter of type $\mathord{\text{w.q.Prime}}$ $h$, $\mathord{\text{w.IsSplit}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{w.q.Prime}}, \\
\mathord{\text{w.IsSplit}}
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma isSplit_of_q_prime (h : w.q.Prime) :
  w.IsSplit
```

## Lean context

```lean
open Nat NumberField StablyUnram FiniteField Ideal Quotient Fint selfAdjoint

variable {E} [Field E] [NumberField E] [IsCMField E] [StablyUnram E] {w : FinPlace E}
```
