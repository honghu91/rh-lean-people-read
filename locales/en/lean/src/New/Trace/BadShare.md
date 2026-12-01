# Mathematical notes on `BadShare.lean`

Source file `src/New/Trace/BadShare.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> Bad types have small share in the regular representation. For a product of groups GL_r(F_q),
> types that are not good have share at most a multiple of 1/q per factor plus a term decaying
> exponentially in the number of factors. This is a standard computation of Plancherel shares from
> Green's degree formula and counts of squarefree and primitive polynomials over F_q, followed by a
> union bound over the factors. Related work: Green, The characters of the finite general linear
> groups, 1955; Dudko, Plancherel measures for GL(n,q), arXiv 0806.1345, 2008; Lidl–Niederreiter,
> Finite Fields, ch. 3, 1983.
> 
> Good types and cubic twists of cuspidal characters. For r = 3, 9, 27, … and q ≡ 1 mod 9, a cuspidal
> character of GL_r(F_q) from a faithful character of F_{q^r}^× has a cubic twist of the same kind
> that avoids two given ones and agrees with it off irreducible characteristic polynomials. The twist
> claim holds because cuspidal characters vanish off powers of irreducible polynomials by Green's
> character table and the determinant is a cube for proper powers, and the rest is finite-field
> counting. Related work: Green, The characters of the finite general linear groups, 1955;
> Lidl–Niederreiter, Finite Fields, ch. 2–3, 1983.
> 
> This file: The bound `bad_share_le` for the share of bad types. Primitive labels: stable under
> scaling of roots; norm of a generator generates. A
> primitive cuspidal character has a cubic twist agreeing off irreducible characteristic
> polynomials.

## `IsPrimitiveLabel`

> c is a primitive label of degree r: an irreducible label of degree r (`IsLabel`) with a
> root of multiplicative order q^r − 1 in the algebraic closure, q = |k|.

**Definition of the proposition**

For any parameter $r$, parameter of type $k\left[X\right]$ $c$, $\mathord{\text{IsLabel}}\left(r, c\right)$ holds and ($\mathord{\text{Irreducible}}\left(c\right)$ holds and (There exists parameter of type $\mathord{\text{AlgebraicClosure}}\left(k\right)$ $\xi$ such that $\mathord{\text{c.aeval}}\left(\xi\right)$ equals $0$ and $\mathord{\text{IsPrimitiveRoot}}\left(\xi, \mathord{\text{.card}}\left(k\right)^{r} - 1\right)$ holds)).

$$
\begin{gathered}
\forall\, r,\; c : k\left[X\right], \\
\mathord{\text{IsLabel}}\left(r, c\right) \land \mathord{\text{Irreducible}}\left(c\right) \land \left(\exists\, \xi : \mathord{\text{AlgebraicClosure}}\left(k\right),\quad \mathord{\text{c.aeval}}\left(\xi\right) = 0 \land \mathord{\text{IsPrimitiveRoot}}\left(\xi, \mathord{\text{.card}}\left(k\right)^{r} - 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
def IsPrimitiveLabel r (c : k[X]) := IsLabel r c ∧ Irreducible c ∧
  ∃ ξ : AlgebraicClosure k, c.aeval ξ = 0 ∧ IsPrimitiveRoot ξ (.card k ^ r - 1)
```

## `IsPrimitiveLabel.scaleRoots`

> Let a ∈ k^× with a^M = 1, M ≥ 1 and M² dividing |k| − 1. If c is primitive for r
> (irreducible, with a root of order |k|^r − 1), so is the polynomial whose roots are a times
> those of c.

**Lemma**

For any parameter $M$, assuming $\mathord{\text{a.1}}^{M}$ equals $1$ (denoted by $\mathord{\text{ha}}$) and $M^{2}$ divides $\mathord{\text{.card}}\left(k\right) - 1$ (denoted by $\mathord{\text{hM}}$), if $\mathord{\text{IsPrimitiveLabel}}\left(r, c\right)$ holds, then $\mathord{\text{IsPrimitiveLabel}}\left(r, \mathord{\text{c.scaleRoots}}\left(a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, M,\; \mathord{\text{ha}} : \mathord{\text{a.1}}^{M} = 1,\; \mathord{\text{hM}} : M^{2} \mid \mathord{\text{.card}}\left(k\right) - 1, \\
\mathord{\text{IsPrimitiveLabel}}\left(r, c\right)\;\Longrightarrow \\
\mathord{\text{IsPrimitiveLabel}}\left(r, \mathord{\text{c.scaleRoots}}\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma IsPrimitiveLabel.scaleRoots {M} (ha : a.1 ^ M = 1) (hM : M ^ 2 ∣ .card k - 1) :
  IsPrimitiveLabel r c → IsPrimitiveLabel r (c.scaleRoots a)
```

## `IsPrimitiveLabel.isPrimitiveRoot_prod_roots`

> The norm of a generator is a generator: for a primitive label c of degree r, the product of
> its roots has order |k| − 1, and for one exponent e it equals ξ^e for every root ξ.

**Lemma**

For any parameter of type $\mathord{\text{IsPrimitiveLabel}}\left(r, c\right)$ $\mathord{\text{hc}}$, $\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{c.aroots}}\left(\mathord{\text{AlgebraicClosure}}\left(k\right)\right).\mathord{\text{prod}}, \mathord{\text{.card}}\left(k\right) - 1\right)$ holds and (There exists parameter $e$ such that For any parameter $\xi$, if $\xi$ belongs to $\mathord{\text{c.aroots}}\left(\mathord{\text{AlgebraicClosure}}\left(k\right)\right)$, then $\xi^{e}$ equals $\mathord{\text{c.aroots}}\left(\mathord{\text{\_}}\right).\mathord{\text{prod}}$).

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \mathord{\text{IsPrimitiveLabel}}\left(r, c\right), \\
\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{c.aroots}}\left(\mathord{\text{AlgebraicClosure}}\left(k\right)\right).\mathord{\text{prod}}, \mathord{\text{.card}}\left(k\right) - 1\right) \land \left(\exists\, e,\quad \forall\, \xi,\quad \xi \in \mathord{\text{c.aroots}}\left(\mathord{\text{AlgebraicClosure}}\left(k\right)\right) \Longrightarrow \xi^{e} = \mathord{\text{c.aroots}}\left(\mathord{\text{\_}}\right).\mathord{\text{prod}}\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma IsPrimitiveLabel.isPrimitiveRoot_prod_roots (hc : IsPrimitiveLabel r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (.card k - 1) ∧ ∃ e, ∀ ξ ∈ c.aroots
  (AlgebraicClosure k), ξ ^ e = (c.aroots _).prod
```

## `goodTuples`

> The set of tuples (c_w) of polynomials over the finite fields k_w, each an allowed label of
> degree r (no root x with x^M = 1), with at least one c_w irreducible with a primitive root.

**Definition**

Given parameter $\iota$, $\iota$ is a finite type, parameter of type $\iota \to \mathord{\text{\_}}$ $k$, an instance of $\forall\, w,\quad \mathord{\text{Field}}\left(k\left(w\right)\right)$ is available, an instance of $\forall\, w,\quad \mathord{\text{Finite}}\left(k\left(w\right)\right)$ is available, parameter $M$, $r$, define $\mathord{\text{goodTuples}}\left(\iota, k, M, r\right)$ as $\left\{ c \in \mathord{\text{Fintype.piFinset}}\left(w \mapsto \mathord{\text{monicsOfDegree}}\left(k\left(w\right), r\right)\right) \;\middle|\; \left(\forall\, w,\quad \mathord{\text{IsLabel}}\left(r, c\left(w\right)\right) \land \left(\forall\, x,\quad x^{M} = 1 \Longrightarrow \neg c\left(w\right).\mathord{\text{IsRoot}}\left(x\right)\right)\right) \land \left(\exists\, w,\quad \mathord{\text{IsPrimitiveLabel}}\left(r, c\left(w\right)\right)\right) \right\}$.

$$
\mathord{\text{goodTuples}}\left(\iota, k, M, r\right) = \left\{ c \in \mathord{\text{Fintype.piFinset}}\left(w \mapsto \mathord{\text{monicsOfDegree}}\left(k\left(w\right), r\right)\right) \;\middle|\; \left(\forall\, w,\quad \mathord{\text{IsLabel}}\left(r, c\left(w\right)\right) \land \left(\forall\, x,\quad x^{M} = 1 \Longrightarrow \neg c\left(w\right).\mathord{\text{IsRoot}}\left(x\right)\right)\right) \land \left(\exists\, w,\quad \mathord{\text{IsPrimitiveLabel}}\left(r, c\left(w\right)\right)\right) \right\}
$$

**Lean declaration (line 55)**

```lean
noncomputable def goodTuples {ι} [Fintype ι] {k : ι → _} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    M r := {c ∈ Fintype.piFinset fun w ↦ monicsOfDegree (k w) r |
  (∀ w, IsLabel r (c w) ∧ ∀ x, x ^ M = 1 → ¬(c w).IsRoot x) ∧ ∃ w, IsPrimitiveLabel r (c w)}
```

## `exists_labelIdem_eq_off_irreducible`

> Let |k| ≡ 1 mod 9, r = |n| = 3^{a+1}, and S, T have at most one element each. Some P has
> e_P(g) = e_c(g) for all g with reducible characteristic polynomial and, if c is a primitive label of
> degree r, is one outside S ∪ T.
> 
> Good types and cubic twists of cuspidal characters.

**Lemma**

For any parameter $k$, $n$, $a$, parameter $c$, parameter of type $\mathord{\text{Set}}\left(k\left[X\right]\right)$ $S$, $T$, parameter of type $\mathord{\text{S.Subsingleton}}$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{T.Subsingleton}}$ $\mathord{\text{hT}}$, assuming $k$ is a field and an instance of $\mathord{\text{Finite}}\left(k\right)$ is available and $n$ is a finite type and $\mathord{\text{Fintype.card}}\left(n\right)$ equals $3^{a + 1}$ (denoted by $\mathord{\text{hr}}$) and $9$ divides $\mathord{\text{.card}}\left(k\right) - 1$ (denoted by $\mathord{\text{hq}}$), There exists parameter $P$ such that (if $\mathord{\text{IsPrimitiveLabel}}\left(\mathord{\text{Fintype.card}}\left(n\right), c\right)$ holds, then $\mathord{\text{IsPrimitiveLabel}}\left(\mathord{\text{Fintype.card}}\left(n\right), P\right)$ holds and $P$ does not belong to $S \cup T$) and (For any parameter $g$, if it is not the case that $\mathord{\text{Irreducible}}\left(\mathord{\text{g.1.charpoly}}\right)$ holds, then $\mathord{\text{labelIdem}}\left(n, c\right).\mathord{\text{coeff}}\left(g\right)$ equals $\mathord{\text{labelIdem}}\left(n, P\right).\mathord{\text{coeff}}\left(g\right)$).

$$
\begin{gathered}
\forall\, k, n, a,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{Finite}}\left(k\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \mathord{\text{hr}} : \mathord{\text{Fintype.card}}\left(n\right) = 3^{a + 1},\; \mathord{\text{hq}} : 9 \mid \mathord{\text{.card}}\left(k\right) - 1,\; c,\; S, T : \mathord{\text{Set}}\left(k\left[X\right]\right),\; \mathord{\text{hS}} : \mathord{\text{S.Subsingleton}},\; \mathord{\text{hT}} : \mathord{\text{T.Subsingleton}}, \\
\exists\, P,\quad \left(\mathord{\text{IsPrimitiveLabel}}\left(\mathord{\text{Fintype.card}}\left(n\right), c\right) \Longrightarrow \mathord{\text{IsPrimitiveLabel}}\left(\mathord{\text{Fintype.card}}\left(n\right), P\right) \land P \notin S \cup T\right) \land \left(\forall\, g,\quad \neg \mathord{\text{Irreducible}}\left(\mathord{\text{g.1.charpoly}}\right) \Longrightarrow \mathord{\text{labelIdem}}\left(n, c\right).\mathord{\text{coeff}}\left(g\right) = \mathord{\text{labelIdem}}\left(n, P\right).\mathord{\text{coeff}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma exists_labelIdem_eq_off_irreducible {k n a} [Field k] [Finite k] [Fintype n] (hr :
  Fintype.card n = 3 ^ (a + 1)) (hq : 9 ∣ .card k - 1) c {S T : Set k[X]} (hS : S.Subsingleton)
  (hT : T.Subsingleton) : ∃ P, (IsPrimitiveLabel (Fintype.card n) c →
  IsPrimitiveLabel (Fintype.card n) P ∧ P ∉ S ∪ T) ∧ ∀ g, ¬Irreducible g.1.charpoly →
  (labelIdem n c).coeff g = (labelIdem n P).coeff g
```

## `bad_share_le`

> Bad share: take f fields of order q, 1 < r = |n| < q, M ≥ 1, (1+M+2r)/q ≤ ε ≤ 1, 2r(2r log
> q + 1)L ≤ f. For e the sum of `tupleIdem` over `goodTuples` M r, Re (1 − e)(1) ≤ fε + exp(−L).
> 
> Bad types have small share in the regular representation.

**Lemma**

For any parameter $n$, $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $k$, natural number $q$, $M$, $r$, $f$, real number $\varepsilon$, $L$, assuming $n$ is a finite type and $\iota$ is a finite type and an instance of $\forall\, w,\quad \mathord{\text{Field}}\left(k\left(w\right)\right)$ is available and an instance of $\forall\, w,\quad \mathord{\text{Finite}}\left(k\left(w\right)\right)$ is available and $M$ is nonzero and For any parameter $w$, $\mathord{\text{.card}}\left(k\left(w\right)\right)$ equals $q$ (denoted by $\mathord{\text{hq}}$) and $\mathord{\text{card}}\left(n\right)$ equals $r$ (denoted by $\mathord{\text{hr}}$) and $\mathord{\text{card}}\left(\iota\right)$ equals $f$ (denoted by $\mathord{\text{hf}}$) and $1$ is less than $r$ (denoted by $\mathord{\text{hn}}$) and $r$ is less than $q$ (denoted by $\mathord{\text{h2}}$) and $\varepsilon$ is less than or equal to $1$ (denoted by $\mathord{\text{hε}}$) and $\frac{1 + M + 2 \cdot r}{q}$ is less than or equal to $\varepsilon$ (denoted by $\mathord{\text{hs}}$) and $2 \cdot r \cdot \left(2 \cdot \left(r \cdot \mathord{\text{.log}}\left(q\right)\right) + 1\right) \cdot L$ is less than or equal to $f$ (denoted by $\mathord{\text{hL}}$), $\left(1 - \sum_{c \in \mathord{\text{goodTuples}}\left(M, r\right)} \mathord{\text{tupleIdem}}\left(\left(k := k\right), n, c\right)\right).\mathord{\text{coeff}}\left(1\right).\mathord{\text{re}}$ is less than or equal to $f \cdot \varepsilon + \mathord{\text{exp}}\left(-L\right)$.

$$
\begin{gathered}
\forall\, n, \iota,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; k : \iota \to \mathord{\text{\_}},\; \left[\forall\, w,\quad \mathord{\text{Field}}\left(k\left(w\right)\right)\right],\; \left[\forall\, w,\quad \mathord{\text{Finite}}\left(k\left(w\right)\right)\right],\; q, M, r, f\in \mathbb{N},\; \left[M\ne 0\right],\; \varepsilon, L\in \mathbb{R},\; \mathord{\text{hq}} : \forall\, w,\quad \mathord{\text{.card}}\left(k\left(w\right)\right) = q,\; \mathord{\text{hr}} : \mathord{\text{card}}\left(n\right) = r,\; \mathord{\text{hf}} : \mathord{\text{card}}\left(\iota\right) = f,\; \mathord{\text{hn}} : 1 < r,\; \mathord{\text{h2}} : r < q,\; \mathord{\text{hε}} : \varepsilon \le 1,\; \mathord{\text{hs}} : \frac{1 + M + 2 \cdot r}{q} \le \varepsilon,\; \mathord{\text{hL}} : 2 \cdot r \cdot \left(2 \cdot \left(r \cdot \mathord{\text{.log}}\left(q\right)\right) + 1\right) \cdot L \le f, \\
\left(1 - \sum_{c \in \mathord{\text{goodTuples}}\left(M, r\right)} \mathord{\text{tupleIdem}}\left(\left(k := k\right), n, c\right)\right).\mathord{\text{coeff}}\left(1\right).\mathord{\text{re}} \le f \cdot \varepsilon + \mathord{\text{exp}}\left(-L\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma bad_share_le {n ι} [Fintype n] [Fintype ι] {k : ι → _}
    [∀ w, Field (k w)] [∀ w, Finite (k w)] {q M r f : ℕ} [NeZero M] (ε L : ℝ) (hq : ∀ w, .card (k w)
    = q) (hr : card n = r) (hf : card ι = f) (hn : 1 < r) (h2 : r < q) (hε : ε ≤ 1)
    (hs : (1 + M + 2 * r) / q ≤ ε) (hL : 2 * r * (2 * (r * .log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + exp (-L)
```

## Lean context

```lean
open Polynomial Finset Nat Fint Fintype Real minpoly ComplexOrder AlgebraicClosure

variable {k} [Field k] [Finite k] {c : k[X]} (a : kˣ) {r}
```
