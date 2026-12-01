# Mathematical notes on `EqualLinesOrbit.lean`

Source file `src/New/Seesaw/EqualLinesOrbit.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> Part of: Unfolded periods as finite sums with controlled denominators (see
> New.Seesaw.SeesawTheorem).
> 
> This file: Lattice bases adapted to the flag, their diagonal lines, nearness and glue conditions.
> Lattices with equal adapted lines lie in one double coset, by integral Witt.

## `flagOrder`

> The numbering of the basis indices used for triangularity: 4i + 1 on the i-th string vector
> (0 ≤ i < s) and 2s on the indices of X.

**Definition**

Given parameter $i$, define $\mathord{\text{flagOrder}}\left(i\right)$ as $\mathord{\text{e.symm}}\left(i\right).\mathord{\text{elim}}\left(\mathord{\text{\_}} \mapsto 2 \cdot s, \left(4 \cdot \mathord{\cdot}.1 + 1\right)\right)$.

$$
\mathord{\text{flagOrder}}\left(i\right) = \mathord{\text{e.symm}}\left(i\right).\mathord{\text{elim}}\left(\mathord{\text{\_}} \mapsto 2 \cdot s, \left(4 \cdot \mathord{\cdot}.1 + 1\right)\right)
$$

**Lean declaration (line 18)**

```lean
def flagOrder i := (e.symm i).elim (fun _ ↦ 2 * s) (4 * ·.1 + 1)
```

## `mul_apply_string_of_blockTriangular`

> For matrices A, B block triangular for the order `flagOrder` e and a string index i = e(a),
> the (i,i) entry of AB is the product of the (i,i) entries of A and B.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 24)**

```lean
lemma mul_apply_string_of_blockTriangular {e : X ⊕ Fin s ≃ ι} {R} [CommRing R] {A B} (h :
  BlockTriangular (R := R) A (flagOrder
  e)) (h' : BlockTriangular B (flagOrder e)) a : letI i := e (.inr a); (A * B) i i =
    A i i * B i i := sum_eq_single _ ((reindex_equiv e).1.2 (by grind [flagOrder, BlockTriangular]))
```

## `Grading.IsAdaptedBasis`

> The conditions that b is block triangular for `flagOrder`, spans the same Ô-lattice as x, and
> has diagonal entry β_i at the i-th string vector.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 31)**

```lean
structure Grading.IsAdaptedBasis (x b : GL ι (𝔸f E)) (β : _ → (𝔸f E)ˣ) where
  triangular : b.1.BlockTriangular (flagOrder Y.indexEquiv)
  integral : b⁻¹ * x ∈ intGL ι (Ô E)
  diag_eq i : b (Y.indexEquiv (.inr i)) (Y.indexEquiv (.inr i)) = β i
```

## `Grading.IsAdaptedAt`

> For y in G_f: b is an adapted basis (`Grading.IsAdaptedBasis`), with string diagonal β, of the
> lattice spanned by the columns of x_f·y, x_f the finite frame of V.

**Abbreviation**

define $\mathord{\text{Grading.IsAdaptedAt}}$ as $\mathord{\text{Y.IsAdaptedBasis}}\left(\mathord{\text{V.xFin}} \cdot y\right)$.

$$
\mathord{\text{Grading.IsAdaptedAt}} = \mathord{\text{Y.IsAdaptedBasis}}\left(\mathord{\text{V.xFin}} \cdot y\right)
$$

**Lean declaration (line 38)**

```lean
abbrev Grading.IsAdaptedAt := Y.IsAdaptedBasis (V.xFin * y)
```

## `Grading.HasNearLines`

> The lattice of x has an adapted basis whose i-th string entry has the valuations of (a/ā)^n
> c_i, exactly off Q ∪ Q̄ and within k on it; c_i = 1 (s odd), else a⁻¹ (2i < s) or ā.

**Definition of the proposition**

For any parameter $a$, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $Q$, natural number $n$, $k$, parameter $x$, There exists parameter $b$, $\beta$ such that $\mathord{\text{Y.IsAdaptedAt}}\left(x, b, \beta\right)$ holds and (For any parameter $i$, $w$, $\left\lvert \mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right) - \mathord{\text{ideleLogVal}}\left(\frac{a}{\mathord{\text{star}}\left(a\right)}^{n} \cdot \mathord{\text{ite}}\left(\mathord{\text{Odd}}\left(s\right), 1, \mathord{\text{ite}}\left(2 \cdot i < s, a^{-1}, \mathord{\text{star}}\left(a\right)\right)\right), w\right) \right\rvert$ is less than or equal to $\mathord{\text{ite}}\left(w \in Q \lor \mathord{\text{star}}\left(w\right) \in Q, \uparrow k, 0\right)$).

$$
\begin{gathered}
\forall\, a,\; Q : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right),\; n, k\in \mathbb{N},\; x, \\
\exists\, b, \beta,\quad \mathord{\text{Y.IsAdaptedAt}}\left(x, b, \beta\right) \land \left(\forall\, i, w,\quad \left\lvert \mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right) - \mathord{\text{ideleLogVal}}\left(\frac{a}{\mathord{\text{star}}\left(a\right)}^{n} \cdot \mathord{\text{ite}}\left(\mathord{\text{Odd}}\left(s\right), 1, \mathord{\text{ite}}\left(2 \cdot i < s, a^{-1}, \mathord{\text{star}}\left(a\right)\right)\right), w\right) \right\rvert \le \mathord{\text{ite}}\left(w \in Q \lor \mathord{\text{star}}\left(w\right) \in Q, \uparrow k, 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
def Grading.HasNearLines a (Q : Finset _) (n k : ℕ) x := ∃ b β, Y.IsAdaptedAt x b β ∧ ∀ i w,
  |ideleLogVal (β i) w - ideleLogVal ((a /
  star a) ^ n * ite (Odd s) 1 (ite (2 * i < s) a⁻¹ (star a))) w| ≤ ite (w ∈ Q ∨ star w ∈ Q) ↑k 0
```

## `Grading.exists_isAdaptedAt`

**Lemma**

There exists parameter $b$, $\beta$ such that $\mathord{\text{Y.IsAdaptedAt}}\left(y, b, \beta\right)$ holds.

$$
\exists\, b, \beta,\quad \mathord{\text{Y.IsAdaptedAt}}\left(y, b, \beta\right)
$$

**Lean declaration (line 46)**

```lean
lemma Grading.exists_isAdaptedAt : ∃ b β, Y.IsAdaptedAt y b β
```

## `Grading.IsAdaptedAt.gram_string_entry`

**Lemma**

For any parameter of type $\mathord{\text{Y.IsAdaptedAt}}\left(y, b, \beta\right)$ $h$, parameter $i$, $j$, assuming $X$ is a finite type and $j$ is less than or equal to $\mathord{\text{i.rev}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{letI}}\left(k\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(X\right)\right],\; h : \mathord{\text{Y.IsAdaptedAt}}\left(y, b, \beta\right),\; i, j,\; \mathord{\text{hj}} : j \le \mathord{\text{i.rev}}, \\
\mathord{\text{letI}}\left(k\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma Grading.IsAdaptedAt.gram_string_entry [Fintype X] (h : Y.IsAdaptedAt y b β) i j (hj : j ≤
  i.rev) : letI k
```

## `Grading.IsAdaptedBasis.inv`

**Lemma**

For any parameter of type $\mathord{\text{Y.IsAdaptedBasis}}\left(g, b, \beta\right)$ $h$, $\mathord{\text{Y.IsAdaptedBasis}}\left(b^{-1}, b^{-1}, \beta^{-1}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Y.IsAdaptedBasis}}\left(g, b, \beta\right), \\
\mathord{\text{Y.IsAdaptedBasis}}\left(b^{-1}, b^{-1}, \beta^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma Grading.IsAdaptedBasis.inv (h : Y.IsAdaptedBasis g b β) : Y.IsAdaptedBasis b⁻¹ b⁻¹ β⁻¹
```

## `Grading.IsAdaptedBasis.ideleLogVal_le`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(\mathord{\text{v.integer}}, \left(g^{-1} \cdot g'\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right).1\right)$ $e$, parameter $i$, $\mathord{\text{ideleLogVal}}\left(\mathord{\text{β'}}\left(i\right), w\right)$ is less than or equal to $\mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{IsIntMatrix}}\left(\mathord{\text{v.integer}}, \left(g^{-1} \cdot g'\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right).1\right),\; i, \\
\mathord{\text{ideleLogVal}}\left(\mathord{\text{β'}}\left(i\right), w\right) \le \mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma Grading.IsAdaptedBasis.ideleLogVal_le (e : IsIntMatrix v.integer
  ((g⁻¹ * g').map (evalAt w)).1) i : ideleLogVal (β' i) w ≤ ideleLogVal (β i) w
```

## `Grading.IsAdaptedBasis.ideleLogVal_eq`

**Lemma**

For any parameter $i$, assuming $\mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ equals $\mathord{\text{g'.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ (denoted by $e$), $\mathord{\text{ideleLogVal}}\left(\mathord{\text{β'}}\left(i\right), w\right)$ equals $\mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) = \mathord{\text{g'.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right),\; i, \\
\mathord{\text{ideleLogVal}}\left(\mathord{\text{β'}}\left(i\right), w\right) = \mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma Grading.IsAdaptedBasis.ideleLogVal_eq (e : g.map (evalAt w) = g'.map (evalAt w)) i :
  ideleLogVal (β' i) w = ideleLogVal (β i) w
```

## `Grading.IsAdaptedAt.exists_mem_besselFin`

> For E stably unramified (`StablyUnram`): if x, x′ have adapted bases whose string diagonal
> entries β_i, β′_i have equal valuations at all finite places whenever 2i < s, then x′kx⁻¹
> lies in `Grading.besselFin` for some k in K_0.

**Lemma**

For any parameter $E$, $X$, $\iota$, parameter $\varepsilon$, $s$, $N$, parameter of type $\mathord{\text{Space}}\left(E, \iota, \varepsilon\right)$ $V$, parameter of type $\mathord{\text{Grading}}\left(V, N, X, s\right)$ $Y$, parameter $x$, $x'$, $b$, $b'$, $\beta$, $\mathord{\text{β'}}$, parameter of type $\mathord{\text{Y.IsAdaptedAt}}\left(x, b, \beta\right)$ $h$, parameter of type $\mathord{\text{Y.IsAdaptedAt}}\left(x', b', \mathord{\text{β'}}\right)$ $h'$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $\iota$ is a finite type and $X$ is a finite type and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and For any parameter $i$, $w$, if $i$ is less than or equal to $\mathord{\text{i.rev}}$, then $\mathord{\text{ideleLogVal}}\left(\mathord{\text{β'}}\left(i\right), w\right)$ equals $\mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right)$ (denoted by $l$), There exists parameter $k$ such that $k$ belongs to $\mathord{\text{Kf}}\left(E, \iota\right)$ and $x' \cdot k \cdot x^{-1}$ belongs to $\mathord{\text{Y.besselFin}}$.

$$
\begin{gathered}
\forall\, E, X, \iota,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \left[\mathord{\text{Fintype}}\left(X\right)\right],\; \varepsilon, s, N,\; V : \mathord{\text{Space}}\left(E, \iota, \varepsilon\right),\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; Y : \mathord{\text{Grading}}\left(V, N, X, s\right),\; x, x', b, b', \beta, \mathord{\text{β'}},\; h : \mathord{\text{Y.IsAdaptedAt}}\left(x, b, \beta\right),\; h' : \mathord{\text{Y.IsAdaptedAt}}\left(x', b', \mathord{\text{β'}}\right),\; l : \forall\, i, w,\quad i \le \mathord{\text{i.rev}} \Longrightarrow \mathord{\text{ideleLogVal}}\left(\mathord{\text{β'}}\left(i\right), w\right) = \mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right), \\
\exists\, k,\quad k \in \mathord{\text{Kf}}\left(E, \iota\right) \land x' \cdot k \cdot x^{-1} \in \mathord{\text{Y.besselFin}}
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma Grading.IsAdaptedAt.exists_mem_besselFin {E X ι} [Field E] [CMType E] [Fintype ι] [Fintype X]
  {ε s N} {V : Space E ι ε} [StablyUnram E] {Y : Grading V N X s} {x x' b b' β β'} (h :
  Y.IsAdaptedAt x b β) (h' : Y.IsAdaptedAt x' b' β') (l : ∀ i w, i ≤ i.rev → ideleLogVal (β' i) w =
  ideleLogVal (β i) w) : ∃ k ∈ Kf E ι, x' * k * x⁻¹ ∈ Y.besselFin
```

## Lean context

```lean
open Fintype Matrix Valued Space WithZero MatMul

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] {ε s N} {V : Space E ι ε}
  (e : X ⊕ Fin s ≃ ι) (Y : Grading V N X s) (y : Gf E ι)

attribute [local simp] blockTriangular_inv_of_blockTriangular ideleLogVal mul_assoc v_inv

variable {w} {Y : Grading V N X s} {y : Gf E ι} {b β g g' b' β'} (h : Y.IsAdaptedBasis g b β) (h' :
  Y.IsAdaptedBasis g' b' β')

include h h'

omit h h'
```
