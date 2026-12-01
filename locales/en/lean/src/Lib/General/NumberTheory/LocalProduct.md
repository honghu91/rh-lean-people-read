# Mathematical notes on `LocalProduct.lean`

Source file `src/Lib/General/NumberTheory/LocalProduct.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: A finite product of completions is an instance of `SemilocalField`.

## `LocProd`

> The product of the completions E_w over the places w in P.

**Abbreviation**

Given parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $P$, define $\mathord{\text{LocProd}}\left(P\right)$ as $\forall\, w : P,\quad \mathord{\text{LocField}}\left(\mathord{\text{w.1}}\right)$.

$$
\mathord{\text{LocProd}}\left(P\right) = \forall\, w : P,\quad \mathord{\text{LocField}}\left(\mathord{\text{w.1}}\right)
$$

**Lean declaration (line 13)**

```lean
abbrev LocProd (P : Finset (FinPlace E)) := ∀ w : P, LocField w.1
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SemilocalField}}\left(\mathord{\text{LocProd}}\left(P\right)\right)$.

$$
\mathord{\text{SemilocalField}}\left(\mathord{\text{LocProd}}\left(P\right)\right)
$$

**Lean declaration (line 17)**

```lean
noncomputable instance :
  SemilocalField (LocProd P)
```

## `mem_O_locProd`

**Lemma**

For any parameter of type $\mathord{\text{LocProd}}\left(P\right)$ $x$, $x$ belongs to $\mathord{\text{SemilocalField.O}}$ if and only if (For any parameter $i$, $v\left(x\left(i\right)\right)$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, x : \mathord{\text{LocProd}}\left(P\right), \\
x \in \mathord{\text{SemilocalField.O}} \iff \left(\forall\, i,\quad v\left(x\left(i\right)\right) \le 1\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma mem_O_locProd {x : LocProd P} : x ∈ SemilocalField.O ↔ ∀ i, v (x i) ≤ 1
```

## Lean context

```lean
attribute [-simp] Subtype.forall

variable {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}

open Valued
```
