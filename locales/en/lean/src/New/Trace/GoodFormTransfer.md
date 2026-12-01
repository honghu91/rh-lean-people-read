# Mathematical notes on `GoodFormTransfer.lean`

Source file `src/New/Trace/GoodFormTransfer.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> Good forms on different unitary groups have equal traces. On the unitary groups U(Y₀) of the
> rows and U(W_j), the sources of the single lifts, a Hecke eigensystem admits at most one primitive
> cuspidal type at a given prime above g, so good forms on these groups have equal Hecke traces,
> determinants, dimension and eigensystems. Transfer between inner forms for representations
> supercuspidal at two split places, multiplicity one and unicity of depth-zero types are known, and
> equal Hecke traces follow by a simple trace formula. Related work: Harris–Labesse, Conditional base
> change for unitary groups, 2004; Labesse, Changement de base CM et séries discrètes, 2011; Latham,
> Unicity of types for depth-zero supercuspidal representations, 2017.

## `exists_common_hecke_rallis`

> Assume `HasGap` for the signatures s, s' of V, V'. If a, a' times the series with terms
> `Data.rallisTerm` converge to B(z, y) on V and B'(z, y) on V' for all z, y, one p in
> `Data.heckeAlgebra` has B = a⟨z, py⟩ and B' = a'⟨z, py⟩.

**Lemma**

For any parameter $\mathord{\text{ϑ}}$, $j$, parameter $a$, $a'$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathbb{C}$ $B$, $B'$, parameter of type $\forall\, z, y,\quad \mathord{\text{HasSum}}\left(\left(a \cdot \mathord{\text{D.rallisTerm}}\left(\mathord{\text{ϑ}}, j, V, z, y, \mathord{\cdot}\right)\right), B\left(z, y\right)\right)$ $h$, parameter of type $\forall\, z, y,\quad \mathord{\text{HasSum}}\left(\left(a' \cdot \mathord{\text{D.rallisTerm}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, z, y, \mathord{\cdot}\right)\right), B'\left(z, y\right)\right)$ $h'$, There exists parameter of type $\mathord{\text{D.heckeAlgebra}}$ $p$ such that (For any parameter $z$, $y$, $B\left(z, y\right)$ equals $a \cdot \mathord{\text{inner}}\left(\mathbb{C}, z, \mathord{\text{p.1}}\left(V, y\right)\right)$) and (For any parameter $z$, $y$, $B'\left(z, y\right)$ equals $a' \cdot \mathord{\text{inner}}\left(\mathbb{C}, z, \mathord{\text{p.1}}\left(V', y\right)\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{ϑ}}, j,\; a, a',\; B, B' : \mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathbb{C},\; h : \forall\, z, y,\quad \mathord{\text{HasSum}}\left(\left(a \cdot \mathord{\text{D.rallisTerm}}\left(\mathord{\text{ϑ}}, j, V, z, y, \mathord{\cdot}\right)\right), B\left(z, y\right)\right),\; h' : \forall\, z, y,\quad \mathord{\text{HasSum}}\left(\left(a' \cdot \mathord{\text{D.rallisTerm}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, z, y, \mathord{\cdot}\right)\right), B'\left(z, y\right)\right), \\
\exists\, p : \mathord{\text{D.heckeAlgebra}},\quad \left(\forall\, z, y,\quad B\left(z, y\right) = a \cdot \mathord{\text{inner}}\left(\mathbb{C}, z, \mathord{\text{p.1}}\left(V, y\right)\right)\right) \land \left(\forall\, z, y,\quad B'\left(z, y\right) = a' \cdot \mathord{\text{inner}}\left(\mathbb{C}, z, \mathord{\text{p.1}}\left(V', y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma exists_common_hecke_rallis ϑ j {a a'} {B B' : _ → _ → ℂ} (h : ∀ z y,
  HasSum (a * D.rallisTerm ϑ j V z y ·) (B z y))
  (h' : ∀ z y, HasSum (a' * D.rallisTerm ϑ j _ z y ·) (B' z y)) : ∃ p : D.heckeAlgebra,
  (∀ z y, B z y = a * inner ℂ z (p.1 V y)) ∧ ∀ z y, B' z y = a' * inner ℂ z (p.1 V' y)
```

## `trace_heckeOnGood_eq`

> For spaces V, V' satisfying `Data.HasRigidLabels`, with finite-dimensional spaces of forms of
> principal level g (by `HasGap`), each p in `Data.heckeAlgebra` has the same trace on the good forms
> of V and of V'.
> 
> Good forms on different unitary groups have equal traces.

**Lemma**

For any parameter $p$, $\mathord{\text{trace}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{D.heckeOnGood}}\left(V, p\right)\right)$ equals $\mathord{\text{trace}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{D.heckeOnGood}}\left(V', p\right)\right)$.

$$
\begin{gathered}
\forall\, p, \\
\mathord{\text{trace}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{D.heckeOnGood}}\left(V, p\right)\right) = \mathord{\text{trace}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{D.heckeOnGood}}\left(V', p\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma trace_heckeOnGood_eq p : trace ℂ _ (D.heckeOnGood V p) = trace ℂ _ (D.heckeOnGood V' p)
```

## `det_heckeOnGood_eq`

> For spaces V, V' satisfying `Data.HasRigidLabels`, with finite-dimensional spaces of forms of
> principal level g (by `HasGap`), each p in `Data.heckeAlgebra` has the same determinant on the good
> forms of V and of V'.

**Lemma**

For any parameter $p$, $\mathord{\text{D.heckeOnGood}}\left(V, p\right).\mathord{\text{det}}$ equals $\mathord{\text{D.heckeOnGood}}\left(V', p\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, p, \\
\mathord{\text{D.heckeOnGood}}\left(V, p\right).\mathord{\text{det}} = \mathord{\text{D.heckeOnGood}}\left(V', p\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma det_heckeOnGood_eq p : (D.heckeOnGood V p).det = (D.heckeOnGood V' p).det
```

## `goodForms_inf_eigenPart_eq_bot`

> Let V, V' satisfy `Data.HasRigidLabels` and have finite-dimensional spaces of forms of principal
> level g. If no nonzero good form on V' lies in the q-part (Hecke eigensystem q), then no
> nonzero good form on V does.

**Lemma**

For any parameter $q$, assuming $\mathord{\text{D.goodForms}}\left(V'\right) \sqcap \mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, q\right)$ equals $\bot$ (denoted by $e$), $\mathord{\text{D.goodForms}}\left(V\right) \sqcap \mathord{\text{D.eigenPart}}\left(V, q\right)$ equals $\bot$.

$$
\begin{gathered}
\forall\, q,\; e : \mathord{\text{D.goodForms}}\left(V'\right) \sqcap \mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, q\right) = \bot, \\
\mathord{\text{D.goodForms}}\left(V\right) \sqcap \mathord{\text{D.eigenPart}}\left(V, q\right) = \bot
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma goodForms_inf_eigenPart_eq_bot {q} (e : D.goodForms V' ⊓ D.eigenPart _ q = ⊥) :
  D.goodForms V ⊓ D.eigenPart V q = ⊥
```

## `finrank_rows_eq_finrank_goodForms`

> For 1 ≤ j ≤ m, the space of rows (good forms on Y₀) has the same complex dimension as the
> space of good forms on W_j.

**Lemma**

For any parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, $\mathord{\text{D.rowDim}}$ equals $\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.goodForms}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right)\right)$.

$$
\begin{gathered}
\forall\, j : \mathord{\text{D.LiftIndex}}, \\
\mathord{\text{D.rowDim}} = \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.goodForms}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma finrank_rows_eq_finrank_goodForms (j : D.LiftIndex) : D.rowDim =
    finrank ℂ (D.goodForms (D.spaceW j))
```

## Lean context

```lean
namespace Data

open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint

attribute [-instance] instCommRing instSemiring instCommSemiring GradeZero.instRing OneMemClass.one
  AddSubgroupClass.sub
seal eigenPart

variable {P} (D : Data P) {s s'} {V : Space D.E _ s} {V' : Space D.E _ s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h] (o :
  D.HasRigidLabels V) (o' : D.HasRigidLabels V')

attribute [local instance high] Finite.linearMap Finite.map
  FiniteDimensional.finiteDimensional_submodule in

include o o'

omit o o'
```
