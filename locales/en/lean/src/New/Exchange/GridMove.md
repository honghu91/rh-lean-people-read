# Mathematical notes on `GridMove.lean`

Source file `src/New/Exchange/GridMove.lean`

Declarations identified: 44.
Declarations shown in the original Lean: 11.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).
> 
> This file: Tuples of matrices, tidy data on paths, and the periods of the staircase. Weights,
> levels, kernels and final period along the definite edges of the grids.

## `EdgeTuple`

> Tuples: for each ordered pair of nodes (P, P′), a matrix over the residue ring of
> `Data.gridModulus`, columns indexed by the basis of P, rows by that of P′.

**Abbreviation**

define $\mathord{\text{EdgeTuple}}$ as $\forall\, e : \mathord{\text{\_}} \times \mathord{\text{\_}},\quad \mathord{\text{Matrix}}\left(\mathord{\text{D'.NodeIndex}}\left(\mathord{\text{e.2}}\right), \mathord{\text{D'.NodeIndex}}\left(\mathord{\text{e.1}}\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)$.

$$
\mathord{\text{EdgeTuple}} = \forall\, e : \mathord{\text{\_}} \times \mathord{\text{\_}},\quad \mathord{\text{Matrix}}\left(\mathord{\text{D'.NodeIndex}}\left(\mathord{\text{e.2}}\right), \mathord{\text{D'.NodeIndex}}\left(\mathord{\text{e.1}}\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)
$$

**Lean declaration (line 21)**

```lean
abbrev EdgeTuple := ∀ e : _ × _,
  Matrix (D'.NodeIndex e.2) (D'.NodeIndex e.1) (gridModulus ϑ).ResRing
```

## `GridDatum`

> Data: complex linear functionals on the space of complex functions of tuples of matrices
> (`Data.EdgeTuple`).

**Abbreviation**

define $\mathord{\text{GridDatum}}$ as $\left(\mathord{\text{EdgeTuple}}\left(\mathord{\text{ϑ}}\right) \to \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$.

$$
\mathord{\text{GridDatum}} = \left(\mathord{\text{EdgeTuple}}\left(\mathord{\text{ϑ}}\right) \to \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}
$$

**Lean declaration (line 26)**

```lean
abbrev GridDatum := (EdgeTuple ϑ → ℂ) →ₗ[ℂ] ℂ
```

## `IsMuEdge`

> The μ-edges from p to q (those whose character `Data.edgeChar` carries the twist): the first
> index changes if p lies in the grid Z, and stays if p lies in the grid V.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Node}}$ $p$, $q$, $\mathord{\text{p.1}}$ holds if and only if $\mathord{\text{p.2.1}}$ does not equal $\mathord{\text{q.2.1}}$.

$$
\begin{gathered}
\forall\, p, q : \mathord{\text{Node}}, \\
\mathord{\text{p.1}} \iff \mathord{\text{p.2.1}} \ne \mathord{\text{q.2.1}}
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
abbrev IsMuEdge (p q : Node) := p.1 ↔ p.2.1 ≠ q.2.1
```

## `edgeChar`

> The character modulo 𝔪 of an edge: local components (ω_wϑ_w)^l on μ-edges (`Data.IsMuEdge`),
> else ω_w^l; l − 1 is the source's second index if the first indices agree, else its first.

**Definition**

Given parameter of type $\mathord{\text{\_}} \times \mathord{\text{\_}}$ $e$, define $\mathord{\text{edgeChar}}\left(e\right)$ as $\mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{charOfTamePart}}\left(\mathord{\text{gridTamePart}}\left(\mathord{\text{ϑ}}, \mathord{\text{IsMuEdge}}\left(\mathord{\text{e.1}}, \mathord{\text{e.2}}\right), \mathord{\text{ite}}\left(\mathord{\text{e.1.2.1}} = \mathord{\text{e.2.2.1}}, \mathord{\text{e.1.2.2}}, \mathord{\text{e.1.2.1}}\right)\right)\right)$.

$$
\mathord{\text{edgeChar}}\left(e\right) = \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{charOfTamePart}}\left(\mathord{\text{gridTamePart}}\left(\mathord{\text{ϑ}}, \mathord{\text{IsMuEdge}}\left(\mathord{\text{e.1}}, \mathord{\text{e.2}}\right), \mathord{\text{ite}}\left(\mathord{\text{e.1.2.1}} = \mathord{\text{e.2.2.1}}, \mathord{\text{e.1.2.2}}, \mathord{\text{e.1.2.1}}\right)\right)\right)
$$

**Lean declaration (line 34)**

```lean
def edgeChar (e : _ × _) := (gridModulus ϑ).charOfTamePart
  (gridTamePart ϑ (IsMuEdge e.1 e.2) (ite (e.1.2.1 = e.2.2.1) e.1.2.2 e.1.2.1))
```

## `IsAdmissibleFamily`

> The family g lies in the level `Data.nodeLevel` at the node (0, m) of both grids, and at (a, a)
> its value in Z is its value in V extended by 1.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{D.MFoldTwist}}$ $\mathord{\text{ϑ}}$, parameter of type $\forall\, p,\quad \mathord{\text{GL}}\left(\mathord{\text{D.NodeIndex}}\left(p\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)$ $g$, (For any parameter $z$, $g\left(\left(z, 0, \mathord{\text{D.m}}\right)\right)$ belongs to $\mathord{\text{nodeLevel}}\,\ldots$) and (For any parameter $a$, $g\left(\left(\mathord{\text{\_}}, a, a\right)\right)$ equals $\mathord{\text{blockInlGL}}\left(\mathord{\text{D.gridDiagEquiv}}\left(a\right), g\left(\left(\mathord{\text{\_}}, a, a\right)\right)\right)$).

$$
\begin{gathered}
\forall\, D : \mathord{\text{Data}}\left(P\right),\; \mathord{\text{ϑ}} : \mathord{\text{D.MFoldTwist}},\; g : \forall\, p,\quad \mathord{\text{GL}}\left(\mathord{\text{D.NodeIndex}}\left(p\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right), \\
\left(\forall\, z,\quad g\left(\left(z, 0, \mathord{\text{D.m}}\right)\right) \in \mathord{\text{nodeLevel}}\,\ldots\right) \land \left(\forall\, a,\quad g\left(\left(\mathord{\text{\_}}, a, a\right)\right) = \mathord{\text{blockInlGL}}\left(\mathord{\text{D.gridDiagEquiv}}\left(a\right), g\left(\left(\mathord{\text{\_}}, a, a\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
def IsAdmissibleFamily {D : Data P} {ϑ : D.MFoldTwist} (g :
  ∀ p, GL (D.NodeIndex p) (gridModulus ϑ).ResRing) := (∀ z, g (z, 0, D.m) ∈ nodeLevel ..) ∧
  ∀ a, g (_, a, a) = blockInlGL (D.gridDiagEquiv a) (g (_, a, a))
```

## `tupleAction`

> The tuple S moved by g: on an edge from P to P′ the matrix x becomes g_{P′}⁻¹ x g_P.

**Definition**

Given parameter of type $\mathord{\text{EdgeTuple}}\left(\mathord{\text{ϑ'}}\right)$ $S$, parameter of type $\mathord{\text{Node}} \times \mathord{\text{Node}}$ $e$, define $\mathord{\text{tupleAction}}\left(S, e\right)$ as $g\left(\mathord{\text{e.2}}\right)^{-1}.1 \cdot S\left(e\right) \cdot g\left(\mathord{\text{e.1}}\right).1$.

$$
\mathord{\text{tupleAction}}\left(S, e\right) = g\left(\mathord{\text{e.2}}\right)^{-1}.1 \cdot S\left(e\right) \cdot g\left(\mathord{\text{e.1}}\right).1
$$

**Lean declaration (line 44)**

```lean
def tupleAction (S : EdgeTuple ϑ') (e : Node × Node) := (g e.2)⁻¹.1 * S e * (g e.1).1
```

## `edgeCharProd`

> The product over the edges e in w of the character `Data.edgeChar` of e at det g(target)/det
> g(source).

**Definition**

Given parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{Node}} \times \mathord{\text{Node}}\right)$ $w$, define $\mathord{\text{edgeCharProd}}\left(w\right)$ as $\prod_{e \in w} \mathord{\text{edgeChar}}\left(\mathord{\text{ϑ'}}, e\right).\mathord{\text{toUnitHom}}\left(\frac{g\left(\mathord{\text{e.2}}\right).\mathord{\text{det}}}{g\left(\mathord{\text{e.1}}\right).\mathord{\text{det}}}\right)$ with values of type $\mathbb{C}$.

$$
\mathord{\text{edgeCharProd}}\left(w\right) = \prod_{e \in w} \mathord{\text{edgeChar}}\left(\mathord{\text{ϑ'}}, e\right).\mathord{\text{toUnitHom}}\left(\frac{g\left(\mathord{\text{e.2}}\right).\mathord{\text{det}}}{g\left(\mathord{\text{e.1}}\right).\mathord{\text{det}}}\right)
$$

**Lean declaration (line 48)**

```lean
def edgeCharProd (w : Finset (Node × Node)) : ℂ := ∏ e ∈ w,
  (edgeChar ϑ' e).toUnitHom ((g e.2).det / (g e.1).det)
```

## `tupleBound`

> The number |R|^((2n_m)²), R the residue ring of `Data.gridModulus`; used as a bound for the
> number of matrices on an edge.

**Abbreviation**

define $\mathord{\text{tupleBound}}$ as $\mathord{\text{card}}\left(\mathord{\text{D'.gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)^{\left(2 \cdot \mathord{\text{D'.n}}\left(\mathord{\text{D'.m}}\right)\right)^{2}}$.

$$
\mathord{\text{tupleBound}} = \mathord{\text{card}}\left(\mathord{\text{D'.gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)^{\left(2 \cdot \mathord{\text{D'.n}}\left(\mathord{\text{D'.m}}\right)\right)^{2}}
$$

**Lean declaration (line 53)**

```lean
abbrev tupleBound := card (D'.gridModulus ϑ).ResRing ^ (2 * D'.n D'.m) ^ 2
```

## `LeftInvOnMuEdges`

> For every pair of nodes in w that is a μ-edge (`Data.IsMuEdge`), the matrix of the tuple S at
> that pair has a left inverse over O_E/𝔪.

**Abbreviation**

Given parameter of type $\mathord{\text{EdgeTuple}}\left(\mathord{\text{ϑ'}}\right)$ $S$, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{Node}} \times \mathord{\text{Node}}\right)$ $w$, define $\mathord{\text{LeftInvOnMuEdges}}\left(S, w\right)$ as $\forall\, e,\quad e \in w \Longrightarrow \mathord{\text{IsMuEdge}}\left(\mathord{\text{e.1}}, \mathord{\text{e.2}}\right) \Longrightarrow \mathord{\text{HasLeftInv}}\left(S\left(e\right)\right)$.

$$
\mathord{\text{LeftInvOnMuEdges}}\left(S, w\right) = \forall\, e,\quad e \in w \Longrightarrow \mathord{\text{IsMuEdge}}\left(\mathord{\text{e.1}}, \mathord{\text{e.2}}\right) \Longrightarrow \mathord{\text{HasLeftInv}}\left(S\left(e\right)\right)
$$

**Lean declaration (line 57)**

```lean
abbrev LeftInvOnMuEdges (S : EdgeTuple ϑ') (w : Finset (Node × Node)) := ∀ e ∈ w, IsMuEdge e.1 e.2 →
  HasLeftInv (S e)
```

## `IsShortSum`

> Λ is a combination of at most `Data.tupleBound`^n point evaluations, each non-zero coefficient a
> root of unity at a tuple with left invertible matrices on the μ-edges in w.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{Node}} \times \mathord{\text{Node}}\right)$ $w$, parameter of type $\mathord{\text{GridDatum}}\left(\mathord{\text{ϑ'}}\right)$ $\Lambda$, There exists type $X$ such that There exists parameter $W$ such that There exists parameter of type $X \to \mathbb{C}$ $c$, parameter of type $X \to \mathord{\text{\_}}$ $s$ such that $\#W$ is less than or equal to $\mathord{\text{tupleBound}}\left(\mathord{\text{ϑ'}}\right)^{n}$ and ((For any parameter $x$, if $c\left(x\right)$ does not equal $0$, then $\mathord{\text{IsOfFinOrder}}\left(c\left(x\right)\right)$ holds and $\mathord{\text{LeftInvOnMuEdges}}\left(s\left(x\right), w\right)$ holds) and (For any parameter $f$, $\Lambda\left(f\right)$ equals $\sum_{x \in W} c\left(x\right) \cdot f\left(s\left(x\right)\right)$)).

$$
\begin{gathered}
\forall\, w : \mathord{\text{Finset}}\left(\mathord{\text{Node}} \times \mathord{\text{Node}}\right),\; \Lambda : \mathord{\text{GridDatum}}\left(\mathord{\text{ϑ'}}\right), \\
\exists\, X : \mathord{\text{Type}},\quad \exists\, W,\quad \exists\, c : X \to \mathbb{C},\;s : X \to \mathord{\text{\_}},\quad \#W \le \mathord{\text{tupleBound}}\left(\mathord{\text{ϑ'}}\right)^{n} \land \left(\forall\, x,\quad c\left(x\right) \ne 0 \Longrightarrow \mathord{\text{IsOfFinOrder}}\left(c\left(x\right)\right) \land \mathord{\text{LeftInvOnMuEdges}}\left(s\left(x\right), w\right)\right) \land \left(\forall\, f,\quad \Lambda\left(f\right) = \sum_{x \in W} c\left(x\right) \cdot f\left(s\left(x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
def IsShortSum (w : Finset (Node × Node)) (Λ : GridDatum ϑ') := ∃ X : Type, ∃ W,
  ∃ (c : X → ℂ) (s : X → _), #W ≤ tupleBound ϑ' ^ n ∧
  (∀ x, c x ≠ 0 → IsOfFinOrder (c x) ∧ LeftInvOnMuEdges (s x) w) ∧ ∀ f, Λ f = ∑ x ∈ W, c x * f (s x)
```

## `GridDatum.bind`

> The datum f ↦ Λ(S ↦ ∑_x κ(S, x) f(t(S, x))): each tuple S is replaced by the tuples t(S, x)
> with weights κ(S, x).

**Abbreviation**

Given parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{D.MFoldTwist}}$ $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right)$ $\Lambda$, type $X$, $X$ is a finite type, parameter of type $\mathord{\text{\_}} \to X \to \mathbb{C}$ $\kappa$, parameter of type $\mathord{\text{\_}} \to X \to \mathord{\text{\_}}$ $t$, define $\mathord{\text{GridDatum.bind}}\left(D, \mathord{\text{ϑ}}, \Lambda, X, \kappa, t\right)$ as $\left(\Lambda \circ \mathord{\text{ₗ}}\left(\mathord{\text{.pi}}, S \mapsto \sum_{x} \kappa\left(S, x\right) \cdot \mathord{\text{.proj}}\left(t\left(S, x\right)\right)\right) : \mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right)\right)$.

$$
\mathord{\text{GridDatum.bind}}\left(D, \mathord{\text{ϑ}}, \Lambda, X, \kappa, t\right) = \left(\Lambda \circ \mathord{\text{ₗ}}\left(\mathord{\text{.pi}}, S \mapsto \sum_{x} \kappa\left(S, x\right) \cdot \mathord{\text{.proj}}\left(t\left(S, x\right)\right)\right) : \mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right)\right)
$$

**Lean declaration (line 68)**

```lean
abbrev GridDatum.bind {D : Data P} {ϑ : D.MFoldTwist} (Λ : GridDatum ϑ) {X : Type} [Fintype X] (κ :
  _ → X → ℂ) (t : _ → X → _) := (Λ ∘ₗ .pi fun S ↦ ∑ x, κ S x • .proj (t S x) : GridDatum ϑ)
```

## `IsTidy`

> Tidy data of order n for the edges w: admissible families g (`Data.IsAdmissibleFamily`) multiply
> Λ by `Data.edgeCharProd` g w, and Λ is a short sum (`Data.IsShortSum`).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 73)**

```lean
structure IsTidy {D : Data P} {ϑ : D.MFoldTwist} (n : ℕ) (w : Finset (Node × Node)) (Λ :
  GridDatum ϑ) where
  equivariant g : IsAdmissibleFamily g → ∀ f, Λ (f <| tupleAction g ·) = edgeCharProd g w * Λ f
  isShortSum : IsShortSum n w Λ
```

## `IsLevelTidy`

> Λ is a short sum (`Data.IsShortSum`), and each family g lying in the levels at the nodes (0,
> i), i ≤ m, of both grids multiplies Λ by `Data.edgeCharProd` g w.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{Node}} \times \mathord{\text{Node}}\right)$ $w$, parameter of type $\mathord{\text{GridDatum}}\left(\mathord{\text{ϑ'}}\right)$ $\Lambda$, $\mathord{\text{IsShortSum}}\left(n, w, \Lambda\right)$ holds and (For any parameter $g$, if (For any parameter $z$, For any parameter $i$, if $i$ is less than or equal to $\mathord{\text{D'.m}}$, then $g\left(\left(z, 0, i\right)\right)$ belongs to $\mathord{\text{nodeLevel}}\,\ldots$), then For any parameter $f$, $\Lambda\left(\left(f \mathbin{<\!|} \mathord{\text{tupleAction}}\left(g, \mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{edgeCharProd}}\left(g, w\right) \cdot \Lambda\left(f\right)$).

$$
\begin{gathered}
\forall\, w : \mathord{\text{Finset}}\left(\mathord{\text{Node}} \times \mathord{\text{Node}}\right),\; \Lambda : \mathord{\text{GridDatum}}\left(\mathord{\text{ϑ'}}\right), \\
\mathord{\text{IsShortSum}}\left(n, w, \Lambda\right) \land \left(\forall\, g,\quad \left(\forall\, z,\quad \forall\, i,\quad i \le \mathord{\text{D'.m}} \Longrightarrow g\left(\left(z, 0, i\right)\right) \in \mathord{\text{nodeLevel}}\,\ldots\right) \Longrightarrow \left(\forall\, f,\quad \Lambda\left(\left(f \mathbin{<\!|} \mathord{\text{tupleAction}}\left(g, \mathord{\cdot}\right)\right)\right) = \mathord{\text{edgeCharProd}}\left(g, w\right) \cdot \Lambda\left(f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
def IsLevelTidy (w : Finset (Node × Node)) (Λ : GridDatum ϑ') := IsShortSum n w Λ ∧ ∀ g, (∀ z, ∀ i ≤
  D'.m, g (z, 0, i) ∈ nodeLevel ..) → ∀ f, Λ (f <| tupleAction g ·) = edgeCharProd g w * Λ f
```

## `verticalEdge`

> The edge of grid z from the node (a, b) to the node (a, b+1), as an ordered pair of nodes.

**Abbreviation**

Given parameter of type $\mathord{\text{Bool}}$ $z$, natural number $a$, $b$, define $\mathord{\text{verticalEdge}}\left(z, a, b\right)$ as $\left(\left(z, a, b\right), z, a, b + 1\right)$.

$$
\mathord{\text{verticalEdge}}\left(z, a, b\right) = \left(\left(z, a, b\right), z, a, b + 1\right)
$$

**Lean declaration (line 84)**

```lean
abbrev verticalEdge (z : Bool) (a b : ℕ) := ((z, a, b), z, a, b + 1)
```

## `rowEdge`

> The ordered pair of grid nodes (`Data.Node`) from (z, a, b) to (z, a + 1, b): the edge
> that raises the index a by one.

**Abbreviation**

Given parameter of type $\mathord{\text{Bool}}$ $z$, natural number $a$, $b$, define $\mathord{\text{rowEdge}}\left(z, a, b\right)$ as $\left(\left(z, a, b\right), z, a + 1, b\right)$.

$$
\mathord{\text{rowEdge}}\left(z, a, b\right) = \left(\left(z, a, b\right), z, a + 1, b\right)
$$

**Lean declaration (line 88)**

```lean
abbrev rowEdge (z : Bool) (a b : ℕ) := ((z, a, b), z, a + 1, b)
```

## `legEdges`

> The set of edges from (0, i) to (0, i + 1) in grid z, for b ≤ i < m.

**Definition**

Given parameter of type $\mathord{\text{Bool}}$ $z$, natural number $b$, define $\mathord{\text{legEdges}}\left(z, b\right)$ as $\mathord{\text{Ico}}\left(b, \mathord{\text{D'.m}}\right).\mathord{\text{image}}\left(\mathord{\text{verticalEdge}}\left(z, 0\right)\right)$.

$$
\mathord{\text{legEdges}}\left(z, b\right) = \mathord{\text{Ico}}\left(b, \mathord{\text{D'.m}}\right).\mathord{\text{image}}\left(\mathord{\text{verticalEdge}}\left(z, 0\right)\right)
$$

**Lean declaration (line 91)**

```lean
def legEdges (z : Bool) (b : ℕ) := (Ico b D'.m).image (verticalEdge z 0)
```

## `gridPath`

> The edges of a path in grid z: (0, j) → (0, j+1) for b ≤ j < m, and (i, b) → (i+1, b) for i
> < a.

**Definition**

Given parameter of type $\mathord{\text{Bool}}$ $z$, natural number $a$, $b$, define $\mathord{\text{gridPath}}\left(z, a, b\right)$ as $\mathord{\text{range}}\left(a\right).\mathord{\text{image}}\left(\left(\mathord{\text{rowEdge}}\left(z, \mathord{\cdot}, b\right)\right)\right) \cup \mathord{\text{D'.legEdges}}\left(z, b\right)$.

$$
\mathord{\text{gridPath}}\left(z, a, b\right) = \mathord{\text{range}}\left(a\right).\mathord{\text{image}}\left(\left(\mathord{\text{rowEdge}}\left(z, \mathord{\cdot}, b\right)\right)\right) \cup \mathord{\text{D'.legEdges}}\left(z, b\right)
$$

**Lean declaration (line 95)**

```lean
def gridPath (z : Bool) (a b : ℕ) := (range a).image (rowEdge z · b) ∪ D'.legEdges z b
```

## `path`

> The edges of the path of stage n: in both grids, those from (0, n) to (n, n) and those from (0,
> n) to (0, m).

**Abbreviation**

define $\mathord{\text{path}}$ as $\mathord{\text{D'.gridPath}}\left(\mathord{\text{false}}, n, n\right) \cup \mathord{\text{D'.gridPath}}\left(\mathord{\text{true}}, n, n\right)$.

$$
\mathord{\text{path}} = \mathord{\text{D'.gridPath}}\left(\mathord{\text{false}}, n, n\right) \cup \mathord{\text{D'.gridPath}}\left(\mathord{\text{true}}, n, n\right)
$$

**Lean declaration (line 99)**

```lean
abbrev path := D'.gridPath false n n ∪ D'.gridPath true n n
```

## `legDescents`

> The composite of the descents `Data.descentMove` from node (0, m) to node (0, b) of grid z, each
> with the matrix that S puts on its edge; zero for b > m.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 104)**

```lean
def legDescents b : D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z 0 b := if b < D.m then descentMove (S
  (verticalEdge ..)) ∘ₗ legDescents _ else
  Pi.single (M := (D.GridForm .. →ₗ[ℂ] D.GridForm z 0 ·)) _ .id b
```

## `gridPathMap`

> The map on forms from node (0, m) to node (a, b) of grid z: descend to (0, b), then lift a
> times, using the matrices S puts on the edges.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 113)**

```lean
def gridPathMap : ∀ a b, D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z a b
  | 0, _ => legDescents S .. | _ + 1, _ => liftMove (S (rowEdge ..)) ∘ₗ gridPathMap ..
```

## `diagonalPeriodForm`

> The bilinear period (f, F) ↦ ∫ f(x) F((x ⊕ u^j)g) dx over [U(V_{j,j})], for a real point g and
> u = `Modulus.flipScalar` of `Data.gridModulus`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 118)**

```lean
@[simp] def diagonalPeriodForm h g := (Space.periodPairing (isConjKernelPair_gridKernel ⟨h, h⟩) ⟨1,
  ⟨fun x ↦ .reindex (D.gridDiagEquiv j) _ (.sum (x, 1, (gridModulus ϑ₁).flipScalar ^ j)), by
  fun_prop⟩, ⟨1, 0, by simp⟩, _, fun _ ↦ gridSpace_diag h ▸ (Space.height_reindex ..).trans_le
  (Space.height_sum_le ..)⟩ g : D.GridForm .. →ₗ[ℂ] GridForm .. →ₗ[ℂ] ℂ)
```

## `gridPeriod`

> The stage j period of y = (ϑ, Ξ, φ): Λ(ϑ) of S ↦ `Data.diagonalPeriodForm` of NΞ and φ,
> descended to (0, j), lifted to (j, j) with data S; N = `Data.levelIndex` at Y_m.

**Definition**

Given parameter of type $\forall\, \mathord{\text{ϑ}},\quad \mathord{\text{D.GridDatum}}\left(\mathord{\text{ϑ}}\right)$ $\Lambda$, parameter of type $\mathord{\text{\_}} \times \mathord{\text{\_}} \times \mathord{\text{\_}}$ $y$, parameter $h$, $g$, define $\mathord{\text{gridPeriod}}\left(\Lambda, y, h, g\right)$ as $\Lambda\left(\mathord{\text{y.1}}, S \mapsto \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{y.1}}, h, g, \mathord{\text{gridPathMap}}\left(S, \mathord{\text{\_}}, j, j, \mathord{\text{levelIndex}}\left(\mathord{\text{y.1}}, \mathord{\text{false}}, 0, \mathord{\text{D.m}}\right) \cdot \mathord{\text{y.2.1}}\right), \mathord{\text{gridPathMap}}\left(S, \mathord{\text{\_}}, j, j, \mathord{\text{y.2.2}}\right)\right)\right)$.

$$
\mathord{\text{gridPeriod}}\left(\Lambda, y, h, g\right) = \Lambda\left(\mathord{\text{y.1}}, S \mapsto \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{y.1}}, h, g, \mathord{\text{gridPathMap}}\left(S, \mathord{\text{\_}}, j, j, \mathord{\text{levelIndex}}\left(\mathord{\text{y.1}}, \mathord{\text{false}}, 0, \mathord{\text{D.m}}\right) \cdot \mathord{\text{y.2.1}}\right), \mathord{\text{gridPathMap}}\left(S, \mathord{\text{\_}}, j, j, \mathord{\text{y.2.2}}\right)\right)\right)
$$

**Lean declaration (line 125)**

```lean
@[simp] def gridPeriod (Λ : ∀ ϑ, D.GridDatum ϑ) (y : _ × _ × _) h g := Λ y.1 fun S ↦
  diagonalPeriodForm y.1 h g
  (gridPathMap S _ j j (levelIndex y.1 false 0 D.m • y.2.1)) (gridPathMap S _ j j y.2.2)
```

## `edgeCharProd_mul`

**Lemma**

For any parameter $g'$, $\mathord{\text{edgeCharProd}}\left(g \cdot g', w\right)$ equals $\mathord{\text{edgeCharProd}}\left(g, w\right) \cdot \mathord{\text{edgeCharProd}}\left(g', w\right)$.

$$
\begin{gathered}
\forall\, g', \\
\mathord{\text{edgeCharProd}}\left(g \cdot g', w\right) = \mathord{\text{edgeCharProd}}\left(g, w\right) \cdot \mathord{\text{edgeCharProd}}\left(g', w\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma edgeCharProd_mul g' : edgeCharProd (g * g') w =
  edgeCharProd g w * edgeCharProd g' w
```

## `legDescents_congr`

**Lemma**

assuming For any parameter $e$, if $e$ belongs to $\mathord{\text{D.legEdges}}\left(z, b\right)$, then $S\left(e\right)$ equals $S'\left(e\right)$ (denoted by $h$), $\mathord{\text{legDescents}}\left(S, z, b\right)$ equals $\mathord{\text{legDescents}}\left(S', z, b\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, e,\quad e \in \mathord{\text{D.legEdges}}\left(z, b\right) \Longrightarrow S\left(e\right) = S'\left(e\right), \\
\mathord{\text{legDescents}}\left(S, z, b\right) = \mathord{\text{legDescents}}\left(S', z, b\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma legDescents_congr (h : ∀ e ∈ D.legEdges z b, S e = S' e) : legDescents S z b =
  legDescents S' z b
```

## `gridPathMap_congr`

**Lemma**

assuming For any parameter $e$, if $e$ belongs to $\mathord{\text{D.gridPath}}\left(z, a, b'\right)$, then $S\left(e\right)$ equals $S'\left(e\right)$ (denoted by $h$), $\mathord{\text{gridPathMap}}\left(S, z, a, b'\right)$ equals $\mathord{\text{gridPathMap}}\left(S', z, a, b'\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, e,\quad e \in \mathord{\text{D.gridPath}}\left(z, a, b'\right) \Longrightarrow S\left(e\right) = S'\left(e\right), \\
\mathord{\text{gridPathMap}}\left(S, z, a, b'\right) = \mathord{\text{gridPathMap}}\left(S', z, a, b'\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma gridPathMap_congr (h : ∀ e ∈ D.gridPath z a b', S e = S' e) : gridPathMap S z a b' =
  gridPathMap S' z a b'
```

## `IsShortSum.bind`

> Let |X| ≤ q^k, q = `Data.tupleBound` ϑ; for S satisfying `Data.LeftInvOnMuEdges` on w, let each
> κ(S, x) ≠ 0 be a root of unity with t(S, x) satisfying it on w'. If Λ satisfies `Data.IsShortSum` n
> w, then `Data.GridDatum.bind` Λ κ t satisfies `Data.IsShortSum` (n + k) w'.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 143)**

```lean
lemma IsShortSum.bind {n k w w' X} [Fintype X] {κ : _ → X → ℂ} {t} {Λ : GridDatum ϑ} (N : card X ≤
  tupleBound ϑ ^ k) (H : ∀ S x, κ S x ≠ 0 → LeftInvOnMuEdges S w → IsOfFinOrder (κ S x) ∧
  LeftInvOnMuEdges (t S x) w') : IsShortSum n w Λ → IsShortSum
  (n + k) w' (Λ.bind κ t) | ⟨_, W, c, s, h⟩ => ⟨_, W ×ˢ ⊤, (c • κ ∘ s).uncurry, (t ∘
  s).uncurry, by simp [pow_add, mul_le_mul', sum_product, mul_sum, *]; grind [IsOfFinOrder.mul]⟩
```

## `card_matrix_le_tupleBound`

**Lemma**

For any parameter $p$, $q$, assuming $\mathord{\text{p.2}}$ is less than or equal to $\left(\mathord{\text{D.m}}, \mathord{\text{D.m}}\right)$ (denoted by $h$) and $\mathord{\text{q.2}}$ is less than or equal to $\left(\mathord{\text{D.m}}, \mathord{\text{D.m}}\right)$ (denoted by $h'$), $\mathord{\text{card}}\left(\mathord{\text{Matrix}}\left(\mathord{\text{D.NodeIndex}}\left(p\right), \mathord{\text{D.NodeIndex}}\left(q\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)\right)$ is less than or equal to $\mathord{\text{tupleBound}}\left(\mathord{\text{ϑ}}\right)$.

$$
\begin{gathered}
\forall\, p, q,\; h : \mathord{\text{p.2}} \le \left(\mathord{\text{D.m}}, \mathord{\text{D.m}}\right),\; h' : \mathord{\text{q.2}} \le \left(\mathord{\text{D.m}}, \mathord{\text{D.m}}\right), \\
\mathord{\text{card}}\left(\mathord{\text{Matrix}}\left(\mathord{\text{D.NodeIndex}}\left(p\right), \mathord{\text{D.NodeIndex}}\left(q\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)\right) \le \mathord{\text{tupleBound}}\left(\mathord{\text{ϑ}}\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma card_matrix_le_tupleBound {p q} (h : p.2 ≤ (D.m, D.m)) (h' : q.2 ≤ (D.m, D.m)) :
    card (Matrix (D.NodeIndex p) (D.NodeIndex q) (gridModulus ϑ).ResRing) ≤ tupleBound ϑ
```

## `EndIndex`

> The index set of the node (j, m) of grid z; these nodes carry the chain of lifts between
> definite groups.

**Abbreviation**

define $\mathord{\text{EndIndex}}$ as $\mathord{\text{D.GridIndex}}\left(z, a, \mathord{\text{D.m}}\right)$.

$$
\mathord{\text{EndIndex}} = \mathord{\text{D.GridIndex}}\left(z, a, \mathord{\text{D.m}}\right)
$$

**Lean declaration (line 156)**

```lean
abbrev EndIndex := D.GridIndex z a D.m
```

## `endWeightData`

> There are column multiplicities κ and exponents e_j with (κ, e_j) going up (`IsLiftWeight`) from
> node (j, m) to (j+1, m) along the weight `Data.gridWeight` at the larger rank, e_{j+1} that at
> the smaller, and (κ, e_j) of parameter −`Data.gridParam` at (j, m), j ≤ m.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 161)**

```lean
def endWeightData : let ι := D.EndIndex z; Σ' κ, Σ' e : ℕ → _, (∀ j,
    IsLiftWeight (ι j) (ι (j + 1)) κ (D.gridWeight z j (ι (j + 1))) (e j) ∧ D.gridWeight z j (ι j) =
    e (j + 1)) ∧ ∀ j ≤ D.m, IsHCParam κ (e j) (-D.gridParam z 0 j D.m) := by
  intro ι; have hp j h := D.paramsCorrespond_grid true z 0 j _ rfl h .refl
  have s :=
    @strictMono_nat_of_lt_succ _ _ (Fintype.card <| ι ·) (by simp [ι, card_gridIndex, D.t_odd.pos])
  choose κ H using exists_isHCParam_of_le (e := D.gridWeight z 0 (ι 1)) (fun _ ↦
    (Set.range (Fintype.card <| ι ·)).indicator fun _ ↦ D.h - D.t - z.toNat)
    (D.hasGap_gridParam · z 0 D.m |>.neg) (hp 0 D.nat_le_of_hasLogBound · |>.rec (by
    simp [IsMatchedPair, pairSign, gridSigns_eq_one]; grind-ring -linarith -ac -order))
  refine ⟨κ, _, (⟨·, Nat.rec (fun _ ↦ H.1) (by grind [IsHCParam.paramsCorrespond_iff,
    gridSigns_eq_one])⟩) fun j ↦ .imp_left (⟨·, s (by simp), rfl⟩) ?_⟩
  simp +contextual [ι, H, FitsRanks, s.monotone.ne_of_lt_of_lt_nat j, funext_iff, s _, (s.monotone
    j.zero_le).trans_lt]; cases z <;> simp [gridWeight, card_gridIndex] <;> grind
```

## `endDetExp`

> The determinant exponents e_j that complete κ = `Data.endWeightData` to the weight at the node
> (j, m) of grid z.

**Abbreviation**

define $\mathord{\text{endDetExp}}$ as $\mathord{\text{D.endWeightData}}\left(z\right).2.1$.

$$
\mathord{\text{endDetExp}} = \mathord{\text{D.endWeightData}}\left(z\right).2.1
$$

**Lean declaration (line 178)**

```lean
abbrev endDetExp := (D.endWeightData z).2.1
```

## `endLevel`

> The level at node (j, m) of grid z: the elements of K₀ whose reduction modulo `Data.gridModulus`
> lies in the subgroup `Data.nodeLevel` of that node.

**Definition**

define $\mathord{\text{endLevel}}$ as $\mathord{\text{gridModulus}}\left(\mathord{\text{ϑ₁}}\right).\mathord{\text{levelOfSubgroup}}\left(\left(n := \mathord{\text{EndIndex}}\left(z, b'\right)\right), \mathord{\text{nodeLevel}}\left(\mathord{\text{ϑ₁}}, \left(z, b', \mathord{\text{D.m}}\right)\right), \mathord{\text{deriving}}, \mathord{\text{IsLevel}}\right)$.

$$
\mathord{\text{endLevel}} = \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ₁}}\right).\mathord{\text{levelOfSubgroup}}\left(\left(n := \mathord{\text{EndIndex}}\left(z, b'\right)\right), \mathord{\text{nodeLevel}}\left(\mathord{\text{ϑ₁}}, \left(z, b', \mathord{\text{D.m}}\right)\right), \mathord{\text{deriving}}, \mathord{\text{IsLevel}}\right)
$$

**Lean declaration (line 182)**

```lean
def endLevel :=
  (gridModulus ϑ₁).levelOfSubgroup (n := EndIndex z b') (nodeLevel ϑ₁ (z, b', D.m)) deriving IsLevel
```

## `endLevel_le_principalLevel`

**Lemma**

$\mathord{\text{endLevel}}\left(\mathord{\text{ϑ₁}}, z, b'\right)$ is less than or equal to $\mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{gridLevelGen}}\right)$.

$$
\mathord{\text{endLevel}}\left(\mathord{\text{ϑ₁}}, z, b'\right) \le \mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{gridLevelGen}}\right)
$$

**Lean declaration (line 185)**

```lean
lemma endLevel_le_principalLevel : endLevel ϑ₁ z b' ≤ principalLevel _ gridLevelGen
```

## `endKernel`

> The theta kernel of weight `Data.endWeightData` and scale per from the node (j, m) to (j+1, m)
> of grid z, between algebraic forms of the levels `Data.endLevel`; per = `Parameters.jetScale`.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 192)**

```lean
def endKernel := have h := (endWeightData z).2.2.1 b'; thetaKernel h.1 (1 * P.jetScale D.s)
       (h.2 ▸ gridChar_hasWeight ϑ₁ ..) (gridChar_hasWeight ϑ₁ ..) (endLevel ϑ₁ z b')
```

## `boxes_endWeightData_le`

This declaration is shown in the original Lean. Unsupported term ⌈.

**Lean declaration (line 195)**

```lean
lemma boxes_endWeightData_le (h : j ≤ D.m) : Fintype.card (D.EndIndex z j) ≤ 2 * D.n D.m ∧
  boxes (D.endWeightData z).1 (Fintype.card (D.EndIndex z j)) ≤ D.b₁ * D.r ^ 4 ∧ ∀ τ,
  (D.endDetExp z j τ).natAbs ≤ ⌈20 * D.b⌉₊ := by
  have := boxes_le_of_isHCParam ((D.endWeightData z).2.2.2 j h) (by simpa using
    (D.abs_gridParam_le · h le_rfl))
  grw [this.1, card_gridIndex_le] <;> simp [h, this]; exact D.nat_le_of_hasLogBound
```

## `endBranching`

> The branching matrix: the chosen integer matrix that pairs the weights at the nodes (m, m)
> of the grids V and Z.

**Definition**

define $\mathord{\text{endBranching}}$ as $\mathord{\text{Classical.indefiniteDescription}}\left(\mathord{\text{\_}}, \mathord{\text{exists\_branching\_pairing}}\left(\mathord{\text{D.gridDiagEquiv\_spec}}\left(\mathord{\text{le\_rfl}}\right), \mathord{\text{D.gridSigns\_eq\_one}}\left(\mathord{\text{le\_rfl}}\right), \mathord{\text{D.endWeightData}}\left(\mathord{\text{\_}}\right).2.2.2\left(\mathord{\text{\_}}, \mathord{\text{le\_rfl}}\right), \mathord{\text{D.endWeightData}}\left(\mathord{\text{\_}}\right).2.2.2\left(\mathord{\text{\_}}, \mathord{\text{le\_rfl}}\right), \mathord{\text{D.gridParam\_interlace}}\right)\right)$.

$$
\mathord{\text{endBranching}} = \mathord{\text{Classical.indefiniteDescription}}\left(\mathord{\text{\_}}, \mathord{\text{exists\_branching\_pairing}}\left(\mathord{\text{D.gridDiagEquiv\_spec}}\left(\mathord{\text{le\_rfl}}\right), \mathord{\text{D.gridSigns\_eq\_one}}\left(\mathord{\text{le\_rfl}}\right), \mathord{\text{D.endWeightData}}\left(\mathord{\text{\_}}\right).2.2.2\left(\mathord{\text{\_}}, \mathord{\text{le\_rfl}}\right), \mathord{\text{D.endWeightData}}\left(\mathord{\text{\_}}\right).2.2.2\left(\mathord{\text{\_}}, \mathord{\text{le\_rfl}}\right), \mathord{\text{D.gridParam\_interlace}}\right)\right)
$$

**Lean declaration (line 204)**

```lean
def endBranching := Classical.indefiniteDescription _
  (exists_branching_pairing (D.gridDiagEquiv_spec le_rfl) (D.gridSigns_eq_one le_rfl)
  ((D.endWeightData _).2.2.2 _ le_rfl) ((D.endWeightData _).2.2.2 _ le_rfl) D.gridParam_interlace)
```

## `endPairing`

> The complex bilinear form (v′, v) ↦ v′ᵀBv of the branching matrix B = `Data.endBranching`.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 209)**

```lean
abbrev endPairing := (dotProductBilin ℂ ℂ).compl₂ (D.endBranching.1.map (↑)).mulVecLin
```

## `endBlockPoint`

**Definition**

Given parameter $h$, define $\mathord{\text{endBlockPoint}}\left(h\right)$ as $\mathord{\text{U.block}}\left(\mathord{\text{D.gridDiagEquiv}}\left(\mathord{\text{D.m}}\right), \left(h, \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ₁}}\right).\mathord{\text{flipScalar}}^{\mathord{\text{D.m}}}\right)\right)$.

$$
\mathord{\text{endBlockPoint}}\left(h\right) = \mathord{\text{U.block}}\left(\mathord{\text{D.gridDiagEquiv}}\left(\mathord{\text{D.m}}\right), \left(h, \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ₁}}\right).\mathord{\text{flipScalar}}^{\mathord{\text{D.m}}}\right)\right)
$$

**Lean declaration (line 211)**

```lean
def endBlockPoint h := U.block (D.gridDiagEquiv D.m) (h, (gridModulus ϑ₁).flipScalar ^ D.m)
```

## `isStd_gridSpace`

**Typeclass instance**

Given parameter $z$, $i$, provide an instance of $\mathord{\text{D.gridSpace}}\left(0, z, i, \mathord{\text{D.m}}\right).\mathord{\text{IsStd}}$.

$$
\mathord{\text{D.gridSpace}}\left(0, z, i, \mathord{\text{D.m}}\right).\mathord{\text{IsStd}}
$$

**Lean declaration (line 213)**

```lean
instance isStd_gridSpace {z i} : (D.gridSpace 0 z i D.m).IsStd
```

## `endToAlgForm`

> The linear isomorphism from forms at the definite node (0, m) of grid z onto smooth
> algebraic forms of weight (`Data.endWeightData`, `Data.endDetExp`).

**Definition**

define $\mathord{\text{endToAlgForm}}$ as $\mathord{\text{D.gridSpace}}\left(0, z, 0, \mathord{\text{\_}}\right).\mathord{\text{toAlgForm}}\left(\mathord{\text{D.endWeightData}}\left(z\right).2.2.2\left(0, \mathord{\text{zero\_le}}\right)\right)$.

$$
\mathord{\text{endToAlgForm}} = \mathord{\text{D.gridSpace}}\left(0, z, 0, \mathord{\text{\_}}\right).\mathord{\text{toAlgForm}}\left(\mathord{\text{D.endWeightData}}\left(z\right).2.2.2\left(0, \mathord{\text{zero\_le}}\right)\right)
$$

**Lean declaration (line 219)**

```lean
def endToAlgForm := (D.gridSpace 0 z 0 _).toAlgForm ((D.endWeightData z).2.2.2 0 zero_le)
```

## `FixedByEndLevels`

> The two forms, at the nodes (0, m) of both grids, have the levels `Data.endLevel`.

**Definition of the proposition**

For any parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $y$, For any parameter $z$, $\mathord{\text{D.endToAlgForm}}\left(z, y\left(z\right)\right)$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\,\ldots, \mathord{\text{endLevel}}\left(\mathord{\text{ϑ₁}}\,\ldots\right)\right)$.

$$
\begin{gathered}
\forall\, y : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}, \\
\forall\, z, \\
\mathord{\text{D.endToAlgForm}}\left(z, y\left(z\right)\right) \in \mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\,\ldots, \mathord{\text{endLevel}}\left(\mathord{\text{ϑ₁}}\,\ldots\right)\right)
\end{gathered}
$$

**Lean declaration (line 222)**

```lean
abbrev FixedByEndLevels (y : ∀ _, _) := ∀ z,
  D.endToAlgForm z (y z) ∈ levelSpace (algFormRep ..) (endLevel ϑ₁ ..)
```

## `endDatum`

> The datum of the lift from node (j, m) to (j+1, m): the indicator of the matrix of S on that
> edge, on κ₀^(nn′)·vacuum, n, n′ the ranks, κ₀ = `Parameters.vacuumScale`.

**Definition**

Given parameter $j$, define $\mathord{\text{endDatum}}\left(j\right)$ as $\mathord{\text{P.vacuumScale}}\left(\mathord{\text{D.s}}\right)^{\mathord{\text{Fintype.card}}\left(\mathord{\text{D.EndIndex}}\left(z, \mathord{\text{j.succ}}\right) \times \mathord{\text{D.EndIndex}}\left(z, j\right)\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{\_}}, \mathord{\text{Pi.single}}\left(S\left(\mathord{\text{rowEdge}}\left(z, j, \mathord{\text{D.m}}\right)\right), 1\right)\right)$.

$$
\mathord{\text{endDatum}}\left(j\right) = \mathord{\text{P.vacuumScale}}\left(\mathord{\text{D.s}}\right)^{\mathord{\text{Fintype.card}}\left(\mathord{\text{D.EndIndex}}\left(z, \mathord{\text{j.succ}}\right) \times \mathord{\text{D.EndIndex}}\left(z, j\right)\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{\_}}, \mathord{\text{Pi.single}}\left(S\left(\mathord{\text{rowEdge}}\left(z, j, \mathord{\text{D.m}}\right)\right), 1\right)\right)
$$

**Lean declaration (line 227)**

```lean
def endDatum j := P.vacuumScale D.s ^ Fintype.card (D.EndIndex z j.succ × D.EndIndex z j) •
  vacuumDatum (stdSpace ..) (stdSpace ..) _ (Pi.single (S (rowEdge z j D.m)) 1)
```

## `endChain`

**Abbreviation**

Given parameter $j$, $F$, define $\mathord{\text{endChain}}\left(j, F\right)$ as $\mathord{\text{chain}}\left(\mathord{\text{endKernel}}\left(\mathord{\text{ϑ}}, z\right), \mathord{\text{endDatum}}\left(S, z\right), j, \mathord{\text{D.endToAlgForm}}\left(z, F\right)\right)$.

$$
\mathord{\text{endChain}}\left(j, F\right) = \mathord{\text{chain}}\left(\mathord{\text{endKernel}}\left(\mathord{\text{ϑ}}, z\right), \mathord{\text{endDatum}}\left(S, z\right), j, \mathord{\text{D.endToAlgForm}}\left(z, F\right)\right)
$$

**Lean declaration (line 230)**

```lean
abbrev endChain j F := chain (endKernel ϑ z) (endDatum S z) j (D.endToAlgForm z F)
```

## `endPeriod`

> Λ applied to S ↦ the class integral over U(V_{m,m}) of `Data.endPairing` of the two chains of
> lifts `Data.endChain`, in grids V and Z, the second read at `Data.endBlockPoint`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 234)**

```lean
def endPeriod (Λ : GridDatum ϑ) (y : ∀ _, _) := Λ fun S ↦ let c z := (endChain S z _ (y z)).1
  classIntegral stdRatPoints (endLevel ϑ ..) fun h ↦ D.endPairing (c _ h) (c _ (endBlockPoint ϑ h))
```

## `IsTidy.exists_square_move`

> Crossing a square. Let all (L i, M i) satisfy `SquareLaw` χ ε C, χ⁻¹ the product of the
> characters of (p, v), (Q, U), opposite edges having equal characters, with conditions hQ, h
> on admissible families, μ-edges, nodes and w. A tidy Λ of order n on w, (p, v), (Q, U) gives
> a tidy Φ of order n + 2 on w, (U, R), (v, r), with Λ of M, Fourier transformed in the block
> T, equal to C·Φ of L.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 242)**

```lean
lemma IsTidy.exists_square_move {P} {D : Data P} {ϑ z a b n w} {Λ : GridDatum ϑ} {p v Q U R} r {T J}
  [Fintype T] (τ : D.GridIndex z a b ≃ D.NodeIndex U) (σ : D.NodeIndex p ⊕ T ≃ D.NodeIndex Q) (ρ :
  D.NodeIndex r ⊕ T ≃ D.NodeIndex R) (ψ : AddChar _ ℂ) {χ ε C} {L M : J → _} (q : ∀ i,
  SquareLaw χ ε C (L i) (M i)) (hQ : ∀ g, @IsAdmissibleFamily _ D ϑ g →
  g R = blockInlGL ρ (g r) ∧ ∀ k, let u := update (update g p k) Q (blockInlGL σ k)
  IsAdmissibleFamily u ∧ u p = k) (h : U ≠ v ∧ (IsMuEdge Q U ∧ ¬IsMuEdge U R ∨ IsMuEdge p v ∧
  ¬IsMuEdge v r) ∧ (∀ q ∈ [U, R, v, r], q.2 ≤ (D.m, D.m) ∧ q ∉ [p, Q]) ∧ ∀ e ∈ w, e.1 ∉ [p, Q] ∧ e.2
  ∉ [p, Q, R, r]) (H : IsTidy n (insert (p, v) (insert (Q, U) w)) Λ) (X : χ = (edgeChar ϑ (p, v) *
  edgeChar ϑ (Q, U))⁻¹ ∧ edgeChar ϑ (U, R) = edgeChar ϑ (p, v) ∧ edgeChar ϑ (v, r) = edgeChar ϑ (Q,
  U) := by simp [edgeChar]) : ∃ Φ, IsTidy (n + 2) (insert (U, R) (insert (v, r) w)) Φ ∧ ∀ f : _ →
  _ → J, DependsOn f w → Λ (fun S ↦ let x := (S (Q, U)).submatrix τ σ; ∑ k, ψ (k * x.toCols₂).trace
    * M (f S k) (fromRows (S (p, v)) x.toCols₁)) = C * Φ fun S ↦ let x := (S (U, R)).submatrix ρ τ
  L (f S x.toRows₂) (fromCols (S (v, r)) x.toRows₁) := by
  obtain ⟨⟨uv, μ, bQ, hw⟩, ⟨_, W, c, s, -, hc, hΛ⟩, d, d₁, d₄⟩ := h, H.2,
    exists_partner_kernel χ ε (Modulus.isValuationPair_resRing _)
  simp [-Prod.forall, LeftInvOnMuEdges] at hw hQ hc bQ
  let y (S : EdgeTuple ϑ) := fromRows (S (p, v)) ((S (Q, U)).submatrix τ σ).toCols₁
  let t S (M : _ × _) : EdgeTuple ϑ := w.piecewise S (update (update 0 (U, R) M.1) (v, r) M.2)
  let G (d : _ → ℂ) := Λ.bind (fun S M ↦ d (y S) * graphKernel χ ε (M.2.fromCols (M.1.submatrix ρ
    τ).toRows₁) (y S) * ψ ((M.1 * S (Q, U)).submatrix (ρ ∘ .inr) (σ ∘ .inr)).trace) t
  have I g (hg : IsAdmissibleFamily g) (k : GL (D.NodeIndex p) (gridModulus ϑ).ResRing) d f :
    G (d <| (blockGL (g v, reindexGL τ.symm (g U)))⁻¹.1 * · * k.1) (f <| tupleAction g ·) =
    edgeCharProd g (insert (U, R) (insert (v, r) w)) * G d f := by
    erw [(?_ : edgeCharProd .. = _ / _ * _), mul_assoc, ← H.1 _ ((hQ g hg).2 k).1]
    simp [G, hΛ, mul_sum, graphKernel_equivariant χ ε (blockGL (g v, reindexGL τ.symm (g U))) (g r)
      k _ (y (s _)), W.sum_comm, mul_assoc, mul_left_comm _ (_ / _), -coe_units_inv]
    rw [eq_comm, ← ((injective_gl_inv_mul_mul (g R) (g U)).prodMap
      (injective_gl_inv_mul_mul (g r) (g v))).bijective_of_finite.sum_comp]
    congr! 9 <;> simp [y, t, tupleAction, *, entrywise, ← Matrix.mul_assoc, ← map_inv,
      reindex_equiv σ, reindex_equiv ρ, reindex_equiv τ]
    ext1; simp [piecewise, update]
    split_ifs <;> subst_vars <;> simp [tupleAction, *, ← map_inv]
    simp +contextual [edgeCharProd, mt (hw _), *, MulChar.inv_apply_eq_inv', uv.symm]
    field [MulChar.apply_eq_zero_iff]
  have l S : HasLeftInv (S (Q, U)) → HasLeftInv (y S).toRows₂ := .imp' (·.submatrix (σ ∘ .inl) τ)
    (by simp_all [y, entrywise, reindex_equiv τ])
  refine ⟨G 1, ⟨(I · · 1 1), (LinearMap.ext fun f ↦ ?_ : G 1 = G d) ▸ H.2.bind (by
    simp [sq, mul_le_mul', card_matrix_le_tupleBound, *]) fun S M n m ↦ ?_⟩, fun f hL ↦ ?_⟩
  · simpa +unfoldPartialApp [tupleAction, edgeCharProd, G, hΛ, expect_sum_comm, d₁, ← expect_mul,
      ← mul_expect] using congr(𝔼 k, $(I 1 (by simp [IsAdmissibleFamily]) k d f))
  · simp +contextual [t, uv, mt (hw _), -Prod.forall, LeftInvOnMuEdges] at m ⊢
    obtain ⟨E, e', e⟩ := (d₁ ..).1 (left_ne_zero_of_mul n)
    use E.mul (ψ.toMonoidHom.isOfFinOrder (isMulTorsion_of_finite _)), fun _ ↦ (e' (m.1 (by
      lia))).imp' (·.fromCols 0 |>.submatrix τ.symm ρ.symm) (by simp [entrywise, reindex_equiv ρ,
      reindex_equiv τ]), fun _ ↦ e (l _ (m.2.1 (by lia))), m.2.2
  erw [hΛ, hΛ, mul_sum]; congr with i
  exact (or_not.imp_right (hc i)).elim (by simp [·]) fun ⟨_, m', m, _⟩ ↦ .trans congr(_ * ∑ k, _ *
    $(d₄ _ _ _ (q _) (y _) (μ.symm.imp (m' ·.1) (l _ <| m ·.1)))) (by
    simp [@hL (w.piecewise _ _) _ fun _ ↦ (ite_eq_left ·), t, uv, mt (hw _), sum_prod_type,
      reindex_equiv
      (reindex ρ τ), sum_eq_sum_fromRows, mul_comm (graphKernel ..), sum_eq_sum_fromCols, mul_sum,
      @sum_comm (Matrix T ..), mul_left_comm C, mul_assoc, trace, mul_apply, reindex_equiv τ])
```

## Lean context

```lean
noncomputable section

open BigOperators Finset Fintype Function Matrix

variable {P} {D' : Data P} (ϑ : D'.MFoldTwist) {ϑ' : D'.MFoldTwist} (g :
  ∀ p, GL (D'.NodeIndex p) (Data.gridModulus ϑ').ResRing) (n : ℕ)

namespace Data

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) (b : ℕ) in

variable {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) {j} (ϑ₁ : D.MFoldTwist) (w :
  Finset (Node × Node))

variable (S' : EdgeTuple ϑ) (z : Bool) (b a b' : ℕ) {j : ℕ}
```
