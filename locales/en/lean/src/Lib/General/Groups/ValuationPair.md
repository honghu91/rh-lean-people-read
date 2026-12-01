# Mathematical notes on `ValuationPair.lean`

Source file `src/Lib/General/Groups/ValuationPair.lean`

Declarations identified: 78.
Declarations shown in the original Lean: 31.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Unitary group of a form over a star ring; integral, congruence subgroups; topology
> instances. Abstract Heisenberg bicharacter, representation, vacuum function and group action with
> cocycle. Twisted norm and its basic laws, tame cyclic actions, profinite rings. Ring pairs behaving
> as valuation rings after patching along idempotents.

## `Finite.int_weight_induction`

> Strong induction along an integer weight w on a finite type: if P a follows from P b for all
> b with w b < w a, then P holds everywhere.

**Lemma**

For any type $\iota$, parameter of type $\iota \to \mathbb{Z}$ $w$, parameter of type $\iota \to \mathord{\text{Prop}}$ $P$, assuming an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available, if (For any parameter $a$, if (For any parameter $b$, if $w\left(b\right)$ is less than $w\left(a\right)$, then $P\left(b\right)$ holds), then $P\left(a\right)$ holds), then For any parameter $a$, $P\left(a\right)$ holds.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{Type*}},\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; w : \iota \to \mathbb{Z},\; P : \iota \to \mathord{\text{Prop}}, \\
\left(\forall\, a,\quad \left(\forall\, b,\quad w\left(b\right) < w\left(a\right) \Longrightarrow P\left(b\right)\right) \Longrightarrow P\left(a\right)\right)\;\Longrightarrow \\
\forall\, a, \\
P\left(a\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma Finite.int_weight_induction {ι : Type*} [Finite ι] (w : ι → ℤ) {P : ι → Prop} :
  (∀ a, (∀ b, w b < w a → P b) → P a) → ∀ a, P a
```

## `reindex_equiv`

> Change of index along a bijection e: α → β. A universal or existential statement over β, and
> a finite sum or product over β, may be rewritten over α by substituting e(x).

**Lemma**

For any parameter $F$, $\alpha$, $\beta$, parameter of type $F$ $e$, assuming an instance of $\mathord{\text{EquivLike}}\left(F, \alpha, \beta\right)$ is available, (For any parameter of type $\beta \to \mathord{\text{\_}}$ $p$, (For any parameter $y$, $p\left(y\right)$ holds) if and only if (For any parameter $x$, $p\left(e\left(x\right)\right)$ holds)) and ((For any parameter of type $\beta \to \mathord{\text{\_}}$ $p$, (There exists parameter $y$ such that $p\left(y\right)$ holds) if and only if (There exists parameter $x$ such that $p\left(e\left(x\right)\right)$ holds)) and (For any type $M$, parameter of type $\beta \to M$ $f$, assuming $\alpha$ is a finite type and $\beta$ is a finite type, (assuming $M$ is an additive commutative monoid, $\sum_{i} f\left(i\right)$ equals $\sum_{i} f\left(e\left(i\right)\right)$) and (assuming an instance of $\mathord{\text{CommMonoid}}\left(M\right)$ is available, $\prod_{i} f\left(i\right)$ equals $\prod_{i} f\left(e\left(i\right)\right)$))).

$$
\begin{gathered}
\forall\, F, \alpha, \beta,\; \left[\mathord{\text{EquivLike}}\left(F, \alpha, \beta\right)\right],\; e : F, \\
\left(\forall\, p : \beta \to \mathord{\text{\_}},\quad \left(\forall\, y,\quad p\left(y\right)\right) \iff \left(\forall\, x,\quad p\left(e\left(x\right)\right)\right)\right) \land \left(\forall\, p : \beta \to \mathord{\text{\_}},\quad \left(\exists\, y,\quad p\left(y\right)\right) \iff \left(\exists\, x,\quad p\left(e\left(x\right)\right)\right)\right) \land \left(\forall\, \left[\mathord{\text{Fintype}}\left(\alpha\right)\right],\;\left[\mathord{\text{Fintype}}\left(\beta\right)\right],\;M : \mathord{\text{Type}},\;f : \beta \to M,\quad \left(\forall\, \left[\mathord{\text{AddCommMonoid}}\left(M\right)\right],\quad \sum_{i} f\left(i\right) = \sum_{i} f\left(e\left(i\right)\right)\right) \land \left(\forall\, \left[\mathord{\text{CommMonoid}}\left(M\right)\right],\quad \prod_{i} f\left(i\right) = \prod_{i} f\left(e\left(i\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma reindex_equiv {F α β} [EquivLike F α β] (e : F) : (∀ {p : β → _}, (∀ y, p y) ↔ ∀ x, p (e x)) ∧
    (∀ {p : β → _}, (∃ y, p y) ↔ ∃ x, p (e x)) ∧ ∀ [Fintype α] [Fintype β] {M : Type} (f : β → M),
    (∀ [AddCommMonoid M], ∑ i, f i = ∑ i, f (e i)) ∧ ∀ [CommMonoid M], ∏ i, f i = ∏ i, f (e i)
```

## `entrywise`

> Matrices entry by entry: equations, products, products with vectors.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 37)**

```lean
lemma entrywise.{u} {R} {m : Type u} : (∀ {n : Type u} {A B : Matrix m n R}, A = B ↔
    ∀ i j, A i j = B i j) ∧ ∀ [Fintype m] [Semiring R], (∀ v w : m → R, v ⬝ᵥ w = ∑ i, v i * w i) ∧
    ∀ {l : Type u} (A : Matrix l m R) i, (∀ v, (A *ᵥ v) i = ∑ j, A i j * v j) ∧
    ∀ {n : Type u} (B : Matrix m n R) k, (A * B) i k = ∑ j, A i j * B j k := by bound
```

## `IsCompact.preimage_val`

> If K is compact and s is closed in a topological space, then s ∩ K is compact as a subset of
> the subspace s.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 46)**

```lean
lemma IsCompact.preimage_val (k : IsCompact K) (h : IsClosed s := by infer_instance) :
    IsCompact (s ↓∩ K) := h.isProperMap_subtypeVal.isCompact_preimage k
```

## `IsCompact.image_auto`

> The image of a compact set under a continuous map is compact; continuity is found by
> automation unless supplied.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 51)**

```lean
lemma IsCompact.image_auto (h : IsCompact s) f (c : Continuous f := by fun_prop) :
    IsCompact (f '' s : Set Y) := h.image c
```

## `IsOpen.preimage_of_continuous`

> The preimage of an open set under a continuous map is open; continuity is found by
> automation unless supplied.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 56)**

```lean
lemma IsOpen.preimage_of_continuous (h : IsOpen s) (c : Continuous f := by fun_prop) :
  IsOpen (f ⁻¹' s) := c.1 _ h
```

## `IsClosed.preimage_of_continuous`

> The preimage of a closed set under a continuous map is closed; continuity is found by
> automation unless supplied.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 61)**

```lean
lemma IsClosed.preimage_of_continuous (h : IsClosed s) (c : Continuous f := by fun_prop) :
  IsClosed (f ⁻¹' s) := h.preimage c
```

## `IsCompact.integrableOn`

> A continuous function f from a Hausdorff space to a normed group is integrable on a compact
> set K, for a measure ν finite on compact sets. Continuity is proved automatically by
> default.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 70)**

```lean
lemma IsCompact.integrableOn [T2Space X] (k : IsCompact K) (f : X → E)
    (c : Continuous f := by fun_prop) : IntegrableOn f K ν := c.continuousOn.integrableOn_compact k
```

## `HasCompactSupport.integrable`

> A continuous function f of compact support with values in a normed group is integrable, for
> a measure ν finite on compact sets. Continuity is proved automatically by default.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 75)**

```lean
lemma HasCompactSupport.integrable (k : HasCompactSupport f) (c : Continuous f := by fun_prop) :
    Integrable f ν := c.integrable_of_hasCompactSupport k
```

## `integrable_of_compactSpace`

> A continuous function from a compact space X to a normed group is integrable for every finite
> Borel measure ν on X.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 80)**

```lean
lemma integrable_of_compactSpace [CompactSpace X] (c : Continuous f := by
  fun_prop (disch := simp)) : Integrable f ν := HasCompactSupport.integrable (.of_compactSpace _) c

scoped[MatMul] attribute [simp] Matrix.mul_assoc Matrix.mul_add Matrix.add_mul Matrix.sub_mul
  Matrix.mul_sub
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasurableSpace}}\left(\mathord{\text{Matrix}}\left(m, n, R\right)\right)$.

$$
\mathord{\text{MeasurableSpace}}\left(\mathord{\text{Matrix}}\left(m, n, R\right)\right)
$$

**Lean declaration (line 93)**

```lean
instance : MeasurableSpace (Matrix m n R)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{PolishSpace}}\left(\mathord{\text{Rˣ}}\right)$.

$$
\mathord{\text{PolishSpace}}\left(\mathord{\text{Rˣ}}\right)
$$

**Lean declaration (line 100)**

```lean
instance : PolishSpace Rˣ
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{BorelSpace}}\left(\mathord{\text{Rˣ}}\right)$.

$$
\mathord{\text{BorelSpace}}\left(\mathord{\text{Rˣ}}\right)
$$

**Lean declaration (line 105)**

```lean
instance : BorelSpace Rˣ
```

## `Instance 4`

**Typeclass instance**

Given $m$ is a finite type, $n$ is a finite type, an instance of $\mathord{\text{MeasureSpace}}\left(R\right)$ is available, provide an instance of $\mathord{\text{MeasureSpace}}\left(\mathord{\text{Matrix}}\left(m, n, R\right)\right)$.

$$
\mathord{\text{MeasureSpace}}\left(\mathord{\text{Matrix}}\left(m, n, R\right)\right)
$$

**Lean declaration (line 110)**

```lean
instance [Fintype m] [Fintype n] [MeasureSpace R] : MeasureSpace (Matrix m n R)
```

## `inclMatrix`

> For a map u: m → n of index sets, the n×m matrix whose j-th column is the standard basis
> vector e_{u(j)}.

**Definition**

Given parameter $R$, an instance of $\mathord{\text{Zero}}\left(R\right)$ is available, an instance of $\mathord{\text{One}}\left(R\right)$ is available, parameter of type $m \to n$ $u$, define $\mathord{\text{inclMatrix}}\left(R, u\right)$ as $\left(1 : \mathord{\text{Matrix}}\left(n, n, R\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, u\right)$.

$$
\mathord{\text{inclMatrix}}\left(R, u\right) = \left(1 : \mathord{\text{Matrix}}\left(n, n, R\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, u\right)
$$

**Lean declaration (line 114)**

```lean
def inclMatrix R [Zero R] [One R] (u : m → n) := (1 : Matrix n n R).submatrix id u
```

## `signMatrix`

> The complex diagonal matrix whose diagonal entries are the signs s_i = ±1.

**Definition**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $s$, define $\mathord{\text{signMatrix}}\left(s\right)$ as $\mathord{\text{diagonal}}\left(\left(\left(s\left(\mathord{\cdot}\right) : n \to \mathbb{C}\right)\right)\right)$.

$$
\mathord{\text{signMatrix}}\left(s\right) = \mathord{\text{diagonal}}\left(\left(\left(s\left(\mathord{\cdot}\right) : n \to \mathbb{C}\right)\right)\right)
$$

**Lean declaration (line 117)**

```lean
def signMatrix (s : n → ℤˣ) := diagonal (s · : n → ℂ)
```

## `signMatrix_one`

**Lemma**

$\mathord{@}\mathord{\text{signMatrix}}\left(n, 1\right)$ equals $1$.

$$
\mathord{@}\mathord{\text{signMatrix}}\left(n, 1\right) = 1
$$

**Lean declaration (line 119)**

```lean
@[simp] lemma signMatrix_one : @signMatrix n 1 = 1
```

## `mul_inclMatrix`

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{Matrix}}\left(l, n, R\right)$ $M$, parameter of type $m \to n$ $u$, $M \cdot \mathord{\text{inclMatrix}}\left(R, u\right)$ equals $\mathord{\text{M.submatrix}}\left(\mathord{\text{id}}, u\right)$.

$$
\begin{gathered}
\forall\, l,\; M : \mathord{\text{Matrix}}\left(l, n, R\right),\; u : m \to n, \\
M \cdot \mathord{\text{inclMatrix}}\left(R, u\right) = \mathord{\text{M.submatrix}}\left(\mathord{\text{id}}, u\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma mul_inclMatrix {l} (M : Matrix l n R) (u : m → n) : M * inclMatrix R u = M.submatrix id u
```

## `signMatrix_mul_self`

**Lemma**

$\mathord{\text{signMatrix}}\left(\varepsilon\right) \cdot \mathord{\text{signMatrix}}\left(\varepsilon\right)$ equals $1$.

$$
\mathord{\text{signMatrix}}\left(\varepsilon\right) \cdot \mathord{\text{signMatrix}}\left(\varepsilon\right) = 1
$$

**Lean declaration (line 126)**

```lean
lemma signMatrix_mul_self : signMatrix ε * signMatrix ε = 1
```

## `diagGL`

> The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R) with these
> entries.

**Definition**

define $\mathord{\text{diagGL}}$ as $\mathord{\text{Units.map}}\left(\mathord{\text{diagonalRingHom}}\left(n, R\right).1\right).\mathord{\text{comp}}\left(\mathord{\text{MulEquiv.piUnits.symm.toMonoidHom}}\right)$ with values of type $\left(n \to \mathord{\text{Rˣ}}\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, R\right)$.

$$
\mathord{\text{diagGL}} = \mathord{\text{Units.map}}\left(\mathord{\text{diagonalRingHom}}\left(n, R\right).1\right).\mathord{\text{comp}}\left(\mathord{\text{MulEquiv.piUnits.symm.toMonoidHom}}\right)
$$

**Lean declaration (line 130)**

```lean
def diagGL : (n → Rˣ) →* GL n R :=
  (Units.map (diagonalRingHom n R).1).comp MulEquiv.piUnits.symm.toMonoidHom
```

## `coe_diagGL`

**Lemma**

For any parameter of type $n \to \mathord{\text{Rˣ}}$ $t$, $\mathord{\text{diagGL}}\left(t\right).1$ equals $\mathord{\text{diagonal}}\left(i \mapsto \uparrow t\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, t : n \to \mathord{\text{Rˣ}}, \\
\mathord{\text{diagGL}}\left(t\right).1 = \mathord{\text{diagonal}}\left(i \mapsto \uparrow t\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
@[simp] lemma coe_diagGL (t : n → Rˣ) : (diagGL t).1 = diagonal fun i ↦ ↑(t i)
```

## `transposeGL`

> The transpose of g, as an element of GL_n(R).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 136)**

```lean
@[simps] def transposeGL (g : GL n R) : GL n R := by use gᵀ, g⁻¹.1ᵀ <;> simp [← transpose_mul]
```

## `transvectionGL`

> For distinct indices i, j and a in R, the element 1 + aE_{ij} of GL_n(R), with inverse 1 −
> aE_{ij}.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 140)**

```lean
@[simps] def transvectionGL {i j : n} (h : i ≠ j) (a : R) : GL n R := by
  use transvection i j a, transvection i j (-a) <;> simp [transvection_mul_transvection_same, h]
```

## `intGL`

> For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O whose
> inverse has entries in O.

**Definition**

Given parameter $n$, $n$ is a finite type, parameter of type $\mathord{\text{Subring}}\left(R\right)$ $O$, define $\mathord{\text{intGL}}\left(n, O\right)$ as $\mathord{\text{GeneralLinearGroup.map}}\left(\left(n := n\right), \mathord{\text{O.subtype}}\right).\mathord{\text{range}}$.

$$
\mathord{\text{intGL}}\left(n, O\right) = \mathord{\text{GeneralLinearGroup.map}}\left(\left(n := n\right), \mathord{\text{O.subtype}}\right).\mathord{\text{range}}
$$

**Lean declaration (line 145)**

```lean
def intGL n [Fintype n] (O : Subring R) := (GeneralLinearGroup.map (n := n) O.subtype).range
```

## `mem_intGL`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ if and only if ((For any parameter $i$, $j$, $g\left(i, j\right)$ belongs to $O$) and (For any parameter $i$, $j$, $g^{-1}\left(i, j\right)$ belongs to $O$)).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{intGL}}\left(n, O\right) \iff \left(\forall\, i, j,\quad g\left(i, j\right) \in O\right) \land \left(\forall\, i, j,\quad g^{-1}\left(i, j\right) \in O\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma mem_intGL {g} : g ∈ intGL n O ↔ (∀ i j, g i j ∈ O) ∧ ∀ i j, g⁻¹ i j ∈ O
```

## `intGL.map`

> For a ring homomorphism f: O → S, the homomorphism GL_n(O) → GL_n(S) applying f to each
> entry.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 153)**

```lean
def intGL.map (f : O →+* S) : intGL n O →* GL n S := (GeneralLinearGroup.map f).comp (.toHomUnits
  (by use! fun k ↦ of (⟨_, (mem_intGL.1 k.2).1 · ·⟩) <;> aesop (add simp mul_apply)))
```

## `intGL.map_apply`

**Lemma**

For any parameter $i$, $j$, $\mathord{\text{map}}\left(f, k, i, j\right)$ equals $f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_intGL.1}}\left(\mathord{\text{k.2}}\right).1\left(i, j\right) \right\rangle\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\mathord{\text{map}}\left(f, k, i, j\right) = f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_intGL.1}}\left(\mathord{\text{k.2}}\right).1\left(i, j\right) \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
@[simp] lemma intGL.map_apply i j : map f k i j = f ⟨_, (mem_intGL.1 k.2).1 i j⟩
```

## `intGL.map_eq_one`

**Lemma**

$\mathord{\text{map}}\left(f, k\right)$ equals $1$ if and only if (For any parameter $i$, $j$, $f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_intGL.1}}\left(\mathord{\text{k.2}}\right).1\left(i, j\right) \right\rangle - \left\langle \mathord{\text{\_}}, \mathord{\text{mem\_intGL.1}}\left(\mathord{\text{one\_mem}}\left(\mathord{\text{\_}}\right)\right).1\left(i, j\right) \right\rangle\right)$ equals $0$).

$$
\mathord{\text{map}}\left(f, k\right) = 1 \iff \left(\forall\, i, j,\quad f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_intGL.1}}\left(\mathord{\text{k.2}}\right).1\left(i, j\right) \right\rangle - \left\langle \mathord{\text{\_}}, \mathord{\text{mem\_intGL.1}}\left(\mathord{\text{one\_mem}}\left(\mathord{\text{\_}}\right)\right).1\left(i, j\right) \right\rangle\right) = 0\right)
$$

**Lean declaration (line 160)**

```lean
lemma intGL.map_eq_one : map f k = 1 ↔ ∀ i j, f (⟨_, (mem_intGL.1 k.2).1 i j⟩ - ⟨_, (mem_intGL.1
  (one_mem _)).1 i j⟩) = 0
```

## `mem_span_singleton_iff_exists_mul`

This declaration is shown in the original Lean. Unsupported symbol ∙.

**Lean declaration (line 163)**

```lean
@[simp] lemma mem_span_singleton_iff_exists_mul {a x} : x ∈ O ∙ a ↔ ∃ y ∈ O, x = a * y := by
  simp [Submodule.mem_span_singleton, O.smul_def, mul_comm, eq_comm]
```

## `congruenceGL`

> The group of matrices in GL_n(O) whose rows e(i) are congruent to those of 1 modulo M; for e
> the identity, the principal congruence subgroup of level M.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 168)**

```lean
def congruenceGL (M : Submodule O R) (e : m → n) := Subgroup.ofDiv
  {g ∈ intGL n O | ∀ i j, (g.1 - 1) (e i) j ∈ M} ⟨1, by simp⟩ fun g ⟨a, b⟩ k ⟨c, d⟩ ↦ ⟨div_mem a c,
  fun i j ↦ (congrFun₂ (by simp [sub_mul] : (k.2ᵀ * (_ - _)ᵀ)ᵀ = _) ..).subst
  (M.sum_smul_mem (⟨_, (mem_intGL.1 c).2 · j⟩) fun l _ ↦ sub_mem (b ..) (d ..))⟩
```

## `map_conjTranspose_mul_mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, R\right)$ $z$, $B$, assuming For any parameter $x$, $f\left(\mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{star}}\left(f\left(x\right)\right)$ (denoted by $\mathord{\text{hf}}$), $\left(\mathord{\text{zᴴ}} \cdot B \cdot z\right).\mathord{\text{map}}\left(f\right)$ equals $\mathord{\text{z.map}}\left(f, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{B.map}}\left(f\right) \cdot \mathord{\text{z.map}}\left(f\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \forall\, x,\quad f\left(\mathord{\text{star}}\left(x\right)\right) = \mathord{\text{star}}\left(f\left(x\right)\right),\; z, B : \mathord{\text{Matrix}}\left(n, n, R\right), \\
\left(\mathord{\text{zᴴ}} \cdot B \cdot z\right).\mathord{\text{map}}\left(f\right) = \mathord{\text{z.map}}\left(f, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{B.map}}\left(f\right) \cdot \mathord{\text{z.map}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma map_conjTranspose_mul_mul (hf : ∀ x, f (star x) = star (f x)) (z B : Matrix n n R) :
    (zᴴ * B * z).map f = (z.map f)ᴴ * B.map f * z.map f
```

## `gram_mul`

**Lemma**

For any parameter $c$, parameter of type $\mathord{\text{Matrix}}\left(n, m, R\right)$ $X$, parameter of type $\mathord{\text{Matrix}}\left(n, n, R\right)$ $J$, parameter of type $\mathord{\text{Matrix}}\left(m, c, R\right)$ $Y$, assuming $m$ is a finite type, $\left(X \cdot Y\right)\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot \left(X \cdot Y\right)$ equals $\mathord{\text{Yᴴ}} \cdot \left(\mathord{\text{Xᴴ}} \cdot J \cdot X\right) \cdot Y$.

$$
\begin{gathered}
\forall\, c,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; X : \mathord{\text{Matrix}}\left(n, m, R\right),\; J : \mathord{\text{Matrix}}\left(n, n, R\right),\; Y : \mathord{\text{Matrix}}\left(m, c, R\right), \\
\left(X \cdot Y\right)\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot \left(X \cdot Y\right) = \mathord{\text{Yᴴ}} \cdot \left(\mathord{\text{Xᴴ}} \cdot J \cdot X\right) \cdot Y
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma gram_mul {c} [Fintype m] (X : Matrix n m R) (J : Matrix n n R) (Y : Matrix m c R) :
    (X * Y)ᴴ * J * (X * Y) = Yᴴ * (Xᴴ * J * X) * Y
```

## `gram_mul_of_gram_eq`

**Lemma**

For any parameter $J$, $J'$, $J''$, parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $x$, $y$, assuming $\mathord{\text{x.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot x$ equals $J'$ (denoted by $h$) and $\mathord{\text{y.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J' \cdot y$ equals $J''$ (denoted by $k$), $\left(x \cdot y\right).1\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot \left(x \cdot y\right).1$ equals $J''$.

$$
\begin{gathered}
\forall\, J, J', J'',\; x, y : \mathord{\text{GL}}\left(n, R\right),\; h : \mathord{\text{x.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot x = J',\; k : \mathord{\text{y.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J' \cdot y = J'', \\
\left(x \cdot y\right).1\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot \left(x \cdot y\right).1 = J''
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma gram_mul_of_gram_eq {J J' J''} {x y : GL n R} (h : x.1ᴴ * J * x = J') (k : y.1ᴴ * J' * y =
  J'') : (x * y).1ᴴ * J * (x * y).1 = J''
```

## `gram_inv_of_gram_eq`

**Lemma**

For any parameter $J$, $J'$, parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $x$, assuming $\mathord{\text{x.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot x$ equals $J'$ (denoted by $h$), $x^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot J' \cdot x^{-1}$ equals $J$.

$$
\begin{gathered}
\forall\, J, J',\; x : \mathord{\text{GL}}\left(n, R\right),\; h : \mathord{\text{x.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot x = J', \\
x^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot J' \cdot x^{-1} = J
\end{gathered}
$$

**Lean declaration (line 184)**

```lean
lemma gram_inv_of_gram_eq {J J'} {x : GL n R} (h : x.1ᴴ * J * x = J') : x⁻¹.1ᴴ * J' * x⁻¹ = J
```

## `U`

> The unitary group U(J) of a matrix J over a commutative ring with involution: the g in
> GL_n(R) with gᴴJg = J.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 189)**

```lean
def U : Subgroup (GL n R) :=
  ⟨⟨⟨{g | _ᴴ * J * g.1 = J}, gram_mul_of_gram_eq⟩, by simp⟩, gram_inv_of_gram_eq⟩
```

## `USign`

> For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).

**Abbreviation**

define $\mathord{\text{USign}}$ as $U\left(\mathord{\text{signMatrix}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{USign}} = U\left(\mathord{\text{signMatrix}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 193)**

```lean
abbrev USign := U (signMatrix ε)
```

## `mem_U`

**Lemma**

For any parameter $g$, $g$ belongs to $U\left(J\right)$ if and only if $\mathord{\text{g.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot g$ equals $J$.

$$
\begin{gathered}
\forall\, g, \\
g \in U\left(J\right) \iff \mathord{\text{g.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot g = J
\end{gathered}
$$

**Lean declaration (line 197)**

```lean
lemma mem_U {g} : g ∈ U J ↔ g.1ᴴ * J * g = J
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeOut}}\left(U\left(J\right), \mathord{\text{Matrix}}\left(n, n, R\right)\right)$.

$$
\mathord{\text{CoeOut}}\left(U\left(J\right), \mathord{\text{Matrix}}\left(n, n, R\right)\right)
$$

**Lean declaration (line 199)**

```lean
instance : CoeOut (U J) (Matrix n n R)
```

## `form_mul_inv_eq`

**Lemma**

$J \cdot g^{-1}$ equals $\mathord{\text{g.1.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J$.

$$
J \cdot g^{-1} = \mathord{\text{g.1.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J
$$

**Lean declaration (line 203)**

```lean
lemma form_mul_inv_eq : J * g⁻¹ = g.1.1ᴴ * J
```

## `coe_inv`

**Lemma**

For any parameter of type $U\left(J\right)$ $g$, assuming $J \cdot J$ equals $1$ (denoted by $\mathord{\text{hJ}}$), $g^{-1}$ equals $J \cdot \mathord{\text{g.1.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J$.

$$
\begin{gathered}
\forall\, \mathord{\text{hJ}} : J \cdot J = 1,\; g : U\left(J\right), \\
g^{-1} = J \cdot \mathord{\text{g.1.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma coe_inv (hJ : J * J = 1) (g : U J) : g⁻¹ = J * g.1.1ᴴ * J
```

## `inv_val_eq_conjTranspose`

> For g in the unitary group of the identity matrix over a commutative ring R with involution,
> the matrix of g⁻¹ is the conjugate transpose gᴴ.

**Lemma**

For any parameter of type $U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, R\right)\right)\right)$ $g$, $g^{-1}.1.1$ equals $\mathord{\text{gᴴ}}$.

$$
\begin{gathered}
\forall\, g : U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, R\right)\right)\right), \\
g^{-1}.1.1 = \mathord{\text{gᴴ}}
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma inv_val_eq_conjTranspose (g : U (1 : Matrix n n R)) : g⁻¹.1.1 =
  gᴴ
```

## `gram_invariant`

**Lemma**

For any parameter $a$, $b$, parameter of type $\mathord{\text{Matrix}}\left(n, a, R\right)$ $A$, parameter of type $\mathord{\text{Matrix}}\left(n, b, R\right)$ $B$, $\left(\mathord{\text{g.1.1}} \cdot A\right)\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot \left(\mathord{\text{g.1.1}} \cdot B\right)$ equals $\mathord{\text{Aᴴ}} \cdot J \cdot B$.

$$
\begin{gathered}
\forall\, a, b,\; A : \mathord{\text{Matrix}}\left(n, a, R\right),\; B : \mathord{\text{Matrix}}\left(n, b, R\right), \\
\left(\mathord{\text{g.1.1}} \cdot A\right)\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot \left(\mathord{\text{g.1.1}} \cdot B\right) = \mathord{\text{Aᴴ}} \cdot J \cdot B
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma gram_invariant {a b} (A : Matrix n a R) (B : Matrix n b R) : (g.1.1 * A)ᴴ * J * (g.1.1 * B) =
  Aᴴ * J * B
```

## `form_mulVec_mulVec`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 215)**

```lean
lemma form_mulVec_mulVec x y : star (g *ᵥ x) ⬝ᵥ J *ᵥ g *ᵥ y = star x ⬝ᵥ J *ᵥ y := by
  simp [star_mulVec, ↓dotProduct_mulVec, mem_U.1]
```

## `of`

> For invertible J and a matrix M with MᴴJM = J, the element of U(J) with matrix M.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 219)**

```lean
@[simps! coe_val] def of (hJ : IsUnit J) M (h : Mᴴ * J * M = J) : U J :=
  ⟨(isUnit_of_mul_isUnit_right (h ▸ hJ)).unit, h⟩
```

## `map`

> For a ring homomorphism f commuting with the involutions and carrying J to J', the
> homomorphism U(J) → U(J') applying f to each entry.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 224)**

```lean
def map {J J'} (h : Matrix.map J f = J' := by simp) : U (n := n) J →* U J' := .codRestrict
  ((GeneralLinearGroup.map f).comp (U J).subtype) _ fun g ↦
  h ▸ by erw [mem_U, ← map_conjTranspose_mul_mul f hf, g.2]
```

## `mem_range_map`

**Lemma**

For any parameter of type $\mathord{\text{Injective}}\left(f\right)$ $\mathord{\text{inj}}$, parameter of type $\mathord{\text{IsUnit}}\left(J\right)$ $\mathord{\text{hJ}}$, parameter $J'$, parameter $g$, $M$, assuming $\mathord{\text{J.map}}\left(f\right)$ equals $J'$ (denoted by $h$) and $\mathord{\text{M.map}}\left(f\right)$ equals $\uparrow g$ (denoted by $e$), There exists parameter $k$ such that $\mathord{\text{k.1.1}}$ equals $M$ and $\mathord{\text{map}}\left(f, \mathord{\text{hf}}, h, k\right)$ equals $g$.

$$
\begin{gathered}
\forall\, \mathord{\text{inj}} : \mathord{\text{Injective}}\left(f\right),\; \mathord{\text{hJ}} : \mathord{\text{IsUnit}}\left(J\right),\; J',\; h : \mathord{\text{J.map}}\left(f\right) = J',\; g, M,\; e : \mathord{\text{M.map}}\left(f\right) = \uparrow g, \\
\exists\, k,\quad \mathord{\text{k.1.1}} = M \land \mathord{\text{map}}\left(f, \mathord{\text{hf}}, h, k\right) = g
\end{gathered}
$$

**Lean declaration (line 230)**

```lean
lemma mem_range_map (inj : Injective f) (hJ : IsUnit J) {J'} (h : J.map f = J') {g M}
  (e : M.map f = ↑g) : ∃ k, k.1.1 = M ∧ map f hf h k = g
```

## `conj`

> For x in GL_n(R) with xᴴJx = J', the isomorphism U(J') ≅ U(J), g ↦ x g x⁻¹.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 235)**

```lean
@[simps! apply_coe symm_apply_coe] def conj (x : GL n R) {J J'} (h : x.1ᴴ * J * x = J') :
  U J' ≃* U J := by use! fun g ↦ ⟨_, gram_mul_of_gram_eq (gram_mul_of_gram_eq h g.2)
  (gram_inv_of_gram_eq h)⟩, fun g ↦ ⟨_, gram_mul_of_gram_eq
  (gram_mul_of_gram_eq (gram_inv_of_gram_eq h) g.2) h⟩ <;> intro <;> simp [mul_assoc]
```

## `det`

> For J with unit determinant, the determinant as a homomorphism from U(J) to the group of
> elements u of R with uū = 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 242)**

```lean
def det (hJ : IsUnit J.det) : U J →* unitary R := .mk' (fun g ↦ ⟨_, by
  simpa [unitary, mul_comm, mul_assoc, hJ.mul_eq_left] using congr($(g.2).det)⟩) (by simp)
```

## `continuous_map`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 245)**

```lean
lemma continuous_map [TopologicalSpace R] [TopologicalSpace S] (hf : Continuous f := by fun_prop)
    {h J' h'} : Continuous (map f h h' : U J → U J') := .subtype_mk (by simp; fun_prop) _
```

## `isClosed_U`

**Lemma**

assuming an instance of $\mathord{\text{T2Space}}\left(R\right)$ is available, $\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(U\left(J\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{T2Space}}\left(R\right)\right], \\
\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(U\left(J\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 252)**

```lean
lemma isClosed_U [T2Space R] : IsClosed (SetLike.coe (U J))
```

## `Instance 6`

**Typeclass instance**

Given an instance of $\mathord{\text{T2Space}}\left(R\right)$ is available, an instance of $\mathord{\text{LocallyCompactSpace}}\left(R\right)$ is available, provide an instance of $\mathord{\text{LocallyCompactSpace}}\left(U\left(J\right)\right)$.

$$
\mathord{\text{LocallyCompactSpace}}\left(U\left(J\right)\right)
$$

**Lean declaration (line 254)**

```lean
instance [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (U J)
```

## `Instance 7`

**Typeclass instance**

Given an instance of $\mathord{\text{PolishSpace}}\left(R\right)$ is available, provide an instance of $\mathord{\text{PolishSpace}}\left(U\left(J\right)\right)$.

$$
\mathord{\text{PolishSpace}}\left(U\left(J\right)\right)
$$

**Lean declaration (line 257)**

```lean
instance [PolishSpace R] : PolishSpace (U J)
```

## `isClosed_of_entries_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(U\left(J\right)\right)$ $S$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathord{\text{Prop}}$ $p$, assuming For any parameter $g$, $g$ belongs to $S$ if and only if (For any parameter $i$, $j$, if $p\left(i, j\right)$ holds, then $\mathord{\text{g.1.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$) (denoted by $h$), $\mathord{@}\mathord{\text{IsClosed}}\left(U\left(J\right), \mathord{\text{\_}}, S\right)$ holds.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Subgroup}}\left(U\left(J\right)\right),\; p : \mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathord{\text{Prop}},\; h : \forall\, g,\quad g \in S \iff \left(\forall\, i, j,\quad p\left(i, j\right) \Longrightarrow \mathord{\text{g.1.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right), \\
\mathord{@}\mathord{\text{IsClosed}}\left(U\left(J\right), \mathord{\text{\_}}, S\right)
\end{gathered}
$$

**Lean declaration (line 262)**

```lean
lemma isClosed_of_entries_eq_one {S : Subgroup (U J)} {p : _ → _ → Prop} (h : ∀ {g}, g ∈ S ↔ ∀ i j,
  p i j → g.1.1 i j = (1 : Matrix ..) i j) : @IsClosed (U J) _ S
```

## `U.isClosedEmbedding_mat`

> For invertible J over a Hausdorff topological commutative ring with continuous involution,
> the map sending an element of U(J) to its matrix is a closed embedding.

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(J\right)$ $\mathord{\text{hJ}}$, $\mathord{\text{IsClosedEmbedding}}\left(\left(\left(\mathord{\cdot}.1.1 : U\left(J\right) \to \mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hJ}} : \mathord{\text{IsUnit}}\left(J\right), \\
\mathord{\text{IsClosedEmbedding}}\left(\left(\left(\mathord{\cdot}.1.1 : U\left(J\right) \to \mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 268)**

```lean
lemma U.isClosedEmbedding_mat (hJ : IsUnit J) : IsClosedEmbedding (·.1.1 : U J → _)
```

## `U_one_mem_unitaryGroup`

**Lemma**

For any parameter of type $U\left(1\right)$ $h$, $\mathord{\text{h.1.1}}$ belongs to $\mathord{\text{unitaryGroup}}\left(n, \mathbb{C}\right)$.

$$
\begin{gathered}
\forall\, h : U\left(1\right), \\
\mathord{\text{h.1.1}} \in \mathord{\text{unitaryGroup}}\left(n, \mathbb{C}\right)
\end{gathered}
$$

**Lean declaration (line 273)**

```lean
lemma U_one_mem_unitaryGroup (h : U 1) :
  h.1.1 ∈ unitaryGroup n ℂ
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)\right)\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)\right)\right)\right)
$$

**Lean declaration (line 276)**

```lean
instance : CompactSpace (U (1 : Matrix n n ℂ))
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(U\left(\mathord{@}\mathord{\text{signMatrix}}\left(n, 1\right)\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(U\left(\mathord{@}\mathord{\text{signMatrix}}\left(n, 1\right)\right)\right)
$$

**Lean declaration (line 280)**

```lean
instance : CompactSpace (U (@signMatrix n 1))
```

## `U.borelSpace`

**Typeclass instance**

Given parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $J$, provide an instance of $\mathord{\text{BorelSpace}}\left(U\left(J\right)\right)$.

$$
\mathord{\text{BorelSpace}}\left(U\left(J\right)\right)
$$

**Lean declaration (line 282)**

```lean
instance U.borelSpace {J : Matrix n n ℂ} : BorelSpace (U J)
```

## `Instance 10`

**Typeclass instance**

provide an instance of $\mathord{\text{SigmaFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Matrix}}\left(m, n, A\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{SigmaFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Matrix}}\left(m, n, A\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 287)**

```lean
instance : SigmaFinite (@volume (Matrix m n A) _)
```

## `isAddHaarMeasure_pi`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 289)**

```lean
instance isAddHaarMeasure_pi : (@volume (n → A) _).IsAddHaarMeasure where
```

## `Instance 11`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Matrix}}\left(m, n, A\right), \mathord{\text{\_}}\right).\mathord{\text{IsAddHaarMeasure}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Matrix}}\left(m, n, A\right), \mathord{\text{\_}}\right).\mathord{\text{IsAddHaarMeasure}}
$$

**Lean declaration (line 291)**

```lean
instance : (@volume (Matrix m n A) _).IsAddHaarMeasure
```

## `Heisenberg`

> A continuous function β on W × W, W a topological abelian group, with values of modulus one,
> multiplicative in each variable, and β(x,x) = 1.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 300)**

```lean
structure Heisenberg where
  β : W → W → ℂ
  add_left x x' y : β (x + x') y = β x y * β x' y
  add_right x y y' : β x (y + y') = β x y * β x y'
  self_eq_one x : β x x = 1
  norm_eq_one x y : ‖β x y‖ = 1
  cont : Continuous fun p : W × W ↦ β p.1 p.2
```

## `Rep`

> A family of linear isometries ρ(x), x in W, of a complex normed space, strongly continuous,
> with ρ(0) = 1 and ρ(x)ρ(y) = β(x,y)ρ(x+y).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 314)**

```lean
structure Rep X [NormedAddCommGroup X] [NormedSpace ℂ X] where
  ρ : W → X →L[ℂ] X
  mul x y v : ρ x (ρ y v) = β H x y • ρ (x + y) v
  norm_map x v : ‖ρ x v‖ = ‖v‖
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2
```

## `IsVacuum`

> The function e: W → ℂ is a vacuum for β and μ: continuous, integrable, even, real-valued,
> e(0) = 1, and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x).

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 322)**

```lean
class IsVacuum where
  cont : Continuous e
  apply_zero : e 0 = 1
  apply_neg x : e (-x) = e x
  conj_apply x : conj (e x) = e x
  twisted_conv y x : ∫ z, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  integrable : Integrable e μ
```

## `MultiplierAction`

> The action of G on W preserves β and μ, and a continuous multiplier Δ: G → ℂ has Δ(1) = 1,
> Δ(g⁻¹) = conj Δ(g), Δ(g)Δ(h)Δ((gh)⁻¹) ∬ e(hx)e(ghy)β(x,y)e(x+y) = c(g,h).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 332)**

```lean
structure MultiplierAction G [Group G] [TopologicalSpace G] [DistribMulAction G W] (c : G →
  G → ℂ := 1) where
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  Δ : G → ℂ
  continuous_delta : Continuous Δ
  Δ_one : Δ 1 = 1
  Δ_inv g : Δ g⁻¹ = conj (Δ g)
  cocycle g h : Δ g * Δ h * Δ (g * h)⁻¹ *
    ∫ x, ∫ y, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h
```

## `twistedNorm`

> The twisted norm δ · τ(δ) ⋯ τ^{p−1}(δ) of δ in the monoid M, for a map τ : M → M.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 349)**

```lean
@[local simp] def twistedNorm (τ : M → M) p δ := ((List.range p).map (τ^[·] δ)).prod
```

## `IsTameAtLevel`

> σ^p = 1, p > 0, σ(m) = m, some e has ∑_{i<p} σ^i(e) ≡ 1 mod m, and for 0 < i < p every prime
> ideal modulo which σ^i is the identity contains m.

**Definition of the proposition**

For any parameter of type $R \mathbin{\text{→+*}} R$ $\sigma$, parameter $p$, $m$, $\sigma\left(m\right)$ equals $m$ and ((There exists parameter $e$ such that $m$ divides $\sum_{i \in \mathord{\text{.range}}\left(p\right)} \left(\sigma^{i}\right)\left(e\right) - 1$) and ($\sigma^{p}$ equals $1$ and ($0$ is less than $p$ and (For any parameter $i$, if $i$ belongs to $\mathord{\text{Set.Ioo}}\left(0, p\right)$, then For any parameter $P$, assuming an instance of $\mathord{\text{Ideal.IsPrime}}\left(P\right)$ is available, if (For any parameter $x$, $\left(\sigma^{i}\right)\left(x\right) - x$ belongs to $P$), then $m$ belongs to $P$)))).

$$
\begin{gathered}
\forall\, \sigma : R \mathbin{\text{→+*}} R,\; p, m, \\
\sigma\left(m\right) = m \land \left(\exists\, e,\quad m \mid \sum_{i \in \mathord{\text{.range}}\left(p\right)} \left(\sigma^{i}\right)\left(e\right) - 1\right) \land \sigma^{p} = 1 \land 0 < p \land \left(\forall\, i,\quad i \in \mathord{\text{Set.Ioo}}\left(0, p\right) \Longrightarrow \left(\forall\, P,\;\left[\mathord{\text{Ideal.IsPrime}}\left(P\right)\right],\quad \left(\forall\, x,\quad \left(\sigma^{i}\right)\left(x\right) - x \in P\right) \Longrightarrow m \in P\right)\right)
\end{gathered}
$$

**Lean declaration (line 353)**

```lean
def IsTameAtLevel (σ : R →+* R) p m := σ m = m ∧ (∃ e, m ∣ ∑ i ∈ .range p, (σ ^ i) e - 1)
    ∧ σ ^ p = 1 ∧ 0 < p ∧ ∀ i ∈ Set.Ioo 0 p, ∀ P [Ideal.IsPrime P], (∀ x, (σ ^ i) x - x ∈ P) → m ∈ P
```

## `IsProfiniteRing`

> Every sequence in R has a unique limit along the hyperfilter on ℕ, for the topology given by
> the ideals MR, M a nonzero natural number.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 358)**

```lean
def IsProfiniteRing R [CommRing R] := ∀ x : ℕ → R, ∃! L, ∀ M ≠ 0, ∀ᶠ N in .hyperfilter ℕ,
  M.cast ∣ x N - L
```

## `U.mapEnd`

> The endomorphism of the unitary group {g : gᴴg = 1} over R given by applying entrywise a
> ring endomorphism σ commuting with the involution.

**Abbreviation**

Given parameter $\sigma$, parameter $\mathord{\text{hσ}}$, define $\mathord{\text{U.mapEnd}}\left(\sigma, \mathord{\text{hσ}}\right)$ as $\left(\mathord{\text{map}}\left(\sigma, \mathord{\text{hσ}}\right) : \mathord{\text{Monoid.End}}\left(U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, R\right)\right)\right)\right)\right)$.

$$
\mathord{\text{U.mapEnd}}\left(\sigma, \mathord{\text{hσ}}\right) = \left(\mathord{\text{map}}\left(\sigma, \mathord{\text{hσ}}\right) : \mathord{\text{Monoid.End}}\left(U\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, R\right)\right)\right)\right)\right)
$$

**Lean declaration (line 363)**

```lean
abbrev U.mapEnd {σ} hσ := (map σ hσ : Monoid.End (U (1 : Matrix n n R)))
```

## `twistedNorm_conj`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 365)**

```lean
lemma twistedNorm_conj (τ : G →* G) p {y} (h : τ^[p] y = y) δ : twistedNorm τ p (y⁻¹ * δ * τ y) =
  y⁻¹ * twistedNorm τ p δ *
  y := congr(_ * $h) ▸ p.rec (by simp) (by simp_all [List.range_add, mul_assoc])
```

## `twistedNorm_mem`

**Lemma**

For any parameter $\tau$, $p$, assuming For any parameter $k$, if $k$ belongs to $K$, then $\tau\left(k\right)$ belongs to $K$ (denoted by $h$), For any parameter $\delta$, if $\delta$ belongs to $K$, then $\mathord{\text{twistedNorm}}\left(\tau, p, \delta\right)$ belongs to $K$.

$$
\begin{gathered}
\forall\, \tau, p,\; h : \forall\, k,\quad k \in K \Longrightarrow \tau\left(k\right) \in K, \\
\forall\, \delta, \\
\delta \in K\;\Longrightarrow \\
\mathord{\text{twistedNorm}}\left(\tau, p, \delta\right) \in K
\end{gathered}
$$

**Lean declaration (line 369)**

```lean
lemma twistedNorm_mem τ p (h : ∀ k ∈ K, τ k ∈ K) : ∀ {δ}, δ ∈ K →
  twistedNorm τ p δ ∈ K
```

## `map_twistedNorm`

**Lemma**

For any parameter $M$, $\Gamma$, parameter $\sigma$, $\tau$, parameter of type $\Gamma \mathbin{\text{→*}} M$ $e$, parameter $p$, assuming $M$ is a monoid and $\Gamma$ is a monoid and For any parameter $\delta$, $e\left(\tau\left(\delta\right)\right)$ equals $\sigma\left(e\left(\delta\right)\right)$ (denoted by $h$), For any parameter $\delta$, $e\left(\mathord{\text{twistedNorm}}\left(\tau, p, \delta\right)\right)$ equals $\mathord{\text{twistedNorm}}\left(\sigma, p, e\left(\delta\right)\right)$.

$$
\begin{gathered}
\forall\, M, \Gamma,\; \left[\mathord{\text{Monoid}}\left(M\right)\right],\; \left[\mathord{\text{Monoid}}\left(\Gamma\right)\right],\; \sigma, \tau,\; e : \Gamma \mathbin{\text{→*}} M,\; h : \forall\, \delta,\quad e\left(\tau\left(\delta\right)\right) = \sigma\left(e\left(\delta\right)\right),\; p, \\
\forall\, \delta, \\
e\left(\mathord{\text{twistedNorm}}\left(\tau, p, \delta\right)\right) = \mathord{\text{twistedNorm}}\left(\sigma, p, e\left(\delta\right)\right)
\end{gathered}
$$

**Lean declaration (line 372)**

```lean
lemma map_twistedNorm {M Γ} [Monoid M] [Monoid Γ] {σ τ} (e : Γ →* M) (h : ∀ δ, e (τ δ) =
  σ (e δ)) p : ∀ δ, e (twistedNorm τ p δ) = twistedNorm σ p (e δ)
```

## `twistedNorm_succ'`

**Lemma**

For any parameter of type $M \mathbin{\text{→*}} M$ $\tau$, parameter $p$, $\delta$, $\mathord{\text{twistedNorm}}\left(\tau, p + 1, \delta\right)$ equals $\delta \cdot \tau\left(\mathord{\text{twistedNorm}}\left(\tau, p, \delta\right)\right)$.

$$
\begin{gathered}
\forall\, \tau : M \mathbin{\text{→*}} M,\; p, \delta, \\
\mathord{\text{twistedNorm}}\left(\tau, p + 1, \delta\right) = \delta \cdot \tau\left(\mathord{\text{twistedNorm}}\left(\tau, p, \delta\right)\right)
\end{gathered}
$$

**Lean declaration (line 375)**

```lean
lemma twistedNorm_succ' (τ : M →* M) p δ : twistedNorm τ (p + 1) δ =
  δ * τ (twistedNorm τ p δ)
```

## `IsValuationPair`

> For all a, b in A there is an idempotent e of the subring R such that ea lies in Rb and (1 −
> e)b lies in Ra.

This declaration is shown in the original Lean. Unsupported symbol ∙.

**Lean declaration (line 382)**

```lean
abbrev IsValuationPair := ∀ a b : A, ∃ e : R, e.1 * e = e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))
```

## `isValuationPair_valuationSubring`

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{ValuationSubring}}\left(F\right)$ $O$, assuming $F$ is a field, $\mathord{\text{IsValuationPair}}\left(\mathord{\text{O.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; O : \mathord{\text{ValuationSubring}}\left(F\right), \\
\mathord{\text{IsValuationPair}}\left(\mathord{\text{O.1}}\right)
\end{gathered}
$$

**Lean declaration (line 384)**

```lean
lemma isValuationPair_valuationSubring {F} [Field F] (O : ValuationSubring F) :
  IsValuationPair O.1
```

## `IsValuationPair.top`

**Lemma**

if $\mathord{\text{IsValuationPair}}\left(R\right)$ holds, then $\mathord{@}\mathord{\text{IsValuationPair}}\left(R, \mathord{\text{\_}}, \top\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsValuationPair}}\left(R\right)\;\Longrightarrow \\
\mathord{@}\mathord{\text{IsValuationPair}}\left(R, \mathord{\text{\_}}, \top\right)
\end{gathered}
$$

**Lean declaration (line 387)**

```lean
lemma IsValuationPair.top : IsValuationPair R →
  @IsValuationPair R _ ⊤
```

## `cutGL`

> For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of GL_n(A).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 393)**

```lean
def cutGL : GL n A →* GL n A := Units.map ⟨⟨(e • · + (1 - e) • 1), by simp⟩, by simp [he.eq]⟩
```

## `U.cutAt`

> For a self-adjoint idempotent e of A, the endomorphism g ↦ e·g + (1−e)·1 of the unitary group of
> the identity form, the g in GL_n(A) with gᴴg = 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 397)**

```lean
def U.cutAt [StarRing A] (hs : star e = e) := ((cutGL (n := n) he).comp (U 1).subtype).codRestrict
  (U 1) (by simp_all [mem_U, cutGL, he.eq])
```

## Lean context

```lean
noncomputable section

attribute [-simp] Unitary.mul_star_self_of_mem

attribute [fun_prop] Continuous.mul_const

open Function Matrix MeasureTheory MulOpposite Set Notation Topology Units

attribute [simp] Matrix.one_apply conjTranspose_fromCols_eq_fromRows_conjTranspose
  conjTranspose_fromRows_eq_fromCols_conjTranspose fromCols_mul_fromRows fromCols_mul_fromBlocks
  fromBlocks_mul_fromRows fromCols_map fromRows_map fromBlocks_multiply fromBlocks_conjTranspose
  fromBlocks_map

variable {X Y} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] {f : X → E}

variable {m n R S : Type*}

section

variable [Countable m] [Countable n] [Monoid R] [TopologicalSpace R] [ContinuousMul R]
  [MeasurableSpace R] [BorelSpace R]

variable [SecondCountableTopology R] [Finite m] [Finite n] [Countable R] [LocallyCompactSpace R] in
deriving instance Countable, LocallyCompactSpace, BorelSpace for Matrix m n R

variable [PolishSpace R]

end

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R} (ε : n → ℤˣ)

variable {f : O →+* S} {k : intGL n O}

variable [StarRing R] [StarRing S] (J : Matrix n n R) (f : R →+* S)

variable {J} (g : U J) (hf : ∀ x, f (star x) = star (f x) := by simp)

namespace U

variable {f}

end U

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] (J : Matrix n n R)

variable {J} [T2Space R]

omit [IsTopologicalRing R] [ContinuousStar R] in

variable {A} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(@volume A _).IsAddHaarMeasure] [SigmaFinite (@volume A _)] [MeasurableAdd A]

open ComplexConjugate

variable (W) [AddCommGroup W] [TopologicalSpace W]

namespace Heisenberg

variable {W} [MeasurableSpace W] (H) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

end Heisenberg

variable {M} [Monoid M] {R n : _} [CommRing R] [Fintype n] [StarRing R] {G} [Group G] {K : Subgroup
  G}

variable {A : _} [CommRing A] (R : Subring A) {n : _} [Fintype n] {e : A} (he : IsIdempotentElem e)

attribute [local simp] add_mul mul_add smul_smul mul_sub sub_mul
```
