# Mathematical notes on `SpaceDefs.lean`

Source file `src/Lib/Adelic/Unitary/SpaceDefs.lean`

Declarations identified: 72.
Declarations shown in the original Lean: 16.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
> Lib.Adelic.Reduction.MinkowskiSecond).
> 
> This file: Adelic unitary groups, split places, compact levels, framed hermitian spaces, lattices,
> masses.

## `matrix_ext_evalAt`

**Lemma**

For any parameter $m$, $n$, parameter of type $\mathord{\text{Matrix}}\left(m, n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $M$, $N$, assuming For any parameter $u$, $\mathord{\text{M.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $\mathord{\text{N.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ (denoted by $h$), $M$ equals $N$.

$$
\begin{gathered}
\forall\, m, n,\; M, N : \mathord{\text{Matrix}}\left(m, n, \mathord{\text{𝔸f}}\left(E\right)\right),\; h : \forall\, u,\quad \mathord{\text{M.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = \mathord{\text{N.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right), \\
M = N
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma matrix_ext_evalAt {m n} {M N : Matrix m n (𝔸f E)} (h : ∀ u, M.map (evalAt u) =
  N.map (evalAt u)) : M = N
```

## `evalInf`

> The ring homomorphism 𝔸 → ℂ taking an adele of E to its component at the infinite place v.

**Definition**

Given parameter of type $\mathord{\text{InfinitePlace}}\left(E\right)$ $v$, define $\mathord{\text{evalInf}}\left(v\right)$ as $\mathord{\text{Pi.evalRingHom}}\left(\mathord{\text{\_}}, v\right).\mathord{\text{comp}}\left(\mathord{\text{.fst}}\,\ldots\right)$ with values of type $\mathord{\text{𝔸}}\left(E\right) \mathbin{\text{→+*}} \mathbb{C}$.

$$
\mathord{\text{evalInf}}\left(v\right) = \mathord{\text{Pi.evalRingHom}}\left(\mathord{\text{\_}}, v\right).\mathord{\text{comp}}\left(\mathord{\text{.fst}}\,\ldots\right)
$$

**Lean declaration (line 24)**

```lean
@[simps!] def evalInf (v : InfinitePlace E) : 𝔸 E →+* ℂ := (Pi.evalRingHom _ v).comp (.fst ..)
```

## `matrix_ext_𝔸`

**Lemma**

For any parameter $m$, $n$, parameter of type $\mathord{\text{Matrix}}\left(m, n, \mathord{\text{𝔸}}\left(E\right)\right)$ $M$, $N$, assuming For any parameter $w$, $\mathord{\text{M.map}}\left(\mathord{\text{evalInf}}\left(w\right)\right)$ equals $\mathord{\text{N.map}}\left(\mathord{\text{evalInf}}\left(w\right)\right)$ (denoted by $\mathord{\text{h₁}}$) and $\mathord{\text{M.map}}\left(\mathord{\text{RingHom.snd}}\,\ldots\right)$ equals $\mathord{\text{N.map}}\left(\mathord{\text{RingHom.snd}}\,\ldots\right)$ (denoted by $\mathord{\text{h₂}}$), $M$ equals $N$.

$$
\begin{gathered}
\forall\, m, n,\; M, N : \mathord{\text{Matrix}}\left(m, n, \mathord{\text{𝔸}}\left(E\right)\right),\; \mathord{\text{h₁}} : \forall\, w,\quad \mathord{\text{M.map}}\left(\mathord{\text{evalInf}}\left(w\right)\right) = \mathord{\text{N.map}}\left(\mathord{\text{evalInf}}\left(w\right)\right),\; \mathord{\text{h₂}} : \mathord{\text{M.map}}\left(\mathord{\text{RingHom.snd}}\,\ldots\right) = \mathord{\text{N.map}}\left(\mathord{\text{RingHom.snd}}\,\ldots\right), \\
M = N
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma matrix_ext_𝔸 {m n} {M N : Matrix m n (𝔸 E)} (h₁ : ∀ w, M.map (evalInf w) = N.map (evalInf w))
  (h₂ : M.map (RingHom.snd ..) = N.map (RingHom.snd ..)) : M = N
```

## `locGL`

> The homomorphism sending g in GL_n(E_w) to the element of GL_n(𝔸_f) with component g at w
> and 1 at the other places.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 31)**

```lean
def locGL : GL n (LocField w) →* GL n (𝔸f E) := Units.map ⟨⟨fun g ↦ 1 + (g - 1).map (singleAdele
  w), by simp⟩, by noncomm_ring [← Matrix.map_mul, ← Matrix.map_add, map_add, implies_true]⟩
```

## `evalAt_locGL`

**Lemma**

For any parameter $g$, $\left(\mathord{\text{locGL}}\left(w, g\right) : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ equals $g$.

$$
\begin{gathered}
\forall\, g, \\
\left(\mathord{\text{locGL}}\left(w, g\right) : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) = g
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma evalAt_locGL g : (locGL w g : GL n _).map (evalAt w) = g
```

## `evalAt_locGL_of_ne`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $u$, $w$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, assuming $u$ does not equal $w$ (denoted by $h$), $\mathord{\text{locGL}}\left(w, g\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, u, w : \mathord{\text{FinPlace}}\left(E\right),\; h : u \ne w,\; g : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right), \\
\mathord{\text{locGL}}\left(w, g\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
@[simp] lemma evalAt_locGL_of_ne {u w : FinPlace E} (h : u ≠ w) (g : GL n _) :
  (locGL w g).map (evalAt u) = 1
```

## `GL_ext_evalAt`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $a$, $b$, assuming For any parameter $u$, $\mathord{\text{a.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $\mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ (denoted by $h$), $a$ equals $b$.

$$
\begin{gathered}
\forall\, a, b : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right),\; h : \forall\, u,\quad \mathord{\text{a.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = \mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right), \\
a = b
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma GL_ext_evalAt {a b : GL n (𝔸f E)} (h : ∀ u, a.map (evalAt u) = b.map (evalAt u)) : a = b
```

## `isOpen_intGL`

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(R, \mathord{\text{\_}}, O\right)$ $h$, $\mathord{\text{intGL}}\left(n, O\right).\mathord{\text{IsOpen}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{@}\mathord{\text{IsOpen}}\left(R, \mathord{\text{\_}}, O\right), \\
\mathord{\text{intGL}}\left(n, O\right).\mathord{\text{IsOpen}}
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma isOpen_intGL (h : @IsOpen R _ O) : (intGL n O).IsOpen
```

## `isCompact_intGL`

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{IsCompact}}\left(R, \mathord{\text{\_}}, O\right)$ $h$, assuming an instance of $\mathord{\text{T2Space}}\left(R\right)$ is available, $\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{intGL}}\left(n, O\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{T2Space}}\left(R\right)\right],\; h : \mathord{@}\mathord{\text{IsCompact}}\left(R, \mathord{\text{\_}}, O\right), \\
\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{intGL}}\left(n, O\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma isCompact_intGL [T2Space R] (h : @IsCompact R _ O) : IsCompact (SetLike.coe (intGL n O))
```

## `isOpen_congruenceGL`

> If the subring O and the O-submodule M are open in the topological ring R, the group of
> matrices in GL_n(O) whose rows e(i), finitely many, are congruent to those of 1 modulo M is
> open in GL_n(R).

**Lemma**

For any parameter $m$, parameter of type $m \to n$ $e$, parameter of type $\mathord{\text{Submodule}}\left(O, R\right)$ $M$, parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(R, \mathord{\text{\_}}, O\right)$ $h$, parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(R, \mathord{\text{\_}}, M\right)$ $k$, assuming an instance of $\mathord{\text{Finite}}\left(m\right)$ is available, $\mathord{\text{congruenceGL}}\left(M, e\right).\mathord{\text{IsOpen}}$ holds.

$$
\begin{gathered}
\forall\, m,\; e : m \to n,\; \left[\mathord{\text{Finite}}\left(m\right)\right],\; M : \mathord{\text{Submodule}}\left(O, R\right),\; h : \mathord{@}\mathord{\text{IsOpen}}\left(R, \mathord{\text{\_}}, O\right),\; k : \mathord{@}\mathord{\text{IsOpen}}\left(R, \mathord{\text{\_}}, M\right), \\
\mathord{\text{congruenceGL}}\left(M, e\right).\mathord{\text{IsOpen}}
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma isOpen_congruenceGL {m} {e : m → n} [Finite m] {M : Submodule O R} (h : @IsOpen R _ O) (k :
  @IsOpen R _ M) : (congruenceGL M e).IsOpen
```

## `eventually_congruenceGL_subset`

> If the O-submodules M_i of R shrink to 0 along a filter, then the principal congruence
> subgroups of level M_i eventually lie in any given neighbourhood of 1 in GL_n(R).

**Lemma**

For any parameter $\iota$, $l$, $s$, parameter of type $\iota \to \mathord{\text{Submodule}}\left(O, R\right)$ $M$, parameter of type $\mathord{@}\mathord{\text{Tendsto}}\left(\mathord{\text{\_}}, \mathord{\text{Set}}\left(R\right), \left(M\left(\mathord{\cdot}\right)\right), l, \mathord{\text{nhds}}\left(0\right).\mathord{\text{smallSets}}\right)$ $h$, assuming $s$ belongs to $\mathord{\text{nhds}}\left(\left(1 : \mathord{\text{GL}}\left(n, R\right)\right)\right)$ (denoted by $k$), For any parameter $\mathord{\text{ᶠ}}$, $i$, $\mathord{\text{in}}$, $l$, For any parameter $g$, if $g$ belongs to $\mathord{\text{congruenceGL}}\left(M\left(i\right), \mathord{\text{id}}\right)$, then $g$ belongs to $s$.

$$
\begin{gathered}
\forall\, \iota, l, s,\; M : \iota \to \mathord{\text{Submodule}}\left(O, R\right),\; h : \mathord{@}\mathord{\text{Tendsto}}\left(\mathord{\text{\_}}, \mathord{\text{Set}}\left(R\right), \left(M\left(\mathord{\cdot}\right)\right), l, \mathord{\text{nhds}}\left(0\right).\mathord{\text{smallSets}}\right),\; k : s \in \mathord{\text{nhds}}\left(\left(1 : \mathord{\text{GL}}\left(n, R\right)\right)\right), \\
\forall\, \mathord{\text{ᶠ}}, i, \mathord{\text{in}}, l, \\
\forall\, g, \\
g \in \mathord{\text{congruenceGL}}\left(M\left(i\right), \mathord{\text{id}}\right)\;\Longrightarrow \\
g \in s
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma eventually_congruenceGL_subset {ι l s} {M : ι → Submodule O R} (h : @Tendsto _ (Set R) (M ·) l
  (nhds 0).smallSets) (k : s ∈ nhds (1 : GL n R)) : ∀ᶠ i in l, ∀ g ∈ congruenceGL (M i) id, g ∈ s
```

## `Kw`

> For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that, with their
> inverses, have entries in the local integers.

**Abbreviation**

define $\mathord{\text{Kw}}$ as $\mathord{\text{intGL}}\left(n, \mathord{\text{LocInt}}\left(w\right).1\right)$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{LocField}}\left(w\right)\right)\right)$.

$$
\mathord{\text{Kw}} = \mathord{\text{intGL}}\left(n, \mathord{\text{LocInt}}\left(w\right).1\right)
$$

**Lean declaration (line 73)**

```lean
abbrev Kw : Subgroup (GL n (LocField w)) := intGL n (LocInt w).1
```

## `basicDoubleCoset`

> The g in GL_n(E_w) with g and ϖg⁻¹ integral and det g of order j (ϖ a uniformiser); for j ≤
> n, the GL_n(O_w)-double coset of diag(ϖ1_j, 1).

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 77)**

```lean
def basicDoubleCoset (j : ℕ) := {g : GL n (LocField w) | (∀ a b, v (g a b) ≤ 1) ∧
  (∀ a b, v (g⁻¹ a b) ≤ exp 1) ∧ v g.1.det = exp (-↑j)}
```

## `Gf`

> The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 83)**

```lean
@[instance_reducible] def Gf := ↥(U (1 : Matrix n n (𝔸f E)))
  deriving Group, TopologicalSpace, MeasurableSpace, DistribMulAction _ (n → 𝔸f E), PolishSpace,
  CoeOut _ (GL n (𝔸f E)), CoeOut _ (Matrix n n (𝔸f E)), SecondCountableTopology
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{Gf}}\left(E, n\right), n \to \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{ContinuousSMul}}\left(\mathord{\text{Gf}}\left(E, n\right), n \to \mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 87)**

```lean
instance : ContinuousSMul (Gf E n) (n → 𝔸f E)
```

## `Gf.coe_mul`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, $k$, $\left(g \cdot k\right).1$ equals $\mathord{\text{g.1}} \cdot \mathord{\text{k.1}}$.

$$
\begin{gathered}
\forall\, g, k : \mathord{\text{Gf}}\left(E, n\right), \\
\left(g \cdot k\right).1 = \mathord{\text{g.1}} \cdot \mathord{\text{k.1}}
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
@[simp] lemma Gf.coe_mul (g k : Gf E n) : (g * k).1 = g.1 * k.1
```

## `Gf.coe_mul'`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, parameter of type $U\left(1\right)$ $k$, $\left(g \cdot k\right).1$ equals $\mathord{\text{g.1}} \cdot \mathord{\text{k.1}}$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gf}}\left(E, n\right),\; k : U\left(1\right), \\
\left(g \cdot k\right).1 = \mathord{\text{g.1}} \cdot \mathord{\text{k.1}}
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
@[simp] lemma Gf.coe_mul' (g : Gf E n) (k : U 1) : (g * k).1 = g.1 * k.1
```

## `Gf.coe_inv`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, $g^{-1}.1$ equals $\mathord{\text{g.1}}^{-1}$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gf}}\left(E, n\right), \\
g^{-1}.1 = \mathord{\text{g.1}}^{-1}
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
@[simp] lemma Gf.coe_inv (g : Gf E n) : g⁻¹.1 = g.1⁻¹
```

## `Gf.coe_one`

**Lemma**

$\left(1 : \mathord{\text{Gf}}\left(E, n\right)\right).1$ equals $1$.

$$
\left(1 : \mathord{\text{Gf}}\left(E, n\right)\right).1 = 1
$$

**Lean declaration (line 98)**

```lean
@[simp] lemma Gf.coe_one : (1 : Gf E n).1 = 1
```

## `Gf.subtype_apply`

**Lemma**

For any parameter $g$, $\mathord{\text{DFunLike.coe}}\left(\left(F := \mathord{\text{Gf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{\_}}\right), U\left(1\right).\mathord{\text{subtype}}, g\right)$ equals $\mathord{\text{g.1}}$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{DFunLike.coe}}\left(\left(F := \mathord{\text{Gf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{\_}}\right), U\left(1\right).\mathord{\text{subtype}}, g\right) = \mathord{\text{g.1}}
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
@[simp] lemma Gf.subtype_apply g : DFunLike.coe (F := Gf E n →* _) (U 1).subtype g = g.1
```

## `Gf.codRestrict_apply`

**Lemma**

For any parameter $M$, parameter of type $M \mathbin{\text{→*}} \mathord{\text{\_}}$ $f$, parameter $h$, $x$, assuming $M$ is a monoid, $\mathord{\text{DFunLike.coe}}\left(\left(F := M \mathbin{\text{→*}} \mathord{\text{Gf}}\left(E, n\right)\right), \mathord{\text{f.codRestrict}}\left(U\left(1\right), h\right), x\right)$ equals $\left\langle f\left(x\right), h\left(x\right) \right\rangle$.

$$
\begin{gathered}
\forall\, M,\; \left[\mathord{\text{Monoid}}\left(M\right)\right],\; f : M \mathbin{\text{→*}} \mathord{\text{\_}},\; h, x, \\
\mathord{\text{DFunLike.coe}}\left(\left(F := M \mathbin{\text{→*}} \mathord{\text{Gf}}\left(E, n\right)\right), \mathord{\text{f.codRestrict}}\left(U\left(1\right), h\right), x\right) = \left\langle f\left(x\right), h\left(x\right) \right\rangle
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
@[simp] lemma Gf.codRestrict_apply {M} [Monoid M] (f : M →* _) h x :
  DFunLike.coe (F := M →* Gf E n) (f.codRestrict (U 1) h) x = ⟨f x, h x⟩
```

## `Gf.val_ext`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, $k$, if $\mathord{\text{g.1}}$ equals $k$, then $g$ equals $k$.

$$
\begin{gathered}
\forall\, g, k : \mathord{\text{Gf}}\left(E, n\right), \\
\mathord{\text{g.1}} = k\;\Longrightarrow \\
g = k
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
@[ext] lemma Gf.val_ext {g k : Gf E n} : g.1 = k → g = k
```

## `Kf`

> The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the stabiliser of the
> standard lattice Ô^n.

**Definition**

define $\mathord{\text{Kf}}$ as $\mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)$.

$$
\mathord{\text{Kf}} = \mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 109)**

```lean
def Kf : Subgroup (Gf E n) := (intGL n (Ô E)).subgroupOf _
```

## `GInf`

> The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group U(diag
> s) for each infinite place of E.

**Abbreviation**

define $\mathord{\text{GInf}}$ as $\mathord{\text{InfinitePlace}}\left(E\right) \to \mathord{\text{USign}}\left(s\right)$.

$$
\mathord{\text{GInf}} = \mathord{\text{InfinitePlace}}\left(E\right) \to \mathord{\text{USign}}\left(s\right)
$$

**Lean declaration (line 115)**

```lean
abbrev GInf := InfinitePlace E → USign s
```

## `G`

> The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the identity
> matrix at the finite places.

**Abbreviation**

define $G$ as $\mathord{\text{GInf}}\left(E, s\right) \times \mathord{\text{Gf}}\left(E, n\right)$.

$$
G = \mathord{\text{GInf}}\left(E, s\right) \times \mathord{\text{Gf}}\left(E, n\right)
$$

**Lean declaration (line 119)**

```lean
abbrev G := GInf E s × Gf E n
```

## `Instance 2`

> A finite point as an adelic point.

**Typeclass instance**

provide an instance of $\mathord{\text{Coe}}\left(\mathord{\text{Gf}}\left(E, n\right), G\left(E, s\right)\right)$.

$$
\mathord{\text{Coe}}\left(\mathord{\text{Gf}}\left(E, n\right), G\left(E, s\right)\right)
$$

**Lean declaration (line 122)**

```lean
instance : Coe (Gf E n) (G E s)
```

## `stdForm`

> The diagonal adelic matrix that is diag(s) at every infinite place and the identity at the
> finite places.

**Definition**

define $\mathord{\text{stdForm}}$ as $\mathord{\text{diagonal}}\left(\left(\alpha := \mathord{\text{𝔸}}\left(E\right)\right), i \mapsto \left(\mathord{\text{\_}} \mapsto s\left(i\right), 1\right)\right)$.

$$
\mathord{\text{stdForm}} = \mathord{\text{diagonal}}\left(\left(\alpha := \mathord{\text{𝔸}}\left(E\right)\right), i \mapsto \left(\mathord{\text{\_}} \mapsto s\left(i\right), 1\right)\right)
$$

**Lean declaration (line 126)**

```lean
def stdForm := diagonal (α := 𝔸 E) fun i ↦ (fun _ ↦ s i, 1)
```

## `HasLevel`

> The function F on G = G_∞ × G_f has level K ⊂ G_f: F(g·(1, k)) = F(g) for all k ∈ K and g ∈
> G.

**Definition of the proposition**

For any parameter $W$, $S$, parameter of type $G\left(E, s\right) \to W$ $F$, parameter of type $S$ $K$, assuming an instance of $\mathord{\text{Membership}}\left(\mathord{\text{\_}}, S\right)$ is available, For any parameter $k$, if $k$ belongs to $K$, then For any parameter $g$, $F\left(g \cdot \left(1, k\right)\right)$ equals $F\left(g\right)$.

$$
\begin{gathered}
\forall\, W, S,\; \left[\mathord{\text{Membership}}\left(\mathord{\text{\_}}, S\right)\right],\; F : G\left(E, s\right) \to W,\; K : S, \\
\forall\, k, \\
k \in K\;\Longrightarrow \\
\forall\, g, \\
F\left(g \cdot \left(1, k\right)\right) = F\left(g\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
@[simp] abbrev HasLevel {W S} [Membership _ S] (F : G E s → W) (K : S) :=
  ∀ k ∈ K, ∀ g, F (g * (1, k)) = F g
```

## `heckeGL`

> The j-th Hecke operator on a representation π of GL_n(E_w): the action (`heckeFun`) of
> the indicator function of `basicDoubleCoset` j, for K = GL_n(O_w).

**Definition**

Given parameter $A$, $W$, an instance of $\mathord{\text{CommSemiring}}\left(A\right)$ is available, $W$ is an additive commutative monoid, an instance of $\mathord{\text{Module}}\left(A, W\right)$ is available, parameter of type $\mathord{\text{Representation}}\left(A, \mathord{\text{GL}}\left(n, \mathord{\text{LocField}}\left(w\right)\right), W\right)$ $\pi$, parameter $j$, define $\mathord{\text{heckeGL}}\left(A, W, \pi, j\right)$ as $\mathord{\text{heckeFun}}\left(\pi, \mathord{\text{Kw}}\,\ldots, \mathord{\text{basicDoubleCoset}}\left(n, w, j\right).\mathord{\text{indicator}}\left(1\right)\right)$.

$$
\mathord{\text{heckeGL}}\left(A, W, \pi, j\right) = \mathord{\text{heckeFun}}\left(\pi, \mathord{\text{Kw}}\,\ldots, \mathord{\text{basicDoubleCoset}}\left(n, w, j\right).\mathord{\text{indicator}}\left(1\right)\right)
$$

**Lean declaration (line 137)**

```lean
def heckeGL {A W} [CommSemiring A] [AddCommMonoid W] [Module A W] (π : Representation A
  (GL n (LocField w)) W) j := heckeFun π (Kw ..) ((basicDoubleCoset n w j).indicator 1)
```

## `evalAt_star_GL`

**Lemma**

For any parameter $h$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, $\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right), \mathord{\text{star}}\left(g\right)\right).1$ equals $\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right), g\right).1.\mathord{\text{map}}\left(\mathord{\text{conjLoc}}\left(h\right), \mathord{\text{ᵀ}}\right)$.

$$
\begin{gathered}
\forall\, h,\; g : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right), \\
\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right), \mathord{\text{star}}\left(g\right)\right).1 = \mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right), g\right).1.\mathord{\text{map}}\left(\mathord{\text{conjLoc}}\left(h\right), \mathord{\text{ᵀ}}\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma evalAt_star_GL h (g : GL n _) : (map (evalAt w) (star g)).1 =
  ((map (evalAt u) g).1.map (conjLoc h))ᵀ
```

## `evalAt_star_locGL`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, assuming $\mathord{\text{star}}\left(u\right)$ does not equal $w$ (denoted by $h$), $\mathord{\text{star}}\left(\mathord{\text{locGL}}\left(w, g\right)\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{star}}\left(u\right) \ne w,\; g : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right), \\
\mathord{\text{star}}\left(\mathord{\text{locGL}}\left(w, g\right)\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
@[local simp] lemma evalAt_star_locGL (h : star u ≠ w) (g : GL n _) :
    (star (locGL w g)).map (evalAt u) = 1
```

## `Gf.atPlace`

> The homomorphism G_f → GL_n(E_w) sending an element to its component at w.

**Definition**

Given parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, define $\mathord{\text{Gf.atPlace}}\left(w\right)$ as $\mathord{\text{.comp}}\left(\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right), U\left(1\right).\mathord{\text{subtype}}\right)$ with values of type $\mathord{\text{Gf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{LocField}}\left(w\right)\right)$.

$$
\mathord{\text{Gf.atPlace}}\left(w\right) = \mathord{\text{.comp}}\left(\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right), U\left(1\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 147)**

```lean
def Gf.atPlace (w : FinPlace E) : Gf E n →* GL n (LocField w) :=
  .comp (map (evalAt w)) (U 1).subtype
```

## `atSplit`

> For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary element with
> component g at w and 1 off w, w̄.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 152)**

```lean
def atSplit : GL n (LocField w) →* Gf E n := by
  refine .mk' (fun g ↦ ⟨locGL w g * star (locGL w g⁻¹), Units.ext_iff.1 (?_ : star (_ : GL n _) *
    1 * _ = 1)⟩) fun _ _ ↦ Subtype.ext ?_ <;> exact GL_ext_evalAt (by by_cases · = w <;> aesop)
```

## `atPlace_atSplit`

> For a split finite place w (w̄ ≠ w) and g in GL_n(E_w), the element of G_f attached to g by
> `atSplit` has component g at w.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, $\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right).\mathord{\text{atPlace}}\left(w\right)$ equals $g$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right), \\
\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right).\mathord{\text{atPlace}}\left(w\right) = g
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
@[simp] lemma atPlace_atSplit (g : GL n _) : (atSplit hw g).atPlace w =
  g
```

## `Kf.map`

> For a ring homomorphism f from the integral finite adeles to S, the homomorphism K_0 →
> GL_n(S) applying f to each entry.

**Definition**

Given parameter $S$, $S$ is a commutative ring, parameter of type $\mathord{\text{Ô}}\left(E\right) \mathbin{\text{→+*}} S$ $f$, define $\mathord{\text{Kf.map}}\left(S, f\right)$ as $\mathord{\text{intGL.map}}\left(f\right).\mathord{\text{comp}}\left(U\left(1\right).\mathord{\text{subtype.subgroupComap}}\left(\mathord{\text{\_}}\right)\right)$ with values of type $\mathord{\text{Kf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, S\right)$.

$$
\mathord{\text{Kf.map}}\left(S, f\right) = \mathord{\text{intGL.map}}\left(f\right).\mathord{\text{comp}}\left(U\left(1\right).\mathord{\text{subtype.subgroupComap}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 165)**

```lean
def Kf.map {S} [CommRing S] (f : Ô E →+* S) : Kf E n →* GL n S :=
  (intGL.map f).comp ((U 1).subtype.subgroupComap _)
```

## `Gf.supportedOn`

> The subgroup of G_f of elements supported on S ∪ S̄, that is, with component 1 at every
> place outside S ∪ S̄.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 170)**

```lean
def Gf.supportedOn := ⨅ w, ⨅ _ : w ∉ S ∧ star w ∉ S, (atPlace (n := n) w).ker
```

## `localLevel`

> The subgroup of G_f of elements whose component at each place w in S lies in K w; by default
> K w is GL_n(O_w).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 174)**

```lean
def localLevel (K := fun w : FinPlace E ↦ Kw n w) : Subgroup (Gf E n) := by
  use! {g | ∀ w ∈ S, g.atPlace w ∈ K w} <;> simp_all [mul_mem]
```

## `Gf.trivialOn`

> The subgroup of G_f of elements with component 1 at every place in S (hence, being unitary,
> also at the conjugate places).

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 179)**

```lean
def Gf.trivialOn := ⨅ w ∈ S, (atPlace (n := n) w).ker
```

## `Kf.reduceAt`

> Reduction modulo w: the homomorphism from K_0 = G_f ∩ GL_n(Ô) to GL_n of the residue field
> at w.

**Definition**

define $\mathord{\text{Kf.reduceAt}}$ as $\mathord{\text{map}}\left(n, \mathord{\text{\_root\_.reduceAt}}\left(w\right)\right)$.

$$
\mathord{\text{Kf.reduceAt}} = \mathord{\text{map}}\left(n, \mathord{\text{\_root\_.reduceAt}}\left(w\right)\right)
$$

**Lean declaration (line 185)**

```lean
def Kf.reduceAt := map n (_root_.reduceAt w)
```

## `mem_localLevel`

**Lemma**

For any parameter $K$, $g$, $g$ belongs to $\mathord{\text{localLevel}}\left(n, S, K\right)$ if and only if (For any parameter $w$, if $w$ belongs to $S$, then $\mathord{\text{g.atPlace}}\left(w\right)$ belongs to $K\left(w\right)$).

$$
\begin{gathered}
\forall\, K, g, \\
g \in \mathord{\text{localLevel}}\left(n, S, K\right) \iff \left(\forall\, w,\quad w \in S \Longrightarrow \mathord{\text{g.atPlace}}\left(w\right) \in K\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma mem_localLevel {K g} : g ∈ localLevel n S K ↔ ∀ w ∈ S, g.atPlace w ∈ K w
```

## `mem_Kf`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{Kf}}\left(E, n\right)$ if and only if (For any parameter $i$, $j$, $\mathord{\text{g.1}}\left(i, j\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{Kf}}\left(E, n\right) \iff \left(\forall\, i, j,\quad \mathord{\text{g.1}}\left(i, j\right) \in \mathord{\text{Ô}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma mem_Kf {g} : g ∈ Kf E n ↔ ∀ i j, g.1 i j ∈ Ô E
```

## `isOpen_Kf`

**Lemma**

$\mathord{\text{Kf}}\left(E, n\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{Kf}}\left(E, n\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 192)**

```lean
lemma isOpen_Kf : (Kf E n).IsOpen
```

## `isCompact_Kf`

> Known result: Adelic points of unitary groups, levels and Haar measures.

**Lemma**

$\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)\right)
$$

**Lean declaration (line 195)**

```lean
lemma isCompact_Kf : IsCompact (SetLike.coe (Kf E n))
```

## `IsLevel`

> The subgroup K of the finite adelic unitary group G_f is a level: it is open and contained
> in K_0 = G_f ∩ GL_n(Ô).

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 200)**

```lean
class IsLevel K where
  le : K ≤ Kf E n
  isOpen : K.IsOpen
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLevel}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)$.

$$
\mathord{\text{IsLevel}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)
$$

**Lean declaration (line 204)**

```lean
instance : IsLevel (Kf E n)
```

## `stdLevelIndex`

> For a subgroup K of G_f, the index [K₀ : K ∩ K₀], where K₀ = `Kf`; it is 0 if the index
> is infinite.

**Abbreviation**

Given parameter $K$, define $\mathord{\text{stdLevelIndex}}\left(K\right)$ as $\mathord{\text{Subgroup.relIndex}}\left(K, \mathord{\text{Kf}}\left(E, n\right)\right)$.

$$
\mathord{\text{stdLevelIndex}}\left(K\right) = \mathord{\text{Subgroup.relIndex}}\left(K, \mathord{\text{Kf}}\left(E, n\right)\right)
$$

**Lean declaration (line 208)**

```lean
abbrev stdLevelIndex K := Subgroup.relIndex K (Kf E n)
```

## `mkAdelicGL`

> The element of GL_n(𝔸) with components a_w in GL_n(ℂ) at the infinite places and finite part
> b.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 212)**

```lean
@[simps! apply_val] def mkAdelicGL : (InfinitePlace E → GL n ℂ) × GL n (𝔸f E) →* GL n (𝔸 E) :=
  .toHomUnits (by use! fun g ↦ of fun i j ↦ ((g.1 · i j), g.2 i j) <;>
    simp_all [entrywise, ← prod_mk_sum, funext_iff, apply_ite])
```

## `G.toUnitary`

> The isomorphism from G = G_∞ × G_f to the unitary group over the adeles of the standard form
> `stdForm`.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 218)**

```lean
def G.toUnitary : G E s ≃* U (stdForm E s) where
  toFun g := ⟨mkAdelicGL (_, g.2), by apply matrix_ext_𝔸 <;> simp [stdForm,
          ↓Matrix.map_mul, -mul_one, -Matrix.mul_one]; exacts [(g.1 · |>.2), g.2.2]⟩
  invFun g := by refine (fun w ↦ U.map (evalInf w) ?_ ?_ g, U.map (.snd ..) ?_ ?_ g) <;>
    simp [stdForm, signMatrix]
  map_mul' _ _ := Subtype.ext (.symm (map_mul ..).symm)
```

## `G.mat`

> The n×n matrix over the adeles of an element g of the adelic unitary group G.

**Definition**

define $\mathord{\text{G.mat}}$ as $\mathord{\text{g.toUnitary.1.1}}$.

$$
\mathord{\text{G.mat}} = \mathord{\text{g.toUnitary.1.1}}
$$

**Lean declaration (line 226)**

```lean
@[local simp] def G.mat := g.toUnitary.1.1
```

## `G.mat_fst`

**Lemma**

For any parameter $i$, $j$, $w$, $\mathord{\text{g.mat}}\left(i, j\right).1\left(w\right)$ equals $\mathord{\text{g.1}}\left(w\right).1\left(i, j\right)$.

$$
\begin{gathered}
\forall\, i, j, w, \\
\mathord{\text{g.mat}}\left(i, j\right).1\left(w\right) = \mathord{\text{g.1}}\left(w\right).1\left(i, j\right)
\end{gathered}
$$

**Lean declaration (line 228)**

```lean
@[simp] lemma G.mat_fst i j w : (g.mat i j).1 w = (g.1 w).1 i j
```

## `G.mat_snd`

**Lemma**

For any parameter $i$, $j$, $\mathord{\text{g.mat}}\left(i, j\right).2$ equals $\mathord{\text{g.2.1}}\left(i, j\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\mathord{\text{g.mat}}\left(i, j\right).2 = \mathord{\text{g.2.1}}\left(i, j\right)
\end{gathered}
$$

**Lean declaration (line 230)**

```lean
@[simp] lemma G.mat_snd i j : (g.mat i j).2 = g.2.1 i j
```

## `G.mat_one`

**Lemma**

$\mathord{\text{mat}}\left(\left(1 : G\left(E, s\right)\right)\right)$ equals $1$.

$$
\mathord{\text{mat}}\left(\left(1 : G\left(E, s\right)\right)\right) = 1
$$

**Lean declaration (line 232)**

```lean
@[simp] lemma G.mat_one : mat (1 : G E s) = 1
```

## `G.mat_mul`

**Lemma**

$\left(g \cdot k\right).\mathord{\text{mat}}$ equals $\mathord{\text{g.mat}} \cdot \mathord{\text{k.mat}}$.

$$
\left(g \cdot k\right).\mathord{\text{mat}} = \mathord{\text{g.mat}} \cdot \mathord{\text{k.mat}}
$$

**Lean declaration (line 234)**

```lean
@[simp] lemma G.mat_mul : (g * k).mat = g.mat * k.mat
```

## `G.continuous_mat`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{mat}} : G\left(E, s\right) \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{mat}} : G\left(E, s\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 236)**

```lean
@[fun_prop] lemma G.continuous_mat : Continuous (mat : G E s → _)
```

## `Instance 4`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 239)**

```lean
instance : PolishSpace (GL n (𝔸f E)) where

deriving instance LocallyCompactSpace, BorelSpace, IsTopologicalGroup for Gf E n, G E s
```

## `IsLevel.isCompact`

**Lemma**

assuming an instance of $\mathord{\text{IsLevel}}\left(K\right)$ is available, $\mathord{\text{IsCompact}}\left(\mathord{\text{K.carrier}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsLevel}}\left(K\right)\right], \\
\mathord{\text{IsCompact}}\left(\mathord{\text{K.carrier}}\right)
\end{gathered}
$$

**Lean declaration (line 243)**

```lean
lemma IsLevel.isCompact [h : IsLevel K] : IsCompact K.carrier
```

## `Instance 5`

**Typeclass instance**

Given an instance of $\mathord{\text{IsLevel}}\left(K\right)$ is available, provide an instance of $\mathord{\text{CompactSpace}}\left(K\right)$.

$$
\mathord{\text{CompactSpace}}\left(K\right)
$$

**Lean declaration (line 246)**

```lean
instance [h : IsLevel K] : CompactSpace K
```

## `Instance 6`

> The Haar measure that gives `Kf` mass one.

**Typeclass instance**

provide an instance of $\mathord{\text{MeasureSpace}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)$.

$$
\mathord{\text{MeasureSpace}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)
$$

**Lean declaration (line 249)**

```lean
instance : MeasureSpace (Gf E n)
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Gf}}\left(E, n\right), \mathord{\text{\_}}\right).\mathord{\text{IsHaarMeasure}}$.

$$
\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{Gf}}\left(E, n\right), \mathord{\text{\_}}\right).\mathord{\text{IsHaarMeasure}}
$$

**Lean declaration (line 252)**

```lean
instance : (@volume (Gf E n) _).IsHaarMeasure
```

## `volume_Kf`

> For the chosen Haar measure on the finite adelic unitary group G_f, the subgroup K_0 = G_f ∩
> GL_n(Ô) has volume 1.

**Lemma**

$\mathord{\text{volume}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)\right)$ equals $1$.

$$
\mathord{\text{volume}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)\right) = 1
$$

**Lean declaration (line 256)**

```lean
@[simp] lemma volume_Kf : volume (SetLike.coe (Kf E n)) = 1
```

## `Space`

> A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
> diag(s) at the infinite places and 1 at the finite places.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 268)**

```lean
structure Space n [Fintype n] s where
  J : Matrix n n E
  x : GL n (𝔸 E)
  gram_point : x.1ᴴ * J.map toAdele * x.1 = stdForm E s
```

## `toRatCoords`

> For a space (J, x), the isomorphism g ↦ x g x⁻¹ from G to the adelic unitary group U(J)(𝔸).

**Definition**

define $\mathord{\text{toRatCoords}}$ as $\mathord{\text{G.toUnitary.trans}}\left(\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{V.gram\_point}}\right)\right)$.

$$
\mathord{\text{toRatCoords}} = \mathord{\text{G.toUnitary.trans}}\left(\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{V.gram\_point}}\right)\right)
$$

**Lean declaration (line 278)**

```lean
def toRatCoords := G.toUnitary.trans (U.conj _ V.gram_point)
```

## `ratEmbed`

> For a space (J, x), the homomorphism γ ↦ x⁻¹ γ x from the rational unitary group U(J)(E) to
> G.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 282)**

```lean
def ratEmbed := V.toRatCoords.symm.toMonoidHom.comp (U.map _ (by simp) rfl)
```

## `embFin`

> For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite part of x^{-1} γ
> x.

**Definition**

define $\mathord{\text{embFin}}$ as $\mathord{\text{MonoidHom.snd}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{V.ratEmbed}}\right)$.

$$
\mathord{\text{embFin}} = \mathord{\text{MonoidHom.snd}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{V.ratEmbed}}\right)
$$

**Lean declaration (line 286)**

```lean
def embFin := (MonoidHom.snd ..).comp V.ratEmbed
```

## `Γ`

> For a space (J, x), the subgroup x^{-1} U(J)(E) x of G, the image of the rational unitary
> group.

**Definition**

define $\Gamma$ as $\mathord{\text{V.ratEmbed.range}}$.

$$
\Gamma = \mathord{\text{V.ratEmbed.range}}
$$

**Lean declaration (line 290)**

```lean
def Γ := V.ratEmbed.range
```

## `Γf`

> For a space (J, x), the subgroup of G_f formed by the finite parts of the elements x^{-1} γ
> x, γ in U(J)(E).

**Abbreviation**

define $\mathord{\text{Γf}}$ as $\mathord{\text{V.embFin.range}}$.

$$
\mathord{\text{Γf}} = \mathord{\text{V.embFin.range}}
$$

**Lean declaration (line 294)**

```lean
abbrev Γf := V.embFin.range
```

## `vecAtPoint`

> For a space (J, x), the adelic vector x⁻¹y attached to a rational vector y in E^n.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 297)**

```lean
def vecAtPoint :=
  V.x⁻¹.1.mulVecLin ∘ₛₗ .mk (σ := toAdele) ⟨(toAdele ∘ ·), by simp⟩ (by simp [funext_iff])
```

## `baseLattice`

> For a space V = (J, x), the lattice E^n ∩ x_f Ô^n of rational vectors y with x⁻¹y integral
> at all finite places, as an additive subgroup.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 302)**

```lean
def baseLattice :
  AddSubgroup (n → E) := by use! {y | ∀ i, (V.vecAtPoint y i).2 ∈ Ô E} <;> simp_all [add_mem]
```

## `stdSpace`

> The definite space I_n with J = 1 and x = 1: the sum of n norms with its standard lattice.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 310)**

```lean
@[simps] def stdSpace : Space E n 1 := ⟨1, 1, by simp [stdForm]; rfl⟩
```

## `mass`

> The mass of the genus of O_E^l: the sum of 1/#Aut over the classes Γ\G_f/K_0 for the space
> I_l.

**Definition**

Given parameter $l$, define $\mathord{\text{mass}}\left(l\right)$ as $\left(\mathord{\text{classSum}}\left(\mathord{\text{stdSpace}}\left(E, \mathord{\text{Fin}}\left(l\right)\right).\mathord{\text{Γf}}, \mathord{\text{Kf}}\,\ldots, 1\right) : \mathbb{R}\right)$.

$$
\mathord{\text{mass}}\left(l\right) = \left(\mathord{\text{classSum}}\left(\mathord{\text{stdSpace}}\left(E, \mathord{\text{Fin}}\left(l\right)\right).\mathord{\text{Γf}}, \mathord{\text{Kf}}\,\ldots, 1\right) : \mathbb{R}\right)
$$

**Lean declaration (line 314)**

```lean
def mass l := (classSum (stdSpace E (Fin l)).Γf (Kf ..) 1 : ℝ)
```

## `stdEmbFin`

> The homomorphism U_n(E) → G_f sending a matrix γ over E with γᴴγ = 1 to its image over the
> finite adeles.

**Abbreviation**

define $\mathord{\text{stdEmbFin}}$ as $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}$.

$$
\mathord{\text{stdEmbFin}} = \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}
$$

**Lean declaration (line 320)**

```lean
abbrev stdEmbFin := (stdSpace E n).embFin
```

## `stdRatPoints`

> The image of U_n(E), the matrices γ over E with γᴴγ = 1, in the finite adelic unitary group
> G_f.

**Abbreviation**

define $\mathord{\text{stdRatPoints}}$ as $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{Γf}}$.

$$
\mathord{\text{stdRatPoints}} = \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{Γf}}
$$

**Lean declaration (line 324)**

```lean
abbrev stdRatPoints := (stdSpace E n).Γf
```

## Lean context

```lean
noncomputable section

open NumberField MeasureTheory Measure Matrix GeneralLinearGroup WithZero Filter Valued

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] (w : FinPlace E)

variable {R : Type _} [CommRing R] [TopologicalSpace R] {O : Subring R}

variable [IsTopologicalRing R]

variable (n)

variable (E) [IsCMField E]

variable [IsEmpty n] in
deriving instance Subsingleton for Gf E n

variable {n} (s : n → ℤˣ)

variable {E s} {u w : FinPlace E} (hw : w.IsSplit)

variable (n) (S : Set (FinPlace E))

variable {n S} (w) (g k : G E s) {K : Subgroup (Gf E n)}

end

attribute [local simp] evalAt_star_locGL

attribute [local simp] G.mat

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] {s : n → ℤˣ}

namespace Space

variable {E} (V : Space E n s)

end Space

variable (n)

variable {E n}
```
