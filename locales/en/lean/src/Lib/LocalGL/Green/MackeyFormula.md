# Mathematical notes on `MackeyFormula.lean`

Source file `src/Lib/LocalGL/Green/MackeyFormula.lean`

Declarations identified: 54.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Similarity classes of matrices, class functions, parabolic induction product, rank parts,
> means. Class functions under parabolic induction form a commutative ring; constant one is
> invertible. Block means (coproduct), cuspidality, inner product, adjoints, Brauer lift, cuspidal
> function. Group order times a central idempotent of the group algebra is a character. Mackey
> formula: block means are multiplicative for parabolic induction.

## `SimClass`

> Similarity classes of square matrices over k of all sizes: pairs (n, endomorphism of kⁿ)
> modulo intertwining by linear isomorphisms.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 21)**

```lean
def SimClass := Quot fun a b : Σ n, End k (Fin n → k) ↦ ∃ e : _ ≃ₗ[k] _, e.conj a.2 = b.2
```

## `Hall`

> The complex functions on similarity classes of square matrices over k of all sizes; the
> product is induction, (F∗H)(g) = ∑ F(g|W)H(g|V/W) over the g-stable subspaces W.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 25)**

```lean
@[implicit_reducible] def Hall := SimClass k → ℂ deriving AddCommGroup, Module ℂ, TopologicalSpace,
    T2Space, IsTopologicalAddGroup
```

## `simClassOf`

> The similarity class of an endomorphism g of a finite-dimensional k-vector space V, obtained
> by choosing a basis of V.

**Definition**

define $\mathord{\text{simClassOf}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left\langle \mathord{\text{\_}}, \mathord{\text{finBasis}}\,\ldots.\mathord{\text{equivFun.conj}}\left(g\right) \right\rangle\right)$ with values of type $\mathord{\text{SimClass}}\left(k\right)$.

$$
\mathord{\text{simClassOf}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left\langle \mathord{\text{\_}}, \mathord{\text{finBasis}}\,\ldots.\mathord{\text{equivFun.conj}}\left(g\right) \right\rangle\right)
$$

**Lean declaration (line 33)**

```lean
def simClassOf : SimClass k := .mk _ ⟨_, (finBasis ..).equivFun.conj g⟩
```

## `simClassOf_out`

**Lemma**

$\mathord{\text{simClassOf}}\left(\mathord{\text{c.out.2}}\right)$ equals $c$.

$$
\mathord{\text{simClassOf}}\left(\mathord{\text{c.out.2}}\right) = c
$$

**Lean declaration (line 35)**

```lean
@[simp] lemma simClassOf_out : simClassOf c.out.2 = c
```

## `StableSubspace`

> The subspaces W of V that are stable under the endomorphism g.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 38)**

```lean
abbrev StableSubspace := {W : Submodule k V // ∀ x ∈ W, g x ∈ W}
```

## `StableSubspace.endOnSub`

> The endomorphism of a g-stable subspace W obtained by restricting g.

**Definition**

Given parameter of type $\mathord{\text{End}}\left(k, V\right)$ $g$, parameter of type $\mathord{\text{StableSubspace}}\left(g\right)$ $W$, define $\mathord{\text{StableSubspace.endOnSub}}\left(g, W\right)$ as $\mathord{\text{g.restrict}}\left(\mathord{\text{W.2}}\right)$ with values of type $\mathord{\text{End}}\left(k, W\right)$.

$$
\mathord{\text{StableSubspace.endOnSub}}\left(g, W\right) = \mathord{\text{g.restrict}}\left(\mathord{\text{W.2}}\right)
$$

**Lean declaration (line 41)**

```lean
def StableSubspace.endOnSub {g : End k V} (W : StableSubspace g) : End k W := g.restrict W.2
```

## `StableSubspace.endOnQuot`

> The endomorphism of the quotient of V by a g-stable subspace W induced by g.

**Definition**

Given parameter of type $\mathord{\text{End}}\left(k, V\right)$ $g$, parameter of type $\mathord{\text{StableSubspace}}\left(g\right)$ $W$, define $\mathord{\text{StableSubspace.endOnQuot}}\left(g, W\right)$ as $\mathord{\text{W.1.mapQ}}\left(\mathord{\text{\_}}, g, \mathord{\text{W.2}}\right)$.

$$
\mathord{\text{StableSubspace.endOnQuot}}\left(g, W\right) = \mathord{\text{W.1.mapQ}}\left(\mathord{\text{\_}}, g, \mathord{\text{W.2}}\right)
$$

**Lean declaration (line 44)**

```lean
def StableSubspace.endOnQuot {g : End k V} (W : StableSubspace g) := W.1.mapQ _ g W.2
```

## `SimClass.dim`

> The function sending the class of an endomorphism of k^n to the dimension n.

**Abbreviation**

define $\mathord{\text{SimClass.dim}}$ as $\mathord{\text{c.out.1}}$.

$$
\mathord{\text{SimClass.dim}} = \mathord{\text{c.out.1}}
$$

**Lean declaration (line 47)**

```lean
abbrev SimClass.dim := c.out.1
```

## `SimClass.charpoly`

> The function sending the similarity class of a k-linear endomorphism of k^n to its
> characteristic polynomial in k[X].

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 51)**

```lean
def SimClass.charpoly : SimClass k → Polynomial k :=
  Quot.lift (·.2.charpoly) fun _ _ ⟨_, h⟩ ↦ by simp [← h]
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Mul}}\left(\mathord{\text{Hall}}\left(k\right)\right)$.

$$
\mathord{\text{Mul}}\left(\mathord{\text{Hall}}\left(k\right)\right)
$$

**Lean declaration (line 54)**

```lean
instance : Mul (Hall k)
```

## `Hall.constOne`

> The function 𝟙 on similarity classes of square matrices over k that takes the value 1 on
> every class, in every size.

**Definition**

define $\mathord{\text{Hall.constOne}}$ as $\mathord{\text{\_}} \mapsto 1$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.constOne}} = \mathord{\text{\_}} \mapsto 1
$$

**Lean declaration (line 59)**

```lean
@[simp] def Hall.constOne : Hall k := fun _ ↦ 1
```

## `Hall.rankPart`

> The function on similarity classes equal to F on classes of dimension n and zero on the
> others.

**Definition**

Given natural number $n$, parameter of type $\mathord{\text{Hall}}\left(k\right)$ $F$, define $\mathord{\text{Hall.rankPart}}\left(n, F\right)$ as $c \mapsto \mathord{\text{ite}}\left(\mathord{\text{c.dim}} = n, F\left(c\right), 0\right)$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.rankPart}}\left(n, F\right) = c \mapsto \mathord{\text{ite}}\left(\mathord{\text{c.dim}} = n, F\left(c\right), 0\right)
$$

**Lean declaration (line 63)**

```lean
@[simp] def Hall.rankPart (n : ℕ) (F : Hall k) : Hall k := fun c ↦ ite (c.dim = n) (F c) 0
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{One}}\left(\mathord{\text{Hall}}\left(k\right)\right)$.

$$
\mathord{\text{One}}\left(\mathord{\text{Hall}}\left(k\right)\right)
$$

**Lean declaration (line 65)**

```lean
instance : One (Hall k)
```

## `Hall.evalGL`

> For a complex function F on similarity classes and an invertible matrix g in GL_n(k), the
> value of F at the class of the endomorphism g.

**Definition**

Given parameter of type $\mathord{\text{Hall}}\left(k\right)$ $F$, parameter $n$, $n$ is a finite type, parameter of type $\mathord{\text{GL}}\left(n, k\right)$ $g$, define $\mathord{\text{Hall.evalGL}}\left(F, n, g\right)$ as $F\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g.1.toLin'}}\right)\right)$.

$$
\mathord{\text{Hall.evalGL}}\left(F, n, g\right) = F\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g.1.toLin'}}\right)\right)
$$

**Lean declaration (line 69)**

```lean
def Hall.evalGL (F : Hall k) {n} [Fintype n] (g : GL n k) := F (simClassOf g.1.toLin')
```

## `simClassOf_eq_iff`

**Lemma**

$\mathord{\text{simClassOf}}\left(g\right)$ equals $\mathord{\text{simClassOf}}\left(g'\right)$ if and only if (There exists parameter of type $V \mathbin{\text{≃ₗ}_{k}} \mathord{\text{\_}}$ $e$ such that For any parameter $x$, $e\left(g\left(x\right)\right)$ equals $g'\left(e\left(x\right)\right)$).

$$
\mathord{\text{simClassOf}}\left(g\right) = \mathord{\text{simClassOf}}\left(g'\right) \iff \left(\exists\, e : V \mathbin{\text{≃ₗ}_{k}} \mathord{\text{\_}},\quad \forall\, x,\quad e\left(g\left(x\right)\right) = g'\left(e\left(x\right)\right)\right)
$$

**Lean declaration (line 76)**

```lean
lemma simClassOf_eq_iff : simClassOf g = simClassOf g' ↔ ∃ e : V ≃ₗ[k] _, ∀ x, e (g x) =
  g' (e x)
```

## `simClassOf_eq_of_equiv`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 84)**

```lean
lemma simClassOf_eq_of_equiv (h : ∀ x, e (g x) = g' (e x) := by aesop) : simClassOf g =
  simClassOf g' := simClassOf_eq_iff.2 ⟨e, h⟩
```

## `exists_equiv_simClassOf_out`

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{k}} V$ $e$ such that For any parameter $x$, $e\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g₁}}\right).\mathord{\text{out.2}}\left(x\right)\right)$ equals $\mathord{\text{g₁}}\left(e\left(x\right)\right)$.

$$
\exists\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{k}} V,\quad \forall\, x,\quad e\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g₁}}\right).\mathord{\text{out.2}}\left(x\right)\right) = \mathord{\text{g₁}}\left(e\left(x\right)\right)
$$

**Lean declaration (line 87)**

```lean
lemma exists_equiv_simClassOf_out : ∃ e : _ ≃ₗ[k] V, ∀ x, e ((simClassOf g₁).out.2 x) = g₁ (e x)
```

## `dim_simClassOf`

**Lemma**

$\mathord{\text{simClassOf}}\left(g\right).\mathord{\text{dim}}$ equals $\mathord{\text{finrank}}\left(k, V\right)$.

$$
\mathord{\text{simClassOf}}\left(g\right).\mathord{\text{dim}} = \mathord{\text{finrank}}\left(k, V\right)
$$

**Lean declaration (line 90)**

```lean
@[simp] lemma dim_simClassOf : (simClassOf g).dim =
  finrank k V
```

## `charpoly_simClassOf`

**Lemma**

$\mathord{\text{simClassOf}}\left(g\right).\mathord{\text{charpoly}}$ equals $\mathord{\text{g.charpoly}}$.

$$
\mathord{\text{simClassOf}}\left(g\right).\mathord{\text{charpoly}} = \mathord{\text{g.charpoly}}
$$

**Lean declaration (line 93)**

```lean
@[simp] lemma charpoly_simClassOf : (simClassOf g).charpoly = g.charpoly
```

## `Hall.ext`

**Lemma**

assuming For any parameter $n$, parameter of type $\mathord{\text{End}}\left(\mathord{\text{\_}}, \mathord{\text{Fin}}\left(n\right) \to k\right)$ $g$, $f\left(\mathord{\text{simClassOf}}\left(g\right)\right)$ equals $h\left(\mathord{\text{simClassOf}}\left(g\right)\right)$ (denoted by $H$), $f$ equals $h$.

$$
\begin{gathered}
\forall\, H : \forall\, n,\;g : \mathord{\text{End}}\left(\mathord{\text{\_}}, \mathord{\text{Fin}}\left(n\right) \to k\right),\quad f\left(\mathord{\text{simClassOf}}\left(g\right)\right) = h\left(\mathord{\text{simClassOf}}\left(g\right)\right), \\
f = h
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
@[ext] lemma Hall.ext (H : ∀ n (g : End _ (Fin n → k)), f (simClassOf g) = h (simClassOf g)) :
    f = h
```

## `Hall.mul_apply_eq_zero_of_dim_lt`

**Lemma**

For any parameter $m$, $n$, parameter $c$, assuming For any parameter $c$, if $\mathord{\text{c.dim}}$ is less than $m$, then $f\left(c\right)$ equals $0$ (denoted by $F$) and For any parameter $c$, if $\mathord{\text{c.dim}}$ is less than $n$, then $h\left(c\right)$ equals $0$ (denoted by $H$) and $\mathord{\text{c.dim}}$ is less than $m + n$ (denoted by $e$), $\left(f \cdot h\right)\left(c\right)$ equals $0$.

$$
\begin{gathered}
\forall\, m, n,\; F : \forall\, c,\quad \mathord{\text{c.dim}} < m \Longrightarrow f\left(c\right) = 0,\; H : \forall\, c,\quad \mathord{\text{c.dim}} < n \Longrightarrow h\left(c\right) = 0,\; c,\; e : \mathord{\text{c.dim}} < m + n, \\
\left(f \cdot h\right)\left(c\right) = 0
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma Hall.mul_apply_eq_zero_of_dim_lt {m n} (F : ∀ c, c.dim < m → f c = 0) (H : ∀ c, c.dim < n →
  h c = 0) c (e : c.dim < m + n) : (f * h) c = 0
```

## `Hall.add_apply`

**Lemma**

$\left(f + h\right)\left(c\right)$ equals $f\left(c\right) + h\left(c\right)$.

$$
\left(f + h\right)\left(c\right) = f\left(c\right) + h\left(c\right)
$$

**Lean declaration (line 102)**

```lean
@[simp] lemma Hall.add_apply : (f + h) c = f c + h c
```

## `Hall.zero_apply`

**Lemma**

$\left(0 : \mathord{\text{Hall}}\left(k\right)\right)\left(c\right)$ equals $0$.

$$
\left(0 : \mathord{\text{Hall}}\left(k\right)\right)\left(c\right) = 0
$$

**Lean declaration (line 104)**

```lean
@[simp] lemma Hall.zero_apply : (0 : Hall k) c = 0
```

## `Hall.neg_apply`

**Lemma**

$\left(-f\right)\left(c\right)$ equals $-f\left(c\right)$.

$$
\left(-f\right)\left(c\right) = -f\left(c\right)
$$

**Lean declaration (line 106)**

```lean
@[simp] lemma Hall.neg_apply : (-f) c = -f c
```

## `Hall.smul_apply`

**Lemma**

For any parameter $a$, $c$, $\left(a \cdot f\right)\left(c\right)$ equals $a \cdot f\left(c\right)$.

$$
\begin{gathered}
\forall\, a, c, \\
\left(a \cdot f\right)\left(c\right) = a \cdot f\left(c\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
@[simp] lemma Hall.smul_apply a c : (a • f) c = a * f c
```

## `Hall.one_apply`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 110)**

```lean
@[simp] lemma Hall.one_apply : (1 : Hall k) c = if c.dim = 0 then 1 else 0 := rfl
```

## `blockTriangularEnd`

> For endomorphisms a of V and b of W and a linear map x : W → V, the block triangular
> endomorphism (w, v) ↦ (bw, xw + av) of W × V.

**Abbreviation**

Given parameter of type $\mathord{\text{End}}\left(k, V\right)$ $a$, parameter of type $\mathord{\text{End}}\left(k, V'\right)$ $b$, parameter $x$, define $\mathord{\text{blockTriangularEnd}}\left(a, b, x\right)$ as $\mathord{\text{b.prod}}\left(x\right).\mathord{\text{coprod}}\left(\mathord{\text{.prod}}\left(0, a\right)\right)$.

$$
\mathord{\text{blockTriangularEnd}}\left(a, b, x\right) = \mathord{\text{b.prod}}\left(x\right).\mathord{\text{coprod}}\left(\mathord{\text{.prod}}\left(0, a\right)\right)
$$

**Lean declaration (line 114)**

```lean
abbrev blockTriangularEnd (a : End k V) (b : End k V') x := (b.prod x).coprod (.prod 0 a)
```

## `fintypeStableSubspace`

**Typeclass instance**

Given an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{StableSubspace}}\left(g\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{StableSubspace}}\left(g\right)\right)
$$

**Lean declaration (line 116)**

```lean
instance fintypeStableSubspace [Finite k] :
  Fintype (StableSubspace g)
```

## `fintypeLinearHom`

**Typeclass instance**

Given an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, provide an instance of $\mathord{\text{Fintype}}\left(V \mathbin{\text{→ₗ}_{k}} V'\right)$.

$$
\mathord{\text{Fintype}}\left(V \mathbin{\text{→ₗ}_{k}} V'\right)
$$

**Lean declaration (line 119)**

```lean
instance fintypeLinearHom [Finite k] : Fintype (V →ₗ[k] V')
```

## `simClassOf_endOnQuot`

**Lemma**

For any parameter of type $\mathord{\text{StableSubspace}}\left(g\right)$ $W$, parameter of type $\mathord{\text{Surjective}}\left(p\right)$ $s$, assuming For any parameter $x$, $p\left(g\left(x\right)\right)$ equals $g'\left(p\left(x\right)\right)$ (denoted by $\mathord{\text{hp}}$) and $W$ equals $\mathord{\text{p.ker}}$ (denoted by $h$), $\mathord{\text{simClassOf}}\left(\mathord{\text{W.endOnQuot}}\right)$ equals $\mathord{\text{simClassOf}}\left(g'\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \forall\, x,\quad p\left(g\left(x\right)\right) = g'\left(p\left(x\right)\right),\; W : \mathord{\text{StableSubspace}}\left(g\right),\; s : \mathord{\text{Surjective}}\left(p\right),\; h : W = \mathord{\text{p.ker}}, \\
\mathord{\text{simClassOf}}\left(\mathord{\text{W.endOnQuot}}\right) = \mathord{\text{simClassOf}}\left(g'\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma simClassOf_endOnQuot (hp : ∀ x, p (g x) = g' (p x)) (W : StableSubspace g) (s :
  Surjective p) (h : W = p.ker) : simClassOf W.endOnQuot = simClassOf g'
```

## `simClassOf_endOnSub`

**Lemma**

For any parameter of type $\mathord{\text{StableSubspace}}\left(g'\right)$ $U$, parameter of type $\mathord{\text{Injective}}\left(p\right)$ $i$, assuming For any parameter $x$, $p\left(g\left(x\right)\right)$ equals $g'\left(p\left(x\right)\right)$ (denoted by $\mathord{\text{hp}}$) and $\mathord{\text{p.range}}$ equals $U$ (denoted by $h$), $\mathord{\text{simClassOf}}\left(\mathord{\text{U.endOnSub}}\right)$ equals $\mathord{\text{simClassOf}}\left(g\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \forall\, x,\quad p\left(g\left(x\right)\right) = g'\left(p\left(x\right)\right),\; U : \mathord{\text{StableSubspace}}\left(g'\right),\; i : \mathord{\text{Injective}}\left(p\right),\; h : \mathord{\text{p.range}} = U, \\
\mathord{\text{simClassOf}}\left(\mathord{\text{U.endOnSub}}\right) = \mathord{\text{simClassOf}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma simClassOf_endOnSub (hp : ∀ x, p (g x) = g' (p x)) {U : StableSubspace g'} (i :
  Injective p) (h : p.range = U) : simClassOf U.endOnSub = simClassOf g
```

## `StableSubspace.comap`

> For a k-linear map p intertwining g and g', the preimage p⁻¹(W) of a g'-stable subspace W,
> as a g-stable subspace.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 131)**

```lean
def StableSubspace.comap (U : StableSubspace g') : StableSubspace g := ⟨.comap p U, by aesop⟩
```

## `simClassOf_endOnSub_comap`

**Lemma**

For any parameter of type $\mathord{\text{StableSubspace}}\left(g'\right)$ $U$, assuming $\mathord{\text{p.ker}}$ equals $\bot$ (denoted by $i$) and $U$ is less than or equal to $\mathord{\text{p.range}}$ (denoted by $h$), $\mathord{\text{simClassOf}}\left(\mathord{\text{StableSubspace.comap}}\left(p, \mathord{\text{hp}}, U\right).\mathord{\text{endOnSub}}\right)$ equals $\mathord{\text{simClassOf}}\left(\mathord{\text{U.endOnSub}}\right)$.

$$
\begin{gathered}
\forall\, i : \mathord{\text{p.ker}} = \bot,\; U : \mathord{\text{StableSubspace}}\left(g'\right),\; h : U \le \mathord{\text{p.range}}, \\
\mathord{\text{simClassOf}}\left(\mathord{\text{StableSubspace.comap}}\left(p, \mathord{\text{hp}}, U\right).\mathord{\text{endOnSub}}\right) = \mathord{\text{simClassOf}}\left(\mathord{\text{U.endOnSub}}\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
@[simp] lemma simClassOf_endOnSub_comap (i : p.ker = ⊥) (U : StableSubspace g') (h : U ≤ p.range) :
  simClassOf (StableSubspace.comap p hp U).endOnSub = simClassOf U.endOnSub
```

## `StableSubspace.sum_comap`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 141)**

```lean
lemma StableSubspace.sum_comap (F : _ → ℂ) : ∑ W with p.ker ≤ W.1, F W = ∑ W with W.1 ≤ p.range, F
    (comap p hp W) := by apply Finset.sum_nbij' (⟨.map p ·, by aesop⟩) (comap p _) <;>
  simp_all [comap, comap_map_eq, map_comap_eq, map_le_range]
```

## `simClassOf_endOnQuot_comap`

**Lemma**

For any parameter $U$, assuming $\mathord{\text{p.range}}$ equals $\top$ (denoted by $s$), $\mathord{\text{simClassOf}}\left(\mathord{\text{StableSubspace.comap}}\left(p, \mathord{\text{hp}}, U\right).\mathord{\text{endOnQuot}}\right)$ equals $\mathord{\text{simClassOf}}\left(\mathord{\text{U.endOnQuot}}\right)$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{p.range}} = \top,\; U, \\
\mathord{\text{simClassOf}}\left(\mathord{\text{StableSubspace.comap}}\left(p, \mathord{\text{hp}}, U\right).\mathord{\text{endOnQuot}}\right) = \mathord{\text{simClassOf}}\left(\mathord{\text{U.endOnQuot}}\right)
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
@[simp] lemma simClassOf_endOnQuot_comap (s : p.range = ⊤) U : simClassOf (StableSubspace.comap p hp
  U).endOnQuot = simClassOf U.endOnQuot
```

## `Hall.mul_simClassOf`

> For an endomorphism g of a finite-dimensional vector space V over the finite field k, the
> induction product satisfies (f ∗ h)(g) = ∑_W f(g|W) · h(g|V/W), the sum over the g-stable
> subspaces W of V.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 158)**

```lean
@[local simp] lemma Hall.mul_simClassOf : (f * h) (simClassOf g) = ∑ᶠ W : StableSubspace g,
  f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot) := by simp [HMul.hMul,
  Mul.mul, by simpa using StableSubspace.sum_comap _ (exists_equiv_simClassOf_out g).choose_spec]
```

## `simClassOf_eq_dualMap`

> An endomorphism is similar to its transpose.

**Lemma**

$\mathord{\text{simClassOf}}\left(g\right)$ equals $\mathord{\text{simClassOf}}\left(\mathord{\text{g.dualMap}}\right)$.

$$
\mathord{\text{simClassOf}}\left(g\right) = \mathord{\text{simClassOf}}\left(\mathord{\text{g.dualMap}}\right)
$$

**Lean declaration (line 163)**

```lean
lemma simClassOf_eq_dualMap : simClassOf g = simClassOf g.dualMap
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{CommRing}}\left(\mathord{\text{Hall}}\left(k\right)\right)$.

$$
\mathord{\text{CommRing}}\left(\mathord{\text{Hall}}\left(k\right)\right)
$$

**Lean declaration (line 175)**

```lean
instance : CommRing (Hall k)
```

## `Hall.one_sub_constOne_pow_eq_zero`

**Lemma**

For any parameter $m$, For any parameter $c$, if $\mathord{\text{c.dim}}$ is less than $m$, then $\left(\left(1 - \mathord{\text{constOne}} : \mathord{\text{Hall}}\left(k\right)\right)^{m}\right)\left(c\right)$ equals $0$.

$$
\begin{gathered}
\forall\, m, \\
\forall\, c, \\
\mathord{\text{c.dim}} < m\;\Longrightarrow \\
\left(\left(1 - \mathord{\text{constOne}} : \mathord{\text{Hall}}\left(k\right)\right)^{m}\right)\left(c\right) = 0
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma Hall.one_sub_constOne_pow_eq_zero m : ∀ c, c.dim < m → ((1 - constOne : Hall k) ^ m) c = 0
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathbb{C}, \mathord{\text{Hall}}\left(k\right)\right)$.

$$
\mathord{\text{Algebra}}\left(\mathbb{C}, \mathord{\text{Hall}}\left(k\right)\right)
$$

**Lean declaration (line 192)**

```lean
instance : Algebra ℂ (Hall k)
```

## `Hall.isUnit_constOne`

> Over a finite field k, the constant function 𝟙 on similarity classes of square matrices of
> all sizes is invertible for the induction product.

**Lemma**

$\mathord{\text{IsUnit}}\left(\left(\mathord{\text{constOne}} : \mathord{\text{Hall}}\left(k\right)\right)\right)$ holds.

$$
\mathord{\text{IsUnit}}\left(\left(\mathord{\text{constOne}} : \mathord{\text{Hall}}\left(k\right)\right)\right)
$$

**Lean declaration (line 196)**

```lean
lemma Hall.isUnit_constOne : IsUnit (constOne : Hall k)
```

## `Hall.blockAverage`

> For F on similarity classes, the function of two classes a, b averaging F over block upper
> triangular endomorphisms with diagonal blocks a, b and arbitrary off-diagonal block.

**Definition**

Given parameter of type $\mathord{\text{Hall}}\left(k\right)$ $F$, define $\mathord{\text{Hall.blockAverage}}\left(F\right)$ as $\left(\mathord{\text{finMean}}\left(x \mapsto F \mathbin{<\!|} \mathord{\text{simClassOf}} \mathbin{<\!|} \mathord{\text{blockTriangularEnd}}\left(\mathord{\cdot}.\mathord{\text{out.2}}, \mathord{\cdot}.\mathord{\text{out.2}}, x\right)\right)\right)$ with values of type $\mathord{\text{SimClass}}\left(k\right) \to \mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.blockAverage}}\left(F\right) = \left(\mathord{\text{finMean}}\left(x \mapsto F \mathbin{<\!|} \mathord{\text{simClassOf}} \mathbin{<\!|} \mathord{\text{blockTriangularEnd}}\left(\mathord{\cdot}.\mathord{\text{out.2}}, \mathord{\cdot}.\mathord{\text{out.2}}, x\right)\right)\right)
$$

**Lean declaration (line 205)**

```lean
def Hall.blockAverage (F : Hall k) : SimClass k → Hall k :=
  (finMean fun x ↦ F <| simClassOf <| blockTriangularEnd ·.out.2 ·.out.2 x)
```

## `Hall.moebius`

> The inverse μ of the constant function 1 for the induction product; μ(g) is the Möbius
> function μ(0, V) of the lattice of g-stable subspaces of V.

**Abbreviation**

define $\mathord{\text{Hall.moebius}}$ as $\mathord{\text{constOne}}^{-1}\left(\mathord{\text{ʳ}}\right)$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.moebius}} = \mathord{\text{constOne}}^{-1}\left(\mathord{\text{ʳ}}\right)
$$

**Lean declaration (line 210)**

```lean
abbrev Hall.moebius : Hall k := constOne⁻¹ʳ
```

## `Hall.mulMu`

> The pointwise product F·μ, where μ is the inverse, for the parabolic-induction product, of
> the constant class function 1.

**Abbreviation**

Given parameter of type $\mathord{\text{Hall}}\left(k\right)$ $F$, define $\mathord{\text{Hall.mulMu}}\left(F\right)$ as $c \mapsto F\left(c\right) \cdot \mathord{\text{moebius}}\left(c\right)$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.mulMu}}\left(F\right) = c \mapsto F\left(c\right) \cdot \mathord{\text{moebius}}\left(c\right)
$$

**Lean declaration (line 214)**

```lean
abbrev Hall.mulMu (F : Hall k) : Hall k := fun c ↦ F c * moebius c
```

## `Hall.IsCuspidal`

> F is cuspidal: its average over block triangular endomorphisms with diagonal blocks a, b
> vanishes whenever both a and b have nonzero dimension.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Hall}}\left(k\right)$ $F$, For any parameter $a$, $b$, if $\mathord{\text{a.dim}}$ does not equal $0$ and $\mathord{\text{b.dim}}$ does not equal $0$, then $\mathord{\text{F.blockAverage}}\left(a, b\right)$ equals $0$.

$$
\begin{gathered}
\forall\, F : \mathord{\text{Hall}}\left(k\right), \\
\forall\, a, b, \\
\mathord{\text{a.dim}} \ne 0\;\Longrightarrow \\
\mathord{\text{b.dim}} \ne 0\;\Longrightarrow \\
\mathord{\text{F.blockAverage}}\left(a, b\right) = 0
\end{gathered}
$$

**Lean declaration (line 218)**

```lean
def Hall.IsCuspidal (F : Hall k) := ∀ a b, a.dim ≠ 0 → b.dim ≠ 0 → F.blockAverage a b = 0
```

## `Hall.rankInner`

> For n and complex functions F, H on similarity classes, the average over GL_n(k) of the
> conjugate of F times H.

**Definition**

define $\mathord{\text{Hall.rankInner}}$ as $\mathord{@}\mathord{\text{finMean}}\left(\mathord{\text{End}}\left(k, \mathord{\text{Fin}}\left(n\right) \to k\right), \mathord{\text{ˣ}}, g \mapsto \mathord{\text{conj}}\left(F\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g.1}}\right)\right)\right) \cdot H\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g.1}}\right)\right)\right)$.

$$
\mathord{\text{Hall.rankInner}} = \mathord{@}\mathord{\text{finMean}}\left(\mathord{\text{End}}\left(k, \mathord{\text{Fin}}\left(n\right) \to k\right), \mathord{\text{ˣ}}, g \mapsto \mathord{\text{conj}}\left(F\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g.1}}\right)\right)\right) \cdot H\left(\mathord{\text{simClassOf}}\left(\mathord{\text{g.1}}\right)\right)\right)
$$

**Lean declaration (line 222)**

```lean
def Hall.rankInner :=
  @finMean (End k (Fin n → k))ˣ fun g ↦ conj (F (simClassOf g.1)) * H (simClassOf g.1)
```

## `Hall.skew`

> The function sending a class a to the mean over b in GL_n(k) of conj F(b) times the block
> average `Hall.blockAverage` of H at (a, b).

**Definition**

define $\mathord{\text{Hall.skew}}$ as $\left(\mathord{\text{F.rankInner}}\left(n\right) \mathbin{<\!|} \mathord{\text{H.blockAverage}}\left(\mathord{\cdot}\right)\right)$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.skew}} = \left(\mathord{\text{F.rankInner}}\left(n\right) \mathbin{<\!|} \mathord{\text{H.blockAverage}}\left(\mathord{\cdot}\right)\right)
$$

**Lean declaration (line 227)**

```lean
def Hall.skew : Hall k := (F.rankInner n <| H.blockAverage ·)
```

## `Hall.brauerLift`

> The class function β_η sending an endomorphism to the sum of η over the roots in K of its
> characteristic polynomial, counted with multiplicity.

**Definition**

define $\mathord{\text{Hall.brauerLift}}$ as $\left(\mathord{\cdot}.\mathord{\text{charpoly.aroots}}\left(K\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\eta\right) \mathbin{|\!>} \mathord{\text{.sum}}\right)$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{Hall.brauerLift}} = \left(\mathord{\cdot}.\mathord{\text{charpoly.aroots}}\left(K\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\eta\right) \mathbin{|\!>} \mathord{\text{.sum}}\right)
$$

**Lean declaration (line 233)**

```lean
@[simp] def Hall.brauerLift : Hall k := (·.charpoly.aroots K |>.map η |>.sum)
```

## `Hall.greenCuspidal`

> The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the eigenvalue sum β_η with
> the inverse μ of 𝟙, multiplied in the induction product by the constant function 𝟙.

**Definition**

define $\mathord{\text{Hall.greenCuspidal}}$ as $\mathord{\text{brauerLift}}\left(k, \eta\right).\mathord{\text{mulMu}} \cdot \mathord{\text{constOne}}$.

$$
\mathord{\text{Hall.greenCuspidal}} = \mathord{\text{brauerLift}}\left(k, \eta\right).\mathord{\text{mulMu}} \cdot \mathord{\text{constOne}}
$$

**Lean declaration (line 237)**

```lean
def Hall.greenCuspidal := (brauerLift k η).mulMu * constOne
```

## `IsCentralProj.isChar`

> If e is a central self-adjoint idempotent in the complex group algebra of a finite group G,
> then g ↦ |G|·e(g), with e(g) the coefficient of g, is the character of a finite-dimensional
> representation of G.

**Lemma**

For any parameter $G$, parameter of type $\mathbb{C}\left[G\right]$ $e$, parameter of type $\mathord{\text{IsCentralProj}}\left(e\right)$ $h$, assuming $G$ is a group and an instance of $\mathord{\text{Finite}}\left(G\right)$ is available, $\mathord{\text{IsChar}}\left(\left(\mathord{\text{Nat.card}}\left(G\right) \cdot \mathord{\text{e.coeff}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{Finite}}\left(G\right)\right],\; e : \mathbb{C}\left[G\right],\; h : \mathord{\text{IsCentralProj}}\left(e\right), \\
\mathord{\text{IsChar}}\left(\left(\mathord{\text{Nat.card}}\left(G\right) \cdot \mathord{\text{e.coeff}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 242)**

```lean
lemma IsCentralProj.isChar {G} [Group G] [Finite G] {e : ℂ[G]} (h : IsCentralProj e) :
    IsChar (Nat.card G * e.coeff ·)
```

## `Hall.blockAverage_simClassOf`

**Lemma**

$\mathord{\text{F.blockAverage}}\left(\mathord{\text{simClassOf}}\left(a\right), \mathord{\text{simClassOf}}\left(b\right)\right)$ equals $\mathord{\text{finMean}}\left(\left(F \mathbin{<\!|} \mathord{\text{simClassOf}} \mathbin{<\!|} \mathord{\text{blockTriangularEnd}}\left(a, b, \mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{F.blockAverage}}\left(\mathord{\text{simClassOf}}\left(a\right), \mathord{\text{simClassOf}}\left(b\right)\right) = \mathord{\text{finMean}}\left(\left(F \mathbin{<\!|} \mathord{\text{simClassOf}} \mathbin{<\!|} \mathord{\text{blockTriangularEnd}}\left(a, b, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 253)**

```lean
lemma Hall.blockAverage_simClassOf : F.blockAverage (simClassOf a) (simClassOf b) =
  finMean (F <| simClassOf <| blockTriangularEnd a b ·)
```

## `Hall.blockAverage_mul`

> Mackey formula: the block averaging map δ of `Hall.blockAverage` is multiplicative, δ(F * H) =
> δF * δH, with the Hall product taken in each of the two variables on the right.

**Lemma**

For any parameter of type $\mathord{\text{Hall}}\left(k\right)$ $H$, parameter of type $\mathord{\text{End}}\left(k, V\right)$ $a$, parameter of type $\mathord{\text{End}}\left(k, W\right)$ $b$, $\left(F \cdot H\right).\mathord{\text{blockAverage}}\left(\mathord{\text{simClassOf}}\left(a\right), \mathord{\text{simClassOf}}\left(b\right)\right)$ equals $\sum_{A : \mathord{\text{StableSubspace}}\left(a\right)} \left(\mathord{\text{F.blockAverage}}\left(\mathord{\text{simClassOf}}\left(\mathord{\text{A.endOnSub}}\right)\right) \cdot \mathord{\text{H.blockAverage}}\left(\mathord{\text{simClassOf}}\left(\mathord{\text{A.endOnQuot}}\right)\right)\right)\left(\mathord{\text{simClassOf}}\left(b\right)\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{Hall}}\left(k\right),\; a : \mathord{\text{End}}\left(k, V\right),\; b : \mathord{\text{End}}\left(k, W\right), \\
\left(F \cdot H\right).\mathord{\text{blockAverage}}\left(\mathord{\text{simClassOf}}\left(a\right), \mathord{\text{simClassOf}}\left(b\right)\right) = \sum_{A : \mathord{\text{StableSubspace}}\left(a\right)} \left(\mathord{\text{F.blockAverage}}\left(\mathord{\text{simClassOf}}\left(\mathord{\text{A.endOnSub}}\right)\right) \cdot \mathord{\text{H.blockAverage}}\left(\mathord{\text{simClassOf}}\left(\mathord{\text{A.endOnQuot}}\right)\right)\right)\left(\mathord{\text{simClassOf}}\left(b\right)\right)
\end{gathered}
$$

**Lean declaration (line 260)**

```lean
lemma Hall.blockAverage_mul (H : Hall k) (a : End k V) (b : End k W) :
  (F * H).blockAverage (simClassOf a) (simClassOf b) = ∑ A : StableSubspace a, (F.blockAverage
  (simClassOf A.endOnSub) * H.blockAverage (simClassOf A.endOnQuot)) (simClassOf b)
```

## `Hall.blockAverage_of_dim_eq_zero`

**Lemma**

For any parameter $o$, parameter $a$, assuming $\mathord{\text{o.dim}}$ equals $0$ (denoted by $h$), $\mathord{\text{F.blockAverage}}\left(o, a\right)$ equals $F\left(a\right)$ and $\mathord{\text{F.blockAverage}}\left(a, o\right)$ equals $F\left(a\right)$.

$$
\begin{gathered}
\forall\, o,\; h : \mathord{\text{o.dim}} = 0,\; a, \\
\mathord{\text{F.blockAverage}}\left(o, a\right) = F\left(a\right) \land \mathord{\text{F.blockAverage}}\left(a, o\right) = F\left(a\right)
\end{gathered}
$$

**Lean declaration (line 294)**

```lean
lemma Hall.blockAverage_of_dim_eq_zero {o} (h : o.dim = 0) a : F.blockAverage o a = F a ∧
  F.blockAverage a o = F a
```

## `Hall.charpoly_endOnSub_mul_endOnQuot`

**Lemma**

For any parameter of type $\mathord{\text{StableSubspace}}\left(a\right)$ $U$, $\mathord{\text{U.endOnSub.charpoly}} \cdot \mathord{\text{U.endOnQuot.charpoly}}$ equals $\mathord{\text{a.charpoly}}$.

$$
\begin{gathered}
\forall\, U : \mathord{\text{StableSubspace}}\left(a\right), \\
\mathord{\text{U.endOnSub.charpoly}} \cdot \mathord{\text{U.endOnQuot.charpoly}} = \mathord{\text{a.charpoly}}
\end{gathered}
$$

**Lean declaration (line 301)**

```lean
lemma Hall.charpoly_endOnSub_mul_endOnQuot (U : StableSubspace a) :
  U.endOnSub.charpoly * U.endOnQuot.charpoly = a.charpoly
```

## Lean context

```lean
noncomputable section

open Submodule ComplexConjugate Fint Fintype Function LinearEquiv LinearMap Module MonoidAlgebra
  Polynomial Quot QuotientAddGroup Ring LinearMap.BilinForm

variable (k) [Field k]

variable {k} {V} [AddCommGroup V] [Module k V] [Module.Finite k V] (g : Module.End k V) (c :
  SimClass k)

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup
  V'] [Module k V'] [Module.Finite k V'] {g : Module.End k V} {g' : End k V'} (e : V
  ≃ₗ[k] V') (g₁ : End k V) {f h : Hall k} (c : SimClass k) (p : V →ₗ[k] _) (hp : ∀ x, p (g x) =
  g' (p x))

variable {f h : Hall k} (n) (F : Hall k) (H : Hall k)

variable [Finite k]

section

attribute [local simp] Finset.mul_sum Finset.sum_filter Finset.sum_mul injective_id range_eq_top
  finrank_zero_iff mkQ_surjective range_dualMap_mkQ_eq subsingleton_iff_eq_bot
  Subspace.dualCoannihilator_dualAnnihilator_eq Subtype.coe_eq_iff add_mul mul_add

omit [Finite k] in

end

variable (k) {K} [Field K] [Algebra k K] (η : K → ℂ)

attribute [local simp] Hall.blockAverage LinearMap.toMatrix_apply SetLike.ext_iff

variable {k V W : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W] (F : Hall k) (a : End k V) (b : End k W)

omit [Finite k] in
```
