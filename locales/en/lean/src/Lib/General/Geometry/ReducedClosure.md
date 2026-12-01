# Mathematical notes on `ReducedClosure.lean`

Source file `src/Lib/General/Geometry/ReducedClosure.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Line bundles as cocycles of functions on ring-valued points; sections, frames. Dense
> complex points, reduced closure, lifting maps into closed subschemes.

## `specMap`

> For a ring homomorphism φ from ι to κ, the induced morphism of schemes from Spec κ to Spec ι.

**Abbreviation**

Given $\iota$ is a commutative ring, $\kappa$ is a commutative ring, parameter of type $\iota \mathbin{\text{→+*}} \kappa$ $\varphi$, define $\mathord{\text{specMap}}\left(\varphi\right)$ as $\mathord{\text{Spec.map}}\left(\mathord{\text{CommRingCat.ofHom}}\left(\varphi\right)\right)$.

$$
\mathord{\text{specMap}}\left(\varphi\right) = \mathord{\text{Spec.map}}\left(\mathord{\text{CommRingCat.ofHom}}\left(\varphi\right)\right)
$$

**Lean declaration (line 13)**

```lean
noncomputable abbrev specMap [CommRing ι] [CommRing κ] (φ : ι →+* κ) :=
  Spec.map (CommRingCat.ofHom φ)
```

## `LandsIn`

> The morphism t: Y → X lands in the open U, that is, t⁻¹U is all of Y.

**Definition of the proposition**

For any parameter of type $Y \longrightarrow X$ $t$, parameter of type $\mathord{\text{X.Opens}}$ $U$, $\top$ is less than or equal to $t^{-1}\left(\mathord{\text{ᵁ}}, U\right)$.

$$
\begin{gathered}
\forall\, t : Y \longrightarrow X,\; U : \mathord{\text{X.Opens}}, \\
\top \le t^{-1}\left(\mathord{\text{ᵁ}}, U\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
def LandsIn (t : Y ⟶ X) (U : X.Opens) := ⊤ ≤ t ⁻¹ᵁ U
```

## `PointFn`

> Functions on ring-valued points of X: rules attaching an element of A to every point Spec A
> → X, for every ring A, with no compatibility required.

**Abbreviation**

Given parameter $X$, define $\mathord{\text{PointFn}}\left(X\right)$ as $\forall\, A,\quad \left(\mathord{\text{Spec}}.\{\text{0}\}\left(A\right) \longrightarrow X\right) \Longrightarrow A$.

$$
\mathord{\text{PointFn}}\left(X\right) = \forall\, A,\quad \left(\mathord{\text{Spec}}.\{\text{0}\}\left(A\right) \longrightarrow X\right) \Longrightarrow A
$$

**Lean declaration (line 21)**

```lean
abbrev PointFn X := ∀ A, (Spec.{0} A ⟶ X) → A
```

## `landsIn_inf`

**Lemma**

For any parameter $V$, $\mathord{\text{LandsIn}}\left(t, U' \sqcap V\right)$ holds if and only if ($\mathord{\text{LandsIn}}\left(t, U'\right)$ holds and $\mathord{\text{LandsIn}}\left(t, V\right)$ holds).

$$
\begin{gathered}
\forall\, V, \\
\mathord{\text{LandsIn}}\left(t, U' \sqcap V\right) \iff \mathord{\text{LandsIn}}\left(t, U'\right) \land \mathord{\text{LandsIn}}\left(t, V\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma landsIn_inf {V} : LandsIn t (U' ⊓ V) ↔ LandsIn t U' ∧ LandsIn t V
```

## `landsIn_top`

**Lemma**

$\mathord{\text{LandsIn}}\left(t, \top\right)$ holds.

$$
\mathord{\text{LandsIn}}\left(t, \top\right)
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma landsIn_top : LandsIn t ⊤
```

## `landsIn_preimage`

**Lemma**

For any parameter $s$, $\mathord{@}\mathord{\text{LandsIn}}\left(\mathord{\text{\_}}, Z, s, t^{-1}\left(\mathord{\text{ᵁ}}, U'\right)\right)$ holds if and only if $\mathord{\text{LandsIn}}\left(s \gg t, U'\right)$ holds.

$$
\begin{gathered}
\forall\, s, \\
\mathord{@}\mathord{\text{LandsIn}}\left(\mathord{\text{\_}}, Z, s, t^{-1}\left(\mathord{\text{ᵁ}}, U'\right)\right) \iff \mathord{\text{LandsIn}}\left(s \gg t, U'\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
@[simp] lemma landsIn_preimage {s} : @LandsIn _ Z s (t ⁻¹ᵁ U') ↔ LandsIn (s ≫ t) U'
```

## `LandsIn.comp`

**Lemma**

For any parameter of type $\mathord{\text{X.Opens}}$ $U$, if $\mathord{\text{LandsIn}}\left(t, U\right)$ holds, then For any parameter $a$, $\mathord{@}\mathord{\text{LandsIn}}\left(\mathord{\text{\_}}, Z, a \gg t, U\right)$ holds.

$$
\begin{gathered}
\forall\, U : \mathord{\text{X.Opens}}, \\
\mathord{\text{LandsIn}}\left(t, U\right)\;\Longrightarrow \\
\forall\, a, \\
\mathord{@}\mathord{\text{LandsIn}}\left(\mathord{\text{\_}}, Z, a \gg t, U\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma LandsIn.comp {U : X.Opens} : LandsIn t U → ∀ a, @LandsIn _ Z (a ≫ t) U
```

## `PointFn.IsRegularOn`

> The function f is regular on U: for points t: Spec A → X landing in U, its value commutes
> with all ring maps φ: A → B.

**Definition of the proposition**

For any parameter of type $\mathord{\text{PointFn}}\left(X\right)$ $f$, parameter $U$, For any parameter $A$, $B$, parameter $\varphi$, $t$, if $\mathord{\text{LandsIn}}\left(t, U\right)$ holds, then $f\left(B, \mathord{\text{Spec.map}}\left(\varphi\right) \gg t\right)$ equals $\varphi\left(f\left(A, t\right)\right)$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{PointFn}}\left(X\right),\; U, \\
\forall\, A, B,\; \varphi, t, \\
\mathord{\text{LandsIn}}\left(t, U\right)\;\Longrightarrow \\
f\left(B, \mathord{\text{Spec.map}}\left(\varphi\right) \gg t\right) = \varphi\left(f\left(A, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
def PointFn.IsRegularOn (f : PointFn X) U := ∀ ⦃A B⦄ φ t, LandsIn t U → f B (Spec.map φ ≫ t) =
  φ (f A t)
```

## `PointFn.evalSection`

> For a point t: Spec A → X landing in U, the ring map Γ(X, U) → A evaluating sections at t.

**Definition**

Given parameter $A$, parameter $t$, parameter of type $\mathord{\text{LandsIn}}\left(t, U'\right)$ $h$, define $\mathord{\text{PointFn.evalSection}}\left(A, t, h\right)$ as $\mathord{\text{t.appLE}}\left(U', \top, h\right) \gg \mathord{\text{Scheme.ΓSpecIso}}\left(A\right).1$.

$$
\mathord{\text{PointFn.evalSection}}\left(A, t, h\right) = \mathord{\text{t.appLE}}\left(U', \top, h\right) \gg \mathord{\text{Scheme.ΓSpecIso}}\left(A\right).1
$$

**Lean declaration (line 37)**

```lean
noncomputable def PointFn.evalSection {A} t (h : LandsIn t U') :=
  t.appLE U' ⊤ h ≫ (Scheme.ΓSpecIso A).1
```

## `PointFn.ofSection`

> The function on points given by a section s over U: its value at t is t*s if t lands in U,
> and 0 otherwise.

This declaration is shown in the original Lean. Unsupported term *.

**Lean declaration (line 42)**

```lean
noncomputable def PointFn.ofSection {U : X.Opens} :
    Γ(X, U) →ₙ+* PointFn X := by use! fun s _ t ↦ if h : _ then evalSection t h s else 0 <;> aesop
```

## `LineBundle`

> A line bundle on X as an open cover U_i with transition functions g_ij regular on U_i ∩ U_j,
> satisfying g_ii = 1 and g_ij g_jk = g_ik.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 47)**

```lean
@[ext] structure LineBundle (X : Scheme.{0}) (ι : Type) where
  opens : ι → X.Opens
  transition : ι → ι → PointFn X
  cover : ⨆ i, opens i = ⊤ := by simp [← iSup_inf_iSup, ← iInf_iSup_eq_of_finite, LineBundle.cover]
  regular i j : (transition i j).IsRegularOn (opens i ⊓ opens
    j) := by simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _]
  transition_self i A t : LandsIn t (opens i) →
    transition i i A t = 1 := by simp +contextual [LineBundle.transition_self]
  transition_trans i j k A t : LandsIn t (opens i) → LandsIn t (opens j) → LandsIn t (opens k) →
    transition i j A t * transition j k A t = transition i k A t :=
    by (try simp +contextual [LineBundle.transition_trans,
    ← Finset.prod_mul_distrib]) <;> grind [LineBundle.transition_trans]
```

## `PointFn.pull`

> For p: Y → X and a function f on ring-valued points of X, the function t ↦ f(p∘t) on
> ring-valued points of Y.

**Definition**

Given parameter of type $\mathord{\text{PointFn}}\left(X\right)$ $f$, define $\mathord{\text{PointFn.pull}}\left(f\right)$ as $\left(f\left(\mathord{\cdot}\right) \mathbin{<\!|} \mathord{\cdot} \gg p\right)$ with values of type $\mathord{\text{PointFn}}\left(Y\right)$.

$$
\mathord{\text{PointFn.pull}}\left(f\right) = \left(f\left(\mathord{\cdot}\right) \mathbin{<\!|} \mathord{\cdot} \gg p\right)
$$

**Lean declaration (line 65)**

```lean
@[simp] noncomputable def PointFn.pull (f : PointFn X) : PointFn Y := (f · <| · ≫ p)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(R, \mathord{\text{PointFn}}\left(X\right)\right)$.

$$
\mathord{\text{Algebra}}\left(R, \mathord{\text{PointFn}}\left(X\right)\right)
$$

**Lean declaration (line 67)**

```lean
noncomputable instance :
    Algebra R (PointFn X)
```

## `LineBundle.pull`

> The pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover p⁻¹U_i and
> transition functions p*g_ij.

**Definition**

define $\mathord{\text{LineBundle.pull}}$ as $\mathord{\text{mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{L.transition}}\left(\mathord{\cdot}, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right), \mathord{\text{p.iSup\_preimage\_eq\_top}}\left(\mathord{\text{L.3}}\right)\right)$.

$$
\mathord{\text{LineBundle.pull}} = \mathord{\text{mk}}\left(\mathord{\text{\_}}, \left(\mathord{\text{L.transition}}\left(\mathord{\cdot}, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right), \mathord{\text{p.iSup\_preimage\_eq\_top}}\left(\mathord{\text{L.3}}\right)\right)
$$

**Lean declaration (line 72)**

```lean
@[simps] noncomputable def LineBundle.pull :=
  mk _ (L.transition · · |>.pull p) (p.iSup_preimage_eq_top L.3)
```

## `LineBundle.one`

> The trivial line bundle on X: the single open set X and the transition function 1.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 76)**

```lean
@[simps] def LineBundle.one : LineBundle X Unit where opens _ := ⊤; transition _ _ := 1
```

## `LineBundle.inv`

> The dual line bundle: the same cover, with (i, j) transition function g_ji.

**Definition**

define $\mathord{\text{LineBundle.inv}}$ as $\mathord{\text{mk}}\left(\mathord{\text{L.opens}}, i \mapsto \left(\mathord{\text{L.transition}}\left(\mathord{\cdot}, i\right)\right)\right)$.

$$
\mathord{\text{LineBundle.inv}} = \mathord{\text{mk}}\left(\mathord{\text{L.opens}}, i \mapsto \left(\mathord{\text{L.transition}}\left(\mathord{\cdot}, i\right)\right)\right)
$$

**Lean declaration (line 79)**

```lean
@[simps] def LineBundle.inv := mk L.opens fun i ↦ (L.transition · i)
```

## `LineBundle.mul`

> The tensor product L ⊗ M: the cover by the intersections U_i ∩ V_a, with products of
> transition functions; for linear systems, the Segre product.

**Definition**

define $\mathord{\text{LineBundle.mul}}$ as $\mathord{\text{mk}}\left(i : \iota \times \kappa \mapsto \mathord{\text{L.opens}}\left(\mathord{\text{i.1}}\right) \sqcap \mathord{\text{M.opens}}\left(\mathord{\text{i.2}}\right), i, j \mapsto \mathord{\text{L.transition}}\left(\mathord{\text{i.1}}, \mathord{\text{j.1}}\right) \cdot \mathord{\text{M.transition}}\left(\mathord{\text{i.2}}, \mathord{\text{j.2}}\right)\right)$.

$$
\mathord{\text{LineBundle.mul}} = \mathord{\text{mk}}\left(i : \iota \times \kappa \mapsto \mathord{\text{L.opens}}\left(\mathord{\text{i.1}}\right) \sqcap \mathord{\text{M.opens}}\left(\mathord{\text{i.2}}\right), i, j \mapsto \mathord{\text{L.transition}}\left(\mathord{\text{i.1}}, \mathord{\text{j.1}}\right) \cdot \mathord{\text{M.transition}}\left(\mathord{\text{i.2}}, \mathord{\text{j.2}}\right)\right)
$$

**Lean declaration (line 83)**

```lean
@[simps] def LineBundle.mul := mk (fun i : ι × κ ↦ L.opens i.1 ⊓ M.opens i.2) fun i j ↦
  L.transition i.1 j.1 * M.transition i.2 j.2
```

## `LineBundle.IsSection`

> The family (s_i) is a global section of L: each s_i is regular on U_i, and s_i = g_ij s_j at
> points landing in U_i and U_j.

**Definition of the proposition**

(For any parameter $i$, $s\left(i\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right)$ holds) and (For any parameter $i$, $j$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds and $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(j\right)\right)$ holds, then $s\left(i, A, t\right)$ equals $\mathord{\text{L.transition}}\left(i, j, A, t\right) \cdot s\left(j, A, t\right)$).

$$
\left(\forall\, i,\quad s\left(i\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right)\right) \land \left(\forall\, i, j, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(j\right)\right) \Longrightarrow s\left(i, A, t\right) = \mathord{\text{L.transition}}\left(i, j, A, t\right) \cdot s\left(j, A, t\right)\right)
$$

**Lean declaration (line 88)**

```lean
def LineBundle.IsSection := (∀ i, (s i).IsRegularOn (L.opens i)) ∧ ∀ i j A t,
  LandsIn t (L.opens i) → LandsIn t (L.opens j) → s i A t = L.transition i j A t * s j A t
```

## `LineBundle.IsFrame`

> The family s is a nowhere vanishing global section of L: a section with s_i a unit at every
> point landing in U_i.

**Definition of the proposition**

$\mathord{\text{L.IsSection}}\left(s\right)$ holds and (For any parameter $i$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $\mathord{\text{IsUnit}}\left(s\left(i, A, t\right)\right)$ holds).

$$
\mathord{\text{L.IsSection}}\left(s\right) \land \left(\forall\, i, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{IsUnit}}\left(s\left(i, A, t\right)\right)\right)
$$

**Lean declaration (line 93)**

```lean
def LineBundle.IsFrame := L.IsSection s ∧ ∀ i A t, LandsIn t (L.opens i) → IsUnit (s i A t)
```

## `LineBundle.IsIsomorphic`

> The line bundles L and M are isomorphic: L ⊗ M⁻¹ has a nowhere vanishing global section.

**Definition of the proposition**

There exists parameter $u$ such that $\mathord{\text{L.mul}}\left(\mathord{\text{M.inv}}\right).\mathord{\text{IsFrame}}\left(u\right)$ holds.

$$
\exists\, u,\quad \mathord{\text{L.mul}}\left(\mathord{\text{M.inv}}\right).\mathord{\text{IsFrame}}\left(u\right)
$$

**Lean declaration (line 96)**

```lean
def LineBundle.IsIsomorphic := ∃ u, (L.mul M.inv).IsFrame u
```

## `LineBundle.H0`

> The R-module of global sections of L, for a scheme X over R.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 99)**

```lean
def LineBundle.H0 : Submodule R (ι →
  PointFn X) := by use! {s | L.IsSection s ∧ ∀ i A t, ¬LandsIn t (L.opens i) → s i A t =
  0} <;> simp [IsSection, PointFn.IsRegularOn, HSMul.hSMul, SMul.smul] <;> grind
```

## `exists_lift_of_dense_preimage`

> Let i: Y → Z be a closed immersion and f: X → Z with X reduced. If the preimage under f of
> the image of i is dense in X, then f factors through i.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 105)**

```lean
lemma exists_lift_of_dense_preimage {X Y Z} [IsReduced X] i [@IsClosedImmersion Y Z i] (f : X ⟶ Z)
    (h : Dense (f ⁻¹' .range i)) : ∃ g, g ≫ i = f :=
    ⟨_, IsClosedImmersion.lift_fac i _ (map_bot f ▸ (map_gc f).le_u (support_eq_top_iff.1 (by
    ext; simp [i.support_ker, f.continuous.closure_preimage_subset _ (h _)])).le)⟩
```

## `IsDenseFamily`

> The images of the complex points ξ_z : Spec ℂ → X form a dense subset of X.

**Abbreviation**

Given type $Z$, parameter $X$, parameter of type $Z \to \left(\mathord{\text{Spec}}\left(\left\langle \mathbb{C} \right\rangle\right) \longrightarrow X\right)$ $\xi$, define $\mathord{\text{IsDenseFamily}}\left(Z, X, \xi\right)$ as $\mathord{\text{DenseRange}}\left(\left(\xi\left(\mathord{\cdot}, \mathord{\text{closedPoint}}\left(\mathbb{C}\right)\right)\right)\right)$.

$$
\mathord{\text{IsDenseFamily}}\left(Z, X, \xi\right) = \mathord{\text{DenseRange}}\left(\left(\xi\left(\mathord{\cdot}, \mathord{\text{closedPoint}}\left(\mathbb{C}\right)\right)\right)\right)
$$

**Lean declaration (line 111)**

```lean
abbrev IsDenseFamily {Z : Type} {X} (ξ : Z → (Spec ⟨ℂ⟩ ⟶ X)) := DenseRange (ξ · (closedPoint ℂ))
```

## `IsSeparatingFamily`

> The family ξ_z : Spec ℂ → X is separating: X is reduced and the images of the ξ_z have dense
> union.

**Definition of the proposition**

For any type $Z$, parameter $X$, parameter of type $Z \to \left(\mathord{\text{Spec}}\left(\left\langle \mathbb{C} \right\rangle\right) \longrightarrow X\right)$ $\xi$, $\mathord{\text{IsReduced}}\left(X\right)$ holds and $\mathord{\text{IsDenseFamily}}\left(\xi\right)$ holds.

$$
\begin{gathered}
\forall\, Z : \mathord{\text{Type}},\; X,\; \xi : Z \to \left(\mathord{\text{Spec}}\left(\left\langle \mathbb{C} \right\rangle\right) \longrightarrow X\right), \\
\mathord{\text{IsReduced}}\left(X\right) \land \mathord{\text{IsDenseFamily}}\left(\xi\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
def IsSeparatingFamily {Z : Type} {X} (ξ : Z → (Spec ⟨ℂ⟩ ⟶ X)) := IsReduced X ∧ IsDenseFamily ξ
```

## `exists_reduced_closure`

> Reduced closure: complex points ξ_z : Spec ℂ → X factor as ξ_z = i ∘ e_z through a closed
> immersion i : Y → X, with Y reduced and the points e_z dense in Y.

**Lemma**

There exists parameter $Y$, $i$, $e$ such that $\mathord{\text{IsClosedImmersion}}\left(i\right)$ holds and ((For any parameter $z$, $e\left(z\right) \gg i$ equals $\xi\left(z\right)$) and $\mathord{@}\mathord{\text{IsSeparatingFamily}}\left(\kappa, Y, e\right)$ holds).

$$
\exists\, Y, i, e,\quad \mathord{\text{IsClosedImmersion}}\left(i\right) \land \left(\forall\, z,\quad e\left(z\right) \gg i = \xi\left(z\right)\right) \land \mathord{@}\mathord{\text{IsSeparatingFamily}}\left(\kappa, Y, e\right)
$$

**Lean declaration (line 119)**

```lean
lemma exists_reduced_closure : ∃ Y i e, IsClosedImmersion i ∧ (∀ z, e z ≫ i = ξ z) ∧
  @IsSeparatingFamily κ Y
  e
```

## Lean context

```lean
open AlgebraicGeometry CategoryTheory IsLocalRing RingHom Spec Scheme.IdealSheafData

variable {X Y Z : Scheme.{0}} {ι κ : Type} {t : Y ⟶ X} {U' : X.Opens} (ξ : κ → (Spec ⟨ℂ⟩ ⟶ X))

variable (L : LineBundle X ι) (M : LineBundle X κ) (R) [CommRing R] [X.Over (Spec ⟨R⟩)] (p :
  Y ⟶ X) (s : ι → PointFn X)
```
