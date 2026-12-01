# Mathematical notes on `Specialisation.lean`

Source file `src/Lib/Shimura/AbelianScheme/Specialisation.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Geometric points in locally closed sets; homogeneity and dimension of group schemes.
> Properties at geometric specialisations; flat maps are injective on stalks.

## `exists_point_mem`

> For X locally of finite type over an algebraically closed field k, every non-empty locally
> closed subset S of X contains a k-rational point.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 16)**

```lean
lemma exists_point_mem {S} (hS : IsLocallyClosed S) (h : S.Nonempty) : ∃ x : 𝟙_ _ ⟶ Over.mk s,
  x.left (default : Spec _) ∈ S := (@nonempty_inter_closedPoints X _ l.jacobsonSpace _ h hS).elim
  fun x ⟨_, h⟩ ↦ ⟨homMk _ (pointOfClosedPoint_comp s x h), by simpa [pointOfClosedPoint]⟩
```

## `exists_point_over`

> Let f : X → S be locally of finite type and k algebraically closed. A k-point t of S whose
> image lies in the image of f lifts to a k-point y of X with f ∘ y = t.

**Lemma**

For any parameter $S$, parameter of type $X \longrightarrow S$ $f$, parameter of type $\mathord{\text{Spec}}\left(\left\langle k \right\rangle\right) \longrightarrow S$ $t$, assuming an instance of $\mathord{\text{LocallyOfFiniteType}}\left(f\right)$ is available and $t\left(\mathord{\text{IsLocalRing.closedPoint}}\left(k\right)\right)$ belongs to $\mathord{\text{range}}\left(f\right)$ (denoted by $e$), There exists parameter $y$ such that $y \gg f$ equals $t$.

$$
\begin{gathered}
\forall\, S,\; f : X \longrightarrow S,\; \left[\mathord{\text{LocallyOfFiniteType}}\left(f\right)\right],\; t : \mathord{\text{Spec}}\left(\left\langle k \right\rangle\right) \longrightarrow S,\; e : t\left(\mathord{\text{IsLocalRing.closedPoint}}\left(k\right)\right) \in \mathord{\text{range}}\left(f\right), \\
\exists\, y,\quad y \gg f = t
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma exists_point_over {S} (f : X ⟶ S) [LocallyOfFiniteType f] {t : Spec ⟨k⟩ ⟶ S} (e : t
    (IsLocalRing.closedPoint k) ∈ range f) : ∃ y, y ≫ f = t
```

## `IsDenseFamily.of_fibres`

> Let f : A → S be smooth and η_i dense complex points of S. If every complex point of A over
> some η_i is one of the points ξ_z, then the ξ_z are dense in A.

**Lemma**

For any parameter $A$, $S$, $\kappa$, $Z$, $\eta$, parameter of type $\mathord{@}\mathord{\text{IsDenseFamily}}\left(\kappa, S, \eta\right)$ $d$, parameter $f$, parameter of type $Z \to \mathord{\text{\_}}$ $\xi$, assuming an instance of $\mathord{@}\mathord{\text{Smooth}}\left(A, S, f\right)$ is available and For any parameter $i$, $y$, if $y \gg f$ equals $\eta\left(i\right)$, then There exists parameter $z$ such that $\xi\left(z\right)$ equals $y$ (denoted by $h$), $\mathord{\text{IsDenseFamily}}\left(\xi\right)$ holds.

$$
\begin{gathered}
\forall\, A, S, \kappa, Z, \eta,\; d : \mathord{@}\mathord{\text{IsDenseFamily}}\left(\kappa, S, \eta\right),\; f,\; \left[s : \mathord{@}\mathord{\text{Smooth}}\left(A, S, f\right)\right],\; \xi : Z \to \mathord{\text{\_}},\; h : \forall\, i, y,\quad y \gg f = \eta\left(i\right) \Longrightarrow \left(\exists\, z,\quad \xi\left(z\right) = y\right), \\
\mathord{\text{IsDenseFamily}}\left(\xi\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma IsDenseFamily.of_fibres {A S κ Z η} (d : @IsDenseFamily κ S η) f [s : @Smooth A S f] {ξ : Z →
  _} (h : ∀ i y, y ≫ f =
  η i → ∃ z, ξ z = y) : IsDenseFamily ξ
```

## `AddObj.of_chart`

> Let X be a commutative group scheme locally of finite type over an algebraically closed
> field k, and P a morphism property induced by a property Q of ring maps. If a non-empty open
> subscheme has P over k, so does X.

**Lemma**

For any parameter $P$, $Q$, parameter of type $\mathord{\text{AddObj}}\left(\mathord{\text{.mk}}\left(s\right)\right)$ $\mathord{\text{\_}}$, parameter $Y$, parameter of type $Y \longrightarrow X$ $i$, parameter of type $\mathord{\text{Nonempty}}\left(Y\right)$ $v$, parameter of type $P\left(i \gg s\right)$ $h$, assuming an instance of $\mathord{\text{HasRingHomProperty}}\left(P, Q\right)$ is available and an instance of $\mathord{\text{IsOpenImmersion}}\left(i\right)$ is available, $P\left(s\right)$ holds.

$$
\begin{gathered}
\forall\, P, Q,\; \left[\mathord{\text{HasRingHomProperty}}\left(P, Q\right)\right],\; \mathord{\text{\_}} : \mathord{\text{AddObj}}\left(\mathord{\text{.mk}}\left(s\right)\right),\; Y,\; i : Y \longrightarrow X,\; \left[\mathord{\text{IsOpenImmersion}}\left(i\right)\right],\; v : \mathord{\text{Nonempty}}\left(Y\right),\; h : P\left(i \gg s\right), \\
P\left(s\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma AddObj.of_chart {P Q} [HasRingHomProperty P Q] (_ : AddObj (.mk s)) {Y} (i : Y ⟶ X)
    [IsOpenImmersion i] (v : Nonempty Y) (h : P (i ≫ s)) : P s
```

## `AddObj.smoothOfRelativeDimension_of_fibres`

> Let A be an abelian scheme over S with dense complex points y_i over η_i. If g is the only
> possible relative dimension of each fibre over η_i, then A is smooth of relative dimension g
> over S.

**Lemma**

For any parameter $S$, $\kappa$, $g$, $A$, parameter of type $\kappa \to \left(\mathord{\text{Spec}}\left(\left\langle \mathbb{C} \right\rangle\right) \longrightarrow S\right)$ $\eta$, parameter of type $\forall\, i,\quad \mathord{\text{.mk}}\left(\eta\left(i\right)\right) \longrightarrow A$ $y$, parameter of type $\mathord{\text{IsDenseFamily}}\left(\left(y\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right)\right)$ $d$, assuming an instance of $\mathord{\text{IsAbelianScheme}}\left(A\right)$ is available and For any parameter $i$, $n$, if $\mathord{\text{SmoothOfRelativeDimension}}\left(n, \mathord{\text{snd}}\left(\mathord{\text{A.hom}}, \eta\left(i\right)\right)\right)$ holds, then $n$ equals $g$ (denoted by $H$), $\mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{A.hom}}\right)$ holds.

$$
\begin{gathered}
\forall\, S, \kappa, g, A,\; \left[\mathord{\text{IsAbelianScheme}}\left(A\right)\right],\; \eta : \kappa \to \left(\mathord{\text{Spec}}\left(\left\langle \mathbb{C} \right\rangle\right) \longrightarrow S\right),\; y : \forall\, i,\quad \mathord{\text{.mk}}\left(\eta\left(i\right)\right) \longrightarrow A,\; d : \mathord{\text{IsDenseFamily}}\left(\left(y\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right)\right),\; H : \forall\, i, n,\quad \mathord{\text{SmoothOfRelativeDimension}}\left(n, \mathord{\text{snd}}\left(\mathord{\text{A.hom}}, \eta\left(i\right)\right)\right) \Longrightarrow n = g, \\
\mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{A.hom}}\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma AddObj.smoothOfRelativeDimension_of_fibres {S κ g A} [IsAbelianScheme A] {η : κ →
  (Spec ⟨ℂ⟩ ⟶ S)} {y : ∀ i, .mk (η i) ⟶ A} (d : IsDenseFamily (y · |>.left)) (H : ∀ i n,
  SmoothOfRelativeDimension n (snd A.hom (η i)) → n = g) : SmoothOfRelativeDimension g A.hom
```

## `AllSpecializeTo`

> For a scheme S and a property Q of field-valued points: every point of S specialises to the
> image of some point over an algebraically closed field satisfying Q.

This declaration is shown in the original Lean. Unsupported symbol ⤳.

**Lean declaration (line 65)**

```lean
def AllSpecializeTo S (Q : ∀ {k} [Field.{0} k], (Spec ⟨k⟩ ⟶ S) → _) := ∀ s, ∃ᵉ (k)
  (_ : Field k) (_ : IsAlgClosed k) (t), s ⤳ t (IsLocalRing.closedPoint k) ∧ Q t
```

## `Instance 1`

**Typeclass instance**

Given parameter $Z$, parameter $s$, provide an instance of $\mathord{\text{Flat}}\left(\mathord{\text{fromSpecStalk}}\left(Z, s\right)\right)$.

$$
\mathord{\text{Flat}}\left(\mathord{\text{fromSpecStalk}}\left(Z, s\right)\right)
$$

**Lean declaration (line 68)**

```lean
instance {Z} s : Flat (fromSpecStalk Z s)
```

## `stalkMap_injective_of_flat`

**Lemma**

For any parameter $X$, $Y$, parameter $q$, parameter $y$, assuming an instance of $\mathord{@}\mathord{\text{Flat}}\left(X, Y, q\right)$ is available, $\Uparrow \mathord{\text{q.stalkMap}}\left(y\right).\mathord{\text{Injective}}$ holds.

$$
\begin{gathered}
\forall\, X, Y,\; q,\; \left[\mathord{@}\mathord{\text{Flat}}\left(X, Y, q\right)\right],\; y, \\
\Uparrow \mathord{\text{q.stalkMap}}\left(y\right).\mathord{\text{Injective}}
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma stalkMap_injective_of_flat {X Y} q [@Flat X Y q] y : (⇑(q.stalkMap y)).Injective
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme Over Limits.pullback Pullback Set

variable {k X} [Field k] [IsAlgClosed k] (s : X ⟶ Spec ⟨k⟩) [l : LocallyOfFiniteType s]

open RingHom.FaithfullyFlat Flat
```
