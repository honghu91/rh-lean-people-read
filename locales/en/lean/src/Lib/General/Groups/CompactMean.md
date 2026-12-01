# Mathematical notes on `CompactMean.lean`

Source file `src/Lib/General/Groups/CompactMean.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Smooth and unitary representations; averaging projector over a compact subgroup.

## `IsSmoothRep`

> The representation ρ is smooth: every vector is fixed by all g in some neighbourhood of 1.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 16)**

```lean
class IsSmoothRep (ρ : Representation ℂ G V) where eventually_fixed x : ∀ᶠ g in 𝓝 1, ρ g x = x
```

## `IsUnitary`

> The sesquilinear form B is positive definite and invariant under ρ.

**Definition of the proposition**

For any parameter of type $V \mathbin{\text{→ₗ⋆}_{\mathbb{C}}} V \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $B$, (For any parameter $x$, if $x$ does not equal $0$, then $0$ is less than $B\left(x, x\right)$) and (For any parameter $a$, $x$, $y$, $B\left(\rho\left(a, x\right), \rho\left(a, y\right)\right)$ equals $B\left(x, y\right)$).

$$
\begin{gathered}
\forall\, B : V \mathbin{\text{→ₗ⋆}_{\mathbb{C}}} V \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}, \\
\left(\forall\, x,\quad x \ne 0 \Longrightarrow 0 < B\left(x, x\right)\right) \land \left(\forall\, a, x, y,\quad B\left(\rho\left(a, x\right), \rho\left(a, y\right)\right) = B\left(x, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
def IsUnitary (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) := (∀ x ≠ 0, 0 < B x x) ∧ ∀ a x y, B (ρ a x) (ρ a y) = B x y
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Module}}\left(\mathbb{Q}, V\right)$.

$$
\mathord{\text{Module}}\left(\mathbb{Q}, V\right)
$$

**Lean declaration (line 21)**

```lean
local instance : Module ℚ V
```

## `Instance 2`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 23)**

```lean
instance : Unique (@Quotient G _ {1} .univ) := ⟨⟨⟦1⟧⟩,
  (·.out_eq ▸ ((eq (H := ⊥) (K := ⊤)).2 (by simp)).symm)⟩
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{CompactSpace}}\left(G\right)$ is available, provide an instance of $\mathord{@}\mathord{\text{HasFiniteType}}\left(G, \mathord{\text{\_}}, \bot, \top, \mathord{\text{\_}}\right)$.

$$
\mathord{@}\mathord{\text{HasFiniteType}}\left(G, \mathord{\text{\_}}, \bot, \top, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 28)**

```lean
instance [h : CompactSpace G] :
  @HasFiniteType G _ ⊥ ⊤ _
```

## `orbit_mem_smoothInvariants`

**Lemma**

For any parameter $x$, $p : H \times H \mapsto \rho\left(\mathord{\text{p.1}}^{-1} \cdot \mathord{\text{p.2}}, x\right)$ belongs to $\mathord{\text{smoothInvariants}}\left(\bot\right)$.

$$
\begin{gathered}
\forall\, x, \\
\left(p : H \times H \mapsto \rho\left(\mathord{\text{p.1}}^{-1} \cdot \mathord{\text{p.2}}, x\right)\right) \in \mathord{\text{smoothInvariants}}\left(\bot\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
@[local simp ↓] lemma orbit_mem_smoothInvariants x : (fun p : H × H ↦
  ρ (p.1⁻¹ * p.2) x) ∈ smoothInvariants ⊥
```

## `compactMean`

> For a smooth representation ρ and a compact subgroup H, the mean of ρ over H: it sends x to
> the mean of ρ(a⁻¹b)x over (a, b) in H × H.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 39)**

```lean
@[irreducible] def compactMean : End ℂ V := ⟨⟨(classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) ·),
  by simp [↓← classIntegral_add, Pi.add_def]⟩,
  fun c _ ↦ map_classIntegral (DistribSMul.toAddMonoidHom V c) 1⟩
```

## `apply_compactMean`

**Lemma**

For any parameter $h$, parameter $x$, assuming $h$ belongs to $H$ (denoted by $\mathord{\text{hh}}$), $\rho\left(h, \mathord{\text{compactMean}}\left(\rho, H, x\right)\right)$ equals $\mathord{\text{compactMean}}\left(\rho, H, x\right)$.

$$
\begin{gathered}
\forall\, h,\; \mathord{\text{hh}} : h \in H,\; x, \\
\rho\left(h, \mathord{\text{compactMean}}\left(\rho, H, x\right)\right) = \mathord{\text{compactMean}}\left(\rho, H, x\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
@[simp] lemma apply_compactMean {h} (hh : h ∈ H) x : ρ h (compactMean ρ H x) = compactMean ρ H x
```

## `compactMean_apply`

**Lemma**

For any parameter $h$, parameter $x$, assuming $h$ belongs to $H$ (denoted by $\mathord{\text{hh}}$), $\mathord{\text{compactMean}}\left(\rho, H, \rho\left(h, x\right)\right)$ equals $\mathord{\text{compactMean}}\left(\rho, H, x\right)$.

$$
\begin{gathered}
\forall\, h,\; \mathord{\text{hh}} : h \in H,\; x, \\
\mathord{\text{compactMean}}\left(\rho, H, \rho\left(h, x\right)\right) = \mathord{\text{compactMean}}\left(\rho, H, x\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
@[simp] lemma compactMean_apply {h} (hh : h ∈ H) x : compactMean ρ H (ρ h x) = compactMean ρ H x
```

## `map_compactMean_of_const`

**Lemma**

For any parameter $c$, assuming For any parameter $h$, if $h$ belongs to $H$, then $\varphi\left(\rho\left(h, x\right)\right)$ equals $c$ (denoted by $h$), $\varphi\left(\mathord{\text{compactMean}}\left(\rho, H, x\right)\right)$ equals $c$.

$$
\begin{gathered}
\forall\, c,\; h : \forall\, h,\quad h \in H \Longrightarrow \varphi\left(\rho\left(h, x\right)\right) = c, \\
\varphi\left(\mathord{\text{compactMean}}\left(\rho, H, x\right)\right) = c
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma map_compactMean_of_const {c} (h : ∀ h ∈ H, φ (ρ h x) = c) : φ (compactMean ρ H x) = c
```

## `map_compactMean_of_factor`

> Let ρ be smooth, H a compact subgroup, φ linear and invariant under a subgroup K. If each k
> ∈ H has some u with gug⁻¹ ∈ K and ρ(u⁻¹k)x = x, then φ(ρ(g)x') = φ(ρ(g)x) for x' the mean of
> x over H.

**Lemma**

For any parameter of type $V \mathbin{\text{→ₗ}_{\mathbb{C}}} W$ $\varphi$, parameter $g$, assuming For any parameter $k$, if $k$ belongs to $K$, then For any parameter $z$, $\varphi\left(\rho\left(k, z\right)\right)$ equals $\varphi\left(z\right)$ (denoted by $\mathord{\text{hφ}}$) and For any parameter $k$, if $k$ belongs to $H$, then There exists parameter $u$ such that $g \cdot u \cdot g^{-1}$ belongs to $K$ and $\rho\left(u^{-1} \cdot k, x\right)$ equals $x$ (denoted by $h$), $\varphi\left(\rho\left(g, \mathord{\text{compactMean}}\left(\rho, H, x\right)\right)\right)$ equals $\varphi\left(\rho\left(g, x\right)\right)$.

$$
\begin{gathered}
\forall\, \varphi : V \mathbin{\text{→ₗ}_{\mathbb{C}}} W,\; g,\; \mathord{\text{hφ}} : \forall\, k,\quad k \in K \Longrightarrow \left(\forall\, z,\quad \varphi\left(\rho\left(k, z\right)\right) = \varphi\left(z\right)\right),\; h : \forall\, k,\quad k \in H \Longrightarrow \left(\exists\, u,\quad g \cdot u \cdot g^{-1} \in K \land \rho\left(u^{-1} \cdot k, x\right) = x\right), \\
\varphi\left(\rho\left(g, \mathord{\text{compactMean}}\left(\rho, H, x\right)\right)\right) = \varphi\left(\rho\left(g, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma map_compactMean_of_factor {φ : V →ₗ[ℂ] W} {g} (hφ : ∀ k ∈ K, ∀ z, φ (ρ k z) = φ z) (h :
  ∀ k ∈ H, ∃ u, g * u * g⁻¹ ∈ K ∧ ρ (u⁻¹ * k) x = x) : φ (ρ g (compactMean ρ H x)) = φ (ρ g x)
```

## `compactMean_mem_levelSpace`

**Lemma**

For any parameter $x$, $\mathord{\text{compactMean}}\left(\rho, H, x\right)$ belongs to $\mathord{\text{levelSpace}}\left(\rho, H\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{compactMean}}\left(\rho, H, x\right) \in \mathord{\text{levelSpace}}\left(\rho, H\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma compactMean_mem_levelSpace x : compactMean ρ H x ∈ levelSpace ρ H
```

## `compactMean_eq_self`

**Lemma**

For any parameter $x$, assuming $x$ belongs to $\mathord{\text{levelSpace}}\left(\rho, H, 1\right)$ (denoted by $h$), $\mathord{\text{compactMean}}\left(\rho, H, x\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x,\; h : x \in \mathord{\text{levelSpace}}\left(\rho, H, 1\right), \\
\mathord{\text{compactMean}}\left(\rho, H, x\right) = x
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
@[simp] lemma compactMean_eq_self x (h : x ∈ levelSpace ρ H 1) : compactMean ρ H x = x
```

## `IsUnitary.adjoint_eq_inv`

> For an invariant scalar product B, the adjoint of ρ(g) is ρ(g⁻¹): B(ρ(g)x, y) = B(x,
> ρ(g⁻¹)y).

**Lemma**

For any parameter $g$, $x$, $y$, $B\left(\rho\left(g, x\right), y\right)$ equals $B\left(x, \rho\left(g^{-1}, y\right)\right)$.

$$
\begin{gathered}
\forall\, g, x, y, \\
B\left(\rho\left(g, x\right), y\right) = B\left(x, \rho\left(g^{-1}, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma IsUnitary.adjoint_eq_inv g x y : B (ρ g x) y = B x (ρ g⁻¹ y)
```

## `IsUnitary.compactMean_adjoint`

> For ρ smooth with invariant scalar product B, the mean of ρ over a compact subgroup H
> (`compactMean`) is self-adjoint for B.

**Lemma**

For any parameter $x$, $y$, $B\left(\mathord{\text{compactMean}}\left(\rho, H, x\right), y\right)$ equals $B\left(x, \mathord{\text{compactMean}}\left(\rho, H, y\right)\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
B\left(\mathord{\text{compactMean}}\left(\rho, H, x\right), y\right) = B\left(x, \mathord{\text{compactMean}}\left(\rho, H, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma IsUnitary.compactMean_adjoint x y : B (compactMean ρ H x) y = B x (compactMean ρ H y)
```

## Lean context

```lean
noncomputable section

open Subgroup Topology ComplexOrder DoubleCoset Module

variable {G V W} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x} [TopologicalSpace G]

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

variable {ρ H B} (hB : IsUnitary ρ B) {K : Subgroup G} {σ : ℂ →+* ℂ} (φ : V →ₛₗ[σ] W)
unseal compactMean

include hB

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsSmoothRep ρ] in
```
