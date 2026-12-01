# Mathematical notes on `ContinuousCocycles.lean`

Source file `src/Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
> quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> This file: Continuous cocycles, coboundaries, H² and functoriality for discrete modules.

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 17)**

```lean
instance (priority := 100) : ContinuousConstSMul R M := ⟨by fun_prop⟩
```

## `Z1`

> The continuous 1-cocycles of ρ: the R-module of continuous f: G → M with f(gh) = f(g) +
> ρ(g)f(h).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 21)**

```lean
def Z1 := mk (R := R) ⟨⟨{f | Continuous f ∧ ∀ g h, f (g * h) = f g + ρ g (f h)},
  by simp_all [Continuous.add, add_add_add_comm]⟩, by continuity⟩ (by continuity)
```

## `d0`

> The R-linear map from M to functions G → M sending m to g ↦ ρ(g)m − m.

**Abbreviation**

define $\mathord{\text{d0}}$ as $\mathord{\text{LinearMap.pi}}\left(\left(\rho\left(\mathord{\cdot}\right) - \mathord{\text{.id}}\right)\right)$.

$$
\mathord{\text{d0}} = \mathord{\text{LinearMap.pi}}\left(\left(\rho\left(\mathord{\cdot}\right) - \mathord{\text{.id}}\right)\right)
$$

**Lean declaration (line 25)**

```lean
abbrev d0 := LinearMap.pi (ρ · - .id)
```

## `Z2`

> The continuous 2-cocycles of ρ: continuous f: G × G → M with ρ(g)f(h,k) − f(gh,k) + f(g,hk)
> − f(g,h) = 0.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 29)**

```lean
def Z2 := ofLinearComb (R := R) {f | Continuous f ∧ ∀ g h k, f (g * h, k) = f (g, h * k) - f (g, h)
  + ρ g (f (h, k))} ⟨0, by continuity⟩ fun _ ⟨_, _⟩ _ ⟨_, _⟩ _ _ ↦
  ⟨by fun_prop, by intros; simp [*]; module⟩
```

## `B2`

> The 2-coboundaries of ρ: functions (g,h) ↦ ρ(g)c(h) − c(gh) + c(g) on G × G with c: G → M
> continuous.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 35)**

```lean
def B2 := ofLinearComb (R := R) {f : G × G → M | ∃ c, Continuous c ∧ ∀ g h, f (g, h) = ρ g (c h) -
  c (g * h) + c g} ⟨0, 0, by continuity⟩ fun _ ⟨c, _, _⟩ _ ⟨d, _, _⟩ a b ↦
  ⟨a • c + b • d, by fun_prop, by intros; simp [*]; module⟩
```

## `H2`

> Continuous cohomology H²(G,M): continuous 2-cocycles of ρ modulo coboundaries of continuous
> 1-cochains.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 41)**

```lean
@[instance_reducible] def H2 := _ ⧸ (B2 ρ).comap (Z2 ρ).subtype deriving AddCommGroup, Module R
```

## `pairMapZ1`

> For a continuous homomorphism φ: H → G and linear u: M → N with uρ(φg) = ρ'(g)u, the
> additive map f ↦ u∘f∘φ from continuous 1-cocycles of ρ to those of ρ'.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 47)**

```lean
abbrev pairMapZ1 : Z1 ρ →+ Z1 ρ' := ⟨⟨fun f ↦ ⟨(u <| f.1 <| φ.1 ·), f.2.imp (by continuity)
  (by aesop)⟩, by bound⟩, by bound⟩
```

## `pairMapH2`

> The linear map H²(G,M) → H²(H,N) induced by a compatible pair: continuous φ: H → G and
> continuous φ-equivariant linear u: M → N.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 52)**

```lean
def pairMapH2 : H2 ρ →ₗ[R] H2 ρ' := mapQ _ _ ⟨⟨fun f ↦ ⟨(u <| f.1 <| ·.map φ φ), f.2.imp (by
  fun_prop) (by aesop)⟩, by bound⟩, by bound⟩ fun f ⟨c, _, _⟩ ↦ ⟨u ∘ c ∘ φ, by fun_prop, by aesop⟩
```

## `actionRep`

> The R-linear representation of a monoid G on M obtained from a homomorphism χ : G → S into a
> monoid S acting R-linearly on M: g acts as χ(g).

**Abbreviation**

Given parameter $M$, $M$ is an additive commutative monoid, an instance of $\mathord{\text{Module}}\left(R, M\right)$ is available, parameter $G$, $S$, $G$ is a monoid, $S$ is a monoid, an instance of $\mathord{\text{DistribMulAction}}\left(S, M\right)$ is available, an instance of $\mathord{\text{SMulCommClass}}\left(S, R, M\right)$ is available, parameter of type $G \mathbin{\text{→*}} S$ $\chi$, define $\mathord{\text{actionRep}}\left(M, G, S, \chi\right)$ as $\mathord{\text{toModuleEnd}}\,\ldots.\mathord{\text{comp}}\left(\chi\right)$ with values of type $\mathord{\text{Representation}}\left(R, G, M\right)$.

$$
\mathord{\text{actionRep}}\left(M, G, S, \chi\right) = \mathord{\text{toModuleEnd}}\,\ldots.\mathord{\text{comp}}\left(\chi\right)
$$

**Lean declaration (line 58)**

```lean
abbrev actionRep M [AddCommMonoid M] [Module R M] {G S} [Monoid G] [Monoid S] [DistribMulAction S M]
  [SMulCommClass S R M] (χ : G →* S) : Representation R G M := (toModuleEnd ..).comp χ
```

## `charRep`

> For an R-module M and a character χ: G → R^×, the representation of G on M in which g acts
> as the scalar χ(g).

**Definition**

Given parameter $M$, an instance of $\mathord{\text{AddCommGroup}}\left(M\right)$ is available, an instance of $\mathord{\text{Module}}\left(R, M\right)$ is available, parameter of type $G \mathbin{\text{→*}} \mathord{\text{Rˣ}}$ $\chi$, define $\mathord{\text{charRep}}\left(M, \chi\right)$ as $\mathord{\text{actionRep}}\left(R, M, \mathord{\text{Units.coeHom}}\left(R\right).\mathord{\text{comp}}\left(\chi\right)\right)$.

$$
\mathord{\text{charRep}}\left(M, \chi\right) = \mathord{\text{actionRep}}\left(R, M, \mathord{\text{Units.coeHom}}\left(R\right).\mathord{\text{comp}}\left(\chi\right)\right)
$$

**Lean declaration (line 63)**

```lean
def charRep M [AddCommGroup M] [Module R M] (χ : G →* Rˣ) := actionRep R M ((Units.coeHom R).comp χ)
```

## Lean context

```lean
noncomputable section

open Submodule DistribMulAction

variable {R G M H N} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M) [Group H] [TopologicalSpace
  H] [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N] {ρ' : Representation R
  H N} (φ : H →ₜ* G) (u : M →ₗ[R] N) (h : ∀ g m, u (ρ (φ g) m) = ρ' g (u m) := by bound)

variable {ρ}

variable (R) in
```
