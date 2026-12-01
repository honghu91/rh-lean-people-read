# Mathematical notes on `Defs.lean`

Source file `src/Lib/PadicHodge/Crystalline/Defs.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
> (known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> This file: Definitions: (potentially) crystalline, Hodge–Tate jumps, Weil pairs, linear Frobenius,
> crystalline cocycles.

## `OverGp`

> A group Γ together with a homomorphism j from Γ to G_p = Gal(Q̄_p over Q_p) whose image is
> open.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 16)**

```lean
class OverGp Γ (p : outParam ℕ) [Fact p.Prime] [Group Γ] where
  (toGp : Γ →* Gp p) isOpen_range : Fact (IsOpen (SetLike.coe toGp.range))
```

## `GroupOverGp`

> A group G with a homomorphism j onto an open subgroup of G_p = Gal(Q̄_p over Q_p), bundled
> as one object.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 21)**

```lean
class GroupOverGp (p : outParam ℕ) [Fact p.Prime] where (G) [group : Group G] [overGp : OverGp G p]
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeSort}}\left(\mathord{\text{GroupOverGp}}\left(p\right), \mathord{\text{Type}}\right)$.

$$
\mathord{\text{CoeSort}}\left(\mathord{\text{GroupOverGp}}\left(p\right), \mathord{\text{Type}}\right)
$$

**Lean declaration (line 32)**

```lean
instance : CoeSort (GroupOverGp p) Type
```

## `tensorAction`

> For m acting on a ring B and an endomorphism f of T, the Z_p-linear endomorphism b⊗x ↦
> (mb)⊗f(x) of B⊗T, the tensor product taken over Z_p.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 36)**

```lean
def tensorAction {M} [Monoid M] [MulSemiringAction M B] [SMulCommClass M ℤ_[p] B] (m : M) (f :
  End R T) : End ℤ_[p] (B ⊗[ℤ_[p]] T) := map (toLinearMap _ _ m) f
```

## `fixedPeriods`

> For a filter F on Γ, the set of elements of B⊗T (over Z_p) fixed by j(g)⊗ρ(g) for F-almost
> all g.

**Definition**

Given an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), B\right)$ is available, an instance of $\mathord{\text{SMulCommClass}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℤ\_}}\left[p\right], B\right)$ is available, parameter $F$, define $\mathord{\text{fixedPeriods}}\left(F\right)$ as $\left\{ x \;\middle|\; \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, F,\quad \mathord{\text{tensorAction}}\left(B, \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), x\right) = x \right\}$.

$$
\mathord{\text{fixedPeriods}}\left(F\right) = \left\{ x \;\middle|\; \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, F,\quad \mathord{\text{tensorAction}}\left(B, \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), x\right) = x \right\}
$$

**Lean declaration (line 41)**

```lean
def fixedPeriods [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] F :=
  {x | ∀ᶠ g in F, tensorAction B (toGp g) (ρ g) x = x}
```

## `IsAdmissible`

> For a representation T and a filter F on Γ, the property that elements of B⊗T fixed by
> F-almost all g span B⊗T over B.

**Definition of the proposition**

For any parameter $F$, $\mathord{\text{Submodule.span}}\left(\mathord{\text{Bcris}}, \mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, F, \\
\mathord{\text{Submodule.span}}\left(\mathord{\text{Bcris}}, \mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)\right) = \top
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
def IsAdmissible F := Submodule.span Bcris (fixedPeriods ρ Bcris F) = ⊤
```

## `IsCrystalline`

> T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over B.

**Abbreviation**

define $\mathord{\text{IsCrystalline}}$ as $\mathord{\text{IsAdmissible}}\left(\rho, \top\right)$.

$$
\mathord{\text{IsCrystalline}} = \mathord{\text{IsAdmissible}}\left(\rho, \top\right)
$$

**Lean declaration (line 49)**

```lean
abbrev IsCrystalline := IsAdmissible ρ ⊤
```

## `crysCocycles`

> Z_f(T), the R-module of maps c: Γ → T such that some y in B⊗T has 1⊗c(g) = gy − y for all g;
> for T free over Z_p, the crystalline cocycles.

This declaration is shown in the original Lean. Expected }, found ⊗.

**Lean declaration (line 53)**

```lean
def crysCocycles : Submodule R (Γ → T) :=
  ⟨⟨⟨{c | ∃ y, ∀ g, 1 ⊗ₜ c g = tensorAction Bcris (toGp g) (ρ g) y - y}, fun ⟨y, _⟩ ↦
  .imp' (y + ·) (by simp [tmul_add]; grind)⟩, 0, by simp⟩, fun a _ ⟨y, e⟩ ↦ ⟨y.map 1 (a • .id),
  (congr(map 1 (a • .id) $(e ·)).trans (by simp [tensorAction, map_map, LinearMap.comp]))⟩⟩
```

## `IsWeilPair`

> (s, m) is a Weil pair: s in G_p acts on the residue field of the integers of Q̄_p as x ↦
> x^(1/p^m); m = 0 means inertia.

**Definition**

Given parameter of type $\mathord{\text{Gp}}\left(p\right)$ $s$, parameter $m$, define $\mathord{\text{IsWeilPair}}\left(s, m\right)$ as $\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), p^{m}, s^{-1}\right)$.

$$
\mathord{\text{IsWeilPair}}\left(s, m\right) = \mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), p^{m}, s^{-1}\right)
$$

**Lean declaration (line 60)**

```lean
def IsWeilPair (s : Gp p) m := IsFrob (intQpBar p) (p ^ m) s⁻¹
```

## `isWeilPair_zero_iff`

> For s in G_p, (s, 0) is a Weil pair if and only if s lies in the inertia group of the
> valuation ring of Q̄_p.

**Lemma**

For any parameter $s$, $\mathord{\text{IsWeilPair}}\left(s, 0\right)$ holds if and only if $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right)$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{IsWeilPair}}\left(s, 0\right) \iff s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma isWeilPair_zero_iff {s} : IsWeilPair s 0 ↔ s ∈ inertiaGroup _ (intQpBar p)
```

## `χ`

> The p-adic cyclotomic character of Γ: the cyclotomic character of G_p composed with j.

**Abbreviation**

define $\chi$ as $\mathord{\text{cyclotomicGp.comp}}\left(\mathord{\text{𝒥.toGp}}\right)$.

$$
\chi = \mathord{\text{cyclotomicGp.comp}}\left(\mathord{\text{𝒥.toGp}}\right)
$$

**Lean declaration (line 68)**

```lean
abbrev χ := cyclotomicGp.comp 𝒥.toGp
```

## `Dpcris`

> D_pcris(T): the Z_p-submodule of B⊗T of elements fixed by j(g)⊗ρ(g) for all g with j(g) in
> some neighbourhood of 1 in G_p.

**Abbreviation**

define $\mathord{\text{Dpcris}}$ as $\mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, \mathord{\text{nearOne}}\left(\Gamma\right)\right)$.

$$
\mathord{\text{Dpcris}} = \mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, \mathord{\text{nearOne}}\left(\Gamma\right)\right)
$$

**Lean declaration (line 77)**

```lean
abbrev Dpcris := fixedPeriods ρ Bcris (nearOne Γ)
```

## `IsPotCrys`

> T is potentially crystalline: the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T
> over B.

**Abbreviation**

define $\mathord{\text{IsPotCrys}}$ as $\mathord{\text{IsAdmissible}}\left(\rho, \mathord{\text{nearOne}}\left(\Gamma\right)\right)$.

$$
\mathord{\text{IsPotCrys}} = \mathord{\text{IsAdmissible}}\left(\rho, \mathord{\text{nearOne}}\left(\Gamma\right)\right)
$$

**Lean declaration (line 81)**

```lean
abbrev IsPotCrys := IsAdmissible ρ (nearOne Γ)
```

## `HasHodgeTateWeight`

> The element y of C_p⊗T (tensor product over Z_p) has Hodge–Tate weight u: (j(g)⊗ρ(g))y =
> χ(j(g))^(−u)·y for all g in Γ, with χ the p-adic cyclotomic character.

**Definition of the proposition**

For any parameter $y$, For any parameter $g$, $\mathord{\text{tensorAction}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), y\right)$ equals $\left(\mathord{\text{cyclotomicGp}}\left(\mathord{\text{toGp}}\left(g\right)\right)^{-u}\right).1 \cdot y$.

$$
\begin{gathered}
\forall\, y, \\
\forall\, g, \\
\mathord{\text{tensorAction}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), y\right) = \left(\mathord{\text{cyclotomicGp}}\left(\mathord{\text{toGp}}\left(g\right)\right)^{-u}\right).1 \cdot y
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
def HasHodgeTateWeight y := ∀ g, tensorAction ℂ_[p] (toGp g) (ρ g) y =
  (cyclotomicGp (toGp g) ^ (-u)).1 • y
```

## `hodgeTateMaps`

> For γ from R to C_p and integer u, the Q̄_p-space of γ-semilinear f: T→C_p with, for each x,
> f(gx) = χ(g)^(−u)·g f(x) for g near 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 90)**

```lean
def hodgeTateMaps : Submodule (PadicAlgCl p) (T →ₛₗ[toRingHom γ] ℂ_[p]) :=
  ⟨⟨⟨{f | ∀ x, ∀ᶠ g in _, f (ρ g x) = (χ g ^ (-u)).1 • toGp g • f x}, fun h k x ↦
  (h x).mp ((k x).mp (by simp_all))⟩, by simp⟩, fun c _ h x ↦ (h x).mp
  ((eventually_nearOne_apply_eq Γ c).mp (by simp_all [Algebra.smul_def c, ← PadicComplex.coe_eq]))⟩
```

## `jump`

> The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero if infinite)
> of the space `hodgeTateMaps`.

**Definition**

define $\mathord{\text{jump}}$ as $\mathord{\text{finrank}}\left(\mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)\right)$.

$$
\mathord{\text{jump}} = \mathord{\text{finrank}}\left(\mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)\right)
$$

**Lean declaration (line 97)**

```lean
def jump := finrank (PadicAlgCl p) (hodgeTateMaps ρ γ u)
```

## `HasJumps`

> The property of a multiset J of integers that for every integer u the multiplicity of the
> jump u of T at γ equals its count in J.

**Definition of the proposition**

For any parameter $J$, For any parameter $u$, $\mathord{\text{jump}}\left(\rho, \gamma, u\right)$ equals $\mathord{\text{Multiset.count}}\left(u, J\right)$.

$$
\begin{gathered}
\forall\, J, \\
\forall\, u, \\
\mathord{\text{jump}}\left(\rho, \gamma, u\right) = \mathord{\text{Multiset.count}}\left(u, J\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
def HasJumps J := ∀ u, jump ρ γ u = Multiset.count u J
```

## `linearFrob`

> β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m j(s) ⊗ ρ(s) on D_pcris(T),
> if one exists (arbitrary otherwise).

**Definition**

define $\mathord{\text{linearFrob}}$ as $\mathord{\text{Classical.epsilon}}\left(\beta : \mathord{\text{End}}\left(\mathord{\text{Bcris}}, \mathord{\text{\_}}\right) \mapsto \forall\, d,\quad d \in \mathord{\text{Dpcris}}\left(\rho\right) \Longrightarrow \beta\left(d\right) = \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \left(\left\langle \mathord{\text{.ofAdd}}\left(m\right), \mathord{\text{toGp}}\left(s\right) \right\rangle : \mathord{\text{FrobGal}}\right), \rho\left(s\right), d\right)\right)$.

$$
\mathord{\text{linearFrob}} = \mathord{\text{Classical.epsilon}}\left(\beta : \mathord{\text{End}}\left(\mathord{\text{Bcris}}, \mathord{\text{\_}}\right) \mapsto \forall\, d,\quad d \in \mathord{\text{Dpcris}}\left(\rho\right) \Longrightarrow \beta\left(d\right) = \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \left(\left\langle \mathord{\text{.ofAdd}}\left(m\right), \mathord{\text{toGp}}\left(s\right) \right\rangle : \mathord{\text{FrobGal}}\right), \rho\left(s\right), d\right)\right)
$$

**Lean declaration (line 105)**

```lean
def linearFrob := Classical.epsilon fun β : End Bcris _ ↦ ∀ d ∈ Dpcris ρ,
  β d = tensorAction _ (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d
```

## `IsKilledBy`

> The polynomial P over R kills (s, m): T is potentially crystalline and P(β_{s,m}) = 0 on
> B⊗T, the coefficients acting through T.

**Definition of the proposition**

For any parameter $P$, $\mathord{\text{IsPotCrys}}\left(\rho\right)$ holds and $\mathord{\text{Polynomial.eval₂}}\left(\mathord{\text{coefEnd}}\left(R, T\right), \mathord{\text{linearFrob}}\left(\rho, s, m\right), P\right)$ equals $0$.

$$
\begin{gathered}
\forall\, P, \\
\mathord{\text{IsPotCrys}}\left(\rho\right) \land \mathord{\text{Polynomial.eval₂}}\left(\mathord{\text{coefEnd}}\left(R, T\right), \mathord{\text{linearFrob}}\left(\rho, s, m\right), P\right) = 0
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
def IsKilledBy P := IsPotCrys ρ ∧ Polynomial.eval₂ (coefEnd R T) (linearFrob ρ s m) P = 0
```

## `matrixRep`

> For a homomorphism r from Γ to GL_n(R), the representation on R^n in which g acts by
> multiplying column vectors by r(g).

**Abbreviation**

Given parameter $n$, $n$ is a finite type, parameter of type $\Gamma \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, R\right)$ $r$, define $\mathord{\text{matrixRep}}\left(n, r\right)$ as $\mathord{\text{actionRep}}\left(R, n \to R, \mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(r\right)\right)$.

$$
\mathord{\text{matrixRep}}\left(n, r\right) = \mathord{\text{actionRep}}\left(R, n \to R, \mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(r\right)\right)
$$

**Lean declaration (line 117)**

```lean
abbrev matrixRep {n} [Fintype n] (r : Γ →* GL n R) := actionRep R (n → R) ((Units.coeHom _).comp r)
```

## Lean context

```lean
noncomputable section

open TensorProduct Module DistribSMul RingHomClass

attribute [instance_reducible] GroupOverGp.group GroupOverGp.overGp

attribute [instance] OverGp.isOpen_range GroupOverGp.group GroupOverGp.overGp

variable {p} [ThePrime p] {Γ R T} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra
  ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p] (ρ : Representation R Γ T)
  (B) [CommRing B] [Algebra ℤ_[p] B] (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) (s m)

variable (Γ) in def nearOne := (nhds 1).comap 𝒥.toGp

variable (Γ) in lemma eventually_nearOne_apply_eq c : ∀ᶠ g in nearOne Γ, toGp g c = c :=
  ⟨_, (isLocallyConstant_smul c {c}).mem_nhds rfl, .rfl⟩

variable (R T) in def coefEnd :=
  toRingHom ((End.baseChangeHom ℤ_[p] Bcris T).comp (Algebra.lsmul (A := R) ..))
```
