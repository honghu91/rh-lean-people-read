# Mathematical notes on `DiscreteUnits.lean`

Source file `src/Lib/ClassField/GaloisCohomology/DiscreteUnits.lean`

Declarations identified: 37.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
> quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
> Lib.ClassField.GreenbergWiles.GreenbergWilesBound).
> 
> This file: Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros.
> Discrete modules with continuous action, restriction, exact sequences, functions on finite sets.
> Counting in exact sequences; left exactness of continuous 1-cocycles. Trivialised cocycles:
> extension from orbit representatives, corestriction, submultiplicative count in exact sequences.
> Additive notation for the multiplicative group of the algebraic closure.

## `exists_primitive_relation`

> Let ℓ be prime, r > 0, Y a finite abelian group, p: Y → (ℤ/ℓ^r)^ι additive, t: Fin k → ι,
> and #Y[ℓ]·ℓ^{k+1} ≤ ℓ^{|ι|}. Then some vector n with a unit entry vanishes at all t(j) and
> is orthogonal to p(Y).

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 23)**

```lean
lemma exists_primitive_relation {Y ι} [Fact ℓ.Prime] [AddCommGroup Y] [Fintype ι] (p : Y →+ ι →
  ZMod (ℓ ^ r)) (t :
  Fin k → ι) (hr : 0 < r) (h : .card (Submodule.torsionBy ℕ Y ℓ) * ℓ ^ (k + 1) ≤ ℓ ^ Fintype.card
  ι) : Finite Y → ∃ n, (∀ x, p x ⬝ᵥ n = 0) ∧ (∀ j, n (t j) = 0) ∧ ∃ i, IsUnit (n i) := by
  by_contra! ⟨_, H⟩
  have := (index_map_eq (.pi ⊤ fun _ ↦ range (ℓ • .id _)) (mk' (fun n ↦ (mk' (p · ⬝ᵥ n) (by simp), n
    ∘ t)) (by aesop)).rangeRestrict_surjective fun n e i _ ↦ ((@isUnit_natCast_iff_not_dvd_pow ℓ _
    (n i).val Fact.out hr).not_left.1 (by simp [H n (congr($e.1.1 ·))
    (congr($e.1.2 ·))])).natCast.imp (by aesop)).ge.trans ((index_antitone (by
    rintro _ ⟨⟨_, n, ⟨⟩⟩, ⟨⟩⟩; use ℓ • n, by tauto, map_nsmul ..)).trans (index_range (f := ℓ • .id
    _).trans_le (Nat.card_le_card_of_injective (fun x ↦
    ((ofZMod _).comp (QuotientAddGroup.lift (range (ℓ • .id _))
    x.1.1.1 (by simpa [LE.le] using (congr($(x.2).1.1 ·)))), fun j ↦ (⟨_, congr($(x.2).1.2 j)⟩ : ker
    (ℓ • .id _)))) fun x y e ↦ by ext z; exacts [ofZMod_injective congr($e.1 z), congr($e.2 z)])))
  erw [index_pi, index_range, Nat.card_prod, Nat.card_fun,
    IsAddCyclic.card_nsmulAddMonoidHom_ker] at *
  exact (h.trans (by simpa [Nat.gcd_eq_right, hr.ne', ← index_eq_card, index_range])).not_gt
    (mul_lt_mul_of_pos_left (Nat.pow_lt_pow_succ Fact.out) Nat.card_pos)
```

## `DiscreteModule`

> A discrete Γ-module over R: an R-module with the discrete topology and a continuous R-linear
> action of the topological group Γ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 44)**

```lean
structure DiscreteModule where of ::
  {V : Type}
  [addCommGroup : AddCommGroup V]
  [moduleR : Module R V]
  [topologicalSpace : TopologicalSpace V]
  [discrete : DiscreteTopology V]
  ρ : Representation R Γ V
  continuous : Continuous (ρ · ·).uncurry := by
    simp [continuous_prod_of_discrete_right, LinearMap.pi, LinearMap.restrict_apply]; fun_prop
```

## `subgroupIncl`

> The inclusion of a subgroup U in G, as a continuous homomorphism.

**Definition**

Given an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available, parameter of type $\mathord{\text{Subgroup}}\left(G\right)$ $U$, define $\mathord{\text{subgroupIncl}}\left(U\right)$ as $\mathord{\text{ContinuousMonoidHom.mk}}\left(\mathord{\text{U.subtype}}\right)$.

$$
\mathord{\text{subgroupIncl}}\left(U\right) = \mathord{\text{ContinuousMonoidHom.mk}}\left(\mathord{\text{U.subtype}}\right)
$$

**Lean declaration (line 58)**

```lean
def subgroupIncl [TopologicalSpace G] (U : Subgroup G) := ContinuousMonoidHom.mk U.subtype
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeSort}}\left(\mathord{\text{DiscreteModule}}\left(R, \Gamma\right), \mathord{\text{Type}}\right)$.

$$
\mathord{\text{CoeSort}}\left(\mathord{\text{DiscreteModule}}\left(R, \Gamma\right), \mathord{\text{Type}}\right)
$$

**Lean declaration (line 67)**

```lean
instance : CoeSort (DiscreteModule R Γ) Type
```

## `Hom`

> For discrete Γ-modules M and A over R, the R-linear maps M → A commuting with the action of
> Γ.

**Abbreviation**

define $\mathord{\text{Hom}}$ as $\mathord{\text{M.ρ.IntertwiningMap}}\left(\mathord{\text{A.ρ}}\right)$.

$$
\mathord{\text{Hom}} = \mathord{\text{M.ρ.IntertwiningMap}}\left(\mathord{\text{A.ρ}}\right)
$$

**Lean declaration (line 71)**

```lean
abbrev Hom := M.ρ.IntertwiningMap A.ρ
```

## `coboundary`

> The linear map from a discrete Γ-module A to its continuous 1-cocycles sending m to g ↦ gm −
> m.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 75)**

```lean
abbrev coboundary := (d0 A.ρ).codRestrict (Z1 A.ρ) (by simp [Z1, LinearMap.pi]; fun_prop)
```

## `H0`

> The R-submodule of elements of a discrete Γ-module A fixed by all of Γ.

**Abbreviation**

define $\mathord{\text{H0}}$ as $\mathord{\text{A.ρ.invariants}}$.

$$
\mathord{\text{H0}} = \mathord{\text{A.ρ.invariants}}
$$

**Lean declaration (line 78)**

```lean
noncomputable abbrev H0 := A.ρ.invariants
```

## `H2`

> The continuous cohomology H²(Γ,A) of a discrete Γ-module A.

**Abbreviation**

define $\mathord{\text{H2}}$ as $\mathord{\text{\_root\_.H2}}\left(\mathord{\text{A.ρ}}\right)$.

$$
\mathord{\text{H2}} = \mathord{\text{\_root\_.H2}}\left(\mathord{\text{A.ρ}}\right)
$$

**Lean declaration (line 81)**

```lean
abbrev H2 := _root_.H2 A.ρ
```

## `restrictAlong`

> For a continuous homomorphism φ: G → Γ, the discrete Γ-module A viewed as a discrete
> G-module through φ.

**Abbreviation**

Given parameter $G$, $G$ is a group, an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available, parameter of type $\mathord{\text{DiscreteModule}}\left(R, \Gamma\right)$ $A$, parameter of type $G \to \mathord{\text{ₜ}} \cdot \Gamma$ $\varphi$, define $\mathord{\text{restrictAlong}}\left(G, A, \varphi\right)$ as $\mathord{\text{of}}\left(\mathord{\text{A.ρ.comp}}\left(\mathord{\text{φ.1}}\right)\right)$.

$$
\mathord{\text{restrictAlong}}\left(G, A, \varphi\right) = \mathord{\text{of}}\left(\mathord{\text{A.ρ.comp}}\left(\mathord{\text{φ.1}}\right)\right)
$$

**Lean declaration (line 85)**

```lean
abbrev restrictAlong {G} [Group G] [TopologicalSpace G] (A : DiscreteModule R Γ) (φ : G →ₜ* Γ) :=
  of (A.ρ.comp φ.1)
```

## `restrictTo`

> For a subgroup U of Γ, the discrete Γ-module A viewed as a discrete U-module.

**Abbreviation**

define $\mathord{\text{restrictTo}}$ as $\mathord{\text{A.restrictAlong}}\left(\mathord{\text{subgroupIncl}}\left(U\right)\right)$.

$$
\mathord{\text{restrictTo}} = \mathord{\text{A.restrictAlong}}\left(\mathord{\text{subgroupIncl}}\left(U\right)\right)
$$

**Lean declaration (line 91)**

```lean
abbrev restrictTo := A.restrictAlong (subgroupIncl U)
```

## `resH2`

> For a subgroup U of Γ, the restriction map H²(Γ, A) → H²(U, A).

**Abbreviation**

define $\mathord{\text{resH2}}$ as $\mathord{\text{pairMapH2}}\left(\mathord{\text{subgroupIncl}}\left(U\right), \mathord{\text{.id}}\right)$ with values of type $\mathord{\text{A.H2}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{A.restrictTo}}\left(U\right).\mathord{\text{H2}}$.

$$
\mathord{\text{resH2}} = \mathord{\text{pairMapH2}}\left(\mathord{\text{subgroupIncl}}\left(U\right), \mathord{\text{.id}}\right)
$$

**Lean declaration (line 94)**

```lean
abbrev resH2 : A.H2 →ₗ[R] (A.restrictTo U).H2 := pairMapH2 (subgroupIncl U) .id
```

## `Hom.mapH2`

> The linear map H²(Γ,M) → H²(Γ,N) induced by composing cocycles with a Γ-equivariant linear
> map M → N.

**Abbreviation**

Given parameter of type $\mathord{\text{M.Hom}}\left(N\right)$ $\iota$, define $\mathord{\text{Hom.mapH2}}\left(\iota\right)$ as $\mathord{\text{pairMapH2}}\left(\mathord{\text{.id}}\left(\Gamma\right), \mathord{\text{\_}}, \mathord{\text{ι.isIntertwining}}\right)$.

$$
\mathord{\text{Hom.mapH2}}\left(\iota\right) = \mathord{\text{pairMapH2}}\left(\mathord{\text{.id}}\left(\Gamma\right), \mathord{\text{\_}}, \mathord{\text{ι.isIntertwining}}\right)
$$

**Lean declaration (line 98)**

```lean
abbrev Hom.mapH2 (ι : M.Hom N) := pairMapH2 (.id Γ) _ ι.isIntertwining
```

## `IsShortExact`

> Property of equivariant maps ι: M → N, π: N → P: ι is injective, π is surjective, and the
> kernel of π is the image of ι.

**Definition of the proposition**

For any parameter of type $\mathord{\text{M.Hom}}\left(N\right)$ $\iota$, parameter of type $\mathord{\text{N.Hom}}\left(P\right)$ $\pi$, $\Uparrow \iota.\mathord{\text{Injective}}$ holds and ($\Uparrow \iota.\mathord{\text{Exact}}\left(\pi\right)$ holds and $\Uparrow \pi.\mathord{\text{Surjective}}$ holds).

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{M.Hom}}\left(N\right),\; \pi : \mathord{\text{N.Hom}}\left(P\right), \\
\Uparrow \iota.\mathord{\text{Injective}} \land \Uparrow \iota.\mathord{\text{Exact}}\left(\pi\right) \land \Uparrow \pi.\mathord{\text{Surjective}}
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
def IsShortExact (ι : M.Hom N) (π : N.Hom P) := (⇑ι).Injective ∧ (⇑ι).Exact π ∧ (⇑π).Surjective
```

## `IsShortExact.restrictAlong`

**Lemma**

For any parameter $G$, parameter of type $\mathord{\text{M.Hom}}\left(N\right)$ $\iota$, parameter of type $\mathord{\text{N.Hom}}\left(P\right)$ $\pi$, parameter of type $G \to \mathord{\text{ₜ}} \cdot \Gamma$ $\varphi$, assuming $G$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available, if $\mathord{\text{IsShortExact}}\left(\iota, \pi\right)$ holds, then $\mathord{\text{M.restrictAlong}}\left(\varphi\right).\mathord{\text{IsShortExact}}\left(\left(N := \mathord{\text{N.restrictAlong}}\left(\varphi\right)\right), \left(P := \mathord{\text{P.restrictAlong}}\left(\varphi\right)\right), \left\langle \mathord{\text{\_}}, \left(\mathord{\text{ι.2}} \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right) \right\rangle, \left\langle \mathord{\text{\_}}, \left(\mathord{\text{π.2}} \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right) \right\rangle\right)$ holds.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \iota : \mathord{\text{M.Hom}}\left(N\right),\; \pi : \mathord{\text{N.Hom}}\left(P\right),\; \varphi : G \to \mathord{\text{ₜ}} \cdot \Gamma, \\
\mathord{\text{IsShortExact}}\left(\iota, \pi\right)\;\Longrightarrow \\
\mathord{\text{M.restrictAlong}}\left(\varphi\right).\mathord{\text{IsShortExact}}\left(\left(N := \mathord{\text{N.restrictAlong}}\left(\varphi\right)\right), \left(P := \mathord{\text{P.restrictAlong}}\left(\varphi\right)\right), \left\langle \mathord{\text{\_}}, \left(\mathord{\text{ι.2}} \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right) \right\rangle, \left\langle \mathord{\text{\_}}, \left(\mathord{\text{π.2}} \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right) \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma IsShortExact.restrictAlong {G} [Group G] [TopologicalSpace G] {ι : M.Hom N} {π : N.Hom P} (φ :
  G →ₜ* Γ) : IsShortExact ι π → (M.restrictAlong φ).IsShortExact (N := N.restrictAlong φ) (P :=
  P.restrictAlong φ) ⟨_, (ι.2 <| φ ·)⟩ ⟨_, (π.2 <| φ ·)⟩
```

## `submodule`

> A Γ-stable R-submodule W of a discrete Γ-module A, as a discrete Γ-module with the
> restricted action.

**Abbreviation**

Given parameter $W$, $h$, define $\mathord{\text{submodule}}\left(W, h\right)$ as $\mathord{\text{of}}\left(\mathord{\text{A.ρ.subrepresentation}}\left(W, h\right)\right)$.

$$
\mathord{\text{submodule}}\left(W, h\right) = \mathord{\text{of}}\left(\mathord{\text{A.ρ.subrepresentation}}\left(W, h\right)\right)
$$

**Lean declaration (line 110)**

```lean
abbrev submodule W h := of (A.ρ.subrepresentation W h)
```

## `isShortExact_submodule`

This declaration is shown in the original Lean. Expected ,, found ▸.

**Lean declaration (line 112)**

```lean
lemma isShortExact_submodule W h : (A.submodule W h).IsShortExact (P := of (A.ρ.quotient W h)
  ((IsOpenQuotientMap.id.prodMap W.isOpenQuotientMap_mkQ).continuous_comp_iff.1
  (W.mkQL.2.comp A.continuous)) (discrete := ⟨A.discrete.1 ▸
  rfl⟩)) ⟨W.subtype, by aesop⟩ ⟨W.mkQ, by aesop⟩ := ⟨by simp, by aesop_cat, Quot.exists_rep⟩
```

## `funModule`

> For a subgroup U with Γ/U finite and discrete, the discrete Γ-module of functions f: Γ/U → A
> with action (gf)(x) = g·f(g⁻¹x).

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 121)**

```lean
abbrev funModule := of ⟨⟨fun g ↦ .pi fun x : Γ ⧸ U ↦
  A.ρ g ∘ₗ .proj (g⁻¹ • x), by aesop⟩, by aesop (add simp mul_smul)⟩
```

## `const`

> The Γ-equivariant linear map from A to the A-valued functions on Γ/U sending an element to
> the constant function with that value.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 126)**

```lean
def const : A.Hom (A.funModule U) := ⟨.const, by tauto⟩
```

## `sum`

> The Γ-equivariant linear map from the A-valued functions on the finite set Γ/U to A sending
> f to the sum of its values.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 131)**

```lean
noncomputable def sum : (A.funModule U).Hom A :=
    ⟨∑ x, .proj x, by simp [DFunLike.ext_iff, ← map_sum, (MulAction.bijective _).sum_comp]⟩
```

## `Hom.mapZ1`

> For a morphism ι: M → N of Γ-modules, the map on continuous 1-cocycles Z¹(M) → Z¹(N) given
> by composing with ι.

**Abbreviation**

Given parameter of type $\mathord{\text{M.Hom}}\left(N\right)$ $\iota$, define $\mathord{\text{Hom.mapZ1}}\left(\iota\right)$ as $\mathord{\text{pairMapZ1}}\left(\mathord{\text{.id}}\left(\Gamma\right), \mathord{\text{\_}}, \mathord{\text{ι.isIntertwining}}\right)$.

$$
\mathord{\text{Hom.mapZ1}}\left(\iota\right) = \mathord{\text{pairMapZ1}}\left(\mathord{\text{.id}}\left(\Gamma\right), \mathord{\text{\_}}, \mathord{\text{ι.isIntertwining}}\right)
$$

**Lean declaration (line 136)**

```lean
abbrev Hom.mapZ1 (ι : M.Hom N) := pairMapZ1 (.id Γ) _ ι.isIntertwining
```

## `card_eq_mul_of_exact`

**Lemma**

For any parameter $A$, $B$, $C$, parameter of type $A \mathbin{\text{→+}} B$ $f$, parameter of type $B \mathbin{\text{→+}} C$ $g$, parameter of type $\mathord{\text{Injective}}\left(f\right)$ $i$, parameter of type $\mathord{\text{Exact}}\left(f, g\right)$ $h$, parameter $W$, assuming an instance of $\mathord{\text{AddGroup}}\left(A\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(B\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(C\right)$ is available, $\mathord{\text{.card}}\left(W\right)$ equals $\mathord{\text{Nat.card}}\left(\mathord{\text{comap}}\left(f, W\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{map}}\left(g, W\right)\right)$.

$$
\begin{gathered}
\forall\, A, B, C,\; \left[\mathord{\text{AddGroup}}\left(A\right)\right],\; \left[\mathord{\text{AddGroup}}\left(B\right)\right],\; \left[\mathord{\text{AddGroup}}\left(C\right)\right],\; f : A \mathbin{\text{→+}} B,\; g : B \mathbin{\text{→+}} C,\; i : \mathord{\text{Injective}}\left(f\right),\; h : \mathord{\text{Exact}}\left(f, g\right),\; W, \\
\mathord{\text{.card}}\left(W\right) = \mathord{\text{Nat.card}}\left(\mathord{\text{comap}}\left(f, W\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{map}}\left(g, W\right)\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma card_eq_mul_of_exact {A B C} [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B) (g : B →+ C)
    (i : Injective f) (h : Exact f g) W : .card W = Nat.card (comap f W) * .card (map g W)
```

## `IsShortExact.card_eq_mul`

**Lemma**

For any parameter of type $\mathord{\text{N.Hom}}\left(P\right)$ $\pi$, parameter $\iota$, parameter of type $\mathord{\text{M.IsShortExact}}\left(\iota, \pi\right)$ $h$, $\mathord{\text{Nat.card}}\left(N\right)$ equals $\mathord{\text{.card}}\left(M\right) \cdot \mathord{\text{.card}}\left(P\right)$.

$$
\begin{gathered}
\forall\, \pi : \mathord{\text{N.Hom}}\left(P\right),\; \iota,\; h : \mathord{\text{M.IsShortExact}}\left(\iota, \pi\right), \\
\mathord{\text{Nat.card}}\left(N\right) = \mathord{\text{.card}}\left(M\right) \cdot \mathord{\text{.card}}\left(P\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma IsShortExact.card_eq_mul {π : N.Hom P} {ι} (h : M.IsShortExact ι π) : Nat.card N =
  .card M * .card P
```

## `Hom.card_eq_card_comap_mul_card_map`

**Lemma**

For any parameter of type $\mathord{\text{M.Hom}}\left(N\right)$ $\iota$, parameter of type $\mathord{\text{N.Hom}}\left(P\right)$ $\pi$, parameter of type $\mathord{\text{Injective}}\left(\iota\right)$ $h$, parameter of type $\mathord{\text{Exact}}\left(\iota, \pi\right)$ $e$, parameter $W$, $\mathord{\text{.card}}\left(W\right)$ equals $\mathord{\text{Nat.card}}\left(\mathord{\text{comap}}\left(\mathord{\text{ι.mapZ1}}, W\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{map}}\left(\mathord{\text{π.mapZ1}}, W\right)\right)$.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{M.Hom}}\left(N\right),\; \pi : \mathord{\text{N.Hom}}\left(P\right),\; h : \mathord{\text{Injective}}\left(\iota\right),\; e : \mathord{\text{Exact}}\left(\iota, \pi\right),\; W, \\
\mathord{\text{.card}}\left(W\right) = \mathord{\text{Nat.card}}\left(\mathord{\text{comap}}\left(\mathord{\text{ι.mapZ1}}, W\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{map}}\left(\mathord{\text{π.mapZ1}}, W\right)\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma Hom.card_eq_card_comap_mul_card_map (ι : M.Hom N) {π : N.Hom P} (h : Injective ι) (e :
  Exact ι π) W : .card W = Nat.card (comap ι.mapZ1 W) * .card (map π.mapZ1
  W)
```

## `trivialisedCocycles`

> Trivialised cocycles: pairs of f : X → V and continuous z : G → V vanishing on I, with g
> f(g⁻¹x) = f(x) + z(g) for all g, x.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 159)**

```lean
def trivialisedCocycles := ofSub {p : (X → V) × _ | Continuous p.2 ∧ (∀ g x, V.ρ g (p.1 x) = p.1
  (g • x) + p.2 g) ∧ ∀ g ∈ I, p.2 g = 0} ⟨0, by continuity⟩ (by simp_all [Continuous.add]; grind)
```

## `HasFewCocycles`

> The group `DiscreteModule.trivialisedCocycles` of cocycles in V vanishing on I with
> trivialisations at the points of X is finite, of order at most (#V)^k.

**Definition of the proposition**

$\mathord{\text{.card}}\left(\mathord{\text{trivialisedCocycles}}\left(X, I, V\right)\right)$ belongs to $\mathord{\text{Set.Ioc}}\left(0, \mathord{\text{.card}}\left(V\right)^{k}\right)$.

$$
\mathord{\text{.card}}\left(\mathord{\text{trivialisedCocycles}}\left(X, I, V\right)\right) \in \mathord{\text{Set.Ioc}}\left(0, \mathord{\text{.card}}\left(V\right)^{k}\right)
$$

**Lean declaration (line 164)**

```lean
abbrev HasFewCocycles := .card (trivialisedCocycles X I V) ∈ Set.Ioc 0 (.card V ^ k)
```

## `trivialisedCocycles.map`

> For an equivariant map u : A → B, the additive map between the groups
> `DiscreteModule.trivialisedCocycles` of A and B that composes both components of a pair of functions
> with u.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 169)**

```lean
def trivialisedCocycles.map (u : A.Hom B) :
  A.trivialisedCocycles X I →+ B.trivialisedCocycles X I := .mk' (fun p ↦
  ⟨p.1.map (u ∘ ·) (u ∘ ·), p.2.imp (by fun_prop) (by simp_all [← u.isIntertwining])⟩) (by simp)
```

## `trivialisedCocycles.card_eq_of_isShortExact`

**Lemma**

For any parameter of type $\mathord{\text{A.IsShortExact}}\left(\iota, \pi\right)$ $s$, $\mathord{\text{Nat.card}}\left(\mathord{\text{B.trivialisedCocycles}}\left(X, I\right)\right)$ equals $\mathord{\text{.card}}\left(\mathord{\text{A.trivialisedCocycles}}\left(X, I\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{map}}\left(X, I, \pi\right).\mathord{\text{range}}\right)$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{A.IsShortExact}}\left(\iota, \pi\right), \\
\mathord{\text{Nat.card}}\left(\mathord{\text{B.trivialisedCocycles}}\left(X, I\right)\right) = \mathord{\text{.card}}\left(\mathord{\text{A.trivialisedCocycles}}\left(X, I\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{map}}\left(X, I, \pi\right).\mathord{\text{range}}\right)
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma trivialisedCocycles.card_eq_of_isShortExact (s : A.IsShortExact ι π) :
  Nat.card (B.trivialisedCocycles X I) = .card (A.trivialisedCocycles X I) * .card (map X I
  π).range
```

## `trivialisedCocycles.snd_mem_Z1`

**Lemma**

For any parameter $p$, assuming an instance of $\mathord{\text{Nonempty}}\left(X\right)$ is available, if $p$ belongs to $\mathord{\text{C.trivialisedCocycles}}\left(X, I\right)$, then $\mathord{\text{p.2}}$ belongs to $\mathord{\text{Z1}}\left(\mathord{\text{C.ρ}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(X\right)\right],\; p, \\
p \in \mathord{\text{C.trivialisedCocycles}}\left(X, I\right)\;\Longrightarrow \\
\mathord{\text{p.2}} \in \mathord{\text{Z1}}\left(\mathord{\text{C.ρ}}\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma trivialisedCocycles.snd_mem_Z1 [Nonempty X] {p} : p ∈ C.trivialisedCocycles X I → p.2 ∈ Z1
  C.ρ
```

## `trivialisedCocycles.exists_mem_of_orbit_reps`

> Let the x_i represent the G-orbits on X, z be a 1-cocycle vanishing on I, and z(g) = g m_i −
> m_i on the stabiliser of x_i. Then some φ with φ(x_i) = m_i makes (φ, z) a trivialised
> cocycle.

**Lemma**

For any parameter of type $\mathord{\text{DiscreteModule}}\left(R, G\right)$ $V$, parameter $\kappa$, $x$, parameter of type $\mathord{\text{Bijective}}\left(\mathord{\text{Quotient.mk}}\left(\mathord{\text{orbitRel}}\left(G, X\right)\right) \circ x\right)$ $\mathord{\text{hx}}$, parameter $z$, parameter of type $\kappa \to V$ $m$, assuming $z$ belongs to $\mathord{\text{Z1}}\left(\mathord{\text{V.ρ}}\right)$ (denoted by $\mathord{\text{hz}}$) and For any parameter $g$, if $g$ belongs to $I$, then $z\left(g\right)$ equals $0$ (denoted by $\mathord{\text{hI}}$) and For any parameter $i$, $g$, if $g \cdot x\left(i\right)$ equals $x\left(i\right)$, then $z\left(g\right)$ equals $\mathord{\text{V.ρ}}\left(g, m\left(i\right)\right) - m\left(i\right)$ (denoted by $h$), There exists parameter $f$ such that $\left(f, z\right)$ belongs to $\mathord{\text{V.trivialisedCocycles}}\left(X, I\right)$ and (For any parameter $i$, $f\left(x\left(i\right)\right)$ equals $m\left(i\right)$).

$$
\begin{gathered}
\forall\, V : \mathord{\text{DiscreteModule}}\left(R, G\right),\; \kappa, x,\; \mathord{\text{hx}} : \mathord{\text{Bijective}}\left(\mathord{\text{Quotient.mk}}\left(\mathord{\text{orbitRel}}\left(G, X\right)\right) \circ x\right),\; z,\; \mathord{\text{hz}} : z \in \mathord{\text{Z1}}\left(\mathord{\text{V.ρ}}\right),\; \mathord{\text{hI}} : \forall\, g,\quad g \in I \Longrightarrow z\left(g\right) = 0,\; m : \kappa \to V,\; h : \forall\, i, g,\quad g \cdot x\left(i\right) = x\left(i\right) \Longrightarrow z\left(g\right) = \mathord{\text{V.ρ}}\left(g, m\left(i\right)\right) - m\left(i\right), \\
\exists\, f,\quad \left(f, z\right) \in \mathord{\text{V.trivialisedCocycles}}\left(X, I\right) \land \left(\forall\, i,\quad f\left(x\left(i\right)\right) = m\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma trivialisedCocycles.exists_mem_of_orbit_reps {V : DiscreteModule R G} {κ x} (hx :
  Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z} (hz : z ∈ Z1
  V.ρ) (hI : ∀ g ∈ I, z g = 0) (m : κ → V) (h : ∀ i g, g • x i = x i → z g = V.ρ g (m i) - m i) :
  ∃ f, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i, f (x i) = m i
```

## `trivialisedCocycles.corestrict_mem`

> Corestriction: let P be open of finite index, all conjugates of I in I ∩ P, and (f, c)
> trivialised for P. Then y ↦ ∑_{s ∈ G/P} s f(s⁻¹y) trivialises some z, with z(g) = ∑ s
> c(s⁻¹gs) when all conjugates of g lie in P.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 199)**

```lean
lemma trivialisedCocycles.corestrict_mem [IsTopologicalGroup G] (P : OpenSubgroup G) [Fintype (G ⧸
  P.1)] (hI : ∀ g ∈ I, g ∈ P ∧ ∀ s, s⁻¹ * g * s ∈ I) {p} : p ∈ (C.restrictTo P).trivialisedCocycles
  X ((↑) ⁻¹' I) → (fun y ↦ ∑ x : G ⧸ P.1, C.ρ x.out (p.1 (x.out⁻¹ • y)), fun g ↦ ∑ x, C.ρ x.out
  (p.2 ⟨_, QuotientGroup.leftRel_apply.1 (mk_eq_iff_out.1 (Quotient.mk_smul_out _ g⁻¹ x))⟩)) ∈
  C.trivialisedCocycles X I := .imp (by fun_prop) (.imp
  (fun a g y ↦ by simpa [← Finset.sum_add_distrib] using
  Fintype.sum_equiv (toPerm g) _ _ fun x ↦ by simp [mul_smul, subgroupIncl, ← sub_eq_of_eq_add'
  (a _ (x.out⁻¹ • y)), -ContinuousMonoidHom.coe_toMonoidHom]) fun _ g _ ↦ by simp [show ∀ x :
  G ⧸ P.1, g⁻¹ • x = x by simp_all [QuotientGroup.forall_mk, QuotientGroup.eq], *])
```

## `trivialisedCocycles.card_le_of_isShortExact`

> For 0 → A → B → C → 0 exact: if the trivialised cocycles `DiscreteModule.trivialisedCocycles` of
> A and C are finite in number, at most (#A)^k and (#C)^k, likewise for B; equality for B forces
> surjectivity onto those of C and equality for A.

**Lemma**

For any parameter $k$, parameter of type $\mathord{\text{A.IsShortExact}}\left(\iota, \pi\right)$ $s$, parameter of type $\mathord{\text{HasFewCocycles}}\left(X, I, A, k\right)$ $a$, parameter of type $\mathord{\text{HasFewCocycles}}\left(X, I, C, k\right)$ $c$, $\mathord{\text{B.HasFewCocycles}}\left(X, I, k\right)$ holds and (if $\mathord{\text{.card}}\left(B\right)^{k}$ is less than or equal to $\mathord{\text{Nat.card}}\left(\mathord{\text{trivialisedCocycles}}\left(X, I, B\right)\right)$, then $\mathord{\text{map}}\left(X, I, \pi\right).\mathord{\text{range}}$ equals $\top$ and $\mathord{\text{Nat.card}}\left(A\right)^{k}$ is less than or equal to $\mathord{\text{.card}}\left(\mathord{\text{trivialisedCocycles}}\left(X, I, A\right)\right)$).

$$
\begin{gathered}
\forall\, k,\; s : \mathord{\text{A.IsShortExact}}\left(\iota, \pi\right),\; a : \mathord{\text{HasFewCocycles}}\left(X, I, A, k\right),\; c : \mathord{\text{HasFewCocycles}}\left(X, I, C, k\right), \\
\mathord{\text{B.HasFewCocycles}}\left(X, I, k\right) \land \left(\mathord{\text{.card}}\left(B\right)^{k} \le \mathord{\text{Nat.card}}\left(\mathord{\text{trivialisedCocycles}}\left(X, I, B\right)\right) \Longrightarrow \mathord{\text{map}}\left(X, I, \pi\right).\mathord{\text{range}} = \top \land \mathord{\text{Nat.card}}\left(A\right)^{k} \le \mathord{\text{.card}}\left(\mathord{\text{trivialisedCocycles}}\left(X, I, A\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma trivialisedCocycles.card_le_of_isShortExact {k} (s : A.IsShortExact ι π) (a :
  HasFewCocycles X I A k) (c : HasFewCocycles X I C k) : B.HasFewCocycles X I k ∧ (.card B ^ k ≤
  Nat.card (trivialisedCocycles X I B) → (map X I π).range = ⊤ ∧ Nat.card A ^ k ≤
  .card (trivialisedCocycles X I A))
```

## `_root_.DiscreteUnits.ext`

**Lemma**

if $\mathord{\text{x.toMul.1}}$ equals $\mathord{\text{y.toMul.1}}$, then $x$ equals $y$.

$$
\begin{gathered}
\mathord{\text{x.toMul.1}} = \mathord{\text{y.toMul.1}}\;\Longrightarrow \\
x = y
\end{gathered}
$$

**Lean declaration (line 221)**

```lean
@[ext] lemma _root_.DiscreteUnits.ext : x.toMul.1 = y.toMul.1 → x = y
```

## `_root_.DiscreteUnits.ofNeZero`

> A non-zero element a of the field Ω, viewed as an element of the additively written
> multiplicative group `DiscreteUnits` Ω.

**Definition**

define $\mathord{\text{\_root\_.DiscreteUnits.ofNeZero}}$ as $\mathord{\text{.mk0}}\left(a\right)$ with values of type $a \ne 0 \to \mathord{\text{DiscreteUnits}}\left(\Omega\right)$.

$$
\mathord{\text{\_root\_.DiscreteUnits.ofNeZero}} = \mathord{\text{.mk0}}\left(a\right)
$$

**Lean declaration (line 225)**

```lean
def _root_.DiscreteUnits.ofNeZero : a ≠ 0 → DiscreteUnits Ω := .mk0 a
```

## `_root_.DiscreteUnits.val_ofNeZero`

**Lemma**

For any parameter $h$, $\mathord{\text{DiscreteUnits.ofNeZero}}\left(a, h\right).\mathord{\text{toMul.1}}$ equals $a$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{DiscreteUnits.ofNeZero}}\left(a, h\right).\mathord{\text{toMul.1}} = a
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
@[simp] lemma _root_.DiscreteUnits.val_ofNeZero h : (DiscreteUnits.ofNeZero a h).toMul.1 = a
```

## `_root_.DiscreteUnits.val_unitsRep`

**Lemma**

For any parameter of type $\Gamma$ $g$, $\mathord{\text{unitsRep}}\left(g, x\right).\mathord{\text{toMul.1}}$ equals $g \cdot \mathord{\text{x.toMul}}$.

$$
\begin{gathered}
\forall\, g : \Gamma, \\
\mathord{\text{unitsRep}}\left(g, x\right).\mathord{\text{toMul.1}} = g \cdot \mathord{\text{x.toMul}}
\end{gathered}
$$

**Lean declaration (line 232)**

```lean
@[simp] lemma _root_.DiscreteUnits.val_unitsRep (g : Γ) : (unitsRep g x).toMul.1 = g • x.toMul
```

## `_root_.DiscreteUnits.val_ofBase`

**Lemma**

For any parameter $a$, $\mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, a\right).1.\mathord{\text{toMul.1}}$ equals $\mathord{\text{algebraMap}}\left(K, \Omega, \mathord{\text{a.toMul.1}}\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, a\right).1.\mathord{\text{toMul.1}} = \mathord{\text{algebraMap}}\left(K, \Omega, \mathord{\text{a.toMul.1}}\right)
\end{gathered}
$$

**Lean declaration (line 235)**

```lean
@[simp] lemma _root_.DiscreteUnits.val_ofBase a : (DiscreteUnits.ofBase Γ Ω a).1.toMul.1 =
  algebraMap K Ω a.toMul.1
```

## `_root_.DiscreteUnits.exists_nsmul`

**Lemma**

For any parameter $n$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(\Omega\right)$ is available and $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$), There exists parameter $y$ such that $n \cdot y$ equals $x$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(\Omega\right)\right],\; n,\; \mathord{\text{hn}} : n \ne 0, \\
\exists\, y,\quad n \cdot y = x
\end{gathered}
$$

**Lean declaration (line 238)**

```lean
lemma _root_.DiscreteUnits.exists_nsmul [IsAlgClosed Ω] {n} (hn : n ≠ 0) : ∃ y, n • y = x
```

## Lean context

```lean
open Quotient AddMonoidHom AddSubgroup Classical Function MulAction QZ ZMod

variable {ℓ r k : ℕ} (R Γ : Type) [CommRing R] [Group Γ] [TopologicalSpace Γ]

variable {G} [Group G] {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (M A :
  DiscreteModule R Γ)

attribute [instance] DiscreteModule.addCommGroup DiscreteModule.moduleR
  DiscreteModule.topologicalSpace DiscreteModule.discrete

attribute [fun_prop] DiscreteModule.continuous

namespace DiscreteModule

variable (U : Subgroup Γ) {M N P : DiscreteModule R Γ}

variable [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

open Fint in

omit [IsTopologicalGroup Γ]

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) (k : ℕ) {A B : DiscreteModule R G} {C ι} {π :
  B.Hom C} {Ω} [Field Ω] {x y : DiscreteUnits Ω} (a : Ω)

variable {X I}

variable (x) {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] {K} [Field K] [Algebra K Ω]
  [SMulCommClass Γ K Ω]
```
