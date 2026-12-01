# Mathematical notes on `GaloisDefs.lean`

Source file `src/Lib/ClassField/Places/GaloisDefs.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Profinite Galois groups, local fields, places, decomposition, inertia, Frobenius,
> cyclotomic character.

## `Ω`

> A fixed algebraic closure of ℚ.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 15)**

```lean
def Ω := AlgebraicClosure ℚ deriving Field, IsAlgClosed, CharZero
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra.IsAlgebraic}}\left(\mathbb{Q}, \Omega\right)$.

$$
\mathord{\text{Algebra.IsAlgebraic}}\left(\mathbb{Q}, \Omega\right)
$$

**Lean declaration (line 17)**

```lean
instance : Algebra.IsAlgebraic ℚ Ω
```

## `ClosurePlace`

> The valuation subrings of Ω: its finite places, together with Ω itself (the trivial
> valuation).

**Abbreviation**

define $\mathord{\text{ClosurePlace}}$ as $\mathord{\text{ValuationSubring}}\left(\Omega\right)$.

$$
\mathord{\text{ClosurePlace}} = \mathord{\text{ValuationSubring}}\left(\Omega\right)
$$

**Lean declaration (line 21)**

```lean
abbrev ClosurePlace := ValuationSubring Ω
```

## `IsComplexConj`

> The element c of Γ is a complex conjugation: for some embedding j : Ω → ℂ, j(cx) is the
> complex conjugate of j(x) for all x.

**Definition of the proposition**

For any parameter $\Gamma$, parameter of type $\Gamma$ $c$, assuming an instance of $\mathord{\text{SMul}}\left(\Gamma, \Omega\right)$ is available, There exists parameter of type $\Omega \mathbin{\text{→+*}} \mathbb{C}$ $j$ such that For any parameter $x$, $j\left(c \cdot x\right)$ equals $\mathord{\text{star}}\left(j\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \Gamma,\; \left[\mathord{\text{SMul}}\left(\Gamma, \Omega\right)\right],\; c : \Gamma, \\
\exists\, j : \Omega \mathbin{\text{→+*}} \mathbb{C},\quad \forall\, x,\quad j\left(c \cdot x\right) = \mathord{\text{star}}\left(j\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
def IsComplexConj {Γ} [SMul Γ Ω] (c : Γ) := ∃ j : Ω →+* ℂ, ∀ x, j (c • x) = star (j x)
```

## `DiscreteUnits`

> The multiplicative group Ω^×, written additively; it is given the discrete topology.

**Abbreviation**

define $\mathord{\text{DiscreteUnits}}$ as $\mathord{\text{Additive}}\left(\mathord{\text{Ωˣ}}\right)$.

$$
\mathord{\text{DiscreteUnits}} = \mathord{\text{Additive}}\left(\mathord{\text{Ωˣ}}\right)
$$

**Lean declaration (line 31)**

```lean
abbrev DiscreteUnits := Additive Ωˣ
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{TopologicalSpace}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)$.

$$
\mathord{\text{TopologicalSpace}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)
$$

**Lean declaration (line 33)**

```lean
instance : TopologicalSpace (DiscreteUnits Ω)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)
$$

**Lean declaration (line 35)**

```lean
instance : DiscreteTopology (DiscreteUnits Ω)
```

## `IsProGalois`

> The profinite group Γ acts on the Galois extension Ω/K as its Galois group, with open
> stabilisers.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 39)**

```lean
class IsProGalois [TopologicalSpace Γ] extends IsGaloisGroup Γ K Ω, IsGalois K Ω,
    IsTopologicalGroup Γ, CompactSpace Γ, TotallyDisconnectedSpace Γ where
  isOpen_stabilizer (x : Ω) : @IsOpen Γ _ (stabilizer Γ x)
```

## `Instance 4`

> A place `A` of `Ω` is read as its valuation: `A x`.

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{ValuationSubring}}\left(\Omega\right), \left(\Omega \to \mathord{\cdot}.\mathord{\text{ValueGroup}}\right)\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{ValuationSubring}}\left(\Omega\right), \left(\Omega \to \mathord{\cdot}.\mathord{\text{ValueGroup}}\right)\right)
$$

**Lean declaration (line 44)**

```lean
instance : CoeFun (ValuationSubring Ω) (Ω → ·.ValueGroup)
```

## `decompGroup`

> The decomposition group of a valuation subring A of Ω: the elements of Γ mapping A onto
> itself.

**Abbreviation**

define $\mathord{\text{decompGroup}}$ as $\mathord{\text{stabilizer}}\left(\Gamma, A\right)$.

$$
\mathord{\text{decompGroup}} = \mathord{\text{stabilizer}}\left(\Gamma, A\right)
$$

**Lean declaration (line 50)**

```lean
abbrev decompGroup := stabilizer Γ A
```

## `valuationVia`

> For a valuation subring A of Ω and x in K, the value of the image of x in Ω under the
> multiplicative valuation attached to A.

**Abbreviation**

Given parameter $x$, define $\mathord{\text{valuationVia}}\left(x\right)$ as $A\left(\mathord{\text{algebraMap}}\left(K, \Omega, x\right)\right)$.

$$
\mathord{\text{valuationVia}}\left(x\right) = A\left(\mathord{\text{algebraMap}}\left(K, \Omega, x\right)\right)
$$

**Lean declaration (line 54)**

```lean
abbrev valuationVia x := A (algebraMap K Ω x)
```

## `valRingBelow`

> The valuation subring A ∩ K of K.

**Abbreviation**

define $\mathord{\text{valRingBelow}}$ as $\mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{valuationSubring}}$.

$$
\mathord{\text{valRingBelow}} = \mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{valuationSubring}}
$$

**Lean declaration (line 57)**

```lean
abbrev valRingBelow := (A.valuation.comap (algebraMap K Ω)).valuationSubring
```

## `IsLocalGalois`

> Γ = Gal(Ω/K) with Ω algebraically closed of characteristic 0 stabilises A, and A ∩ K is a
> discrete valuation ring with finite residue field: K is a henselian local field.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 61)**

```lean
class IsLocalGalois (A : outParam (ValuationSubring Ω)) [TopologicalSpace Γ] extends IsProGalois Γ K
  Ω, IsAlgClosed Ω, CharZero Ω where
  mem_decompGroup g : g ∈ decompGroup Γ A
  dvr : IsDiscreteValuationRing (valRingBelow K A)
  finite_residue : Finite (IsLocalRing.ResidueField (valRingBelow K A))
```

## `unitsRep`

> The ℤ-linear representation of Γ on Ω^× (written additively) coming from the action of Γ on
> the field Ω by ring automorphisms.

**Definition**

define $\mathord{\text{unitsRep}}$ as $\mathord{@}\mathord{\text{.ofMulDistribMulAction}}\left(\Gamma, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{mulDistribMulActionRight}}\right)$ with values of type $\mathord{\text{Representation}}\left(\mathbb{Z}, \Gamma, \mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)$.

$$
\mathord{\text{unitsRep}} = \mathord{@}\mathord{\text{.ofMulDistribMulAction}}\left(\Gamma, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{mulDistribMulActionRight}}\right)
$$

**Lean declaration (line 71)**

```lean
def unitsRep : Representation ℤ Γ (DiscreteUnits Ω) :=
  @.ofMulDistribMulAction Γ _ _ _ mulDistribMulActionRight
```

## `IsFrob`

> σ stabilises A and σx ≡ x^q modulo the maximal ideal for all x in A; for q the residue order
> of the base, an arithmetic Frobenius.

**Definition of the proposition**

For any parameter $q$, $\sigma$, $\sigma$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ and (For any parameter $x$, if $\mathord{\text{A.valuation}}\left(x\right)$ is less than or equal to $1$, then $\mathord{\text{A.valuation}}\left(\sigma \cdot x - x^{q}\right)$ is less than $1$).

$$
\begin{gathered}
\forall\, q, \sigma, \\
\sigma \in \mathord{\text{decompGroup}}\left(\Gamma, A\right) \land \left(\forall\, x,\quad \mathord{\text{A.valuation}}\left(x\right) \le 1 \Longrightarrow \mathord{\text{A.valuation}}\left(\sigma \cdot x - x^{q}\right) < 1\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
def IsFrob q σ := σ ∈ decompGroup Γ A ∧ ∀ x, A.valuation x ≤ 1 → A.valuation (σ • x - x ^ q) < 1
```

## `IsPlaceOver`

> The valuation subring A of Ω lies over the prime v of K: an integer of K is in the maximal
> ideal of A exactly when it lies in v.

**Definition of the proposition**

For any parameter of type $\mathord{\text{𝓞}}\left(K\right)$ $x$, $\mathord{\text{A.valuation}}\left(\mathord{\text{algebraMap}}\left(K, \Omega, x\right)\right)$ is less than $1$ if and only if $x$ belongs to $\mathord{\text{v.asIdeal}}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝓞}}\left(K\right), \\
\mathord{\text{A.valuation}}\left(\mathord{\text{algebraMap}}\left(K, \Omega, x\right)\right) < 1 \iff x \in \mathord{\text{v.asIdeal}}
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
def IsPlaceOver := ∀ x : 𝓞 K, A.valuation (algebraMap K Ω x) < 1 ↔ x ∈ v.asIdeal
```

## `mem_decompGroup_iff`

**Lemma**

$\sigma$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ if and only if (For any parameter $x$, $\sigma \cdot x$ belongs to $A$ if and only if $x$ belongs to $A$).

$$
\sigma \in \mathord{\text{decompGroup}}\left(\Gamma, A\right) \iff \left(\forall\, x,\quad \sigma \cdot x \in A \iff x \in A\right)
$$

**Lean declaration (line 85)**

```lean
lemma mem_decompGroup_iff : σ ∈ decompGroup Γ A ↔ ∀ x, σ • x ∈ A ↔ x ∈ A
```

## `smul_eq_comap`

**Lemma**

$g \cdot A$ equals $\mathord{\text{A.comap}}\left(\mathord{\text{toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, g^{-1}\right)\right)$.

$$
g \cdot A = \mathord{\text{A.comap}}\left(\mathord{\text{toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, g^{-1}\right)\right)
$$

**Lean declaration (line 88)**

```lean
lemma smul_eq_comap : g • A = A.comap (toRingHom _ _ g⁻¹)
```

## `conj_mem_decompGroup_smul`

**Lemma**

if $\sigma$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$, then $g \cdot \sigma \cdot g^{-1}$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, g \cdot A\right)$.

$$
\begin{gathered}
\sigma \in \mathord{\text{decompGroup}}\left(\Gamma, A\right)\;\Longrightarrow \\
g \cdot \sigma \cdot g^{-1} \in \mathord{\text{decompGroup}}\left(\Gamma, g \cdot A\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma conj_mem_decompGroup_smul : σ ∈ decompGroup Γ A →
  g * σ * g⁻¹ ∈ decompGroup Γ (g • A)
```

## `isEquiv_comap`

**Lemma**

$\mathord{\text{comap}}\left(A', j\right).\mathord{\text{valuation.IsEquiv}}\left(\mathord{\text{A'.valuation.comap}}\left(j\right)\right)$ holds.

$$
\mathord{\text{comap}}\left(A', j\right).\mathord{\text{valuation.IsEquiv}}\left(\mathord{\text{A'.valuation.comap}}\left(j\right)\right)
$$

**Lean declaration (line 93)**

```lean
lemma isEquiv_comap : (comap A' j).valuation.IsEquiv (A'.valuation.comap j)
```

## `val_comap_lt_one`

**Lemma**

For any parameter $x$, $\mathord{\text{comap}}\left(A', j, x\right)$ is less than $1$ if and only if $A'\left(j\left(x\right)\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{comap}}\left(A', j, x\right) < 1 \iff A'\left(j\left(x\right)\right) < 1
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma val_comap_lt_one {x} : (comap A' j) x < 1 ↔ A' (j x) < 1
```

## `val_smul_lt_one`

**Lemma**

For any parameter of type $\Gamma$ $g$, parameter $x$, $\left(g \cdot A\right)\left(g \cdot x\right)$ is less than $1$ if and only if $A\left(x\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, g : \Gamma,\; x, \\
\left(g \cdot A\right)\left(g \cdot x\right) < 1 \iff A\left(x\right) < 1
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma val_smul_lt_one (g : Γ) {x} : (g • A) (g • x) < 1 ↔ A x < 1
```

## `decompGroup.map`

**Lemma**

if $s$ belongs to $\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A'\right)$, then $\varphi\left(s\right)$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, \mathord{\text{A'.comap}}\left(j\right)\right)$.

$$
\begin{gathered}
s \in \mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A'\right)\;\Longrightarrow \\
\varphi\left(s\right) \in \mathord{\text{decompGroup}}\left(\Gamma, \mathord{\text{A'.comap}}\left(j\right)\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma decompGroup.map : s ∈ decompGroup _ A' → φ s ∈ decompGroup Γ (A'.comap j)
```

## `IsFrob.map`

**Lemma**

if $\mathord{\text{IsFrob}}\left(A', q, s\right)$ holds, then $\mathord{\text{IsFrob}}\left(\mathord{\text{A'.comap}}\left(j\right), q, \varphi\left(s\right)\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsFrob}}\left(A', q, s\right)\;\Longrightarrow \\
\mathord{\text{IsFrob}}\left(\mathord{\text{A'.comap}}\left(j\right), q, \varphi\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma IsFrob.map : IsFrob A' q s → IsFrob (A'.comap j) q (φ s)
```

## `IsFrob.conj`

**Lemma**

For any parameter $g$, $\mathord{\text{IsFrob}}\left(g \cdot A, q, g \cdot \sigma \cdot g^{-1}\right)$ holds.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{IsFrob}}\left(g \cdot A, q, g \cdot \sigma \cdot g^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma IsFrob.conj g : IsFrob (g • A) q (g * σ * g⁻¹)
```

## `IsFrob.mul_iff`

> If σ is a Frobenius at A for the exponent q, then στ is a Frobenius for qq' exactly when τ
> is a Frobenius for q'.

**Lemma**

$\mathord{\text{IsFrob}}\left(A, q \cdot q', \sigma \cdot \tau\right)$ holds if and only if $\mathord{\text{IsFrob}}\left(A, q', \tau\right)$ holds.

$$
\mathord{\text{IsFrob}}\left(A, q \cdot q', \sigma \cdot \tau\right) \iff \mathord{\text{IsFrob}}\left(A, q', \tau\right)
$$

**Lean declaration (line 115)**

```lean
lemma IsFrob.mul_iff : IsFrob A (q * q') (σ * τ) ↔ IsFrob A q' τ
```

## `IsFrob.pow`

**Lemma**

For any parameter $n$, $\mathord{\text{IsFrob}}\left(A, q^{n}, \sigma^{n}\right)$ holds.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{IsFrob}}\left(A, q^{n}, \sigma^{n}\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma IsFrob.pow n : IsFrob A (q ^ n) (σ ^ n)
```

## `inertiaGroup`

> The inertia group of A: the σ in Γ stabilising the valuation subring A with σx − x in the
> maximal ideal for every x in A.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 124)**

```lean
def inertiaGroup : Subgroup Γ :=
  ⟨⟨⟨{σ | IsFrob A 1 σ}, (·.mul_iff.2)⟩, by simp⟩, (·.mul_iff.1 (by simp))⟩
```

## `IsFrob.inv_mul`

**Lemma**

if $\mathord{\text{IsFrob}}\left(A, q, \tau\right)$ holds, then $\sigma^{-1} \cdot \tau$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$.

$$
\begin{gathered}
\mathord{\text{IsFrob}}\left(A, q, \tau\right)\;\Longrightarrow \\
\sigma^{-1} \cdot \tau \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma IsFrob.inv_mul : IsFrob A q τ → σ⁻¹ * τ ∈ inertiaGroup Γ A
```

## `cycChar`

> The ℓ-adic cyclotomic character Γ → ℤ_ℓ^× of a group Γ acting on the field Ω by ring
> automorphisms.

**Definition**

define $\mathord{\text{cycChar}}$ as $\mathord{\text{cyclotomicCharacter}}\left(\Omega, l\right).\mathord{\text{comp}}\left(\mathord{\text{toRingAut}}\,\ldots\right)$ with values of type $\Gamma \mathbin{\text{→*}} \mathord{\text{ℤ\_}}\left[l\right]\left(\mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{cycChar}} = \mathord{\text{cyclotomicCharacter}}\left(\Omega, l\right).\mathord{\text{comp}}\left(\mathord{\text{toRingAut}}\,\ldots\right)
$$

**Lean declaration (line 133)**

```lean
def cycChar : Γ →* ℤ_[l]ˣ := (cyclotomicCharacter Ω l).comp (toRingAut ..)
```

## `cycCharIn`

> The ℓ-adic cyclotomic character of Γ composed with ℤ_ℓ^× → O^×, for a commutative
> ℤ_ℓ-algebra O.

**Abbreviation**

define $\mathord{\text{cycCharIn}}$ as $\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, O\right).1\right).\mathord{\text{comp}}\left(\mathord{\text{cycChar}}\left(\left(\Gamma := \Gamma\right), \Omega, l\right)\right)$.

$$
\mathord{\text{cycCharIn}} = \mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, O\right).1\right).\mathord{\text{comp}}\left(\mathord{\text{cycChar}}\left(\left(\Gamma := \Gamma\right), \Omega, l\right)\right)
$$

**Lean declaration (line 137)**

```lean
abbrev cycCharIn := (map (algebraMap _ O).1).comp (cycChar (Γ := Γ) Ω l)
```

## Lean context

```lean
noncomputable section

open NumberField Pointwise MulAction Units MulSemiringAction ValuationSubring SetLike

variable (O Γ : Type*) (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

variable {Ω} (A : ValuationSubring Ω)

variable {Γ K} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

variable {A q} {σ τ g : Γ} {Γ' Ω'} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] {φ : Γ' → Γ}
  {j : Ω →+* Ω'} (e : ∀ g x, j (φ g • x) = g • j x) {A' s q'} (h : IsFrob A q σ)

attribute [local simp↓] IsFrob mem_decompGroup_iff mul_smul smul_sub val_comap_lt_one

include e

omit e

include h

variable (Γ A) in

variable (Ω)
```
