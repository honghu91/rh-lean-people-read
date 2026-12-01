# Mathematical notes on `LocalDefs.lean`

Source file `src/Lib/ClassField/Places/LocalDefs.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
> (known result; see Lib.ClassField.Local.ArtinMapAtPlace).
> 
> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
> (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> This file: Definitions: uniformiser, order, cyclotomic character, local invariant, local Artin map,
> chosen place.

## `IsUniformiser`

> The element π of K is a uniformiser for A: an x in K has A-valuation below 1 exactly when
> its valuation is at most that of π.

**Definition of the proposition**

For any parameter $\pi$, For any parameter $x$, $\mathord{\text{valuationVia}}\left(K, A, x\right)$ is less than $1$ if and only if $\mathord{\text{valuationVia}}\left(K, A, x\right)$ is less than or equal to $\mathord{\text{valuationVia}}\left(K, A, \pi\right)$.

$$
\begin{gathered}
\forall\, \pi, \\
\forall\, x, \\
\mathord{\text{valuationVia}}\left(K, A, x\right) < 1 \iff \mathord{\text{valuationVia}}\left(K, A, x\right) \le \mathord{\text{valuationVia}}\left(K, A, \pi\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
def IsUniformiser π := ∀ x, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π
```

## `fixedFieldOf`

> For a subgroup H of Γ, the intermediate field of Ω/K consisting of the elements fixed by H.

**Abbreviation**

Given an instance of $\mathord{\text{IsProGalois}}\left(\Gamma, K, \Omega\right)$ is available, parameter of type $\mathord{\text{Subgroup}}\left(\Gamma\right)$ $H$, define $\mathord{\text{fixedFieldOf}}\left(H\right)$ as $\mathord{\text{FixedPoints.intermediateField}}\left(H\right)$ with values of type $\mathord{\text{IntermediateField}}\left(K, \Omega\right)$.

$$
\mathord{\text{fixedFieldOf}}\left(H\right) = \mathord{\text{FixedPoints.intermediateField}}\left(H\right)
$$

**Lean declaration (line 29)**

```lean
abbrev fixedFieldOf [IsProGalois Γ K Ω] (H : Subgroup Γ) : IntermediateField K Ω :=
  FixedPoints.intermediateField H
```

## `cycCharMod`

> The cyclotomic character modulo N: the homomorphism Γ → (ℤ/N)^× giving the action of Γ on
> the N-th roots of unity in Ω.

**Definition**

Given parameter $N$, $N$ is nonzero, an instance of $\mathord{\text{HasEnoughRootsOfUnity}}\left(\Omega, N\right)$ is available, define $\mathord{\text{cycCharMod}}\left(N\right)$ as $\mathord{\text{modularCyclotomicCharacter}}\left(\Omega, \mathord{\text{HasEnoughRootsOfUnity.natCard\_rootsOfUnity}}\left(\Omega, N\right)\right).\mathord{\text{comp}}\left(\mathord{\text{MulSemiringAction.toRingAut}}\left(\Gamma, \Omega\right)\right)$.

$$
\mathord{\text{cycCharMod}}\left(N\right) = \mathord{\text{modularCyclotomicCharacter}}\left(\Omega, \mathord{\text{HasEnoughRootsOfUnity.natCard\_rootsOfUnity}}\left(\Omega, N\right)\right).\mathord{\text{comp}}\left(\mathord{\text{MulSemiringAction.toRingAut}}\left(\Gamma, \Omega\right)\right)
$$

**Lean declaration (line 38)**

```lean
def cycCharMod N [NeZero N] [HasEnoughRootsOfUnity Ω N] := (modularCyclotomicCharacter
  Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp (MulSemiringAction.toRingAut Γ Ω)
```

## `QZChar.toHom`

> A continuous character χ : Γ → ℚ/ℤ as a group homomorphism to ℚ/ℤ written multiplicatively.

**Definition**

define $\mathord{\text{QZChar.toHom}}$ as $\mathord{\text{MonoidHom.mk'}}\left(\left(\mathord{\text{Multiplicative.ofAdd}} \mathbin{<\!|} \mathord{\text{χ.1}}\left(\mathord{\cdot}\right)\right), \mathord{\text{χ.2.2}}\right)$.

$$
\mathord{\text{QZChar.toHom}} = \mathord{\text{MonoidHom.mk'}}\left(\left(\mathord{\text{Multiplicative.ofAdd}} \mathbin{<\!|} \mathord{\text{χ.1}}\left(\mathord{\cdot}\right)\right), \mathord{\text{χ.2.2}}\right)
$$

**Lean declaration (line 42)**

```lean
def QZChar.toHom := MonoidHom.mk' (Multiplicative.ofAdd <| χ.1 ·) χ.2.2
```

## `QZChar.ker`

> The kernel of a continuous character χ : Γ → ℚ/ℤ, as a subgroup of Γ.

**Abbreviation**

define $\mathord{\text{QZChar.ker}}$ as $\mathord{\text{toHom}}\left(\chi\right).\mathord{\text{ker}}$.

$$
\mathord{\text{QZChar.ker}} = \mathord{\text{toHom}}\left(\chi\right).\mathord{\text{ker}}
$$

**Lean declaration (line 45)**

```lean
abbrev QZChar.ker := (toHom χ).ker
```

## `QZChar.abelianLift`

> The homomorphism induced by the continuous character χ on the topological abelianisation of
> Γ, with values in ℚ/ℤ written multiplicatively.

This declaration is shown in the original Lean. Expected ,, found {.

**Lean declaration (line 49)**

```lean
def QZChar.abelianLift : TopologicalAbelianization Γ →* Multiplicative QZ := QuotientGroup.lift _
  (toHom χ) (closure_minimal (Abelianization.commutator_subset_ker _) ⟨χ.2.1.1 {0}ᶜ ⟨⟩⟩)
```

## `DiscreteUnits.ofBase`

> The homomorphism from K^× to the Γ-invariants of Ω^× (both written additively) induced by
> the map K → Ω.

**Definition**

Given an instance of $\mathord{\text{SMulCommClass}}\left(\Gamma, K, \Omega\right)$ is available, define $\mathord{\text{DiscreteUnits.ofBase}}$ as $\mathord{\text{.codRestrict}}\left(\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{toAdditive}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{ext}}\left(\mathord{\text{smul\_algebraMap}}\,\ldots\right)\right)$ with values of type $\mathord{\text{Additive}}\left(\mathord{\text{Kˣ}}\right) \mathbin{\text{→+}} \mathord{@}\mathord{\text{unitsRep}}\left(\Gamma, \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{invariants}}$.

$$
\mathord{\text{DiscreteUnits.ofBase}} = \mathord{\text{.codRestrict}}\left(\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{toAdditive}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{ext}}\left(\mathord{\text{smul\_algebraMap}}\,\ldots\right)\right)
$$

**Lean declaration (line 56)**

```lean
def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] : Additive Kˣ →+ (@unitsRep Γ Ω _ _ _).invariants :=
  .codRestrict (map (algebraMap K Ω)).toAdditive _ fun _ _ ↦ ext (smul_algebraMap ..)
```

## `residueCard`

> The number of elements of the residue field of the valuation ring of K induced by A (zero if
> infinite).

**Abbreviation**

define $\mathord{\text{residueCard}}$ as $\mathord{\text{Nat.card}}\left(\mathord{\text{IsLocalRing.ResidueField}}\left(\mathord{\text{valRingBelow}}\left(K, A\right)\right)\right)$.

$$
\mathord{\text{residueCard}} = \mathord{\text{Nat.card}}\left(\mathord{\text{IsLocalRing.ResidueField}}\left(\mathord{\text{valRingBelow}}\left(K, A\right)\right)\right)
$$

**Lean declaration (line 63)**

```lean
abbrev residueCard := Nat.card (IsLocalRing.ResidueField (valRingBelow K A))
```

## `ordRat`

> The order normalised on K: a chosen additive f : Ω^× → ℚ with n f(x) = a exactly when x^n
> and π^a have equal valuation, for uniformisers π of K.

**Definition**

define $\mathord{\text{ordRat}}$ as $\mathord{\text{epsilon}}\left(f : \mathord{\text{DiscreteUnits}}\left(\Omega\right) \mathbin{\text{→+}} \mathbb{Q} \mapsto \forall\, \pi : \mathord{\text{Kˣ}},\quad \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right) \Longrightarrow \left(\forall\, x,\;n\in \mathbb{N},\;a\in \mathbb{Z},\quad \mathord{\text{A.valuation}}\left(\mathord{\text{x.toMul}}\right)^{n} = \mathord{\text{valuationVia}}\left(K, A, \pi\right)^{a} \iff n \cdot f\left(x\right) = a\right)\right)$.

$$
\mathord{\text{ordRat}} = \mathord{\text{epsilon}}\left(f : \mathord{\text{DiscreteUnits}}\left(\Omega\right) \mathbin{\text{→+}} \mathbb{Q} \mapsto \forall\, \pi : \mathord{\text{Kˣ}},\quad \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right) \Longrightarrow \left(\forall\, x,\;n\in \mathbb{N},\;a\in \mathbb{Z},\quad \mathord{\text{A.valuation}}\left(\mathord{\text{x.toMul}}\right)^{n} = \mathord{\text{valuationVia}}\left(K, A, \pi\right)^{a} \iff n \cdot f\left(x\right) = a\right)\right)
$$

**Lean declaration (line 67)**

```lean
def ordRat := epsilon fun f : DiscreteUnits Ω →+ ℚ ↦ ∀ π : Kˣ, IsUniformiser A π.1 →
  ∀ x (n : ℕ) (a : ℤ), A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a
```

## `IsClassOfInv`

> Property of an additive b: ℚ/ℤ → H²(Γ, Ω^×): it is injective, and (χ, w) = n·b(χ(φ)) for
> unramified χ, Frobenius φ and invariant w of integer order n.

**Definition of the proposition**

For any parameter of type $\mathord{\text{QZ}} \mathbin{\text{→+}} \mathord{\text{H2}}\left(\mathord{@}\mathord{\text{unitsRep}}\left(\Gamma, \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$ $b$, $\Uparrow b.\mathord{\text{Injective}}$ holds and (For any parameter $\chi$, if (For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$, then $\mathord{\text{χ.1}}\left(g\right)$ equals $0$), then For any parameter $\varphi$, if $\mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(K, A\right), \varphi\right)$ holds, then For any parameter $w$, integer $n$, if $\mathord{\text{ordRat}}\left(K, A, \mathord{\text{w.1}}\right)$ equals $n$, then $\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, w\right)$ equals $n \cdot b\left(\mathord{\text{χ.1}}\left(\varphi\right)\right)$).

$$
\begin{gathered}
\forall\, b : \mathord{\text{QZ}} \mathbin{\text{→+}} \mathord{\text{H2}}\left(\mathord{@}\mathord{\text{unitsRep}}\left(\Gamma, \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right), \\
\Uparrow b.\mathord{\text{Injective}} \land \left(\forall\, \chi,\quad \left(\forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \Longrightarrow \mathord{\text{χ.1}}\left(g\right) = 0\right) \Longrightarrow \left(\forall\, \varphi,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(K, A\right), \varphi\right) \Longrightarrow \left(\forall\, w,\;n\in \mathbb{Z},\quad \mathord{\text{ordRat}}\left(K, A, \mathord{\text{w.1}}\right) = n \Longrightarrow \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, w\right) = n \cdot b\left(\mathord{\text{χ.1}}\left(\varphi\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
def IsClassOfInv (b : QZ →+ H2 (@unitsRep Γ Ω _ _ _)) := (⇑b).Injective ∧ ∀ χ,
  (∀ g ∈ inertiaGroup Γ A, χ.1 g = 0) → ∀ φ, IsFrob A (residueCard K A) φ → ∀ w (n : ℤ),
  ordRat K A w.1 = n → cyclicClass _ χ w = n • b (χ.1 φ)
```

## `classOfInv`

> A chosen additive map ℚ/ℤ → H²(Γ, Ω^×) with the property `IsClassOfInv`; for a local field it
> sends r to the class of invariant r.

**Definition**

define $\mathord{\text{classOfInv}}$ as $\mathord{\text{epsilon}}\left(\mathord{\text{IsClassOfInv}}\left(\Gamma, K, A\right)\right)$.

$$
\mathord{\text{classOfInv}} = \mathord{\text{epsilon}}\left(\mathord{\text{IsClassOfInv}}\left(\Gamma, K, A\right)\right)
$$

**Lean declaration (line 78)**

```lean
def classOfInv := epsilon (IsClassOfInv Γ K A)
```

## `IsLocalArtin`

> The homomorphism f : L^× → Γ^ab satisfies χ(f x) = −inv(δχ ∪ x) for all characters χ and all
> x, inv the local invariant; for L = K, the local Artin map.

**Definition of the proposition**

For any parameter $L$, parameter of type $\mathord{\text{Lˣ}} \mathbin{\text{→*}} \mathord{\text{TopologicalAbelianization}}\left(\Gamma\right)$ $f$, assuming $L$ is a field and an instance of $\mathord{\text{Algebra}}\left(L, \Omega\right)$ is available and an instance of $\mathord{\text{SMulCommClass}}\left(\Gamma, L, \Omega\right)$ is available, For any parameter $\chi$, $x$, $\mathord{\text{classOfInv}}\left(\Gamma, K, A, \mathord{\text{QZChar.abelianLift}}\left(\chi, f\left(x\right)\right).\mathord{\text{toAdd}}\right)$ equals $-\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{DiscreteUnits.ofBase}}\left(\mathord{\text{\_}}, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)$.

$$
\begin{gathered}
\forall\, L,\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(L, \Omega\right)\right],\; \left[\mathord{\text{SMulCommClass}}\left(\Gamma, L, \Omega\right)\right],\; f : \mathord{\text{Lˣ}} \mathbin{\text{→*}} \mathord{\text{TopologicalAbelianization}}\left(\Gamma\right), \\
\forall\, \chi, x, \\
\mathord{\text{classOfInv}}\left(\Gamma, K, A, \mathord{\text{QZChar.abelianLift}}\left(\chi, f\left(x\right)\right).\mathord{\text{toAdd}}\right) = -\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{DiscreteUnits.ofBase}}\left(\mathord{\text{\_}}, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
def IsLocalArtin {L} [Field L] [Algebra L Ω] [SMulCommClass Γ L Ω] (f :
  Lˣ →* TopologicalAbelianization Γ) := ∀ χ x, classOfInv Γ K A
  (QZChar.abelianLift χ (f x)).toAdd = -cyclicClass _ χ (DiscreteUnits.ofBase _ Ω (.ofMul x))
```

## `localArtin`

> The local Artin map at v: a chosen homomorphism from K_v^× to the abelianised decomposition
> group of A with χ(Art x) = −inv(χ, x) for all χ and x ∈ K^×.

**Definition**

define $\mathord{\text{localArtin}}$ as $\mathord{\text{epsilon}}\left(f : \mathord{\text{v.adicCompletion}}\left(K, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathord{\text{\_}} \mapsto \mathord{\text{IsLocalArtin}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A, \mathord{\text{f.comp}}\left(\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right).1\right)\right)\right)\right)$.

$$
\mathord{\text{localArtin}} = \mathord{\text{epsilon}}\left(f : \mathord{\text{v.adicCompletion}}\left(K, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathord{\text{\_}} \mapsto \mathord{\text{IsLocalArtin}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A, \mathord{\text{f.comp}}\left(\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right).1\right)\right)\right)\right)
$$

**Lean declaration (line 92)**

```lean
def localArtin := epsilon fun f : (v.adicCompletion K)ˣ →* _ ↦ IsLocalArtin (decompGroup Γ A)
  (fixedFieldOf (decompGroup Γ A)) A (f.comp (map (algebraMap K _).1))
```

## `placeOver`

> For a finite prime v of the number field K, a chosen valuation subring of Ω lying over v.

**Definition**

Given an instance of $\mathord{\text{Algebra}}\left(K, \mathord{\text{\_root\_.Ω}}\right)$ is available, define $\mathord{\text{placeOver}}$ as $\mathord{\text{epsilon}}\left(\left(\mathord{\text{IsPlaceOver}}\left(\mathord{\cdot}, v\right)\right)\right)$ with values of type $\mathord{\text{ClosurePlace}}$.

$$
\mathord{\text{placeOver}} = \mathord{\text{epsilon}}\left(\left(\mathord{\text{IsPlaceOver}}\left(\mathord{\cdot}, v\right)\right)\right)
$$

**Lean declaration (line 96)**

```lean
def placeOver [Algebra K _root_.Ω] : ClosurePlace := epsilon (IsPlaceOver · v)
```

## Lean context

```lean
noncomputable section

open NumberField Units Classical

variable {Γ K Ω} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (A :
  ValuationSubring Ω) [TopologicalSpace Γ]

section

variable (Ω) [IsTopologicalGroup Γ] (χ : QZChar Γ)

variable (Γ)

variable (K) {Ω}

end

variable (Γ) [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
```
