# Mathematical notes on `Components.lean`

Source file `src/Lib/Cyclotomic/Kolyvagin/Components.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Stickelberger annihilation and Kolyvagin–Rubin bound for odd twisted components (known
> result; see Lib.Cyclotomic.Kolyvagin.ComponentBound).
> 
> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
> (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> This file: Locally constant cocycles for a character with vanishing conditions; the odd
> component.

## `cycPowDirichlet`

> The character Υ = cyc^e·ψ of Gal(ℚ̄/ℚ) with values in O^×: cyc is the l-adic cyclotomic
> character, and ψ is read through the action on N-th roots of unity.

**Definition**

define $\mathord{\text{cycPowDirichlet}}$ as $\mathord{\text{cycCharIn}}\left(\left(\Gamma := \mathord{\text{Gal}}\left(\frac{\Omega}{\mathbb{Q}}\right)\right), O, \Omega, l\right)^{e} \cdot \mathord{\text{ψ.toUnitHom.comp}}\left(\mathord{\text{cycCharMod}}\left(\Omega, N\right)\right)$.

$$
\mathord{\text{cycPowDirichlet}} = \mathord{\text{cycCharIn}}\left(\left(\Gamma := \mathord{\text{Gal}}\left(\frac{\Omega}{\mathbb{Q}}\right)\right), O, \Omega, l\right)^{e} \cdot \mathord{\text{ψ.toUnitHom.comp}}\left(\mathord{\text{cycCharMod}}\left(\Omega, N\right)\right)
$$

**Lean declaration (line 17)**

```lean
noncomputable def cycPowDirichlet :=
  cycCharIn (Γ := Gal(Ω/ℚ)) O Ω l ^ e * ψ.toUnitHom.comp (cycCharMod Ω N)
```

## `vanishingCocycles`

> The O-module of locally constant maps x : Gal(Ω/ℚ) → B with x(gh) = x(g) + χ(g)x(h) (cocycles
> for the character χ) that vanish on the set s.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 22)**

```lean
noncomputable def vanishingCocycles (χ : Gal(Ω/ℚ) →* Oˣ) B [AddCommGroup B] [Module O B] (s :
  Set _) := locConst (O := O) B ⊓ ⟨⟨⟨{x | (∀ g h, x (g * h) = x g + (χ g).1 • x h) ∧ ∀ g ∈ s,
  x g = 0}, by simp_all; grind⟩, by simp⟩, by simp_all [smul_comm (χ _).1]⟩
```

## `inertiaOff`

> The elements of Gal(Ω/ℚ(μ_N)) lying in the inertia group of some place above neither l nor
> any prime of T.

**Definition**

Given natural number $N$, $l$, $N$ is nonzero, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{Nat.Primes}}\right)$ $T$, define $\mathord{\text{inertiaOff}}\left(N, l, T\right)$ as $\left\{ i \;\middle|\; \exists\, A,\quad \left(i \in \mathord{\text{cycloGalGroup}}\left(N\right) \land \mathord{\text{A.valuation}}\left(l\right) = 1 \land i \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)\right) \land \left(\forall\, r,\quad r \in T \Longrightarrow \neg \mathord{\text{A.valuation}}\left(\left(r : \Omega\right)\right) < 1\right) \right\}$.

$$
\mathord{\text{inertiaOff}}\left(N, l, T\right) = \left\{ i \;\middle|\; \exists\, A,\quad \left(i \in \mathord{\text{cycloGalGroup}}\left(N\right) \land \mathord{\text{A.valuation}}\left(l\right) = 1 \land i \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)\right) \land \left(\forall\, r,\quad r \in T \Longrightarrow \neg \mathord{\text{A.valuation}}\left(\left(r : \Omega\right)\right) < 1\right) \right\}
$$

**Lean declaration (line 28)**

```lean
def inertiaOff (N l : ℕ) [NeZero N] (T : Finset Nat.Primes) := {i | ∃ A, (i ∈ cycloGalGroup N ∧
  A.valuation l = 1 ∧ i ∈ inertiaGroup _ A) ∧ ∀ r ∈ T, ¬A.valuation (r : Ω) < 1}
```

## `component`

> The locally constant O/l^ν-valued cocycles for (cyc^eψ)⁻¹ vanishing at `cmConj`, on inertia over
> ℚ(μ_N) away from l, and on decomposition groups over ℚ(μ_{Nl^∞}) above l.

**Abbreviation**

Given parameter $\nu$, define $\mathord{\text{component}}\left(\nu\right)$ as $\mathord{\text{vanishingCocycles}}\left(\mathord{\text{cycPowDirichlet}}\left(l, e, \psi\right)^{-1}, \mathord{\text{QuotSpan}}\left(\left(l^{\nu} : O\right)\right), \mathord{\text{insert}}\left(\mathord{\text{cmConj}}, \mathord{\text{cycloGalGroup}}\left(N\right) \cap \left(\mathord{\text{inertiaAbove}}\left(\mathord{\text{placesDividing}}\left(\mathbb{Q}, l\right), \mathord{\text{ᶜ}}\right) \cup \mathord{\text{shaLocalSet}}\left(l, \mathbb{Q}, 1\right)\right)\right)\right)$.

$$
\mathord{\text{component}}\left(\nu\right) = \mathord{\text{vanishingCocycles}}\left(\mathord{\text{cycPowDirichlet}}\left(l, e, \psi\right)^{-1}, \mathord{\text{QuotSpan}}\left(\left(l^{\nu} : O\right)\right), \mathord{\text{insert}}\left(\mathord{\text{cmConj}}, \mathord{\text{cycloGalGroup}}\left(N\right) \cap \left(\mathord{\text{inertiaAbove}}\left(\mathord{\text{placesDividing}}\left(\mathbb{Q}, l\right), \mathord{\text{ᶜ}}\right) \cup \mathord{\text{shaLocalSet}}\left(l, \mathbb{Q}, 1\right)\right)\right)\right)
$$

**Lean declaration (line 33)**

```lean
noncomputable abbrev component ν := vanishingCocycles (cycPowDirichlet l e ψ)⁻¹ (QuotSpan (l ^ ν :
  O)) (insert cmConj (cycloGalGroup N ∩ (inertiaAbove (placesDividing ℚ l)ᶜ ∪ shaLocalSet l ℚ 1)))
```

## Lean context

```lean
variable {O} [CommRing O] {N} (l e : ℕ) [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  (ψ : DirichletCharacter O N)
```
