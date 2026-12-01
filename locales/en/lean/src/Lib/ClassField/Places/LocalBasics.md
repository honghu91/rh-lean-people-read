# Mathematical notes on `LocalBasics.lean`

Source file `src/Lib/ClassField/Places/LocalBasics.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Principal units, places above q, primes 1 mod m split in cyclotomic fields.

## `galUnitsRep`

> The action of Gal(Ω/ℚ) on the multiplicative group Ω^×, written additively, as a ℤ-linear
> representation.

**Abbreviation**

define $\mathord{\text{galUnitsRep}}$ as $\mathord{@}\mathord{\text{unitsRep}}\left(\mathord{\text{Gal}}, \frac{\Omega}{\mathbb{Q}}, \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{galUnitsRep}} = \mathord{@}\mathord{\text{unitsRep}}\left(\mathord{\text{Gal}}, \frac{\Omega}{\mathbb{Q}}, \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 14)**

```lean
noncomputable abbrev galUnitsRep := @unitsRep Gal(Ω/ℚ) Ω _ _ _
```

## `principalUnits`

> The principal units of the valuation subring B of ℚ̄ (elements congruent to 1 modulo its
> maximal ideal), as a subgroup of ℚ̄^× written additively.

**Definition**

Given parameter of type $\mathord{\text{ClosurePlace}}$ $B$, define $\mathord{\text{principalUnits}}\left(B\right)$ as $\mathord{\text{B.principalUnitGroup.toAddSubgroup}}$ with values of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)$.

$$
\mathord{\text{principalUnits}}\left(B\right) = \mathord{\text{B.principalUnitGroup.toAddSubgroup}}
$$

**Lean declaration (line 18)**

```lean
noncomputable def principalUnits (B : ClosurePlace) : AddSubgroup (DiscreteUnits Ω) :=
  B.principalUnitGroup.toAddSubgroup
```

## `exists_isPlaceOver_prime`

**Lemma**

assuming $\mathord{\text{B.valuation}}\left(q\right)$ is less than $1$ (denoted by $h$), There exists parameter of type $\mathord{\text{FinPlace}}\left(\mathbb{Q}\right)$ $v$ such that $\mathord{\text{IsPlaceOver}}\left(B, v\right)$ holds and ($\mathord{\text{v.q}}$ equals $q$ and $\mathord{\text{ordRat}}\left(\mathbb{Q}, B, \mathord{\text{.ofNeZero}}\left(q, \mathord{\text{NeZero.out}}\right)\right)$ equals $1$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{B.valuation}}\left(q\right) < 1, \\
\exists\, v : \mathord{\text{FinPlace}}\left(\mathbb{Q}\right),\quad \mathord{\text{IsPlaceOver}}\left(B, v\right) \land \mathord{\text{v.q}} = q \land \mathord{\text{ordRat}}\left(\mathbb{Q}, B, \mathord{\text{.ofNeZero}}\left(q, \mathord{\text{NeZero.out}}\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma exists_isPlaceOver_prime (h : B.valuation q < 1) : ∃ v : FinPlace ℚ, IsPlaceOver B v ∧ v.q =
  q ∧ ordRat ℚ B (.ofNeZero q NeZero.out) = 1
```

## `decompGroup_le_cycloGalGroup`

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 25)**

```lean
lemma decompGroup_le_cycloGalGroup (h : B q < 1) (k : q ≡ 1 [MOD m]) : decompGroup _ B ≤
  cycloGalGroup m := by
  obtain ⟨⟨_, v, ⟨⟩, _⟩, c⟩ := exists_isPlaceOver_prime h, k.coprime_of_modEq_one.valuation_eq_one h
  exact (v.exists_isFrob _).rec fun _ f ↦ v.decompGroup_le f Fact.out (fun _ ↦
    (cycCharMod_of_mem_inertiaGroup · c)) ((f.mem_ker_cycCharMod_iff c).2 k)
```

## Lean context

```lean
variable {q m : ℕ} [NeZero m] {B : ClosurePlace} [Fact q.Prime]
```
