# Mathematical notes on `LValueRatio.lean`

Source file `src/New/Exchange/LValueRatio.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Finitely many pairs (character, integer), from finiteness of tame Hecke characters.
> Powers of tame characters, m-fold twists, characters of the chain. Ratio of twisted to untwisted
> Hecke L-value; the trivial twist.

## `Data.finite_pair`

> Pairs are finitely many.

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{@}\mathord{\text{Pair}}\left(P, D\right)\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{@}\mathord{\text{Pair}}\left(P, D\right)\right)
$$

**Lean declaration (line 14)**

```lean
instance Data.finite_pair : Finite (@Pair P D)
```

## `Data.TameChar.pow`

> For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q
> and tame part ψⁿ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 22)**

```lean
noncomputable def Data.TameChar.pow ϑ n :=
  @mk P D (toAutChar ϑ ^ n) _ (ϑ.ψ ^ n) (mod_cast ϑ.hasWeight.zpow n) (by simp_all [ϑ.5]) ϑ.6 ϑ.7
```

## `Data.MFoldTwist`

> An m-fold twist: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and 1 ≤ n ≤
> m.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 27)**

```lean
structure Data.MFoldTwist (D :
  Data P) extends D.Twist where pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, ψ w ^ n ≠ 1
```

## `Data.chainChar`

> For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for
> lift j of a chain; μ_j⁰ = `Data.μ₀` j.

**Abbreviation**

Given parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\mathord{\text{ϑ}}$, $j$, define $\mathord{\text{Data.chainChar}}\left(D, \mathord{\text{ϑ}}, j\right)$ as $\mathord{\text{D.liftChar}}\left(\mathord{\text{.pow}}\left(\mathord{\text{ϑ}}, j\right), j\right)$.

$$
\mathord{\text{Data.chainChar}}\left(D, \mathord{\text{ϑ}}, j\right) = \mathord{\text{D.liftChar}}\left(\mathord{\text{.pow}}\left(\mathord{\text{ϑ}}, j\right), j\right)
$$

**Lean declaration (line 32)**

```lean
noncomputable abbrev Data.chainChar (D : Data P) ϑ j := D.liftChar (.pow ϑ j) j
```

## `Data.instOneTws`

**Typeclass instance**

Given parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, provide an instance of $\mathord{\text{One}}\left(\mathord{\text{D.MFoldTwist}}\right)$.

$$
\mathord{\text{One}}\left(\mathord{\text{D.MFoldTwist}}\right)
$$

**Lean declaration (line 34)**

```lean
noncomputable instance Data.instOneTws (D : Data P) : One D.MFoldTwist
```

## `Data.instCoeTwsTwist`

**Typeclass instance**

Given parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, provide an instance of $\mathord{\text{Coe}}\left(\mathord{\text{D.MFoldTwist}}, \mathord{\text{D.Twist}}\right)$.

$$
\mathord{\text{Coe}}\left(\mathord{\text{D.MFoldTwist}}, \mathord{\text{D.Twist}}\right)
$$

**Lean declaration (line 36)**

```lean
instance Data.instCoeTwsTwist (D : Data P) : Coe D.MFoldTwist D.Twist
```

## `Data.MFoldTwist.powTwist`

> For an m-fold twist ϑ and 1 ≤ n ≤ m, the power ϑⁿ as a twist.

**Definition**

Given parameter $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{LiftIndex}}\left(D\right)$ $n$, define $\mathord{\text{Data.MFoldTwist.powTwist}}\left(\mathord{\text{ϑ}}, n\right)$ as $\mathord{\text{Twist.mk}}\left(\mathord{\text{ϑ.pow}}\left(n\right), \mathord{@}\mathord{\text{pow\_ne\_one}}\left(P, D, \mathord{\text{ϑ}}, n, \mathord{\text{n.2}}\right)\right)$.

$$
\mathord{\text{Data.MFoldTwist.powTwist}}\left(\mathord{\text{ϑ}}, n\right) = \mathord{\text{Twist.mk}}\left(\mathord{\text{ϑ.pow}}\left(n\right), \mathord{@}\mathord{\text{pow\_ne\_one}}\left(P, D, \mathord{\text{ϑ}}, n, \mathord{\text{n.2}}\right)\right)
$$

**Lean declaration (line 39)**

```lean
noncomputable def Data.MFoldTwist.powTwist ϑ (n : LiftIndex D) :=
  Twist.mk (ϑ.pow n) (@pow_ne_one P D ϑ n n.2)
```

## `Data.twist_one_spec`

This declaration is shown in the original Lean. Unsupported term ∅.

**Lean declaration (line 42)**

```lean
lemma Data.twist_one_spec : ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).1 = 1) ∧
  (1 : D.Twist).Q = ∅ := by tauto
```

## `Data.Pair.ratio`

> The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)|, Euler factors removed at the chosen places above g in
> both, and at Q in the numerator.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 47)**

```lean
noncomputable def Data.Pair.ratio (p : D.Pair) (ϑ : D.TameChar) (s : ℤˣ := 1) := (‖(p.ν *
  ϑ.toAutChar ^ s.1)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z‖ / ‖p.ν⁻¹.L {w | D.IsChosen w} p.z‖ : ℂ)
```

## Lean context

```lean
variable {P : Parameters} {D : Data P}
```
