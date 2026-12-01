# Mathematical notes on `SelmerMembership.lean`

Source file `src/Lib/ClassField/GreenbergWiles/SelmerMembership.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
> Lib.ClassField.GreenbergWiles.GreenbergWilesBound).
> 
> Set-up used by: Greenberg–Wiles formula, as a lower bound for the dual side.
> 
> This file: Membership in Selmer groups of cocycles; dropping conditions and places where
> unramified.

## `mem_selmerModule_iff`

**Lemma**

$c$ belongs to $\mathord{\text{selmerModule}}\left(\rho, S, L, B\right)$ if and only if ((For any parameter $g$, $h$, $c\left(g \cdot h\right)$ equals $c\left(g\right) + \rho\left(g\right) \cdot c\left(h\right)$) and ((For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaAbove}}\left(\mathord{\text{Sᶜ}}\right)$, then $c\left(g\right)$ equals $0$) and ($c$ belongs to $\mathord{\text{obeying}}\left(L, B\right)$ and $\mathord{\text{IsLocallyConstant}}\left(c\right)$ holds))).

$$
c \in \mathord{\text{selmerModule}}\left(\rho, S, L, B\right) \iff \left(\forall\, g, h,\quad c\left(g \cdot h\right) = c\left(g\right) + \rho\left(g\right) \cdot c\left(h\right)\right) \land \left(\forall\, g,\quad g \in \mathord{\text{inertiaAbove}}\left(\mathord{\text{Sᶜ}}\right) \Longrightarrow c\left(g\right) = 0\right) \land c \in \mathord{\text{obeying}}\left(L, B\right) \land \mathord{\text{IsLocallyConstant}}\left(c\right)
$$

**Lean declaration (line 17)**

```lean
lemma mem_selmerModule_iff : c ∈ selmerModule ρ S L B ↔ (∀ g h, c (g * h) = c g + ρ g • c h) ∧
  (∀ g ∈ inertiaAbove Sᶜ, c g = 0) ∧ c ∈ obeying L B ∧ IsLocallyConstant
  c
```

## `selmerModule_mono`

> A member c of the Selmer module for (S, L) lies in that for (T, K) if K ⊆ L and c vanishes
> on inertia at all places of S outside T.

This declaration is shown in the original Lean. Unsupported symbol \.

**Lean declaration (line 23)**

```lean
lemma selmerModule_mono (k : c ∈ selmerModule ρ S L B) (l : K ⊆ L) (h : ∀ v ∈ S \ T,
  ∀ g ∈ inertiaAbove {v}, c g = 0 := by simp) :
  c ∈ selmerModule ρ T K B := by simp_all [mem_selmerModule_iff, obeying, inertiaAbove]; grind
```

## Lean context

```lean
open Matrix.Module

variable {E : Type} {Λ n B} [Field E] [EmbeddedNumberField E] [CommRing Λ] [Fintype n]
  [AddCommGroup B] [Module Λ B] {ρ : Gal(Ω/E) → Matrix n n Λ} {S T L K c}
```
