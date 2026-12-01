# Mathematical notes on `FormRepresentation.lean`

Source file `src/Lib/Adelic/CuspForms/FormRepresentation.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Algebraic modular forms: invariant inner product, finite dimension per level.

## `exists_isUnitary_formTranslation`

> The space of forms of weight κ on a positive definite V carries an inner product for which
> right translation is unitary.

**Lemma**

There exists parameter $B$ such that $\mathord{\text{IsUnitary}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), B\right)$ holds.

$$
\exists\, B,\quad \mathord{\text{IsUnitary}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), B\right)
$$

**Lean declaration (line 17)**

```lean
lemma exists_isUnitary_formTranslation : ∃ B, IsUnitary (V.formTranslation κ) B
```

## `finite_formTranslation_levelSpace`

> For an open subgroup K of the finite adelic points and a character χ of K, the forms of
> weight κ on a positive definite V on which K acts through χ form a finite-dimensional
> complex vector space.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 29)**

```lean
lemma finite_formTranslation_levelSpace {K : Subgroup _} (hK : K.IsOpen) (χ : K →* ℂ := 1) :
  Module.Finite ℂ (levelSpace (V.formTranslation κ) K χ) :=
  @finiteDimensional_of_le _ _ _ _ _ _ _ (finite_levelSpace_smoothFormRep (H := .of_le
  inf_le_right (hK.and isOpen_Kf)) (χ := χ.comp (inclusion inf_le_left))) fun _ h k ↦ h ⟨k, k.2.1⟩
```

## Lean context

```lean
open Submodule Subgroup ComplexOrder

namespace Space

variable {E n} [Field E] [Fintype n] [CMType E] (V : Space E n 1) (κ)
```
