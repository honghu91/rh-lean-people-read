# Mathematical notes on `HyperbolicSplitting.lean`

Source file `src/Lib/Weil/MixedModel/HyperbolicSplitting.lean`

Declarations identified: 1.
Declarations shown in the original Lean: 1.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Standard polarisation of the hyperbolic space as a splitting.

## `hyperbolicSplitting`

> The splitting of hyperbolic space of rank 2p over the zero space, with l the first p and k
> the last p basis vectors.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 10)**

```lean
noncomputable def hyperbolicSplitting E p [Field E] [CMType E] [WeilData E] [Fintype p] :
  (hypSpace E p).Splitting (stdSpace E Empty)
  p := by use .fromRows 0 1, .fromRows 1 0, 0 <;> first | (ext ⟨⟩; done) | simp +arith
```
