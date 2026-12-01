# Mathematical notes on `JetRename.lean`

Source file `src/Lib/General/Algebra/JetRename.lean`

Declarations identified: 1.
Declarations shown in the original Lean: 1.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: The Fischer pairing is preserved by an injective renaming of the variables.

## `jet_rename`

> The jet pairing P(∂)F(0) of a polynomial P with a power series F over a commutative ring is
> unchanged when both are renamed along an injective map of variables.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 10)**

```lean
lemma jet_rename {σ τ R} (e : σ ↪ τ) [CommRing R] {P Q} (h : .rename e P = Q) F :
    jet R Q (F.rename e) = jet R P F := h ▸ P.induction_on' (by
  simp [MvPolynomial.rename_monomial, ← Finsupp.embDomain_eq_mapDomain, Finsupp.prod]) (by aesop)
```
