# Mathematical notes on `ColumnCoords.lean`

Source file `src/New/Filling/ColumnCoords.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> This file: Dictionary between adelic groups and frame coordinates; columns in orthonormal
> coordinates.

## `mem_unipotent_iff`

**Lemma**

For any parameter $g$, ($g$ belongs to $\mathord{\text{Y.unipotent}}$ if and only if $\mathord{\text{h.adelicEquiv}}\left(g\right)$ belongs to $\mathord{\text{besselU}}$) and ($g$ belongs to $\mathord{\text{Y.besselGroup}}$ if and only if $\mathord{\text{h.adelicEquiv}}\left(g\right)$ belongs to $\mathord{\text{besselS}}$).

$$
\begin{gathered}
\forall\, g, \\
\left(g \in \mathord{\text{Y.unipotent}} \iff \mathord{\text{h.adelicEquiv}}\left(g\right) \in \mathord{\text{besselU}}\right) \land \left(g \in \mathord{\text{Y.besselGroup}} \iff \mathord{\text{h.adelicEquiv}}\left(g\right) \in \mathord{\text{besselS}}\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma mem_unipotent_iff {g} : (g ∈ Y.unipotent ↔ h.adelicEquiv g ∈ besselU) ∧ (g ∈ Y.besselGroup ↔
  h.adelicEquiv g ∈ besselS)
```

## `adelicToFin_adelicEquiv_inclX`

**Lemma**

For any parameter $a$, $\mathord{\text{S.adelicToFin}}\left(\mathord{\text{h.adelicEquiv}}\left(\mathord{\text{Y.inclX}}\left(a\right)\right)\right)$ equals $\mathord{\text{S.inclHFin}}\left(\mathord{\text{a.2}}\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{S.adelicToFin}}\left(\mathord{\text{h.adelicEquiv}}\left(\mathord{\text{Y.inclX}}\left(a\right)\right)\right) = \mathord{\text{S.inclHFin}}\left(\mathord{\text{a.2}}\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma adelicToFin_adelicEquiv_inclX a : S.adelicToFin (h.adelicEquiv (Y.inclX a)) =
  S.inclHFin a.2
```

## `finiteEquiv_inclX`

**Lemma**

For any parameter $a$, $\mathord{\text{h.finiteEquiv}}\left(\mathord{\text{Y.inclX}}\left(a\right).2\right)$ equals $\mathord{\text{S.inclHFin}}\left(\mathord{\text{a.2}}\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{h.finiteEquiv}}\left(\mathord{\text{Y.inclX}}\left(a\right).2\right) = \mathord{\text{S.inclHFin}}\left(\mathord{\text{a.2}}\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma finiteEquiv_inclX a : h.finiteEquiv (Y.inclX a).2 = S.inclHFin a.2
```

## `adelicToInf_inclX`

This declaration is shown in the original Lean. Expected ,, found ▸.

**Lean declaration (line 30)**

```lean
lemma adelicToInf_inclX a : S.adelicToInf (h.adelicEquiv (Y.inclX a)) = (toBesselH 𝔰 1 ⟨a.1 ·,
  @signMatrix_one .. ▸ (a.1 _).2⟩) := by
  ext _ (_ | (_ | _) | _) (_ | (_ | _) | _) <;>
    simp [h.index_eq, adelicToInf_apply, one_apply, apply_ite Prod.fst, ite_apply] <;>
    first | rfl | lia | (split_ifs <;> simp_all; lia)
```

## `weylBesselEquiv`

> A linear isomorphism A from Weyl coordinates of type kw to Bessel coordinates with Av·W(gy)
> = A(S_kw(gᵀ)v)·W(y) for g in ∏_v U(X₀), W the Bessel function, S_kw the Schur matrix.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 38)**

```lean
noncomputable def weylBesselEquiv : {A : _ ≃ₗ[ℂ] _ // ∀ (g : _ → _) y v, A v ⬝ᵥ S.besselFn
  ((toBesselH 𝔰 1 <| g ·) * y) = A (schur kw (g · |>.1.1ᵀ) *ᵥ v) ⬝ᵥ S.besselFn y} := by
  choose A A' _ _ t using (h.1 · |>.2)
  let e := (funUnique Unit (WeylIndex 𝔰.κ kw)).symm.trans (piComm _)
  use toLinearEquivRight'OfInv (?_ : (kroneckerPi A').submatrix id e * (kroneckerPi A).submatrix e
    id = 1) ?_ <;> simp [← coe_refl, ← kroneckerPi_mul, *]
  intros; rw [← vecMul_transpose]; repeat erw [← dotProduct_mulVec]
  congr 1; ext; simpa [mulVec_eq_sum, Fintype.prod_sum, reindex_equiv e,
    schur_apply_eq_prod (κ := kw)] using! congr(∏ v, $(t v ..) _)
```

## `columnCoords`

> The isomorphism from algebraic forms of weight (kw, 0) and level Kc on U(X₀) to ℓ²(classes ×
> coordinates): evaluate at class representatives, then change coordinates by
> `Filling.Fits.weylBesselEquiv`.

This declaration is shown in the original Lean. Unsupported symbol ≪.

**Lean declaration (line 51)**

```lean
noncomputable def columnCoords : levelSpace (algFormRep kw 0) S.columnLevel ≃ₗ[ℂ] EuclideanSpace ℂ
  (S.Classes × S.BesselCoord) := freeLevelEquiv _ _ 1 S.aut_columnLevel ≪≫ₗ .piCongrRight (fun _ ↦
  h.weylBesselEquiv.1) ≪≫ₗ .symm (WithLp.linearEquiv .. ≪≫ₗ .curry ..)
```

## Lean context

```lean
open Equiv Grading Matrix

namespace Filling.Fits

attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH

variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)
```
