# Mathematical notes on `MiddleGroupEmbedding.lean`

Source file `src/Lib/Adelic/Poincare/MiddleGroupEmbedding.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation
> (known result; see Lib.Adelic.Poincare.BesselSubgroup).
> 
> Set-up used by: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation.
> 
> This file: Block embedding of U(k) onto the reductive part H of the Bessel subgroup.

## `toBesselH`

> The embedding of the unitary group of the identity form on A^κ into the unitary group of the
> whole space with middle form `Shape.middleGram` N,
> acting on X₀ and fixing the other basis vectors.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 17)**

```lean
@[local simp, simps! -isSimp apply_coe_val] noncomputable def toBesselH {A} [CommRing A] [StarRing
  A] (𝔰 : Shape) (N : A) := ((Units.map
  ⟨⟨(Matrix.fromBlocks 1 0 0 <| ·.fromBlocks 0 0 1 |>.fromBlocks 0 0 1), by simp⟩, by simp⟩).comp
  (U 1).subtype).codRestrict (𝔰.middleGram N).G (by simp [↓mem_U, middleGram])
```

## `toBesselH_mem`

**Lemma**

For any parameter $u$, $\mathord{\text{toBesselH}}\left(\mathord{\text{𝔰}}, N, u\right)$ belongs to $\mathord{\text{besselH}}$.

$$
\begin{gathered}
\forall\, u, \\
\mathord{\text{toBesselH}}\left(\mathord{\text{𝔰}}, N, u\right) \in \mathord{\text{besselH}}
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
@[simp] lemma toBesselH_mem u : toBesselH 𝔰 N u ∈ besselH
```

## `exists_toBesselH_eq`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 26)**

```lean
lemma exists_toBesselH_eq {h} (hh : h ∈ besselH) (hN : IsUnit N := by simp) : ∃ u, h =
  toBesselH 𝔰 N u := by
  cases by simpa [floorGroup_apply hh, mem_U, middleGram, hN.mul_right_eq_zero] using h.2
  use U.of (by simp)
    (h.1.1.submatrix 𝔰.indexX₀ 𝔰.indexX₀) ?_ <;> ext : 2 <;> simp [floorGroup_apply hh] <;> aesop
```

## `exists_besselU_mul_toBesselH`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 32)**

```lean
lemma exists_besselU_mul_toBesselH [TraceOne A] [IsHermUnit (𝔰.middleGram N).splitGram] {s} (h :
  s ∈ besselS) (hN : IsUnit N := by simp) :
  ∃ u ∈ besselU, ∃ g, s = u * toBesselH 𝔰 N g := by grind [mem_besselS, exists_toBesselH_eq]
```

## Lean context

```lean
attribute [local simp] Matrix.mul_apply splitGram

attribute [local simp←] Matrix.ext_iff

variable {A : Type} [CommRing A] [StarRing A] {𝔰} {N : A}
```
