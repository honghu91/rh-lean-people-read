# Mathematical notes on `MixedCartan.lean`

Source file `src/Lib/GLn/Dual/MixedCartan.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
> see Lib.GLn.Branching.Branching).
> 
> This file: Integral isometric Cartan component of a Weyl module tensor a dual Weyl module.

## `mixedWeight`

> The column multiplicity function sending (τ,i) to kp_τ(i) + km_τ(|n|−i), with truncated
> subtraction of natural numbers.

**Abbreviation**

Given parameter $\tau$, $i$, define $\mathord{\text{mixedWeight}}\left(\tau, i\right)$ as $\mathord{\text{kp}}\left(\tau, i\right) + \mathord{\text{km}}\left(\tau, \mathord{\text{card}}\left(n\right) - i\right)$.

$$
\mathord{\text{mixedWeight}}\left(\tau, i\right) = \mathord{\text{kp}}\left(\tau, i\right) + \mathord{\text{km}}\left(\tau, \mathord{\text{card}}\left(n\right) - i\right)
$$

**Lean declaration (line 15)**

```lean
abbrev mixedWeight τ i := kp τ i + km τ (card n - i)
```

## `PolyRep.MixedCartanEmbedding`

> An integral isometry Δ_l → Δ_kp ⊗ Δ_km of Weyl lattices with integral left inverse, sending
> ev₁ to ev₁ ⊗ ev_{w₀} (w₀ the reversal) and intertwining ∏_τ det(g_τ)^{−∑_{0<i<|n|}
> km_τ(i)}·S_l(g) with S_kp(g) ⊗ S_km(g⁻ᵀ) in characteristic 0.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 20)**

```lean
structure PolyRep.MixedCartanEmbedding where
  matrix : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n l) ℤ
  hasLeftInv : HasLeftInv matrix
  gram_eq : matrixᵀ * weylGram n kp ⊗ₖ weylGram n km * matrix = weylGram _ _
  top R [Field R] [CharZero R] : let v {κ} p := weylEval (R := R) _ κ (permArray fun _ a ↦
      p (equivFin n a))
    matrix.map (↑) *ᵥ v Fin.val = (vecMulVec (v (·.rev)) (v Fin.val)).vec
  intertwines {R} [Field R] [CharZero R] (g : Φ → GL n R) v :
    matrix.map (↑) *ᵥ weylRep l (-∑ i ∈ Ico 1 (card n),
    km · i) g *ᵥ v = schur kp (g ·) ⊗ₖ schur _ (fun τ ↦ (g τ)⁻¹.1ᵀ) *ᵥ matrix.map (↑) *ᵥ v
```

## `nonempty_mixedCartanEmbedding`

> Duality for Weyl lattices: for all column counts kp and km, a map `PolyRep.MixedCartanEmbedding`
> exists from the lattice with column counts kp_τ(i) + km_τ(|n| − i) to Δ_kp ⊗ Δ_km, that is, an
> equivariant integral isometry with integral left inverse sending ev₁ to ev₁ ⊗ ev_{w₀}.

**Lemma**

$\mathord{\text{Nonempty}}\left(\mathord{\text{MixedCartanEmbedding}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}, \mathord{\text{mixedWeight}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}\right)\right)\right)$ holds.

$$
\mathord{\text{Nonempty}}\left(\mathord{\text{MixedCartanEmbedding}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}, \mathord{\text{mixedWeight}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}\right)\right)\right)
$$

**Lean declaration (line 34)**

```lean
lemma nonempty_mixedCartanEmbedding :
  Nonempty (MixedCartanEmbedding n kp km (mixedWeight n kp km))
```

## `mixedCartan`

> A chosen element of `PolyRep.MixedCartanEmbedding` for l = `mixedWeight` n kp km: an integral
> map Δ_l → Δ_kp ⊗ Δ_km together with its laws.

**Definition**

define $\mathord{\text{mixedCartan}}$ as $\mathord{\text{nonempty\_mixedCartanEmbedding}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}\right).\mathord{\text{some}}$.

$$
\mathord{\text{mixedCartan}} = \mathord{\text{nonempty\_mixedCartanEmbedding}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}\right).\mathord{\text{some}}
$$

**Lean declaration (line 47)**

```lean
noncomputable def mixedCartan := (nonempty_mixedCartanEmbedding n kp km).some
```

## Lean context

```lean
open Finset Matrix Kronecker Fintype PolyRep MatMul

variable {Φ} (n) [Fintype Φ] [Fintype n] (kp km l : Φ → ℕ → ℕ)
```
