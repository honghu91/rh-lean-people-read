# Mathematical notes on `Kronecker.lean`

Source file `src/Lib/Weil/DualPair/Kronecker.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: The Kronecker product map U(S)×U(T) → unitary group of Hom(S,T).

## `kroneckerGL`

> The Kronecker product x ⊗ y of invertible matrices x and y over a commutative semiring, as
> an invertible matrix with inverse x⁻¹ ⊗ y⁻¹.

This declaration is shown in the original Lean. Expected ,, found ⊗.

**Lean declaration (line 19)**

```lean
@[local simp] noncomputable def kroneckerGL [CommSemiring R] (x : GL m R) (y : GL n R) :
    GL (m × n) R := ⟨x ⊗ₖ y, ↑x⁻¹ ⊗ₖ ↑y⁻¹, by simp, by simp⟩
```

## `U.kron`

> For SK = 1 and J = T ⊗ Kᵀ, the homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ from U(S) × U(T) to U(J):
> the action x ↦ hxg⁻¹ on matrices.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 24)**

```lean
@[simps! apply_coe_val] noncomputable def U.kron [CommRing R] [StarRing R] {S K : Matrix n n R}
    {T : Matrix m m R} {J} (hS : S * K = 1) (h : J = T ⊗ₖ Kᵀ) : U S × U T →* U J := .mk'
  (fun p ↦ ⟨kroneckerGL p.2 (transposeGL p.1⁻¹), by simpa [U, inv_eq_right_inv hS, h,
                 conjTranspose_nonsing_inv] using! congr($(p.2.2) ⊗ₖ $(p.1.2)⁻¹ᵀ)⟩) (by aesop)
```

## `map_kronecker`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 29)**

```lean
lemma map_kronecker {a b c d R S} [Ring R] [Ring S] (f : R →+* S) (A : Matrix a b R)
    (B : Matrix c d R) : (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by aesop
```

## Lean context

```lean
open Matrix Kronecker

scoped[Kronecker] attribute [simp] conjTranspose_kronecker det_kronecker' transpose_map
  conjTranspose_transpose_eq_transpose_conjTranspose

scoped[Kronecker] attribute [simp ←] mul_kronecker_mul transpose_mul

variable {m n R : Type*} [Fintype m] [Fintype n]
```
