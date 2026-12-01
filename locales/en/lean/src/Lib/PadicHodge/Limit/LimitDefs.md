# Mathematical notes on `LimitDefs.lean`

Source file `src/Lib/PadicHodge/Limit/LimitDefs.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Limits of crystalline representations with bounded weights are crystalline (known
> result; see Lib.PadicHodge.Limit.LocalLimit).
> 
> This file: A_max periods embed in B_max periods; crystalline with weights in [0,h]; bundled
> representations.

## `periodTensorMap_injective`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 14)**

```lean
lemma periodTensorMap_injective [Flat ℤ_[p] T] : (periodTensorMap _ _ .id : Amax ⊗[_] T →
  Bcris ⊗ T).Injective := Flat.rTensor_preserves_injective_linearMap (Algebra.algHom ..).toLinearMap
  (injective_BPlus_Bcris.comp injective_Amax_BPlus)
```

## `IsCrystallineUpTo`

> The representation is crystalline and all its Hodge–Tate jumps, at every γ: R → C_p, lie in
> [0, h].

**Definition of the proposition**

For any natural number $h$, parameter of type $\mathord{\text{Representation}}\left(R, \Gamma, T\right)$ $\rho$, $\mathord{\text{IsCrystalline}}\left(\rho\right)$ holds and (For any parameter $\gamma$, $k$, if $\mathord{\text{jump}}\left(\rho, \gamma, k\right)$ does not equal $0$, then $0$ is less than or equal to $k$ and $k$ is less than or equal to $h$).

$$
\begin{gathered}
\forall\, h\in \mathbb{N},\; \rho : \mathord{\text{Representation}}\left(R, \Gamma, T\right), \\
\mathord{\text{IsCrystalline}}\left(\rho\right) \land \left(\forall\, \gamma, k,\quad \mathord{\text{jump}}\left(\rho, \gamma, k\right) \ne 0 \Longrightarrow 0 \le k \land k \le h\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
def IsCrystallineUpTo (h : ℕ) (ρ : Representation R Γ T) := IsCrystalline ρ ∧ ∀ γ k,
  jump ρ γ k ≠ 0 → 0 ≤ k ∧ k ≤ h
```

## `PadicRep`

> A representation of Γ over Q̄_p of some finite dimension: a finite index type m with a group
> homomorphism r from Γ to GL_m(Q̄_p), with no continuity required.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 25)**

```lean
structure PadicRep Γ [Group Γ] p [ThePrime p] where
  {Index : Type} [fintypeIndex : Fintype Index] (rep : Γ →* GL Index (PadicAlgCl p))
```

## `applyVec`

> For a Z_p-linear map u from T to square matrices over Q̄_p and a vector v, the Z_p-linear
> map sending x to u(x)v.

**Abbreviation**

Given parameter $m$, $m$ is a finite type, parameter of type $T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{Matrix}}\left(m, m, \mathord{\text{PadicAlgCl}}\left(p\right)\right)$ $u$, parameter $v$, define $\mathord{\text{applyVec}}\left(m, u, v\right)$ as $\mathord{\text{Matrix.mulVecBilin}}\left(\mathord{\text{\_}}, \mathord{\text{ℤ\_}}\left[p\right]\right).\mathord{\text{flip}}\left(v\right) \circ \mathord{\text{ₗ}}\left(u\right)$.

$$
\mathord{\text{applyVec}}\left(m, u, v\right) = \mathord{\text{Matrix.mulVecBilin}}\left(\mathord{\text{\_}}, \mathord{\text{ℤ\_}}\left[p\right]\right).\mathord{\text{flip}}\left(v\right) \circ \mathord{\text{ₗ}}\left(u\right)
$$

**Lean declaration (line 32)**

```lean
noncomputable abbrev applyVec {m} [Fintype m] (u : T →ₗ[ℤ_[p]] Matrix m m (PadicAlgCl p)) v :=
  (Matrix.mulVecBilin _ ℤ_[p]).flip v ∘ₗ u
```

## Lean context

```lean
open TensorProduct Module

variable {p} [ThePrime p] {Γ T R : Type} [Group Γ] [OverGp Γ p] [AddCommGroup T] [Module ℤ_[p] T]
  [CommRing R] [Module R T] [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] R T]

attribute [instance] PadicRep.fintypeIndex
```
