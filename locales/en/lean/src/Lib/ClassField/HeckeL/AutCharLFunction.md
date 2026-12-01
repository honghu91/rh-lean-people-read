# Mathematical notes on `AutCharLFunction.lean`

Source file `src/Lib/ClassField/HeckeL/AutCharLFunction.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
> (known result; see Lib.ClassField.HeckeL.HeckeContinuation).
> 
> Part of: ℓ-adic avatar of an algebraic Hecke character and its local behaviour (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
> (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: L-function of a base-changed U(1) character: type, symmetry, non-vanishing for s ≥ 1.

## `IsHeckeOfType.toAlgebraic`

> For ψ a character of finite ideles of type m(Φ_w) − m(Φ̄_w), with m(Φ_w) + m(Φ̄_w) = k
> constant, the algebraic Hecke character ψ|·|^{k/2} of infinity type m.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 24)**

```lean
def IsHeckeOfType.toAlgebraic : AlgHeckeChar E :=
  ⟨(ψ * .toHomUnits ⟨⟨(finIdeleAbs · |>.sqrt), by simp⟩, id (by
  simp [finIdeleAbs])⟩ ^ k, .ofAdd m), (_ ⊓ idelesUnitOff ∅).isOpen_mono (by aesop_cat (add simp
  [finIdeleAbs, ideleAbs_eq_prod_of_v_eq_one])) (H.1.and (isOpen_idelesUnitOff _)), fun x ↦ by
  simp [abs_norm_eq_prod_norm_sq, eq_inv_of_mul_eq_one_left (H.2 x), prod_embeddings_eq_prod_pairs,
    sqrt_prod, ← prod_zpow, ← mul_inv, ← prod_mul_distrib]; congr! 1
  simp [← hk ‹_›, div_zpow, zpow_add₀, zpow_sub₀, field, ← mul_zpow, mul_conj', sq]⟩
```

## `IsHeckeOfType.toAlgebraic_locIdele`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 32)**

```lean
@[simp] lemma IsHeckeOfType.toAlgebraic_locIdele w x : ((H.toAlgebraic hk).1.1 (locIdele w x)).1 =
  ψ (locIdele w x) * √w.q ^ (k * (Valued.v x.1).log) := by simp [toAlgebraic,
  norm_locField_eq_q_zpow, sqrt_eq_rpow, zpow_mul', ← rpow_zpow_comm]
```

## `HeckeChar.isHeckeOfType_finPart`

> If the unitary Hecke character χ is z ↦ ∏_w (z_w/|z_w|)^{n_w} at infinity, its finite part
> has type n: open kernel, and inverse to ∏_w (Φ_w x/|Φ_w x|)^{n_w} on E^×.

**Lemma**

assuming For any parameter $z$, $\mathord{\text{χ.1}}\left(\mathord{\text{.map}}\left(\mathord{\text{.inl}}\,\ldots, z\right)\right)$ equals $\prod_{w} \frac{\mathord{\text{z.1}}\left(w\right)}{\left\lVert \mathord{\text{z.1}}\left(w\right) \right\rVert}^{n\left(w\right)}$ (denoted by $h$), $\mathord{\text{IsHeckeOfType}}\left(\mathord{\text{χ.finPart}}, n\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, z,\quad \mathord{\text{χ.1}}\left(\mathord{\text{.map}}\left(\mathord{\text{.inl}}\,\ldots, z\right)\right) = \prod_{w} \frac{\mathord{\text{z.1}}\left(w\right)}{\left\lVert \mathord{\text{z.1}}\left(w\right) \right\rVert}^{n\left(w\right)}, \\
\mathord{\text{IsHeckeOfType}}\left(\mathord{\text{χ.finPart}}, n\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma HeckeChar.isHeckeOfType_finPart (h : ∀ z, χ.1 (.map (.inl ..) z) = ∏ w,
  (z.1 w / ‖z.1 w‖) ^ n w) : IsHeckeOfType χ.finPart n
```

## `WeilData.charUnramifiedAt_upsilon`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $v$, assuming an instance of $\mathord{\text{SplittingChar}}\left(E\right)$ is available, $\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{υ.finPart}}, v\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{SplittingChar}}\left(E\right)\right],\; v : \mathord{\text{FinPlace}}\left(E\right), \\
\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{υ.finPart}}, v\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma WeilData.charUnramifiedAt_upsilon [SplittingChar E] (v : FinPlace E) : CharUnramifiedAt
  υ.finPart v
```

## `AutChar.L`

> The partial Hecke L-function of the character x ↦ ν(x/x̄) of E, without the Euler factors at
> S ∪ S̄.

**Definition**

Given parameter $S$, define $\mathord{\text{AutChar.L}}\left(S\right)$ as $\mathord{\text{eulerProd}}\left(\mathord{\text{heckeCoeff}}\left(\mathord{\text{ν.baseChange.finPart}}, \mathord{\text{.conjClosure}}\left(S\right)\right)\right)$.

$$
\mathord{\text{AutChar.L}}\left(S\right) = \mathord{\text{eulerProd}}\left(\mathord{\text{heckeCoeff}}\left(\mathord{\text{ν.baseChange.finPart}}, \mathord{\text{.conjClosure}}\left(S\right)\right)\right)
$$

**Lean declaration (line 51)**

```lean
def AutChar.L S := eulerProd (heckeCoeff ν.baseChange.finPart (.conjClosure S))
```

## `baseChange_apply_inf`

**Lemma**

For any parameter $z$, $\mathord{\text{ν.baseChange.1}}\left(\mathord{\text{.map}}\left(\mathord{\text{.inl}}\,\ldots, z\right)\right)$ equals $\prod_{w} \frac{\mathord{\text{z.1}}\left(w\right)}{\left\lVert \mathord{\text{z.1}}\left(w\right) \right\rVert}^{\left(2 \cdot e\right)\left(w\right)}$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{ν.baseChange.1}}\left(\mathord{\text{.map}}\left(\mathord{\text{.inl}}\,\ldots, z\right)\right) = \prod_{w} \frac{\mathord{\text{z.1}}\left(w\right)}{\left\lVert \mathord{\text{z.1}}\left(w\right) \right\rVert}^{\left(2 \cdot e\right)\left(w\right)}
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma baseChange_apply_inf z : ν.baseChange.1 (.map (.inl ..) z) = ∏ w, (z.1 w / ‖z.1 w‖) ^ (2 • e)
  w
```

## `isHeckeOfType`

> If the character ν of U(1)(𝔸) has weight e and tame part ψ, then the restriction of x ↦
> ν(x/x̄) to the finite ideles of E is the finite part of a Hecke character of type 2e.

**Lemma**

$\mathord{\text{IsHeckeOfType}}\left(\mathord{\text{ν.baseChange.finPart}}, 2 \cdot e\right)$ holds.

$$
\mathord{\text{IsHeckeOfType}}\left(\mathord{\text{ν.baseChange.finPart}}, 2 \cdot e\right)
$$

**Lean declaration (line 63)**

```lean
lemma isHeckeOfType : IsHeckeOfType ν.baseChange.finPart (2 • e)
```

## `L_ne_zero`

> Let ν have weight e ≠ 0 and some tame part, and let S be finite. Then the L-function of x ↦
> ν(x/x̄) without the factors at S ∪ S̄ is non-zero at every real s ≥ 1.

**Lemma**

For any parameter of type $\mathord{\text{S.Finite}}$ $\mathord{\text{hS}}$, parameter $s$, assuming $e$ does not equal $0$ (denoted by $\mathord{\text{he}}$), if $1$ is less than or equal to $s$, then $\mathord{\text{ν.L}}\left(S, s\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{S.Finite}},\; \mathord{\text{he}} : e \ne 0,\; s, \\
1 \le s\;\Longrightarrow \\
\mathord{\text{ν.L}}\left(S, s\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma L_ne_zero (hS : S.Finite) (he : e ≠ 0) {s} : 1 ≤ s → ν.L S s ≠ 0
```

## `charUnramifiedAt`

**Lemma**

$\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{ν.baseChange.finPart}}, w\right)$ holds.

$$
\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{ν.baseChange.finPart}}, w\right)
$$

**Lean declaration (line 73)**

```lean
lemma charUnramifiedAt : CharUnramifiedAt ν.baseChange.finPart w
```

## `atUnif_star`

> Let ν have weight e and tame part ψ, with ψ_w and ψ_w̄ trivial. Then the Hecke character x ↦
> ν(x/x̄) takes mutually inverse values at the chosen uniformisers at w̄ and at w.

**Lemma**

$\mathord{\text{ν.baseChange.atUnif}}\left(\mathord{\text{star}}\left(w\right)\right)$ equals $\mathord{\text{ν.baseChange.atUnif}}\left(w\right)^{-1}$.

$$
\mathord{\text{ν.baseChange.atUnif}}\left(\mathord{\text{star}}\left(w\right)\right) = \mathord{\text{ν.baseChange.atUnif}}\left(w\right)^{-1}
$$

**Lean declaration (line 78)**

```lean
lemma atUnif_star : ν.baseChange.atUnif (star w) = (ν.baseChange.atUnif w)⁻¹
```

## `toAlgebraic`

> For a character ν of U(1) of weight e, the algebraic Hecke character ν(x/x̄) υ(x)^{−k}
> |x|^{j−k/2}, of infinity type j + e − k on the CM type, j − e on its conjugate.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 88)**

```lean
def toAlgebraic := IsHeckeOfType.toAlgebraic (m := fun σ ↦ j + ite (σ = Φ (.mk σ)) (e (.mk σ) - k)
  (-e (.mk σ))) (k := 2 * j - k) (by simp; lia) ((ν.baseChange * (υ ^ k)⁻¹).isHeckeOfType_finPart
  fun z ↦ by cases k <;> simp [h.baseChange_apply_inf, field, upsilon_eq_prod_mul_of_v_eq 1,
  two_mul, zpow_add₀, zpow_sub₀, (z.isUnit.apply _).ne_zero, prod_pow])
```

## `charUnramifiedAt_toAlgebraic`

**Lemma**

$\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{h.toAlgebraic}}\left(k, j\right).1.1, w\right)$ holds.

$$
\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{h.toAlgebraic}}\left(k, j\right).1.1, w\right)
$$

**Lean declaration (line 93)**

```lean
lemma charUnramifiedAt_toAlgebraic : CharUnramifiedAt (h.toAlgebraic k j).1.1 w
```

## Lean context

```lean
noncomputable section

open WeilData Finset Complex Real

variable {E} [Field E] [CMType E] {ψ} {m : (E →+* ℂ) → ℤ} {k}
  (hk : ∀ w, m (Φ w) + m (star (Φ w)) = k) (H : IsHeckeOfType ψ fun w ↦ m (Φ w) - m (star (Φ w)))

variable {n e} (χ : HeckeChar E) (ν : AutChar E)

namespace AutChar.HasWeight

variable {ν S} {ψ : _} [h : ν.HasWeight e ψ] {w} (a : ψ w = 1) (b : ψ (star w) = 1)

include h

include a b

variable [WeilData E] (k j : ℤ)
```
