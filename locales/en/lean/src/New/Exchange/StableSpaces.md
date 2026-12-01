# Mathematical notes on `StableSpaces.lean`

Source file `src/New/Exchange/StableSpaces.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> This file: A stable space containing a standard datum contains all partner data.

## `IntegralFrame.exists_stdRowDatum_eq_stdDatum`

**Lemma**

For any parameter $\sigma$, There exists parameter $c$ such that $\left\lVert c \right\rVert$ equals $1$ and $\mathord{\text{stdRowDatum}}\left(\sigma, \chi, \mathord{\text{A.L'}}\right)$ equals $\mathord{\text{A.stdDatum}}\left(\left(c \cdot \mathord{\text{invOnUnits}}\left(\chi, \mathord{\cdot}.\mathord{\text{det}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \sigma, \\
\exists\, c,\quad \left\lVert c \right\rVert = 1 \land \mathord{\text{stdRowDatum}}\left(\sigma, \chi, \mathord{\text{A.L'}}\right) = \mathord{\text{A.stdDatum}}\left(\left(c \cdot \mathord{\text{invOnUnits}}\left(\chi, \mathord{\cdot}.\mathord{\text{det}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma IntegralFrame.exists_stdRowDatum_eq_stdDatum σ : ∃ c, ‖c‖ = 1 ∧ stdRowDatum σ χ A.L' =
  A.stdDatum (c * invOnUnits χ ·.det)
```

## `partner_mem_of_stdColDatum`

> Let χ be tame and P a GL_n(F)-stable space of Schwartz–Bruhat functions containing rΨ_s, Ψ_s
> the standard datum of an integral s, r ℕ-valued, r(x) ≠ 0 at an integral x with sx = 1. Then
> P contains every locally constant function having a partner.

**Lemma**

For any parameter $p$, $x$, $s$, parameter of type $\mathord{\text{IsIntMatrix}}\left(O, x\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{IsIntMatrix}}\left(O, s\right)$ $\mathord{\text{hs}}$, parameter of type $\mathord{\text{\_}} \to \mathbb{N}$ $r$, assuming $p$ belongs to $P$ (denoted by $\mathord{\text{hp}}$) and $s \cdot x$ equals $1$ (denoted by $\mathord{\text{e₁}}$) and For any parameter $y$, $p\left(y\right)$ equals $r\left(y\right) \cdot \mathord{\text{stdColDatum}}\left(\chi, s, y\right)$ (denoted by $H$) and $r\left(x\right)$ does not equal $0$ (denoted by $\mathord{\text{h₁}}$), $\Psi$ belongs to $P$.

$$
\begin{gathered}
\forall\, p, x, s,\; \mathord{\text{hp}} : p \in P,\; \mathord{\text{hx}} : \mathord{\text{IsIntMatrix}}\left(O, x\right),\; \mathord{\text{hs}} : \mathord{\text{IsIntMatrix}}\left(O, s\right),\; \mathord{\text{e₁}} : s \cdot x = 1,\; r : \mathord{\text{\_}} \to \mathbb{N},\; H : \forall\, y,\quad p\left(y\right) = r\left(y\right) \cdot \mathord{\text{stdColDatum}}\left(\chi, s, y\right),\; \mathord{\text{h₁}} : r\left(x\right) \ne 0, \\
\Psi \in P
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma partner_mem_of_stdColDatum {p x s} (hp : p ∈ P) (hx : IsIntMatrix O x) (hs : IsIntMatrix O s)
  (e₁ : s * x = 1) (r : _ → ℕ) (H : ∀ y, p y = r y • stdColDatum χ s y) (h₁ : r x ≠ 0) : Ψ ∈ P
```

## `IntegralFrame.partner_mem_of_unimodular_vanishing`

> Let P be GL_n(F)-stable and M contain all S_z(y) = S₀(y + LzK'y), S₀ the standard datum of
> K', with L, K' blocks of an `IntegralFrame`.
> If P contains each element of M killed by all Λ with Λ(S_z) = ψ(tr Tz)Λ(S₀), and Λ(S₀) =
> 0 if T is unimodular, then P contains every locally constant function having a partner.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 57)**

```lean
lemma IntegralFrame.partner_mem_of_unimodular_vanishing {ψ} {M : Submodule ℂ _} (hψ :
  HasIntegralConductor ψ) :
  let S (z : Matrix b b F) y := stdColDatum χ A.K' (y + A.L * z * (A.K' * y))
  (∀ z, S z ∈ M) →
    (∀ Ψ ∈ M, (∀ T (Λ : _ →ₗ[ℂ] ℂ), (∀ z, Λ (S z) = ψ (T * z).trace • Λ (stdColDatum χ
  A.K')) → (IsPrimitiveMatrix O T → Λ (stdColDatum χ A.K') = 0) → Λ Ψ = 0) → Ψ ∈ P) → Ψ ∈ P := by
  obtain ⟨R, π, η, κ, u, d⟩ := id hχ
  let l r := ite (r = 1) 1 (@map b b _ _ r (surjInv κ.1))
  intro S hM h₂
  obtain ⟨⟨c, _, aK, aL, aK', _⟩, ⟨φ, hφ, e⟩, hl⟩ := A.blocks_spec,
    exists_primitive_residue_addChar κ hψ.2, fun r ↦ congrFun₂ (by aesop : (l r).map π = r)
  use partner_mem_of_stdColDatum hP hS hΨ Q (hP (-V.ϖ⁻¹ • 1) _ (h₂ (∑ r, η r.det • S (V.ϖ.2 •
    (l r).map (↑))) (sum_mem (by bound)) fun T Λ hZ _ ↦ by_contra ?_)) (aL.sub (aK.smul ϖ_mem)) c
    (by simp [*]) _ (fun y ↦ .trans (sum_apply ..) ((sum_filter_ne_zero _).symm.trans
    (sum_eq_card_nsmul ?_))) (card_ne_zero.2 ⟨1, by simp [l, ← Units.smul_def, S, invOnUnits, *]⟩)
  simp_intro q [hZ, ← mul_assoc, ← sum_mul]
  have i a b := (hψ.2 _).1 fun s _ ↦ by simpa [trace_mul_single] using ((right_eq_mul₀ q.2).1
    (.trans
    (congrArg _ (by grind [stdColDatum, IsIntMatrix.add, mul, IsIntMatrix.sub, =_ Matrix.mul_assoc,
    add_sub_cancel_right, Matrix.mul_add, IsIntMatrix, zero_mem])) (hZ (.single b a s))))
  obtain := (matrix_gauss_sum hφ u (η ·.det) (by simp)).1 (of (π ⟨_, i · ·⟩)), d (det (of (⟨_, i ·
    ·⟩))), isPrimitiveMatrix_of_stdColDatum_ne_zero (χ := χ) .one T, (e <| trace <|
    of (⟨_, i · ·⟩) * l ·)
  simp_all [matrixFourier, trace, mul_apply, det_apply', η.inv_apply_eq_inv, IsIntMatrix]
  simp_intro r hr
  obtain ⟨_, g, i, k, _⟩ := d (l r).det, show IsIntMatrix O ((l r).map (·.1)) by
    simp [IsIntMatrix], isIntMatrix_of_stdColDatum_ne_zero aK' hr.2
  obtain := d (det (of (⟨_, g.mul k · ·⟩) - of (⟨_, ϖ_mem⟩ * ⟨_, mul c i · ·⟩))), d (det (of (⟨_,
    g.mul k · ·⟩))), (aL.mul (g.mul k)).sub (i.smul ϖ_mem), invOnUnits_mul (χ :=
    χ) g.det_mem k.det_mem
  simp_all [↓S, ↓← det_mul, det_apply, (κ.2 _).2, ← Matrix.mul_assoc, Units.smul_def,
    smul_smul, ← mul_assoc, -MulMemClass.mk_mul_mk]
```

## Lean context

```lean
open Matrix MeasureTheory SemilocalField schwartzBruhat IsIntMatrix Finset Function MatMul Fint

variable {F a b m n} [V : SemilocalField F] [Fintype a] [Fintype b] [Fintype m] [Fintype n]
  {χ P Φ Ψ} [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)} (hP : ∀ g : GL n F,
  ∀ f ∈ P, (f <| g.1 * ·) ∈ P) (hS : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (Q :
  IsPartner V.O e χ Φ Ψ) (A : IntegralFrame F n m b)

attribute [local simp] mul_add stdColDatum

include hS hP hΨ Q
```
