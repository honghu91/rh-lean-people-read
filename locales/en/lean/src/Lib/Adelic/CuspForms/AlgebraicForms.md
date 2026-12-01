# Mathematical notes on `AlgebraicForms.lean`

Source file `src/Lib/Adelic/CuspForms/AlgebraicForms.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Forms on a definite unitary group are algebraic modular forms; integrals become class
> sums.

## `isStd_signedSpace`

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and $s$ equals $1$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{IsStd}}$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \mathord{\text{hs}} : s = 1, \\
\mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{IsStd}}
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma isStd_signedSpace [StablyUnram E] (hs : s = 1) : (signedSpace E s).IsStd
```

## `algFormCoeff_algFormRep`

**Lemma**

For any parameter $L$, $a$, $g$, $\mathord{\text{algFormCoeff}}\left(s, L, \mathord{\text{algFormRep}}\left(\kappa, e, a, \varphi\right), g\right)$ equals $\mathord{\text{algFormCoeff}}\left(s, L, \varphi, g \cdot \left(1, a\right)\right)$.

$$
\begin{gathered}
\forall\, L, a, g, \\
\mathord{\text{algFormCoeff}}\left(s, L, \mathord{\text{algFormRep}}\left(\kappa, e, a, \varphi\right), g\right) = \mathord{\text{algFormCoeff}}\left(s, L, \varphi, g \cdot \left(1, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma algFormCoeff_algFormRep L a g : algFormCoeff s L (algFormRep κ e a φ) g =
  algFormCoeff s L φ (g * (1, a))
```

## `integral_eq_classIntegral_of_isLevel`

> Let V be standard, F automorphic, and K an open subgroup of K₀. Then ∫_{Γ\G} F equals
> [K₀:K]⁻¹ times the integral over Γ\G_f, with vol K = 1, of g ↦ ∫_{G_∞} F(x, g) dx.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 28)**

```lean
lemma integral_eq_classIntegral_of_isLevel {F} (hF : V.IsAutomorphic F) {K} (o : IsLevel K) : ∫ g,
  F g ∂V.quotMeasure = (stdLevelIndex K : ℂ)⁻¹ * classIntegral stdRatPoints K (∫ x, F ⟨x, ·⟩) := by
  have ⟨a, b, L, k⟩ := hF; induction i
  simp [inf_of_le_left, integral_quotMeasure_eq_classSum b (by tauto) _ (o :=
    ⟨inf_le_of_right_le o.1, (isOpen_mono (H₂ := rightStab _) (show ∀ _ ∈ L.1, ∀ _, _ from
      (by simp [← k · · ⟨_, ·⟩])) L.2).inter o.2⟩) inf_le_left a,
    classIntegral, ← relIndex_inf_mul_relIndex, Rat.smul_def, o.1, field]
```

## `isAutomorphic_algFormCoeff`

> Let V be standard and φ an algebraic form of weight (κ, e) with open stabiliser under right
> translation. For every linear functional L, the function g ↦ L(ḡ_∞⁻¹ φ(g_f)) on G
> (`algFormCoeff`) is automorphic.

**Lemma**

For any parameter $L$, $\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{algFormCoeff}}\left(s, L, \psi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, L, \\
\mathord{\text{V.IsAutomorphic}}\left(\mathord{\text{algFormCoeff}}\left(s, L, \psi\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma isAutomorphic_algFormCoeff {L} : V.IsAutomorphic (algFormCoeff s L ψ)
```

## `star_ofAlgForm`

**Lemma**

For any parameter $x$, $g$, assuming $s$ equals $1$ (denoted by $h$), $\mathord{\text{star}}\left(\mathord{\text{ofAlgForm}}\left(l, s, \varphi, \left(x, g\right)\right)\right)$ equals $\mathord{\text{gramForm}}\left(\mathord{\text{φ.1}}\left(g\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h : s = 1,\; x, g, \\
\mathord{\text{star}}\left(\mathord{\text{ofAlgForm}}\left(l, s, \varphi, \left(x, g\right)\right)\right) = \mathord{\text{gramForm}}\left(\mathord{\text{φ.1}}\left(g\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma star_ofAlgForm (h : s = 1) x g : star (ofAlgForm l s φ (x, g)) = gramForm (φ.1 g)
    (conjWeylRep κ e x (highestVector κ l))
```

## `integral_mul_eq_classIntegral`

> On a standard space, for l = 2λ the parameter of (κ, e), φ a smooth algebraic form and Φ
> automorphic with Φ(x, g) = L_g(ρ(x)v⁺), L_g linear: ∫_{[G]} ΦF_φ = (dim ρ)⁻¹ ∫_{Γ\G_f}
> L_g(φ(g)) dg, with F_φ = `ofAlgForm` and vol K₀ = 1.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 58)**

```lean
lemma integral_mul_eq_classIntegral K [IsLevel K] {Φ} (hΦ : V.IsAutomorphic Φ) (L : _ →
  _ →ₗ[ℂ] ℂ) (H : ∀ x g, Φ (x, g) = L g (conjWeylRep κ e x (highestVector κ l))) : ∫ g,
  Φ g * ofAlgForm l s φ g ∂V.quotMeasure = (Fintype.card (WeylIndex n κ) * stdLevelIndex K :
  ℂ)⁻¹ * classIntegral stdRatPoints K fun g ↦ L g (φ.1 g) := by cases i.1; simp [H, h _,
  ↓integral_eq_classIntegral_of_isLevel (hΦ.map₂ (isAutomorphic_algFormCoeff φ) (· * ·)) ‹_›]
```

## `isForm_ofAlgForm`

**Lemma**

$\mathord{\text{V.IsForm}}\left(\mathord{\text{typeKernel}}\left(l, s\right), \mathord{\text{ofAlgForm}}\left(l, s, \psi\right)\right)$ holds.

$$
\mathord{\text{V.IsForm}}\left(\mathord{\text{typeKernel}}\left(l, s\right), \mathord{\text{ofAlgForm}}\left(l, s, \psi\right)\right)
$$

**Lean declaration (line 64)**

```lean
lemma isForm_ofAlgForm : V.IsForm (typeKernel l s) (ofAlgForm l s ψ)
```

## `toAlgForm`

> For V standard and l twice the Harish-Chandra parameter of (κ, e), the linear isomorphism F
> ↦ φ_F from forms of type e_l to smooth algebraic forms of weight (κ, e).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 71)**

```lean
noncomputable def toAlgForm (V : Space E n s) [i : V.IsStd] (h : IsHCParam κ e l) :
  V.Form (typeKernel l s) ≃ₗ[ℂ] AlgForm n κ e := .symm (.ofBijective ((ofAlgForm ..).codRestrict _
  (isForm_ofAlgForm h)) (by exact i.std_induction ⟨(injective_iff_map_eq_zero _).2 fun φ z ↦ by
  ext; exact highestVector_cyclic (h · |>.1) e (.proj _) _ (.inl (inv_inv · ▸ congr($z.1 (_, _)))),
  fun ⟨y, ⟨c, r, K, k⟩, _, f⟩ ↦
  ⟨⟨fun g ↦ ∫ x, (Fintype.card (WeylIndex n κ) * y (x, g)) • conjWeylRep κ e x (highestVector κ l),
  isOpen_mono (H₁ := K.1) (H₂ := rightStab _) (fun a b g ↦ by simp [← k a b ⟨_, g⟩]) K.2,
  fun γ g ↦ ((MeasureTheory.integral_mul_left_eq_self
  ..).symm.trans (by simp [← r _ ⟨γ, rfl⟩ (_, g)]; rfl)).trans ((weightRep κ e _
  γ).toContinuousLinearMap.integral_comp_comm integrable_of_compactSpace)⟩, Subtype.ext (.trans
  (funext fun ⟨x, g⟩ ↦ ((MeasureTheory.integral_mul_left_eq_self _ x).trans ((gramForm (n :=
  n) _ ∘ₗ conjWeylRep κ e _).toContinuousLinearMap.integral_comp_comm
  integrable_of_compactSpace)).symm.trans (by
    simp [h.prod_formalDegree, h.gramForm_conjWeylRep_eq_dsCoeff, ← Complex.ofReal_prod]; ac_rfl))
  (f integrable_of_compactSpace))⟩⟩))
```

## `ofAlgForm_toAlgForm`

**Lemma**

For any parameter $y$, $\mathord{\text{ofAlgForm}}\left(l, s, \mathord{\text{V.toAlgForm}}\left(h, y\right)\right)$ equals $y$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{ofAlgForm}}\left(l, s, \mathord{\text{V.toAlgForm}}\left(h, y\right)\right) = y
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma ofAlgForm_toAlgForm y : ofAlgForm l s (V.toAlgForm h y) = y
```

## `toAlgForm_formRep`

> The isomorphism `Space.toAlgForm` from forms of type e_l to smooth algebraic forms of weight
> (κ, e) commutes with right translation by G_f.

**Lemma**

For any parameter $a$, $y$, $\mathord{\text{V.toAlgForm}}\left(h, \mathord{\text{V.formRep}}\left(\mathord{\text{\_}}, a, y\right)\right)$ equals $\mathord{\text{algFormRep}}\left(\kappa, e, a, \mathord{\text{V.toAlgForm}}\left(h, y\right)\right)$.

$$
\begin{gathered}
\forall\, a, y, \\
\mathord{\text{V.toAlgForm}}\left(h, \mathord{\text{V.formRep}}\left(\mathord{\text{\_}}, a, y\right)\right) = \mathord{\text{algFormRep}}\left(\kappa, e, a, \mathord{\text{V.toAlgForm}}\left(h, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
@[local simp] lemma toAlgForm_formRep a y : V.toAlgForm h (V.formRep _ a y) =
  algFormRep κ e a (V.toAlgForm h y)
```

## `algFormEquiv`

> For V standard, l twice the Harish-Chandra parameter of (κ, e) and K a subgroup of G_f, the
> isomorphism φ ↦ F_φ from K-fixed algebraic forms to K-fixed forms of type e_l.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 99)**

```lean
noncomputable def algFormEquiv K : levelSpace (algFormRep κ e) K ≃ₗ[ℂ] levelSpace (V.formRep
  (typeKernel l s)) K := (V.toAlgForm h).symm.ofSubmodules _ _ (by ext; simp [↓← toAlgForm_formRep])
```

## `_root_.isSphericalWith_toAlgForm_iff`

> For V standard and l twice the Harish-Chandra parameter of (κ, e), a form y of type e_l is
> spherical at w with Hecke polynomial p if and only if its algebraic form, as a function on
> G_f, is.

**Lemma**

For any parameter $y$, $w$, $p$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $\mathord{\text{\_}}$ does not equal $w$ (denoted by $u$), $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, u, p, \mathord{\text{V.toAlgForm}}\left(h, y\right).1\right)$ holds if and only if $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{V.formRep}}\left(\mathord{\text{\_}}\right), u, p, y\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; y, w, p,\; u : \mathord{\text{\_}} \ne w, \\
\mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, u, p, \mathord{\text{V.toAlgForm}}\left(h, y\right).1\right) \iff \mathord{\text{IsSphericalWith}}\left(\mathord{\text{V.formRep}}\left(\mathord{\text{\_}}\right), u, p, y\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma _root_.isSphericalWith_toAlgForm_iff [WeilData E] {y w p} {u : _ ≠ w} : IsSphericalWith
  (rightRegular ..) u p (V.toAlgForm h y).1 ↔ IsSphericalWith (V.formRep _) u p y
```

## Lean context

```lean
attribute [-simp] Fintype.card_pi

variable {E n} [Field E] [CMType E] [Fintype n] {κ}
  {e : NumberField.InfinitePlace E → ℤ} {l s} {V : Space E n s} [i : V.IsStd] {φ : AlgForm n κ e}
  (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e)

namespace Space

open Subgroup

attribute [local simp] dsKernel algFormCoeff_apply realConv typeKernel gramForm_highestVector_self
  mul_assoc schur_orthogonality

include h

variable (V)
```
