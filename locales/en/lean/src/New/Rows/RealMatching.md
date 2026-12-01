# Mathematical notes on `RealMatching.lean`

Source file `src/New/Rows/RealMatching.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).
> 
> This file: Real-place matching of determinant polynomials via invariant functionals on Fock
> space.

## `blockSigns`

> For a bijection f : p ⊕ l ≃ b, the sign function on b equal to +1 on the image of p and −1
> on the image of l.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 20)**

```lean
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm
```

## `posBlockEmb`

> The homomorphism, place by place, from the archimedean definite unitary group on m to that
> of signs `blockSigns` j, acting on the positive block and trivially on the negative block.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 24)**

```lean
@[simps!] def posBlockEmb : GInf E (1 : m → _) →* GInf E (blockSigns j) :=
  ((U.reindex j (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft _
```

## `posBlockEmb_spec`

**Lemma**

For any parameter $k$, $\mathord{\text{posBlockEmb}}\left(j, k, \tau\right)^{-1}.1.1$ equals $\mathord{\text{posBlockEmb}}\left(j, k^{-1}, \tau\right)$ and ($\uparrow \mathord{\text{posBlockEmb}}\left(j, k, \tau\right)$ belongs to $\mathord{\text{blockDiagAlg}}\left(\mathord{\text{blockSigns}}\left(j\right)\right)$ and ($\mathord{\text{principalMinor}}\left(\mathord{\text{posBlockEmb}}\left(j, k, \tau\right), \left(\mathord{\text{blockSigns}}\left(j, \mathord{\cdot}\right) = 1\right)\right)$ equals $k\left(\tau\right).1.1.\mathord{\text{det}}$ and $\mathord{\text{principalMinor}}\left(\mathord{\text{posBlockEmb}}\left(j, k, \tau\right), \left(\mathord{\text{blockSigns}}\left(j, \mathord{\cdot}\right) = -1\right)\right)$ equals $1$)).

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{posBlockEmb}}\left(j, k, \tau\right)^{-1}.1.1 = \mathord{\text{posBlockEmb}}\left(j, k^{-1}, \tau\right) \land \uparrow \mathord{\text{posBlockEmb}}\left(j, k, \tau\right) \in \mathord{\text{blockDiagAlg}}\left(\mathord{\text{blockSigns}}\left(j\right)\right) \land \mathord{\text{principalMinor}}\left(\mathord{\text{posBlockEmb}}\left(j, k, \tau\right), \left(\mathord{\text{blockSigns}}\left(j, \mathord{\cdot}\right) = 1\right)\right) = k\left(\tau\right).1.1.\mathord{\text{det}} \land \mathord{\text{principalMinor}}\left(\mathord{\text{posBlockEmb}}\left(j, k, \tau\right), \left(\mathord{\text{blockSigns}}\left(j, \mathord{\cdot}\right) = -1\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma posBlockEmb_spec k : (posBlockEmb j k τ)⁻¹.1.1 = posBlockEmb j k⁻¹ τ ∧ ↑(posBlockEmb j k τ) ∈
  blockDiagAlg (blockSigns j) ∧ principalMinor (posBlockEmb j k τ) (blockSigns j · = 1) =
  (k τ).1.1.det ∧ principalMinor (posBlockEmb j k τ) (blockSigns j · = -1) = 1
```

## `card_neg_blockSigns`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 33)**

```lean
@[simp↓] lemma card_neg_blockSigns : card {i // blockSigns f i = -1} = card l := by
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]
```

## `matchedPoly`

> The polynomial ∏_τ (determinant of the negative-negative variable block)^{d_τ+|n|−2|l|} ·
> ∏_{τ,k} det(η_{τk} y_τ), with d_τ = |ι_τ| and y_τ the positive-positive variable block.

**Definition**

define $\mathord{\text{matchedPoly}}$ as $\left(\prod_{\tau} \mathord{\text{letterMinor}}\left(\tau, j \circ \mathord{\text{inr}}, f \circ \mathord{\text{inr}}\right)^{\mathord{\text{card}}\left(\iota\left(\tau\right)\right) + \mathord{\text{card}}\left(n\right) - 2 \cdot \mathord{\text{card}}\left(l\right)}\right) \cdot \mathord{\text{pairedDetProd}}\left(\left(X\left(\left\langle \mathord{\cdot}, j \mathbin{<\!|} \mathord{\text{inl}}\left(\mathord{\cdot}\right), f \mathbin{<\!|} \mathord{\text{inl}}\left(\mathord{\cdot}\right) \right\rangle\right)\right), \eta\right)$.

$$
\mathord{\text{matchedPoly}} = \left(\prod_{\tau} \mathord{\text{letterMinor}}\left(\tau, j \circ \mathord{\text{inr}}, f \circ \mathord{\text{inr}}\right)^{\mathord{\text{card}}\left(\iota\left(\tau\right)\right) + \mathord{\text{card}}\left(n\right) - 2 \cdot \mathord{\text{card}}\left(l\right)}\right) \cdot \mathord{\text{pairedDetProd}}\left(\left(X\left(\left\langle \mathord{\cdot}, j \mathbin{<\!|} \mathord{\text{inl}}\left(\mathord{\cdot}\right), f \mathbin{<\!|} \mathord{\text{inl}}\left(\mathord{\cdot}\right) \right\rangle\right)\right), \eta\right)
$$

**Lean declaration (line 38)**

```lean
def matchedPoly := (∏ τ, letterMinor τ (j ∘ inr) (f ∘ inr) ^
  (card (ι τ) + card n - 2 * card l)) * pairedDetProd (X ⟨·, j <| inl ·, f <| inl ·⟩) η
```

## `posFockVector`

> The linear map renaming a polynomial's m-indexed variables into the positive block of n via
> j, then taking its Fock vector for signs `blockSigns` j against a definite space a.

**Abbreviation**

define $\mathord{\text{posFockVector}}$ as $\mathord{\text{polyVector}}\left(\mathord{\text{realSigns}}\left(E, \mathord{\text{homSigns}}\left(\left(n' := a\right), \mathord{\text{blockSigns}}\left(j\right), 1\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{renameRowsCols}}\left(\mathord{\text{id}}, j \circ \mathord{\text{inl}}\right).\mathord{\text{toLinearMap}}\right)$.

$$
\mathord{\text{posFockVector}} = \mathord{\text{polyVector}}\left(\mathord{\text{realSigns}}\left(E, \mathord{\text{homSigns}}\left(\left(n' := a\right), \mathord{\text{blockSigns}}\left(j\right), 1\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{renameRowsCols}}\left(\mathord{\text{id}}, j \circ \mathord{\text{inl}}\right).\mathord{\text{toLinearMap}}\right)
$$

**Lean declaration (line 43)**

```lean
abbrev posFockVector := polyVector (realSigns E (homSigns (n' := a) (blockSigns j) 1)) ∘ₗ
  (renameRowsCols id (j ∘ inl)).toLinearMap
```

## `realPairWeil_stackedDetProd`

**Lemma**

For any parameter $k$, $u$, $\mathord{\text{realPairWeil}}\left(\gamma, 0, \left(\mathord{\text{posBlockEmb}}\left(j, k\right), u\right), \left(\mathord{\text{posFockVector}}\left(j, \left(\mathord{\text{stackedDetProd}}\left(e, \tau \mapsto \left(\eta\left(\tau, \mathord{\cdot}\right) \cdot k\left(\tau\right).1.1^{-1}\left(\mathord{\text{ᵀ}}\right)\right)\right)\right)\right)\right)\right)$ equals $\left(\prod_{\tau} k\left(\tau\right).1.1.\mathord{\text{det}}^{\mathord{\text{card}}\left(\iota\left(\tau\right)\right)}\right)^{-1} \cdot \mathord{\text{posFockVector}}\left(j, \mathord{\text{stackedDetProd}}\left(e, \eta\right)\right)$.

$$
\begin{gathered}
\forall\, k, u, \\
\mathord{\text{realPairWeil}}\left(\gamma, 0, \left(\mathord{\text{posBlockEmb}}\left(j, k\right), u\right), \left(\mathord{\text{posFockVector}}\left(j, \left(\mathord{\text{stackedDetProd}}\left(e, \tau \mapsto \left(\eta\left(\tau, \mathord{\cdot}\right) \cdot k\left(\tau\right).1.1^{-1}\left(\mathord{\text{ᵀ}}\right)\right)\right)\right)\right)\right)\right) = \left(\prod_{\tau} k\left(\tau\right).1.1.\mathord{\text{det}}^{\mathord{\text{card}}\left(\iota\left(\tau\right)\right)}\right)^{-1} \cdot \mathord{\text{posFockVector}}\left(j, \mathord{\text{stackedDetProd}}\left(e, \eta\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma realPairWeil_stackedDetProd k u : realPairWeil γ 0 (posBlockEmb j k,
  u) (posFockVector j (stackedDetProd e fun τ ↦ (η τ · * (k τ).1.1⁻¹ᵀ))) = (∏ τ,
  (k τ).1.1.det ^ card (ι τ))⁻¹ • posFockVector j (stackedDetProd e
  η)
```

## `real_matching`

> Archimedean step of explicit matching, weights γ_τ = |l| − |ι_τ|. For some polynomial Q₀, each v
> has κ such that, if ℓ_g(Ω(x)w) = ℓ_{gx₁}(w) and ℓ_x(v) = ℓ′(Q) whenever Ω(1, x)v_{Q₀} = v_Q, then
> κ·ℓ₁(`posFockVector` j (`stackedDetProd` e η)) = ℓ′(`matchedPoly` f j η) for all η.

**Lemma**

There exists parameter $\mathord{\text{Q₀}}$ such that For any parameter $v$, There exists parameter $\kappa$ such that For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$ $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $\mathord{\text{ℓ'}}$, if (For any parameter $g$, $x$, $w$, $\mathord{\text{ℓ}}\left(g, \mathord{\text{realPairWeil}}\left(\gamma, 0, x, w\right)\right)$ equals $\mathord{\text{ℓ}}\left(g \cdot \mathord{\text{x.1}}, w\right)$) and (For any parameter $x$, $Q$, if $\mathord{\text{realPairWeil}}\left(\left(s := \mathord{\text{blockSigns}}\left(f\right)\right), \gamma, 0, \left(1, x\right), \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{Q₀}}\right)\right)$ equals $\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right)$, then $\mathord{\text{ℓ}}\left(x, v\right)$ equals $\mathord{\text{ℓ'}}\left(Q\right)$), then For any parameter $\eta$, $\kappa \cdot \mathord{\text{ℓ}}\left(1, \mathord{\text{posFockVector}}\left(j, \mathord{\text{stackedDetProd}}\left(e, \eta\right)\right)\right)$ equals $\mathord{\text{ℓ'}}\left(\mathord{\text{matchedPoly}}\left(\left(\iota := \iota\right), f, j, \eta\right)\right)$.

$$
\exists\, \mathord{\text{Q₀}},\quad \forall\, v,\quad \exists\, \kappa,\quad \forall\, \mathord{\text{ℓ}} : \mathord{\text{\_}} \to \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\;\mathord{\text{ℓ'}} : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C},\quad \left(\forall\, g, x, w,\quad \mathord{\text{ℓ}}\left(g, \mathord{\text{realPairWeil}}\left(\gamma, 0, x, w\right)\right) = \mathord{\text{ℓ}}\left(g \cdot \mathord{\text{x.1}}, w\right)\right) \Longrightarrow \left(\forall\, x, Q,\quad \mathord{\text{realPairWeil}}\left(\left(s := \mathord{\text{blockSigns}}\left(f\right)\right), \gamma, 0, \left(1, x\right), \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{Q₀}}\right)\right) = \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right) \Longrightarrow \mathord{\text{ℓ}}\left(x, v\right) = \mathord{\text{ℓ'}}\left(Q\right)\right) \Longrightarrow \left(\forall\, \eta,\quad \kappa \cdot \mathord{\text{ℓ}}\left(1, \mathord{\text{posFockVector}}\left(j, \mathord{\text{stackedDetProd}}\left(e, \eta\right)\right)\right) = \mathord{\text{ℓ'}}\left(\mathord{\text{matchedPoly}}\left(\left(\iota := \iota\right), f, j, \eta\right)\right)\right)
$$

**Lean declaration (line 61)**

```lean
lemma real_matching : ∃ Q₀, ∀ v, ∃ κ, ∀ (ℓ : _ → _ →L[ℂ] ℂ) (ℓ' : _ →ₗ[ℂ] ℂ), (∀ g x w,
  ℓ g (realPairWeil γ 0 x w) = ℓ (g * x.1) w) → (∀ x Q, realPairWeil (s := blockSigns f) γ 0 (1,
  x) (polyVector _ Q₀) = polyVector _ Q → ℓ x v = ℓ' Q) → ∀ η,
  κ * ℓ 1 (posFockVector j (stackedDetProd e η)) = ℓ' (matchedPoly (ι := ι) f j η)
```

## Lean context

```lean
noncomputable section

open NumberField Finset Matrix MvPolynomial Sum Fintype Function Prod Real ComplexOrder

variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [Fintype m] [Fintype a]
  [Fintype b] [Fintype p] [Fintype l] (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ, Fintype (ι τ)] {γ} (hγ : γ = fun τ ↦ (card l - card (ι τ) : ℤ))
  (τ : InfinitePlace E) (η : ∀ τ, ι τ → _)

omit [NumberField E] in

include hγ

attribute [local simp↓] mul_pow prod_ne_zero_iff posBlockEmb_spec diagTorus matchedPoly
  pairedDetProd stackedDetProd fst_prod snd_prod fst_sum C_mul' snd_sum smul_smul diagonal_apply
  AlgHom.map_det realPairWeil_polyVector Nat.card_eq_fintype_card val_posBlockEmb_apply_coe
  letterMinor injective_id inl_injective bind₁_bind₁ smul_pow prod_smul prod_pair _root_.funext_iff
```
