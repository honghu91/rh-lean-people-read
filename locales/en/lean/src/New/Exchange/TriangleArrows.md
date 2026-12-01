# Mathematical notes on `TriangleArrows.lean`

Source file `src/New/Exchange/TriangleArrows.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Injectivity and norm of a chain of theta lifts. The chain of m theta lifts from U(Y_0) to the
> definite U(Y_m), mostly outside the range of Rallis's formula, is injective at level g, and on rows
> its Gram determinant is the product of the determinants of m Hecke-type operators times a power of
> one scalar that costs little height at the chosen twists. Norm and injectivity of one cuspidal theta
> lift, also below Weil's range, are known. Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil
> formula and Rallis inner product formula (Thm 1.3), 2014; Bruinier–Funke, Injectivity of the
> Kudla–Millson lift, 2010; He, Compositions of theta correspondences, 2005.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: The lifts and descents of the data form a triangle with two laws.

## `formNegEquiv`

> The linear isometry from forms of parameter l on S to forms of parameter l on the opposite
> space, by the identification of the two unitary groups.

This declaration is shown in the original Lean. Expected ), found ≪.

**Lean declaration (line 27)**

```lean
def formNegEquiv l : S.Form (typeKernel l s) ≃ₗᵢ[ℂ] S.neg.Form (typeKernel l _) := .symm
  (LinearEquiv.isometryOfInner
  (.ofEq _ _ (.symm (SetLike.ext ((isForm_neg_iff_and_integral_neg S _).1 _))) ≪≫ₗ .ofSubmodule'
  (.funCongrLeft ℂ ℂ G.neg.1) _) fun _ _ ↦ .symm ((isForm_neg_iff_and_integral_neg S _).2 _))
```

## `IsEdgeFamily.exists_adjoint_first_arrow`

> Given an edge from S to T and an edge from the opposite space of S with characters a⁻¹υ^{rk S},
> a⁻¹υ^{rk T} (that is, b = a⁻¹υ^{card n} at S and at T), the lift along the first with datum Ψ is the
> adjoint of the descent along the second with some datum Ψ′, via `formNegEquiv`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 35)**

```lean
lemma IsEdgeFamily.exists_adjoint_first_arrow {l k' Φ Φ'} (h : IsEdgeFamily a (kernelPair l s) k'
  false Φ) i {𝔪} Ψ : let b i n [Fintype n] := (a i n)⁻¹ * upsilonU1 ^ card n
  IsEdgeFamily b (kernelPair l (-s)) k' true Φ' → ∃ Ψ', ∀ y x, ⟪x, modLift S T (a i) (𝔪 := 𝔪) Φ Ψ _
    _ y⟫ = ⟪modDescent _ T (b i) (𝔪 := 𝔪) Φ' Ψ' (k' false) _ x, formNegEquiv S l y⟫ := fun h' ↦ by
  obtain ⟨⟨c, _⟩, κ, K⟩ := exists_modKernel_neg_left S T, h'.petersson_descent_eq _
  exact ⟨c • conj κ • _, (reindex_equiv (formNegEquiv ..).symm).1.2 fun y x ↦ by
  simp [modDescent, modDatum, Pi.smul_comp]
  erw [← star_inj, mul_comm, mul_comm _ κ, ← K, inner_eq_petersson,
    h.isArrow_modDatum.1.coe_formLift]; simp_all [modKernel, pairTheta, Space.lift, Space.petersson,
    ← integral_conj, mul_assoc, isForm_neg_iff_and_integral_neg S S.neg, mul_left_comm _ c]; tauto⟩
```

## `TriForm`

> The space of forms on the hermitian space at position (i, n) of the triangle whose type has
> the doubled parameter `Data.gridParam` z i 0 n.

**Abbreviation**

define $\mathord{\text{TriForm}}$ as $\mathord{\text{D.gridSpace}}\left(i\,\ldots\right).\mathord{\text{Form}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.gridParam}}\left(z, i, 0, n\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{TriForm}} = \mathord{\text{D.gridSpace}}\left(i\,\ldots\right).\mathord{\text{Form}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.gridParam}}\left(z, i, 0, n\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 52)**

```lean
abbrev TriForm := (D.gridSpace i ..).Form (typeKernel (D.gridParam z i 0 n) _)
```

## `triLift`

> The theta lift from forms at node (0, n) to node (0, n+1) of grid z, offset i, with
> characters `Data.gridChar` of index n+i, harmonic `Data.gridHarmonic`, and indicator of the standard
> inclusion modulo `Data.triangleModulus`.

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 57)**

```lean
def triLift : D.TriForm z i n →ₗ[ℂ] D.TriForm z i (n + 1) := modLift _ _ (gridChar ϑ (!z) (n + i))
  (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))
  (inclusionDatum (triangleModulus z ϑ).ResRing) ..
```

## `triNegEquiv`

> For each i, the linear isometric isomorphism from forms at (0,0) to forms at (i,0), composed
> of i passages to the opposite hermitian space.

**Definition**

define $\mathord{\text{triNegEquiv}}$ as $\mathord{\text{Nat.rec}}\left(\mathord{\text{.refl}}\,\ldots, \mathord{\text{\_}} \mapsto \left(\mathord{\cdot}.\mathord{\text{trans}}\left(\mathord{\text{formNegEquiv}}\,\ldots\right)\right)\right)$ with values of type $\forall\, i,\quad \mathord{\text{D.TriForm}}\left(z, 0, 0\right) \mathbin{\text{≃ₗ}} \mathord{\text{ᵢ}}\left[\mathbb{C}\right]\left(\mathord{\text{D.TriForm}}, z, i, 0\right)$.

$$
\mathord{\text{triNegEquiv}} = \mathord{\text{Nat.rec}}\left(\mathord{\text{.refl}}\,\ldots, \mathord{\text{\_}} \mapsto \left(\mathord{\cdot}.\mathord{\text{trans}}\left(\mathord{\text{formNegEquiv}}\,\ldots\right)\right)\right)
$$

**Lean declaration (line 63)**

```lean
def triNegEquiv : ∀ i, D.TriForm z 0 0 ≃ₗᵢ[ℂ] D.TriForm z i 0 := Nat.rec (.refl ..) fun _ ↦
  (·.trans (formNegEquiv ..))
```

## `triBase`

> The space of forms at the base corner of the triangle: forms of level g on Y₀ if z is false,
> forms fixed by principal level `Data.gridLevelGen` if true.

**Definition**

define $\mathord{\text{triBase}}$ as $\mathord{\text{levelSpace}}\left(\mathord{\text{formRep}}\,\ldots, \mathord{\text{z.rec}}\left(\mathord{\text{D.chosenLevel}}, \mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridLevelGen}}\right)\right)\right)$ with values of type $\mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{D.TriForm}}\left(z, 0, 0\right)\right)$.

$$
\mathord{\text{triBase}} = \mathord{\text{levelSpace}}\left(\mathord{\text{formRep}}\,\ldots, \mathord{\text{z.rec}}\left(\mathord{\text{D.chosenLevel}}, \mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridLevelGen}}\right)\right)\right)
$$

**Lean declaration (line 68)**

```lean
def triBase : Submodule ℂ (D.TriForm z 0 0) :=
  levelSpace (formRep ..) (z.rec D.chosenLevel (principalLevel _ D.gridLevelGen))
```

## `triNegEquiv_formRep`

**Lemma**

For any parameter $k$, $y$, For any parameter $i$, $\mathord{\text{D.triNegEquiv}}\left(z, i, \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, k, y\right)\right)$ equals $\mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, k, \mathord{\text{D.triNegEquiv}}\left(z, i, y\right)\right)$.

$$
\begin{gathered}
\forall\, k, y, \\
\forall\, i, \\
\mathord{\text{D.triNegEquiv}}\left(z, i, \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, k, y\right)\right) = \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, k, \mathord{\text{D.triNegEquiv}}\left(z, i, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma triNegEquiv_formRep k y : ∀ i, D.triNegEquiv z i (formRep _ _ k y) =
  formRep _ _ k (D.triNegEquiv z i y)
```

## `hasSum_inner_triLift`

> Inner product formula for the first lift a in row i < m: a is injective on `Data.triBase`, and
> for y there N₀⟨ax, ay⟩ (N₀ = `triangleOrder` z ϑ 0) is the sum over γ of C·`cosetTerm` x y γ divided
> by the number of matrices over the residue ring, with one constant C.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 77)**

```lean
lemma hasSum_inner_triLift (h : i < D.m) : ∃ C,
  ∀ ϑ (y : D.triBase z), let a y := D.triLift z ϑ i 0 (D.triNegEquiv z i y)
  (∀ v, (∀ x, ⟪v, x⟫ = ⟪a y, a x⟫) → v ∈ D.triBase z ∧ (v = 0 → y = 0)) ∧ ∀ x, HasSum (fun γ ↦ C *
    (cosetTerm (card (D.GridIndex z 0 1)) (gridChar ϑ (!z) i (D.GridIndex z 0 1))
    (triangleModulus z ϑ).places.conjClosureᶜ x y γ / card (D.GridIndex z 0 1 × D.GridIndex z 0 0 →
    (triangleModulus z ϑ).ResRing))) (triangleOrder z ϑ 0 * ⟪a x, a y⟫) := by
  have e := D.paramsCorrespond_grid false z i 0 0 rfl
  obtain ⟨C, -, H⟩ := rallis_inner_product_euler (T :=
    gridSpace ..) e.isEdge_jointHarmonic (by simp [card_gridIndex]; grind [Bool])
  use C, fun ϑ y ↦ ?_
  have r u := by simpa [triNegEquiv_formRep] using congr(D.triNegEquiv z i $(y.2 u))
  specialize H (gridChar ϑ ..) (gridChar ϑ ..) (isSharp_modDatum (F := Pi.single
    (inclMatrix (triangleModulus z ϑ).ResRing .inl) 1) _ _ (.inr nonempty_modulus_places) _ (by
    simp; exact inclMatrix_transpose_mul_self .inl) (by cases z <;> exact ((auxPair ..).tame_eq_one
    · <| places_levelModulus.ge.mt ·)) (by simp)) _ fun k ⟨u, a, e⟩ g ↦ congr($(r ⟨k, e ▸ by
    cases z; exacts [D.levelY_le_chosenLevel ϑ 0 ⟨u, (LevelPlaces.ker_reductionK₀_eq _).le a, rfl⟩,
      (mem_principalLevel_iff gridModulus_one_ideal _).2 a]⟩).1 g)
  refine ⟨fun v p ↦ ⟨fun u ↦ ext_inner_right ℂ (((formRep ..).apply_bijective u).2.forall.2
    fun x ↦ ?_), fun o ↦ by simpa using H.1 (inner_self_eq_zero.1 (by erw [← p]; simp [o]))⟩,
    fun x ↦ ((H.2 _).mul_left _).congr_fun (by simp [cosetTerm, ← triNegEquiv_formRep, field,
      Bool.cond_false, -Bool.cond_eq_ite])⟩
  let o : Kf .. := ⟨u.1, by cases z; exacts [levelOf_le_Kf u.2, u.2.1]⟩
  choose k f using reductionK₀_surjective (blockGL ((triangleModulus z ϑ).reductionK₀ o,
    (1 : GL (Fin (D.t - z.toNat)) _)))
  erw [inner_formRep, one_smul, p, p, ← (gridSpace ..).inner_formRep k.1]
  repeat erw [(isEdgeFamily_of_paramsCorrespond (D.gridChar · _ _) _
    e).isArrow_modDatum.1.formRep_formLift_of_eq_smul (pairWeil_modDatum_single (y :=
    inclMatrix _ .inl) o k (by erw [f, ← map_inv]; simp [inclMatrix_inl]; rfl))]
  erw [inner_smul_left, inner_smul_right, ← mul_assoc, conj_mul', r, ← triNegEquiv_formRep,
    Circle.norm_coe, one_pow, one_mul]; rfl
```

## `exists_isTriangle`

> For some descents d, the lifts `Data.triLift`, the orders `Data.triangleOrder`, the cost
> `Data.CostsSquares` and the embeddings of `Data.triBase` in the forms at (i, 0) form a triangle
> `IsTriangle` of size m; the cost bound and second law are asserted for z false only.

**Theorem**

There exists parameter $d$ such that $\mathord{\text{IsTriangle}}\left(\mathord{\text{D.m}}, \mathord{\text{D.triangleOrder}}\left(z\right), \mathord{\text{D.CostsSquares}}, \mathord{\text{D.triLift}}\left(z\right), d, i \mapsto \mathord{\text{D.triNegEquiv}}\left(z, i\right).\mathord{\text{toLinearIsometry.comp}}\left(\mathord{\text{D.triBase}}\left(z\right).\mathord{\text{subtypeₗᵢ}}\right), z = \mathord{\text{false}}\right)$ holds.

$$
\exists\, d,\quad \mathord{\text{IsTriangle}}\left(\mathord{\text{D.m}}, \mathord{\text{D.triangleOrder}}\left(z\right), \mathord{\text{D.CostsSquares}}, \mathord{\text{D.triLift}}\left(z\right), d, i \mapsto \mathord{\text{D.triNegEquiv}}\left(z, i\right).\mathord{\text{toLinearIsometry.comp}}\left(\mathord{\text{D.triBase}}\left(z\right).\mathord{\text{subtypeₗᵢ}}\right), z = \mathord{\text{false}}\right)
$$

**Lean declaration (line 113)**

```lean
theorem exists_isTriangle : ∃ d, IsTriangle D.m (D.triangleOrder z) D.CostsSquares (D.triLift z) d
    (fun i ↦ (D.triNegEquiv z i).toLinearIsometry.comp (D.triBase z).subtypeₗᵢ) (z = false)
```

## Lean context

```lean
noncomputable section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

open WeilData Space Modulus ComplexInnerProductSpace

variable {E N N'} [Field E] [CMType E] [WeilData E] [Fintype N] [Fintype N'] {s s'}
  (S : Space E N s) (T : Space E N' s') {I} {a : I → _} {P} (D : Data P) (z ϑ i n)

namespace Data

seal U w Int.add instInv

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair
```
