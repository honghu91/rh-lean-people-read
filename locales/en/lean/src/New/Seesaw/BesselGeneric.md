# Mathematical notes on `BesselGeneric.lean`

Source file `src/New/Seesaw/BesselGeneric.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Names for column coordinates and projection to rows on the data. Transformation law,
> support and normal form of the Bessel seed of the Poincaré series.

## `Data.filling_fits`

> The filling data of D fit the space Y₀ with its lattice, in the sense of `Filling.Fits`.

**Lemma**

$\mathord{\text{D.filling.Fits}}\left(\mathord{\text{\_}}, \mathord{\text{D.paramW}}, \mathord{\text{D.κ}}, \mathord{\text{D.gradingY}}\left(0\right), \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \mathord{\text{D.latticeScale}}\left(0\right)\right)^{-1}\right)$ holds.

$$
\mathord{\text{D.filling.Fits}}\left(\mathord{\text{\_}}, \mathord{\text{D.paramW}}, \mathord{\text{D.κ}}, \mathord{\text{D.gradingY}}\left(0\right), \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \mathord{\text{D.latticeScale}}\left(0\right)\right)^{-1}\right)
$$

**Lean declaration (line 14)**

```lean
lemma Data.filling_fits : D.filling.Fits _ D.paramW D.κ (D.gradingY 0) (scalarFin _
  (D.latticeScale 0))⁻¹
```

## `Data.columnCoords`

> The isomorphism that translates a column on X₀ by the central element `Data.latticeScale` 0,
> then takes its values at the class representatives in the coordinates of
> `Filling.Fits.columnCoords`.

This declaration is shown in the original Lean. Unsupported symbol ≪.

**Lean declaration (line 27)**

```lean
noncomputable def Data.columnCoords :=
  .ofBijective _ (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.columnCoords
```

## `Data.goodProjTranslate`

> For s in 𝖦, the linear map y ↦ |𝖦|·e₀(sy) from the forms `Data.principalForms` on Y₀ to the
> image of the good idempotent e₀.

**Abbreviation**

Given parameter $s$, define $\mathord{\text{Data.goodProjTranslate}}\left(s\right)$ as $\left(\mathord{\text{Nat.card}}\left(\mathord{\text{D.G}}\right) : \mathbb{C}\right) \cdot \mathord{\text{D.principalRep}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right).\mathord{\text{asAlgebraHom}}\left(\mathord{\text{D.e₀}}\right).\mathord{\text{rangeRestrict}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.principalRep}}, \mathord{\text{\_}}, s\right)$.

$$
\mathord{\text{Data.goodProjTranslate}}\left(s\right) = \left(\mathord{\text{Nat.card}}\left(\mathord{\text{D.G}}\right) : \mathbb{C}\right) \cdot \mathord{\text{D.principalRep}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right).\mathord{\text{asAlgebraHom}}\left(\mathord{\text{D.e₀}}\right).\mathord{\text{rangeRestrict}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.principalRep}}, \mathord{\text{\_}}, s\right)
$$

**Lean declaration (line 32)**

```lean
noncomputable abbrev Data.goodProjTranslate s := (Nat.card D.G : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep _ s
```

## `Filling.Fits.poincare_rat_mul`

> The Poincaré series of φ over a subgroup Δ is left Δ-invariant: it takes the same value at
> γg and at g for every γ in Δ.

**Lemma**

For any parameter $\varphi$, parameter $\Delta$, parameter $\gamma$, parameter $g$, assuming $\gamma$ belongs to $\Delta$ (denoted by $o$), $\mathord{\text{h.poincare}}\left(\varphi, \Delta, \gamma \cdot g\right)$ equals $\mathord{\text{h.poincare}}\left(\varphi, \Delta, g\right)$.

$$
\begin{gathered}
\forall\, \varphi,\; \Delta,\; \gamma,\; o : \gamma \in \Delta,\; g, \\
\mathord{\text{h.poincare}}\left(\varphi, \Delta, \gamma \cdot g\right) = \mathord{\text{h.poincare}}\left(\varphi, \Delta, g\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma Filling.Fits.poincare_rat_mul φ {Δ} γ (o : γ ∈ Δ) g : h.poincare φ Δ (γ * g) =
  h.poincare φ Δ g
```

## `Filling.Fits.exists_besselFin_mul_mem_of_ne_zero`

> If 𝖶_φ, the Poincaré series over the rational points of the Bessel subgroup of Y, is nonzero
> at g, some finite adelic element of that subgroup moves g_f into the principal level
> `Filling.stdPrincipalLevel`.

**Lemma**

For any parameter $\varphi$, parameter $g$, assuming $\mathord{\text{h.poincare}}\left(\varphi, \mathord{\text{Y.ratBessel}}, g\right)$ does not equal $0$ (denoted by $\mathord{\text{hg}}$), There exists parameter $r$ such that $r$ belongs to $\mathord{\text{Y.besselFin}}$ and $r \cdot \mathord{\text{g.2}}$ belongs to $\mathord{\text{S.stdPrincipalLevel}}$.

$$
\begin{gathered}
\forall\, \varphi,\; g,\; \mathord{\text{hg}} : \mathord{\text{h.poincare}}\left(\varphi, \mathord{\text{Y.ratBessel}}, g\right) \ne 0, \\
\exists\, r,\quad r \in \mathord{\text{Y.besselFin}} \land r \cdot \mathord{\text{g.2}} \in \mathord{\text{S.stdPrincipalLevel}}
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma Filling.Fits.exists_besselFin_mul_mem_of_ne_zero φ {g} (hg : h.poincare φ Y.ratBessel g ≠ 0) :
  ∃ r ∈ Y.besselFin, r * g.2 ∈ S.stdPrincipalLevel
```

## `Filling.Fits.poincare_bessel_normal_form`

> For a column ψ of level Kc, n unipotent, a in U(X₀)(𝔸) and x_f in `Filling.stdPrincipalLevel`,
> the Poincaré series of ψ over `Grading.ratBessel` at nax is χ(n)·A(a_∞⁻¹ψ(a_f η))·W(x_∞) (dot
> product), with χ(n) = `stdAddChar`(−σ(n)/(gϖ)), σ = `simpleRootSum`, A =
> `Filling.Fits.weylBesselEquiv`.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 58)**

```lean
lemma Filling.Fits.poincare_bessel_normal_form ψ [S.IsAdmissible] {n} (hn :
  n ∈ Y.unipotent) a {x} (hx : x.2 ∈ S.stdPrincipalLevel) :
  h.poincare (h.columnCoords ψ) Y.ratBessel (n * (Y.inclX a * x)) = stdAddChar E
  (toAdele (-(S.g * S.ϖ : E)⁻¹) * simpleRootSum (h.adelicEquiv n)) * h.weylBesselEquiv.1
  (conjWeylRep _ 0 a.1⁻¹ (ψ.1.1 (a.2 * η))) ⬝ᵥ S.besselFn (h.realHomeo x.1) := by
  have A {g} o : S.adelicToFin (h.adelicEquiv g) ∈ besselU :=
    toLatBasis_mem_besselU.2 ((h.mem_unipotent_iff.1.1 o).map_mem_unitriangularOn _)
  obtain ⟨⟨d : S.Classes, γ, k, e⟩, u, hu, l⟩ := exists_eq_map_mul_rep_mul stdEmbFin S.columnLevel
    (·.out_eq) (a.2 * η), exists_besselU_approx (A hn) (S.inclHFin (a.2 * η))
  have U u (o : u ∈ besselU) :=
    h.mem_unipotent_iff.1.2 ((h.adelicEquiv_ratEquiv u).substr (o.map_mem_unitriangularOn _))
  have Q g (k : (S.h d)⁻¹ * (S.inclHFin η * h.finiteEquiv g.2) ∈ S.principalLevel) :
      h.poincare (h.columnCoords ψ) Y.ratBessel g =
    h.weylBesselEquiv.1 (ψ.1.1 d.out) ⬝ᵥ S.besselFn (h.realHomeo g.1) := by
    have key γ w {c i} (o : h.cutBessel (c, i) (γ * g) ≠ 0) : c = d ∧ ∃ u : S.classUnip c,
      Subtype.mk _
      (Subgroup.mem_inf.2 ⟨(h.ratEquiv u).2, Y.unipotent_le_besselGroup (U u u.2.1)⟩) = ⟨γ, w⟩ := by
      obtain ⟨σ, e⟩ := h.ratEquiv.surjective ⟨γ, w.1⟩; obtain rfl := congr($e.1)
      simp [cutBessel_ratEquiv_mul] at o; exact .imp_right (⟨⟨_, ·⟩,
        rfl⟩) (eq_and_mem_classUnip_of_besselS (toAdele.injective <| by
        simpa using! h.mem_unipotent_iff.2.1 w.2 · · ·)
        (by simpa [termPosition] using mul_mem o.1 (inv_mem k)))
    rw [poincare, Fintype.sum_prod_type,
      Fintype.sum_eq_single d (by simp +contextual [Not.imp_symm (key _ _)]), dotProduct]; congr! 2
    rw [← Function.Injective.tsum_eq (by simp [Function.Injective]) (key _ ·.2 · |>.2),
      tsum_cutBessel_classUnip (d, _), ite_eq_left k]
  obtain ⟨r, _⟩ := U _ (inv_mem hu), levelSpace_smoothFormRep_apply ψ.2 γ d.out k
  rw [← poincare_rat_mul (o := Subgroup.mem_inf.2 ⟨(h.ratEquiv _).2, Y.unipotent_le_besselGroup r⟩),
    ← mul_assoc, ← poincare_rat_mul (o := Y.inclX_mem_ratBessel ⟨γ⁻¹, rfl⟩), Q]
  simp only [realHomeo_mul, adelicToInf_inclX, h.weylBesselEquiv.2, besselFn_adelicToInf_mul
    (h.mem_unipotent_iff.1.1 (mul_mem r hn)), dotProduct_smul, ← coe_map_conj_inv_eq_transpose]
  rw [unipotentChar_eq_of_mem_principalLevel (one_mem _) (A (mul_mem r hn)) (a.2 * η)
    (by simpa using! inv_mem l), map_mul h.adelicEquiv, simpleRootSum_mul] <;> simp_all [mul_add,
    AddChar.map_add_eq_mul, Space.weightRep, weylRep, ←
    map_mul, -map_neg, -map_inv, (stdSpace ..).ratEmbed.map_inv, h.mem_unipotent_iff]
  simpa [↓finiteEquiv_eq_adelicToFin, adelicToFin_adelicEquiv_inclX, eq_mul_inv_of_mul_eq e] using!
    mul_mem (IsAdmissible.columnLevel_eq.le k.2).out (mul_mem
    (inv_mem l) (h.mem_stdPrincipalLevel_iff.1 hx))
```

## `Filling.Fits.isGeneric_poincare`

> Under `Filling.IsAdmissible`, if jc = −(gϖ)⁻¹ (j = `WeilData.j`, c the scale of the grading),
> the
> Poincaré series over the rational Bessel subgroup of an algebraic form ψ of level Kc
> satisfies the hypotheses `Grading.IsGeneric` of the unfolding step on Y.

**Lemma**

For any parameter $\psi$, assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available and $\mathord{\text{WeilData.j}} \cdot \mathord{\text{Y.c}}$ equals $-\left(\mathord{\text{S.g}} \cdot \mathord{\text{S.ϖ}} : E\right)^{-1}$ (denoted by $\mathord{\text{hjc}}$), $\mathord{\text{Y.IsGeneric}}\left(\mathord{\text{h.poincare}}\left(\mathord{\text{h.columnCoords}}\left(\psi\right), \mathord{\text{Y.ratBessel}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \psi,\; \left[\mathord{\text{S.IsAdmissible}}\right],\; \mathord{\text{hjc}} : \mathord{\text{WeilData.j}} \cdot \mathord{\text{Y.c}} = -\left(\mathord{\text{S.g}} \cdot \mathord{\text{S.ϖ}} : E\right)^{-1}, \\
\mathord{\text{Y.IsGeneric}}\left(\mathord{\text{h.poincare}}\left(\mathord{\text{h.columnCoords}}\left(\psi\right), \mathord{\text{Y.ratBessel}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma Filling.Fits.isGeneric_poincare ψ [S.IsAdmissible] (hjc : WeilData.j * Y.c = -(S.g * S.ϖ :
  E)⁻¹) : Y.IsGeneric (h.poincare (h.columnCoords ψ) Y.ratBessel)
```

## Lean context

```lean
variable {P} (D : Data P) {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η}
  [Frame 𝔰 ε] (h : S.Fits V l kw Y η)

attribute [local simp] Filling.Fits.adelicEquiv_ratEquiv Filling.Fits.finiteEquiv_inclX mul_assoc
  conjWeylRep

variable [WeilData E]
```
