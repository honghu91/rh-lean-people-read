# Mathematical notes on `PoincareSeries.lean`

Source file `src/New/Filling/PoincareSeries.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> Also holds known results stated on this proof's data: Poincaré series along a Bessel subgroup,
> unfolding; unipotent strong approximation (known result; see Lib.Adelic.Poincare.BesselSubgroup).
> 
> This file: Poincaré series from cut-off Bessel function: convergence, being a form, unfolding, inner
> products.

## `Fits`

> V fits S: the Bessel systems have types (l v, kw v), `typeKernel` l is an idempotent
> kernel, Y is
> standardly indexed, η is central in U(X₀)(𝔸_f), and x_f = idele × η × lattice basis ×
> integral matrix ≡ 1 at the chosen places.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 26)**

```lean
structure Fits (l kw : _ → _) (Y : Grading V S.N _ _) (η : Gf E 𝔰.κ) where
  isBessel v : IsBessel (S.besselSys v) (l v) (kw v)
  index_eq : Y.indexEquiv = 𝔰.besselIndexEquiv
  isIdempotentKernel : IsIdempotentKernel (typeKernel l ε)
  point_eq : ∃ k, (∀ i (w : S.chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
    ∃ u : (𝔸f E)ˣ, V.xFin = u • (toBesselH _ ↑S.N η).1 * S.latBasis * k.1
  central a : Commute η a
```

## `stdPrincipalLevel`

> The principal level at the chosen places above g, as an open subgroup of the finite adelic
> unitary group in orthonormal local bases.

**Definition**

define $\mathord{\text{stdPrincipalLevel}}$ as $\left\langle \mathord{\text{levelOf}}\left(\left(\left(\mathord{\cdot}.2 : \mathord{\text{Sigma}}\left(\left(\mathord{\text{S.chosenPlaces}}\left(\mathord{\cdot}\right)\right)\right) \to \mathord{\text{\_}}\right)\right), \bot\right), \mathord{\text{isOpen\_levelOf}} \right\rangle$ with values of type $\mathord{\text{OpenSubgroup}}\left(\mathord{\text{Gf}}\left(E, \mathord{\text{𝔰.BesselIndex}}\right)\right)$.

$$
\mathord{\text{stdPrincipalLevel}} = \left\langle \mathord{\text{levelOf}}\left(\left(\left(\mathord{\cdot}.2 : \mathord{\text{Sigma}}\left(\left(\mathord{\text{S.chosenPlaces}}\left(\mathord{\cdot}\right)\right)\right) \to \mathord{\text{\_}}\right)\right), \bot\right), \mathord{\text{isOpen\_levelOf}} \right\rangle
$$

**Lean declaration (line 36)**

```lean
def stdPrincipalLevel : OpenSubgroup (Gf E 𝔰.BesselIndex) :=
  ⟨levelOf (·.2 : Sigma (S.chosenPlaces ·) → _) ⊥, isOpen_levelOf⟩
```

## `ratEquiv`

> The isomorphism from the rational points of the unitary group of S onto the discrete
> subgroup Γ of V, given by `Space.ratEmbed`.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 50)**

```lean
def ratEquiv : S.G E ≃* V.Γ :=
  .trans (.subgroupCongr (X.J_eq_ratGram ▸ rfl)) (V.ratEmbed.ofInjective V.ratEmbed_injective)
```

## `adelicEquiv`

> The isomorphism, given by the point of V, from the standard adelic group of signs ε onto the
> adelic points of the unitary group of S.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 55)**

```lean
def adelicEquiv : _root_.G E ε ≃* S.G (𝔸 E) :=
  V.toRatCoords.trans (.subgroupCongr (by simp [X.J_eq_ratGram]))
```

## `adelicEquiv_ratEquiv`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{X.adelicEquiv}}\left(\mathord{\text{X.ratEquiv}}\left(\gamma\right)\right)$ equals $\mathord{\text{S.ratToAdelic}}\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{X.adelicEquiv}}\left(\mathord{\text{X.ratEquiv}}\left(\gamma\right)\right) = \mathord{\text{S.ratToAdelic}}\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma adelicEquiv_ratEquiv γ : X.adelicEquiv (X.ratEquiv γ) =
  S.ratToAdelic γ
```

## `realHomeo`

> The homeomorphism from G_∞ onto ∏_v G₁, g_v ↦ d_v⁻¹x_v g_v p⁻¹, with x the point of V, d_v =
> `Filling.basisScaleGL` v and p the fixed frame `Frame`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 63)**

```lean
def realHomeo := Homeomorph.piCongrRight fun v ↦ frameEquiv.symm.toHomeomorph.trans
  (.mulLeft ⟨_ * .map (evalInf v) V.x * _, gram_mul_of_gram_eq
  (gram_mul_of_gram_eq (gram_inv_of_gram_eq (S.gram_basisScaleGL v)) (by simpa [X.J_eq_ratGram,
  stdForm] using! congr((map $V.gram_point (evalInf v))))) (gram_inv_of_gram_eq p.gram_eq)⟩)
```

## `realHomeo_mul`

**Lemma**

For any parameter $g'$, $\mathord{\text{X.realHomeo}}\left(\left(g \cdot g'\right).1\right)$ equals $\mathord{\text{S.adelicToInf}}\left(\mathord{\text{X.adelicEquiv}}\left(g\right)\right) \cdot \mathord{\text{X.realHomeo}}\left(\mathord{\text{g'.1}}\right)$.

$$
\begin{gathered}
\forall\, g', \\
\mathord{\text{X.realHomeo}}\left(\left(g \cdot g'\right).1\right) = \mathord{\text{S.adelicToInf}}\left(\mathord{\text{X.adelicEquiv}}\left(g\right)\right) \cdot \mathord{\text{X.realHomeo}}\left(\mathord{\text{g'.1}}\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma realHomeo_mul g' : X.realHomeo (g * g').1 =
  S.adelicToInf (X.adelicEquiv g) * X.realHomeo g'.1
```

## `finiteEquiv`

> The isomorphism g ↦ η⁻¹(x_f g x_f⁻¹)η from the standard finite adelic unitary group onto
> that of S, written in the lattice basis; x_f is the finite point of V.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 75)**

```lean
def finiteEquiv : Gf E 𝔰.BesselIndex ≃* S.GFin := (U.conj _ (by simpa [X.J_eq_ratGram] using
  V.gram_xFin)).trans (S.toLatBasis.trans (MulAut.conj (S.inclHFin η)⁻¹))
```

## `finiteEquiv_eq_adelicToFin`

**Lemma**

$\mathord{\text{X.finiteEquiv}}\left(\mathord{\text{g.2}}\right)$ equals $\mathord{\text{S.inclHFin}}\left(\eta\right)^{-1} \cdot \mathord{\text{S.adelicToFin}}\left(\mathord{\text{X.adelicEquiv}}\left(g\right)\right) \cdot \mathord{\text{S.inclHFin}}\left(\eta\right)$.

$$
\mathord{\text{X.finiteEquiv}}\left(\mathord{\text{g.2}}\right) = \mathord{\text{S.inclHFin}}\left(\eta\right)^{-1} \cdot \mathord{\text{S.adelicToFin}}\left(\mathord{\text{X.adelicEquiv}}\left(g\right)\right) \cdot \mathord{\text{S.inclHFin}}\left(\eta\right)
$$

**Lean declaration (line 78)**

```lean
lemma finiteEquiv_eq_adelicToFin : X.finiteEquiv g.2 =
  (S.inclHFin η)⁻¹ * S.adelicToFin (X.adelicEquiv g) * S.inclHFin η
```

## `reduction_finiteEquiv_iff`

**Lemma**

For any parameter $k$, $s$, (There exists parameter $h$ such that $\mathord{\text{S.reduction}}\left(\left\langle \mathord{\text{X.finiteEquiv}}\left(k\right), h \right\rangle\right)$ equals $s$) if and only if (There exists parameter $h$ such that $\mathord{\text{Kf.reduceFamily}}\left(\mathord{\text{\_}}, \left\langle k, h \right\rangle\right)$ equals $\mathord{\text{Sigma.uncurry}}\left(s\right)$).

$$
\begin{gathered}
\forall\, k, s, \\
\left(\exists\, h,\quad \mathord{\text{S.reduction}}\left(\left\langle \mathord{\text{X.finiteEquiv}}\left(k\right), h \right\rangle\right) = s\right) \iff \left(\exists\, h,\quad \mathord{\text{Kf.reduceFamily}}\left(\mathord{\text{\_}}, \left\langle k, h \right\rangle\right) = \mathord{\text{Sigma.uncurry}}\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma reduction_finiteEquiv_iff k s : (∃ h, S.reduction ⟨X.finiteEquiv k, h⟩ = s) ↔ ∃ h,
  Kf.reduceFamily _ ⟨k, h⟩ = Sigma.uncurry s
```

## `mem_stdPrincipalLevel_iff`

**Lemma**

For any parameter $k$, $k$ belongs to $\mathord{\text{S.stdPrincipalLevel}}$ if and only if $\mathord{\text{X.finiteEquiv}}\left(k\right)$ belongs to $\mathord{\text{S.principalLevel}}$.

$$
\begin{gathered}
\forall\, k, \\
k \in \mathord{\text{S.stdPrincipalLevel}} \iff \mathord{\text{X.finiteEquiv}}\left(k\right) \in \mathord{\text{S.principalLevel}}
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma mem_stdPrincipalLevel_iff {k} : k ∈ S.stdPrincipalLevel ↔ X.finiteEquiv k ∈
  S.principalLevel
```

## `cutBessel`

> For a = (c, i), the function of adelic g equal to β_c(g_∞) W_i(g_∞) if f⁻¹(h_c⁻¹η) g_f lies
> in the level `Filling.stdPrincipalLevel`, and 0 otherwise; f = `Filling.Fits.finiteEquiv`.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 96)**

```lean
def cutBessel := if X.finiteEquiv.symm ((S.h a.1)⁻¹ * S.inclHFin η) * g.2 ∈ S.stdPrincipalLevel then
  (S.classCutoff a.1 (X.realHomeo g.1)).toReal • S.besselFn (X.realHomeo g.1) a.2 else 0
```

## `cutBessel_ratEquiv_mul`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 99)**

```lean
lemma cutBessel_ratEquiv_mul γ : X.cutBessel a
  (X.ratEquiv γ * g) = let y := S.ratToInf γ * X.realHomeo g.1; if (S.h a.1)⁻¹ * (S.ratToFin γ *
    (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel then (S.classCutoff a.1 y).toReal •
    S.besselFn y a.2 else 0 := by simp [cutBessel, X.mem_stdPrincipalLevel_iff,
  finiteEquiv_eq_adelicToFin, ↓realHomeo_mul, adelicEquiv_ratEquiv, ratToFin, ratToInf]
```

## `poincare`

> The Poincaré series of φ over a subgroup Δ (by default Γ): g ↦ ∑_a φ_a ∑_{γ∈Δ}
> `Filling.Fits.cutBessel` a (γg), a running over pairs (class, coordinate).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 107)**

```lean
@[local simp] def poincare (Δ := V.Γ) g := ∑ a, φ a * ∑' γ : Δ, X.cutBessel a (γ * g)
```

## `measurable_cutBessel`

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\mathord{\text{Measurable}}\left(\mathord{\text{X.cutBessel}}\left(a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right], \\
\mathord{\text{Measurable}}\left(\mathord{\text{X.cutBessel}}\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
@[fun_prop] lemma measurable_cutBessel [StablyUnram E] : Measurable (X.cutBessel a)
```

## `tsum_cutBessel_classUnip`

> For a = (c, i) and adelic y, the sum over u ∈ 𝖴_c(g) of the cut-off function of a at uy
> equals W_i(y_∞) if h_c⁻¹ η f(y_f) ∈ K(g), and 0 otherwise; f = `Filling.Fits.finiteEquiv`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 116)**

```lean
lemma tsum_cutBessel_classUnip [StablyUnram E] : ∑' u : S.classUnip a.1,
  X.cutBessel a (X.ratEquiv u * g) = if (S.h a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2)
  ∈ S.principalLevel then S.besselFn (X.realHomeo g.1) a.2 else 0 := by
  convert tsum_toReal_smul_of_tsum_eq_one (S.tsum_classCutoff_eq_one _ (X.realHomeo g.1)) _ with u
  simp [cutBessel_ratEquiv_mul, besselFn_mul_of_mem_classUnip,
    ← S.principalLevel.mul_mem_cancel_left u.2.2 (y := _ * (_ * X.finiteEquiv _))]
```

## `tsum_cutBessel_le`

> The sum over γ ∈ Γ of |`cutBessel` a (γg)| is bounded uniformly in g.
> 
> Known result: Poincaré series along a Bessel subgroup, unfolding; unipotent strong
> approximation.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 127)**

```lean
lemma tsum_cutBessel_le [StablyUnram E] :
    ∃ M : NNReal, ∀ g, ∑' γ : V.Γ, ‖X.cutBessel a (γ * g)‖ₑ ≤ M :=
  ((amplitudeAbs_lt_top_and_cut_le .univ a.1 1).1 _).1.imp fun _ h g ↦ by
  choose! δ d using
    @id (∃ γ, (S.h a.1)⁻¹ * (S.ratToFin γ * (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel)
  grw [← h (S.ratToInf δ * X.realHomeo g.1), ← ((Equiv.divLeft δ).symm.trans X.ratEquiv.1).tsum_eq,
    ← tsum_subtype_eq_of_support_subset]; gcongr; all_goals simp [cutBessel_ratEquiv_mul, -map_mul,
    besselFn]
  split; grw [← real_smul, enorm_toReal_smul_le]; simp [enorm]; grw [nnnorm_apply_le]; simp
  use fun _ _ e _ _ ↦ (mul_mem (d ⟨_, e⟩) (inv_mem e)).imp (by simp)
```

## `integral_poincare`

> Unfolding, under `Filling.IsAdmissible`: for a form y on V and a subgroup Δ ≤ Γ, y times the
> Poincaré series of φ over Δ is integrable on Δ∖G, with integral ∑_a φ_a ∫_G
> y·`Filling.Fits.cutBessel` a.
> 
> Known result: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 143)**

```lean
lemma integral_poincare [StablyUnram E]
    {Δ q y} (h : Δ ≤ V.Γ) (k : V.IsForm q y) : let F := y * X.poincare φ Δ
  Integrable F Δ.qms ∧ integral Δ.qms F = ∑ a, φ a * ∫ g, y g * X.cutBessel a g :=
  have {a} := inf_eq_right.2 h ▸ integral_quotMeasure_tsum (Γ :=
    _ ⊓ Δ) (k.isBoundedMeasurable.integrable_mul_comp (c := X.cutBessel a)
    ⟨by fun_prop, (lintegral_orbitMeasure_lintegral (by fun_prop)).ge.trans_lt
    (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal V.quotMeasure (by
    simp_rw [lintegral_count]; apply tsum_cutBessel_le))⟩ id)
  by simp_all [Pi.mul_def, mul_comm (y _), sum_mul, integral_finsetSum, integrable_finsetSum,
    Integrable.const_mul, tsum_mul_right, k.rat_mul, @h _]
```

## `poincareMap`

> The Poincaré series φ ↦ `Filling.Fits.poincare` φ as a linear map into the forms on V of type
> `typeKernel` l fixed by the level `Filling.stdPrincipalLevel`.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 156)**

```lean
def poincareMap [StablyUnram E] :
    {Q : _ →ₗ[ℂ] levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel // ∀ φ,
  (Q φ).1.1 = X.poincare φ} := by
  choose _ h using X.tsum_cutBessel_le
  choose y e using fun a ↦ let o := (cosetProdEquiv (S.classUnip a.1)).trans X.ratEquiv.1
    have e g := (o.tsum_eq (X.cutBessel a <| · * g)).symm.trans
      (o.summable_iff.2 (.of_enorm ((h a g).trans_lt (by simp)).ne)).tsum_prod
    (V.exists_form_eq_tsum (ι := Quotient _) X.3 S.stdPrincipalLevel (by fun_prop)
      (by simp_all [cutBessel, ← mul_assoc, mul_mem_cancel_right]) e (by simp) (h a · |>.trans' (by
      grw [← o.tsum_eq, ENNReal.tsum_prod', enorm_tsum_le_tsum_enorm]; rfl))).imp fun _ h g ↦
      (e g).trans (.symm (congr($h g).trans (tsum_congr fun _ ↦ by
      simp [o, tsum_cutBessel_classUnip, realConv, besselFn]
      rw [← funext (X.1 · |>.3 ..), ← integral_fintype_prod_volume_eq_prod]
      split <;> simp [realHomeo]; rfl)))
  use (basisFun ..).constr ℂ y; intro; ext
  simp [e]; erw [Submodule.coe_sum]; simp; rfl
```

## `petersson_poincare`

> Unfolding. Under `Filling.IsAdmissible`, for coordinate columns a = (c, i), a' = (c', i') and k
> in K₀ with reduction s, the Petersson product ⟨k𝒫a', 𝒫a⟩ is the volume of
> `Filling.stdPrincipalLevel` times entry (i, i') of the amplitude sum over all rational terms over
> (c, s, c').

**Lemma**

For any parameter $k$, $s$, assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and $\mathord{\text{Kf.reduceFamily}}\left(\mathord{\text{\_}}, k\right)$ equals $\mathord{\text{Sigma.uncurry}}\left(s\right)$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{V.formRep}}\left(\mathord{\text{\_}}, k, \mathord{\text{X.poincareMap.1}}\left(\mathord{\text{.single}}\left(a', 1\right)\right).1\right), \mathord{\text{X.poincareMap.1}}\left(\mathord{\text{.single}}\left(a, 1\right)\right)\right)$ equals $\mathord{\text{volume.real}}\left(\mathord{\text{S.stdPrincipalLevel.carrier}}\right) \cdot \mathord{\text{S.amplitudeSum}}\left(\mathord{\text{.univ}}, \mathord{\text{a.1}}, s, \mathord{\text{a'.1}}, \left(\mathord{\text{a.2}}, \mathord{\text{a'.2}}\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; k, s,\; \mathord{\text{hs}} : \mathord{\text{Kf.reduceFamily}}\left(\mathord{\text{\_}}, k\right) = \mathord{\text{Sigma.uncurry}}\left(s\right), \\
\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{V.formRep}}\left(\mathord{\text{\_}}, k, \mathord{\text{X.poincareMap.1}}\left(\mathord{\text{.single}}\left(a', 1\right)\right).1\right), \mathord{\text{X.poincareMap.1}}\left(\mathord{\text{.single}}\left(a, 1\right)\right)\right) = \mathord{\text{volume.real}}\left(\mathord{\text{S.stdPrincipalLevel.carrier}}\right) \cdot \mathord{\text{S.amplitudeSum}}\left(\mathord{\text{.univ}}, \mathord{\text{a.1}}, s, \mathord{\text{a'.1}}, \left(\mathord{\text{a.2}}, \mathord{\text{a'.2}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma petersson_poincare [StablyUnram E] {k s} (hs : Kf.reduceFamily _ k = Sigma.uncurry s) :
  inner ℂ (V.formRep _ k (X.poincareMap.1 (.single a' 1)).1) (X.poincareMap.1 (.single a 1)) =
  volume.real S.stdPrincipalLevel.carrier * S.amplitudeSum .univ a.1 s a'.1 (a.2, a'.2)
```

## Lean context

```lean
noncomputable section

open MeasureTheory Matrix Complex Subgroup Finset PiLp

namespace Filling

variable {E 𝔰 ε} [Field E] [CMType E] [p : Frame 𝔰 ε] (S : Filling E 𝔰) (V :
  Space E _ ε)

namespace Fits

variable {S V l kw Y η} (X : S.Fits V l kw Y η) (a a' : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : _root_.G E ε)

attribute [local simp] mul_assoc termPosition Set.subset_def map_splitGram_ratMiddle

include X in lemma J_eq_ratGram : V.J = S.ratGram := by simp [Y.2, X.index_eq, ← ext_iff,
  gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev]; lia

variable {X} [S.IsAdmissible]
```
