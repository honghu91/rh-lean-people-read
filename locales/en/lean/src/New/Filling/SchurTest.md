# Mathematical notes on `SchurTest.lean`

Source file `src/New/Filling/SchurTest.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).
> 
> This file: Energy of terms of the second moment; splitting; passage to cut Bessel functions. Size
> function of a class of terms; open-cell mass fits under it.

## `energy`

> The energy over Ω of a family A of vectors in a normed group: ν⁻² (ν = `Filling.unipCovolume`)
> times the sum of ‖A(c, s,
> c')‖² over classes c, c' and s ∈ Ω.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 20)**

```lean
noncomputable def energy := ∑ c, ∑ c', ∑ s with s ∈ Ω, ‖A c s c'‖ ^ 2 / S.unipCovolume ^ 2
```

## `linkEnergy`

> The sum, over c, c', s ∈ Ω and links Λ ∈ R, of the squared norms of the blocks over (c,s,c')
> of the elements of T with link Λ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 24)**

```lean
noncomputable def linkEnergy [Side] (R : Set _) := ∑' (c) (c') (s : Ω') (Λ :
  R), ‖S.amplitudeSum (T ∩ link ⁻¹' {Λ.1}) c s.1 c'‖ₑ ^ 2
```

## `amplitudeSum_split`

**Lemma**

assuming an instance of $\mathord{\text{Side}}$ is available, $\mathord{\text{S.amplitudeSum}}\left(T\right)$ equals $\mathord{\text{S.amplitudeSum}}\left(T \cap \mathord{\text{Uᶜ}}\right) + \mathord{\text{S.amplitudeSum}}\left(T \cap U\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Side}}\right], \\
\mathord{\text{S.amplitudeSum}}\left(T\right) = \mathord{\text{S.amplitudeSum}}\left(T \cap \mathord{\text{Uᶜ}}\right) + \mathord{\text{S.amplitudeSum}}\left(T \cap U\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma amplitudeSum_split [Side] : S.amplitudeSum T = S.amplitudeSum (T ∩ Uᶜ) + S.amplitudeSum
  (T ∩ U)
```

## `energy_add_le`

**Lemma**

assuming $0$ is less than $\varepsilon$ (denoted by $\mathord{\text{hε}}$), $\mathord{\text{energy}}\left(A + B, \Omega\right)$ is less than or equal to $\left(1 + \varepsilon\right) \cdot \mathord{\text{energy}}\left(A, \Omega\right) + \left(1 + \varepsilon^{-1}\right) \cdot \mathord{\text{energy}}\left(B, \Omega\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hε}} : 0 < \varepsilon, \\
\mathord{\text{energy}}\left(A + B, \Omega\right) \le \left(1 + \varepsilon\right) \cdot \mathord{\text{energy}}\left(A, \Omega\right) + \left(1 + \varepsilon^{-1}\right) \cdot \mathord{\text{energy}}\left(B, \Omega\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma energy_add_le (hε : 0 < ε) : energy (A + B) Ω ≤
  (1 + ε) * energy A Ω + (1 + ε⁻¹) * energy B Ω
```

## `energy_sub_cut_le`

> Under `Filling.IsAdmissible`, for any set U of rational terms and any Ω, the family A_U − A♭_U,
> the difference of the amplitude sums for the Bessel functions and for their cuts, has energy
> over Ω at most b⁻³⁰d₁, d₁ = `Filling.besselEnergy`.

**Lemma**

$\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(U\right) - \mathord{\text{S.amplitudeSum}}\left(\left(\sigma := \mathord{\text{.cut}}\right), U\right), \Omega\right)$ is less than or equal to $\left(\mathord{\text{S.b}}^{30}\right)^{-1} \cdot \mathord{\text{S.besselEnergy}}$.

$$
\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(U\right) - \mathord{\text{S.amplitudeSum}}\left(\left(\sigma := \mathord{\text{.cut}}\right), U\right), \Omega\right) \le \left(\mathord{\text{S.b}}^{30}\right)^{-1} \cdot \mathord{\text{S.besselEnergy}}
$$

**Lean declaration (line 43)**

```lean
lemma energy_sub_cut_le : energy (S.amplitudeSum U - S.amplitudeSum (σ := .cut) U) Ω ≤
  (S.b ^ 30)⁻¹ * S.besselEnergy
```

## `classSize`

> The number τ²·√(D/(M·g^(2min(ϱ,j)kf)·x^(k+1))), with M = `Filling.countWeight` 0, k = |κ|, f the
> number of infinite places, and D = 𝖽 for j > ϱ, else τ^(13−32j)𝖽₁.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 65)**

```lean
noncomputable def classSize (j : Fin (𝔰.ϱ + 2)) x := S.tailScale ^ 2 * √(ite (𝔰.ϱ < j) S.mainEnergy
  (S.tailScale ^ 13 / (S.tailScale ^ 32) ^ j.1 * S.besselEnergy) /
  (S.countWeight 0 * S.g ^ (2 * min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) * x ^ (𝔰.k + 1)))
```

## `IsNear.le_classSize_and_cellMass_le`

> Let γ be near with x = ∏_v|𝗀_v(γ)| ≥ 1, and let a be the top-level class size
> `Filling.classSize` at x. Then b^(−k³f) ≤ a, and the product over infinite places of the open-cell
> masses `cellMass` at γ is at most (νa/2)².

**Lemma**

For any parameter of type $\mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right)$ $S$, parameter $\gamma$, parameter of type $\mathord{\text{S.IsNear}}\left(\gamma\right)$ $n$, assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available and $1$ is less than or equal to $\mathord{\text{S.termDiscNorm}}\left(\gamma\right)$ (denoted by $N$), $\left(\mathord{\text{S.b}}^{\mathord{\text{𝔰.k}}^{3} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}\right)^{-1}$ is less than or equal to $\mathord{\text{S.classSize}}\left(\top, \mathord{\text{S.termDiscNorm}}\left(\gamma\right)\right)$ and $\prod_{v} \mathord{\text{cellMass}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right), \mathord{\text{S.besselSys}}\left(v\right).\mathord{\text{deg}}, \mathord{\text{S.boxSize}}, \mathord{\text{Fintype.card}}\left(\mathord{\text{S.besselSys}}\left(v\right).I\right)\right)$ is less than or equal to $\frac{\mathord{\text{S.unipCovolume}} \cdot \mathord{\text{S.classSize}}\left(\top, \mathord{\text{S.termDiscNorm}}\left(\gamma\right)\right)}{2}^{2}$.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right),\; \gamma,\; \left[\mathord{\text{ok}} : \mathord{\text{S.IsAdmissible}}\right],\; n : \mathord{\text{S.IsNear}}\left(\gamma\right),\; N : 1 \le \mathord{\text{S.termDiscNorm}}\left(\gamma\right), \\
\left(\mathord{\text{S.b}}^{\mathord{\text{𝔰.k}}^{3} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}\right)^{-1} \le \mathord{\text{S.classSize}}\left(\top, \mathord{\text{S.termDiscNorm}}\left(\gamma\right)\right) \land \prod_{v} \mathord{\text{cellMass}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right), \mathord{\text{S.besselSys}}\left(v\right).\mathord{\text{deg}}, \mathord{\text{S.boxSize}}, \mathord{\text{Fintype.card}}\left(\mathord{\text{S.besselSys}}\left(v\right).I\right)\right) \le \frac{\mathord{\text{S.unipCovolume}} \cdot \mathord{\text{S.classSize}}\left(\top, \mathord{\text{S.termDiscNorm}}\left(\gamma\right)\right)}{2}^{2}
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma IsNear.le_classSize_and_cellMass_le {S : Filling E 𝔰} {γ} [ok : S.IsAdmissible] (n :
  S.IsNear γ) (N : 1 ≤ S.termDiscNorm γ) : (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ ≤ S.classSize ⊤
  (S.termDiscNorm γ) ∧ ∏ v, cellMass (S.ratToInf γ v) (S.besselSys v).deg S.boxSize (Fintype.card
  (S.besselSys v).I) ≤ (S.unipCovolume * S.classSize ⊤ (S.termDiscNorm γ) / 2) ^ 2
```

## `boxCutoff`

> For a class c, the function equal to the cutoff β_c on the set `Filling.boxedPoints` and zero
> outside it.

**Definition**

define $\mathord{\text{boxCutoff}}$ as $\mathord{\text{S.boxedPoints.indicator}}\left(\mathord{\text{S.classCutoff}}\left(c\right)\right)$.

$$
\mathord{\text{boxCutoff}} = \mathord{\text{S.boxedPoints.indicator}}\left(\mathord{\text{S.classCutoff}}\left(c\right)\right)
$$

**Lean declaration (line 103)**

```lean
noncomputable def boxCutoff := S.boxedPoints.indicator (S.classCutoff c)
```

## `schurWeight`

> The weight β⁰_c(γ⁻¹y)·∏_v (Δ(y_v)/Δ((γ⁻¹y)_v))^(k+ϱ+1) of Schur's test, with β⁰ the boxed
> cutoff `Filling.boxCutoff`, Δ = `frameVolume` and k = |κ|.

**Definition**

Given parameter $y$, define $\mathord{\text{schurWeight}}\left(y\right)$ as $\mathord{\text{S.boxCutoff}}\left(c, \mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right) \cdot \left(\prod_{v} \mathord{\text{.ofReal}}\left(\frac{\mathord{\text{frameVolume}}\left(y\left(v\right)\right)}{\mathord{\text{frameVolume}}\left(\left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right)\left(v\right)\right)}^{\mathord{\text{𝔰.k}} + \mathord{\text{𝔰.n}}}\right)\right)$.

$$
\mathord{\text{schurWeight}}\left(y\right) = \mathord{\text{S.boxCutoff}}\left(c, \mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right) \cdot \left(\prod_{v} \mathord{\text{.ofReal}}\left(\frac{\mathord{\text{frameVolume}}\left(y\left(v\right)\right)}{\mathord{\text{frameVolume}}\left(\left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right)\left(v\right)\right)}^{\mathord{\text{𝔰.k}} + \mathord{\text{𝔰.n}}}\right)\right)
$$

**Lean declaration (line 107)**

```lean
noncomputable def schurWeight y := S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) * ∏ v, .ofReal
    ((frameVolume (y v) / frameVolume (((S.ratToInf γ)⁻¹ * y) v)) ^ (𝔰.k + 𝔰.n))
```

## `schurIntegral`

> The integral over y of β⁰_c(y)·∏_v‖W_v(y_v)‖² times the weight `Filling.schurWeight` at (y,
> γ⁻¹y), with β⁰ the truncated cutoff `Filling.boxCutoff`; used in Schur's test.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 114)**

```lean
noncomputable def schurIntegral := ∫⁻ y,
  S.boxCutoff c y * (∏ v, ‖(S.besselSys v).W .cut (y v)‖ₑ ^ 2) * S.schurWeight c' γ' y
```

## `inCut_of_besselKernel_ne_zero`

**Lemma**

For any parameter $y$, parameter $v$, assuming $\mathord{\text{S.besselKernel}}\left(\gamma, y\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{InCut}}\left(y\left(v\right), \mathord{\text{S.b}}\right)$ holds and $\mathord{\text{InCut}}\left(\left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right)\left(v\right), \mathord{\text{S.b}}\right)$ holds.

$$
\begin{gathered}
\forall\, y,\; h : \mathord{\text{S.besselKernel}}\left(\gamma, y\right) \ne 0,\; v, \\
\mathord{\text{InCut}}\left(y\left(v\right), \mathord{\text{S.b}}\right) \land \mathord{\text{InCut}}\left(\left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right)\left(v\right), \mathord{\text{S.b}}\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma inCut_of_besselKernel_ne_zero {y} (h : S.besselKernel γ y ≠ 0) v : InCut (y v) S.b ∧
  InCut (((S.ratToInf γ)⁻¹ * y) v)
  S.b
```

## `measurable_boxCutoff`

**Lemma**

assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available, $\mathord{\text{Measurable}}\left(\mathord{\text{S.boxCutoff}}\left(c\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{S.IsAdmissible}}\right], \\
\mathord{\text{Measurable}}\left(\mathord{\text{S.boxCutoff}}\left(c\right)\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
@[fun_prop] lemma measurable_boxCutoff [S.IsAdmissible] :
  Measurable (S.boxCutoff c)
```

## `measurable_schurWeight`

**Lemma**

assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available, $\mathord{\text{Measurable}}\left(\mathord{\text{S.schurWeight}}\left(c, \gamma\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{S.IsAdmissible}}\right], \\
\mathord{\text{Measurable}}\left(\mathord{\text{S.schurWeight}}\left(c, \gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
@[fun_prop] lemma measurable_schurWeight [S.IsAdmissible] :
  Measurable (S.schurWeight c γ)
```

## `amplitudeAbs_sq_le`

**Lemma**

assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available, $\mathord{\text{S.amplitudeAbs}}\left(c, c', \gamma\right)^{2}$ is less than or equal to $\mathord{\text{S.schurIntegral}}\left(c, c', \gamma\right) \cdot \mathord{\text{S.schurIntegral}}\left(c', c, \gamma^{-1}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{S.IsAdmissible}}\right], \\
\mathord{\text{S.amplitudeAbs}}\left(c, c', \gamma\right)^{2} \le \mathord{\text{S.schurIntegral}}\left(c, c', \gamma\right) \cdot \mathord{\text{S.schurIntegral}}\left(c', c, \gamma^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma amplitudeAbs_sq_le [S.IsAdmissible] : S.amplitudeAbs c c' γ ^ 2 ≤
  S.schurIntegral c c' γ * S.schurIntegral c' c γ⁻¹
```

## `lintegral_boxCutoff_le_of_average`

> Averaging: let s map (X, m) measurably to 𝖴⁰_∞, B ⊆ X with m(B) ≥ 1, F ≥ 0 be measurable and
> left 𝖴⁰_c(g)-invariant, ∫_B F(u·s(x)·y)dm ≤ C for u ∈ 𝖴⁰_∞, y ∈ `Filling.boxedPoints`. Then
> ∫β⁰_c∏_v‖W_v‖²F ≤ C·ν·#`Filling.BesselCoord`, for W_v cut, β⁰ = `Filling.boxCutoff`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 145)**

```lean
lemma lintegral_boxCutoff_le_of_average [S.IsAdmissible] c (m : Measure X) [SFinite m] {s : X → _ →
  _} (ms : Measurable s) (hs : ∀ x v, s x v ∈ besselU0) {F} (mF : Measurable F) (hF :
  ∀ u ∈ S.classUnip₀ c, ∀ y, F (S.ratToInf u * y) = F y) B (hm : 1 ≤ m
  B) {C} (h : ∀ u, (∀ v, u v ∈ besselU0) → ∀ y ∈ S.boxedPoints, ∫⁻ x in B, F (u * s x * y) ∂m ≤
  C) : ∫⁻ y, S.boxCutoff c y * (∏ v, ‖(S.besselSys v).W .cut (y v)‖ₑ ^ 2) * F y ≤
  C * (.ofReal S.unipCovolume * Fintype.card S.BesselCoord) := by
  cases (S.exists_cutoff_classUnip _).choose_spec
  grw [Fintype.card_pi, Nat.cast_prod, ← (S.besselSys _).tail.lintegral_sq_cut_le,
    ← lintegral_classCutoff_mul_prod _ _ c]
  simp (disch := fun_prop) [lintegral_prod, ↓← lintegral_const_mul,
    ← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar₀).lintegral_comp]
  gcongr 1; by_cases x ∈ S.boxedPoints
  any_goals simp +contextual [← ofReal_norm, norm_smul, ((S.besselSys _).tail.isBesselFunction _).2,
    boxCutoff, classCutoff, mul_mem_boxedPoints_iff, *, (isBoxPartition_epsilon c).2, mem_sup_left,
    Subgroup.mem_inf.1 (_ : besselU0).2, ← mul_assoc, mul_right_comm _ _ (F _)]
  set p := Exists.choose _
  have e t := ((Equiv.inv _).tsum_eq _).trans congr(∑' k : (S.classUnip₀ c).subgroupOf (S.classUnip
    c), $(lintegral_mul_left_eq_self (μ := .pi fun _ ↦ 𝔰.besselHaar₀) (fun u ↦ (p * F) (((u *
    t) · |>.1) * x) * p (S.ratToInf k * (u · |>.1) * x)) (⟨_, ratToInf_mem_besselU0 k⁻¹.2.2 ·⟩)))
  simp (disch := first | fun_prop | simp [← mem_subgroupOf]) [mul_assoc, ← Pi.mul_def
    (S.ratToInf _), *, ← lintegral_tsum, ↓lintegral_mul_const, -lintegral_const_mul] at e ⊢
  grw [← mul_one (lintegral ..), hm, ← setLIntegral_const, funext fun x ↦
    (lintegral_mul_right_eq_self _ (⟨_, hs x ·⟩)).symm.trans (e _).symm, lintegral_lintegral_swap]
  gcongr; rw [lintegral_mul_const]; bound
  repeat fun_prop
```

## Lean context

```lean
open Subgroup ComplexOrder ENNReal Finset MeasureTheory Real

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)

variable [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) {ε : ℝ}
  {A B : S.Classes → S.GRes → S.Classes → V} {Ω : Set _}

omit [StablyUnram E] [S.IsAdmissible] in

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes)
  (γ : ↥(S.G E)) (c' : S.Classes) (γ' : ↥(S.G E))

attribute [local instance] Side.cut

variable [StablyUnram E] {S : Filling E 𝔰} {c c' : S.Classes} {γ : ↥(S.G E)} {X : Type _}
  [MeasurableSpace X]

omit [StablyUnram E] in
```
