# Mathematical notes on `UpsilonValues.lean`

Source file `src/Lib/General/NumberTheory/UpsilonValues.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
> (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Splitting character and Weil data: imaginary element, self-dual idele, inert sign. Local
> values of Hecke characters, evaluation of splitting character; ideals principal in integral
> adeles.

## `SplittingChar`

> A splitting character: a continuous unitary character υ of the ideles of E, trivial on E^×,
> with υ(x̄) = υ(x)⁻¹, and equal to ∏ x_τ/|x_τ| when x_f is a unit of Ô.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 22)**

```lean
class SplittingChar where
  υ : HeckeChar E
  υ_unit x : x.map (.snd ..) ∈ (Ô E).units → υ.1 x = ∏ w, x.1.1 w / ‖x.1.1 w‖
  υ_star x : υ.1 (star x) = (υ.1 x)⁻¹
```

## `WeilData`

> Weil data on a stably unramified E: ȷ = −ȷ̄ in E with Im τȷ > 0 and (1 − ȷ⁻¹)/2 integral, a
> finite idele α making Ô self-dual for ψ_f(ȷαᾱzu), and a splitting character υ equal to −1 at
> uniformisers of places w = w̄.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 30)**

```lean
class WeilData extends StablyUnram E, SplittingChar E where
  j : E
  star_j : star j = -j
  im_pos w : 0 < (Φ w j).im
  α : (𝔸f E)ˣ
  self_dual w : v ((j * α.1 * star ↑α) w) = .exp (multiplicity w.1 (differentIdeal ℤ _))
  isIntegral_traceOne : IsIntegral ℤ ((1 - j⁻¹) / 2)
  υ_inert w : star w = w → υ.atUnif w = -1
```

## `scaleIdele`

> The idele whose component at each infinite place τ is (2π Im τȷ)^(-1/2) and whose finite
> part is α.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 49)**

```lean
@[simps! -isSimp val_fst val_snd] noncomputable def scaleIdele : (𝔸 E)ˣ := MulEquiv.prodUnits.symm
    (MulEquiv.piUnits.symm fun w ↦ .mk0 ↑(√(2 * .pi * _))⁻¹ (mod_cast by positivity [im_pos w]), α)
```

## `traceOne`

> The element c₀ = (1 − ȷ⁻¹)/2 of E, ȷ from the Weil data; it is an algebraic integer with c₀
> + c̄₀ = 1.

**Definition**

define $\mathord{\text{traceOne}}$ as $\frac{1 - j^{-1}}{2}$ with values of type $E$.

$$
\mathord{\text{traceOne}} = \frac{1 - j^{-1}}{2}
$$

**Lean declaration (line 56)**

```lean
def traceOne : E := (1 - j⁻¹) / 2
```

## `j_ne_zero`

**Lemma**

$\left(j : E\right)$ does not equal $0$.

$$
\left(j : E\right) \ne 0
$$

**Lean declaration (line 58)**

```lean
@[grind .] lemma j_ne_zero : (j : E) ≠ 0
```

## `_root_.exists_reduction_and_idele_generator`

> For a nonzero ideal I of O_E, reduction mod I extends to ρ: Ô → O_E/I with kernel IÔ = tÔ,
> for an integral finite idele t that is 1 off I and has order ord_w(I) at w; moreover Iy ⊂ Ô
> iff ty ∈ Ô.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 67)**

```lean
lemma _root_.exists_reduction_and_idele_generator {E : Type*} [Field E] [NumberField E] {I} (hI :
  I ≠ ⊥) : ∃ ρ : Ô E →+* _ ⧸
  I, (∀ a, ρ (algebraMap (𝓞 E) _ a) = a) ∧ (∀ {x}, ρ x = 0 ↔ x ∈ I.map (algebraMap ..)) ∧ ∃ t :
  _ˣ, (t.1 ∈ Ô E ∧ (∀ w, ¬I ≤ ↑w → t.1 w = 1) ∧ ∀ x, ρ x = 0 ↔ t⁻¹.1 * x ∈ Ô E) ∧ (∀ w, v (t.1 w)
  = .exp (-multiplicity w.1 I)) ∧ ∀ y, (∀ c ∈ I, c • y ∈ Ô E) ↔ t.1 * y ∈ Ô E := by
  obtain ⟨⟨t, _⟩, a, ha, h⟩ := exists_idele_eq_uniformizer_zpow (-multiplicity ·.1 I)
    ((finite_factors hI).subset fun w hw ↦ by_contra fun h ↦
    hw (by simp [multiplicity_eq_zero_of_not_dvd h])), I.ne_bot_iff.1 hI
  have k : under _ (span {(⟨t, ?m⟩ : Ô E)}) = _ := .trans (ext (by simp [*, Subtype.ext_iff,
    exists_eq_mul_iff_v_le, maxPowDividing_eq_pow_multiplicity, valuation_of_algebraMap,
    ← intValuation_le_pow_iff_mem])) (iInf_maxPowDividing_eq hI)
  have := k ▸ map_under_Ô h (k.ge ha)
  use (RingEquiv.ofBijective _ (bijective_quot_Ô h k ha)).symm.toRingHom.comp (Ideal.Quotient.mk
    _), ?_, ?_, t, ?_, ?_, fun y ↦ by simpa [map_le_iff_le_comap] using! congr($this ≤
    (Subalgebra.toSubmodule ⟨_, (·.2)⟩).comap (.toSpanSingleton ..))
  all_goals simp +contextual [*, RingEquiv.symm_apply_eq, ← dvd_iff_le,
    multiplicity_eq_zero_of_not_dvd, mem_Ô, Quotient.eq_zero_iff_mem, ← t.inv_mul_eq_iff_eq_mul,
    ← log_le_log]
```

## `_root_.upsilon_toAdele`

**Lemma**

$\mathord{\text{υ.1}}\left(\left(\mathord{\text{x.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right)\right) : \mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)\right)\right)$ equals $1$.

$$
\mathord{\text{υ.1}}\left(\left(\mathord{\text{x.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right)\right) : \mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)\right)\right) = 1
$$

**Lean declaration (line 89)**

```lean
lemma _root_.upsilon_toAdele : υ.1 (x.map (toAdele (E := E)) : (𝔸 E)ˣ) = 1
```

## `_root_.upsilon_eq_prod_mul_of_v_eq`

**Lemma**

For any parameter of type $\mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)$ $x$, parameter $y$, assuming For any parameter $w$, $v\left(\mathord{\text{x.1.2}}\left(w\right)\right)$ equals $v\left(\mathord{\text{y.1}}\left(w\right)\right)$ (denoted by $h$), $\mathord{\text{υ.1}}\left(x\right)$ equals $\left(\prod_{w} \frac{\mathord{\text{x.1.1}}\left(w\right)}{\left\lVert \mathord{\text{x.1.1}}\left(w\right) \right\rVert}\right) \cdot \mathord{\text{υ.1}}\left(\mathord{\text{finIdeleIncl}}\left(y\right)\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right),\; y,\; h : \forall\, w,\quad v\left(\mathord{\text{x.1.2}}\left(w\right)\right) = v\left(\mathord{\text{y.1}}\left(w\right)\right), \\
\mathord{\text{υ.1}}\left(x\right) = \left(\prod_{w} \frac{\mathord{\text{x.1.1}}\left(w\right)}{\left\lVert \mathord{\text{x.1.1}}\left(w\right) \right\rVert}\right) \cdot \mathord{\text{υ.1}}\left(\mathord{\text{finIdeleIncl}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma _root_.upsilon_eq_prod_mul_of_v_eq {x : (𝔸 E)ˣ} y (h : ∀ w, v (x.1.2 w) = v (y.1 w)) : υ.1 x =
  (∏ w, x.1.1 w / ‖x.1.1 w‖) * υ.1 (finIdeleIncl y)
```

## `_root_.upsilon_eq_atUnif_zpow`

**Lemma**

For any parameter of type $\mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)$ $x$, assuming For any parameter $u$, if $u$ does not equal $w$, then $v\left(\mathord{\text{x.1.2}}\left(u\right)\right)$ equals $1$ (denoted by $h$), $\mathord{\text{υ.1}}\left(x\right)$ equals $\left(\prod_{w} \frac{\mathord{\text{x.1.1}}\left(w\right)}{\left\lVert \mathord{\text{x.1.1}}\left(w\right) \right\rVert}\right) \cdot \mathord{\text{υ.atUnif}}\left(w\right)^{-\mathord{\text{log}}\left(v\left(\mathord{\text{x.1.2}}\left(w\right)\right)\right)}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right),\; h : \forall\, u,\quad u \ne w \Longrightarrow v\left(\mathord{\text{x.1.2}}\left(u\right)\right) = 1, \\
\mathord{\text{υ.1}}\left(x\right) = \left(\prod_{w} \frac{\mathord{\text{x.1.1}}\left(w\right)}{\left\lVert \mathord{\text{x.1.1}}\left(w\right) \right\rVert}\right) \cdot \mathord{\text{υ.atUnif}}\left(w\right)^{-\mathord{\text{log}}\left(v\left(\mathord{\text{x.1.2}}\left(w\right)\right)\right)}
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma _root_.upsilon_eq_atUnif_zpow {x : (𝔸 E)ˣ} (h : ∀ u ≠ w, v (x.1.2 u) = 1) :
    υ.1 x = (∏ w, x.1.1 w / ‖x.1.1 w‖) * υ.atUnif w ^
    (-log (v (x.1.2 w)))
```

## `_root_.upsilon_atUnif_mul_star`

**Lemma**

$\mathord{\text{υ.atUnif}}\left(w\right) \cdot \mathord{\text{υ.atUnif}}\left(\mathord{\text{star}}\left(w\right)\right)$ equals $1$.

$$
\mathord{\text{υ.atUnif}}\left(w\right) \cdot \mathord{\text{υ.atUnif}}\left(\mathord{\text{star}}\left(w\right)\right) = 1
$$

**Lean declaration (line 101)**

```lean
lemma _root_.upsilon_atUnif_mul_star : υ.atUnif w * υ.atUnif (star w) = 1
```

## Lean context

```lean
open Ideal NumberField Valued WithZero IsDedekindDomain.HeightOneSpectrum

variable (E) [Field E] [CMType E]

attribute [simp] WeilData.star_j

namespace WeilData

variable [WeilData E]

variable {E}

attribute [-simp] multiplicity_eq_one_of_not_finiteMultiplicity

attribute [local simp] mem_span_singleton dvd_def locFullIdele

variable {E : Type*} [Field E] [CMType E] [SplittingChar E] (x : Eˣ) (w :
  FinPlace E)
```
