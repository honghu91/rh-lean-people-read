# Mathematical notes on `LatticeChart.lean`

Source file `src/New/Filling/LatticeChart.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> This file: Continuity and norm formulas for the product Bessel function, kernel and amplitudes. H∩K
> read as congruence subgroup fixing the mark; class sums as finite sums.

## `continuous_besselFn`

**Lemma**

For any parameter $i$, $\mathord{\text{Continuous}}\left(\left(\mathord{\text{S.besselFn}}\left(\mathord{\cdot}, i\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{Continuous}}\left(\left(\mathord{\text{S.besselFn}}\left(\mathord{\cdot}, i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
@[fun_prop] lemma continuous_besselFn i : Continuous (S.besselFn · i)
```

## `continuous_besselKernel`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{S.besselKernel}}\left(\gamma\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{S.besselKernel}}\left(\gamma\right)\right)
$$

**Lean declaration (line 16)**

```lean
@[fun_prop] lemma continuous_besselKernel :
  Continuous (S.besselKernel γ)
```

## `enorm_besselKernel`

**Lemma**

For any parameter $y$, $\left\lVert \mathord{\text{S.besselKernel}}\left(\gamma, y\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ equals $\left(\prod_{v} \left\lVert \mathord{\text{S.besselSys}}\left(v\right).W\left(\sigma, y\left(v\right)\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right) \cdot \left(\prod_{v} \left\lVert \mathord{\text{S.besselSys}}\left(v\right).W\left(\sigma, \left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right)\left(v\right)\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\left\lVert \mathord{\text{S.besselKernel}}\left(\gamma, y\right) \right\rVert\left(\mathord{\text{ₑ}}\right) = \left(\prod_{v} \left\lVert \mathord{\text{S.besselSys}}\left(v\right).W\left(\sigma, y\left(v\right)\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right) \cdot \left(\prod_{v} \left\lVert \mathord{\text{S.besselSys}}\left(v\right).W\left(\sigma, \left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y\right)\left(v\right)\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma enorm_besselKernel y : ‖S.besselKernel γ y‖ₑ =
  (∏ v, ‖(S.besselSys v).W σ (y v)‖ₑ) * ∏ v, ‖(S.besselSys v).W σ (((S.ratToInf γ)⁻¹ * y) v)‖ₑ
```

## `enorm_amplitude_le`

**Lemma**

For any parameter $c$, $c'$, $\left\lVert \mathord{\text{S.amplitude}}\left(c, c', \gamma\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ is less than or equal to $\mathord{\text{S.amplitudeAbs}}\left(c, c', \gamma\right)$.

$$
\begin{gathered}
\forall\, c, c', \\
\left\lVert \mathord{\text{S.amplitude}}\left(c, c', \gamma\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \le \mathord{\text{S.amplitudeAbs}}\left(c, c', \gamma\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma enorm_amplitude_le c c' : ‖S.amplitude c c' γ‖ₑ ≤ S.amplitudeAbs c c' γ
```

## `isIntMatrix_middleBaseChange_mul`

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 34)**

```lean
lemma isIntMatrix_middleBaseChange_mul {m} {l : Matrix _ m _} : (IsIntMatrix (Ô E) (scaleAt
  S.piBar⁻¹.1 𝔰.k₀ * l) → IsIntMatrix (Ô E) (middleBaseChange 𝔰 S.piBar * l)) ∧ (IsIntMatrix (Ô E)
  (middleBaseChange 𝔰 S.piBar * l) ↔ IsIntMatrix (Ô E) l ∧ ∀ j, l 𝔰.k₀ j ∈ Ô E ∙ ↑S.piBar) := by
  simp [← mem_span_unit_iff, -mem_span_singleton_iff_exists_mul]
  grind [mul_mem, piBar_mem, star_mem_Ô, mem_span_singleton_iff_exists_mul (O := Ô E)]
```

## `forall_inclHFin_sub_one_iff`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 40)**

```lean
lemma forall_inclHFin_sub_one_iff (P : _ → _) : P 0 → ((∀ a b, P (((S.inclHFin k).1.1 - 1) a b)) ↔
  ∀ a b, P ((middleBaseChange 𝔰 S.piBar * ((k.1.1 - 1) * scaleAt (star S.piBar⁻¹.1) 𝔰.k₀) :) a
  b)) := by simp_all [inclHFin, toLatBasis, besselLatticeBasis, toBesselH, mul_sub, sub_mul,
  ← star_mul]; congr! 3 <;> grind
```

## `isIntMatrix_scaleAt_sub_one`

> Let the finite idele p be a unit at w or w̄ for each w, and k integral unitary with row o
> congruent to that of 1 modulo pÔ. Then k − 1, with row o divided by p and column o by p̄, is
> integral.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 49)**

```lean
lemma isIntMatrix_scaleAt_sub_one {κ} [Fintype κ] (p : (𝔸f E)ˣ) o (hp : ∀ w, Valued.v (p.1 w) = 1 ∨
  Valued.v (p.1 (star w)) = 1) {k : Gf E κ} (h : k.1 ∈ congruenceGL (Ô E ∙ ↑p) fun () ↦ o) :
  IsIntMatrix (Ô E) (scaleAt p⁻¹.1 o * ((k.1.1 - 1) * scaleAt (star p⁻¹.1) o)) := by
  rcases h.2, star_mem_Ô ∘' mem_span_unit_iff.1 ∘'
    (U.inv_val_eq_conjTranspose k ▸ (inv_mem h).2 ()), h.1.isIntMatrix.sub .one
  simp_all [star_mul, ← Matrix.conjTranspose_apply, mem_Ô, ↓mem_span_unit_iff]; intros
  cases hp ‹_› <;> simp_all [v_inv]
```

## `inclHFin_mem_latStabilizer`

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 57)**

```lean
lemma inclHFin_mem_latStabilizer : S.inclHFin k ∈ S.latStabilizer ↔ ↑k ∈ congruenceGL
  (Ô E ∙ ↑S.piBar) fun () ↦ 𝔰.k₀ := .trans ⟨(·.isIntMatrix.sub .one), by simp_all [latStabilizer,
  ← unitaryLevel_one, S.isUnimodular_latMiddle.splitGram.mem_unitaryLevel, -IsIntMatrix]⟩
  ((S.forall_inclHFin_sub_one_iff _ (by simp)).trans ⟨fun h ↦
  (S.isIntMatrix_middleBaseChange_mul.2.1 (by
    simpa +contextual [Matrix.mul_assoc, ← star_mul, -Matrix.diagonal, -IsIntMatrix] using
      IsIntMatrix.mul h (N := scaleAt (star S.piBar.1) 𝔰.k₀) (by simp [piBar_mem, star_mem_Ô]))).imp
  (mem_Kf.2 <| by simpa using ·.add .one) (by simp),
  S.isIntMatrix_middleBaseChange_mul.1 ∘ isIntMatrix_scaleAt_sub_one _ _ (by grind [N_split])⟩)
```

## `reduction_inclHFin_eq_one_iff`

**Lemma**

For any parameter $h$, $i$, $w$, $\mathord{\text{S.reduction}}\left(\left\langle \mathord{\text{\_}}, h \right\rangle, i, w\right)$ equals $1$ if and only if $\mathord{\text{Kf.reduceAt}}\left(w, \left\langle k, \mathord{\text{S.inclHFin\_mem\_latStabilizer.1}}\left(h\right).1 \right\rangle\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h, i, w, \\
\mathord{\text{S.reduction}}\left(\left\langle \mathord{\text{\_}}, h \right\rangle, i, w\right) = 1 \iff \mathord{\text{Kf.reduceAt}}\left(w, \left\langle k, \mathord{\text{S.inclHFin\_mem\_latStabilizer.1}}\left(h\right).1 \right\rangle\right) = 1
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma reduction_inclHFin_eq_one_iff h i w : S.reduction ⟨_, h⟩ i w = 1 ↔
  Kf.reduceAt w ⟨k, (S.inclHFin_mem_latStabilizer.1 h).1⟩ = 1
```

## `classSum_eq_sum`

**Lemma**

For any parameter $f$, $\mathord{\text{classSum}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{S.columnLevel}}, f\right)$ equals $\left(\sum_{c : \mathord{\text{S.Classes}}} f\left(\mathord{\text{c.out}}\right) : \mathbb{R}\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{classSum}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{S.columnLevel}}, f\right) = \left(\sum_{c : \mathord{\text{S.Classes}}} f\left(\mathord{\text{c.out}}\right) : \mathbb{R}\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma classSum_eq_sum f : classSum stdRatPoints S.columnLevel f = (∑ c : S.Classes,
  f c.out : ℝ)
```

## `card_resField_eq_levelPrime`

**Lemma**

For any parameter $i$, parameter of type $\mathord{\text{S.chosenPlaces}}\left(i\right)$ $w$, $\mathord{\text{.card}}\left(\mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right)\right)$ equals $\mathord{\text{S.levelPrime}}\left(i\right)$.

$$
\begin{gathered}
\forall\, i,\; w : \mathord{\text{S.chosenPlaces}}\left(i\right), \\
\mathord{\text{.card}}\left(\mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right)\right) = \mathord{\text{S.levelPrime}}\left(i\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma card_resField_eq_levelPrime i (w : S.chosenPlaces i) : .card (ResField w.1) =
  S.levelPrime i
```

## Lean context

```lean
namespace Filling

section

variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [σ : Side] {γ}

end

attribute [local simp] IsIntMatrix Matrix.diagonal Matrix.mul_apply middleBaseChange ite_mem

variable {E} [Field E] [CMType E] {𝔰} (S :
  Filling E 𝔰) {k}

attribute [-simp] Matrix.sub_apply in
```
