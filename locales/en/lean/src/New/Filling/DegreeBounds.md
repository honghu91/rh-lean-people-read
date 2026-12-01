# Mathematical notes on `DegreeBounds.lean`

Source file `src/New/Filling/DegreeBounds.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: Last step: pairing on the top group is a multiple of the branching restriction. Bounds
> on the Bessel degree of the filling and on the number of Bessel coordinates.

## `Data.exists_last_stage_map`

> Last step of the seesaw: a linear map R (restriction to Y_m) such that equality of the chains
> through
> R gives ι = B^Ψ, and each matrix coefficient of ψ, paired with a form x on Y_m, is a constant times
> ⟨x, Rψ⟩.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $M$, parameter $e$, There exists parameter of type $\mathord{\text{D.Stage}}\left(M\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $R$ such that (For any parameter $\mathord{\text{ϑ}}$, $\Psi$, $y$, parameter of type $\mathord{\text{D.Column}}$ $\varphi$, if $\mathord{\text{liftChainY}}\left(\mathord{\text{ϑ}}, M, y\right)$ equals $R\left(\mathord{\text{chainComb}}\left(\mathord{\text{ϑ}}, \Psi, \mathord{\text{D.translateDatum}}, M, \varphi\right)\right)$, then $\iota\left(\mathord{\text{ϑ}}, y\right)$ equals $\mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \varphi\right)$) and (For any parameter $t$, There exists parameter $C$ such that For any parameter $x$, parameter $\psi$, parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $F$, if (For any parameter $k$, $F\left(\mathord{\text{D.lastGrading}}\left(e\right).\mathord{\text{inclX}}\left(k\right)\right)$ equals $\mathord{\text{algFormCoeff}}\left(1, t, \psi, \mathord{\text{.blockEmb}}\left(\left(e := \mathord{\text{.refl}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{Sum.elim\_one\_one.symm}}, \left(k, 1\right)\right)\right)$), then $\mathord{\text{D.lastGrading}}\left(e\right).\mathord{\text{ratBessel.qms}}\left[F \cdot \mathord{\text{star}}\left(\mathord{\text{x.1}}\right)\right]$ equals $C \cdot \mathord{\text{inner}}\left(\mathbb{C}, x, R\left(\psi\right)\right)$).

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; M,\; e, \\
\exists\, R : \mathord{\text{D.Stage}}\left(M\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \left(\forall\, \mathord{\text{ϑ}}, \Psi, y,\;\varphi : \mathord{\text{D.Column}},\quad \mathord{\text{liftChainY}}\left(\mathord{\text{ϑ}}, M, y\right) = R\left(\mathord{\text{chainComb}}\left(\mathord{\text{ϑ}}, \Psi, \mathord{\text{D.translateDatum}}, M, \varphi\right)\right) \Longrightarrow \iota\left(\mathord{\text{ϑ}}, y\right) = \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \varphi\right)\right) \land \left(\forall\, t,\quad \exists\, C,\quad \forall\, x,\;\psi,\;F : \mathord{\text{\_}} \to \mathbb{C},\quad \left(\forall\, k,\quad F\left(\mathord{\text{D.lastGrading}}\left(e\right).\mathord{\text{inclX}}\left(k\right)\right) = \mathord{\text{algFormCoeff}}\left(1, t, \psi, \mathord{\text{.blockEmb}}\left(\left(e := \mathord{\text{.refl}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{Sum.elim\_one\_one.symm}}, \left(k, 1\right)\right)\right)\right) \Longrightarrow \mathord{\text{D.lastGrading}}\left(e\right).\mathord{\text{ratBessel.qms}}\left[F \cdot \mathord{\text{star}}\left(\mathord{\text{x.1}}\right)\right] = C \cdot \mathord{\text{inner}}\left(\mathbb{C}, x, R\left(\psi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma Data.exists_last_stage_map {P} (D : Data P) {M} e : ∃ R : D.Stage M →ₗ[ℂ] _,
  (∀ {ϑ Ψ y} {φ : D.Column}, liftChainY ϑ M y = R (chainComb ϑ Ψ D.translateDatum M φ) → ι ϑ y =
  Bμ ϑ Ψ φ) ∧ ∀ t, ∃ C, ∀ x {ψ} {F : _ → ℂ}, (∀ k, F ((D.lastGrading e).inclX k) =
  algFormCoeff 1 t ψ (.blockEmb (e := .refl _) Sum.elim_one_one.symm (k, 1))) →
  (D.lastGrading e).ratBessel.qms[F * star x.1] = C * inner ℂ x (R ψ)
```

## `card_besselCoord_mul_factorial_le`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 42)**

```lean
lemma card_besselCoord_mul_factorial_le : Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f ≤
  ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  grw [Fintype.card_pi, prod_le_pow_card _ _ ((D.k + D.a) ^ D.k) fun v _ ↦ ?_, sub_le,
    factorial_le_pow]; simp [← mul_pow]; gcongr; use D.le_of_hasLogBound
  obtain ⟨_, A, h, ⟨⟩⟩ := (D.filling_fits.1 v).2
  grw [A.square_of_invertible _ ‹_› h,
    ← card_eq_of_equiv_fintype (schur_one_row_eq_symPowMatrix (a := D.κ v 1) (.refl _)
    ..).choose.symm, card_finsuppAntidiag_nat_eq_choose, sub_le, ← choose_symm_add, choose_le_pow]
  gcongr; all_goals grind [card_X₀, D.le_m, κ]
```

## `rowParameter_sub_mem`

**Lemma**

For any parameter $v$, parameter $i$, $l$, assuming $i$ is less than $l$ (denoted by $h$), $\left(\mathord{\text{D.rowParameter}}\left(v, i\right) - \mathord{\text{D.rowParameter}}\left(v, l\right) : \mathbb{R}\right)$ belongs to $\mathord{\text{Set.Icc}}\left(1, \uparrow \mathord{\text{D.w}}\left(l + 2 - \mathord{\text{D.k}}, v\right)\right)$.

$$
\begin{gathered}
\forall\, v,\; i, l,\; h : i < l, \\
\left(\mathord{\text{D.rowParameter}}\left(v, i\right) - \mathord{\text{D.rowParameter}}\left(v, l\right) : \mathbb{R}\right) \in \mathord{\text{Set.Icc}}\left(1, \uparrow \mathord{\text{D.w}}\left(l + 2 - \mathord{\text{D.k}}, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma rowParameter_sub_mem v {i l} (h : i < l) :
  (D.rowParameter v i - D.rowParameter v l : ℝ) ∈ Set.Icc 1 ↑(D.w (l + 2 - D.k) v)
```

## `log_filling_besselDegree_mem_Icc`

> With deg the degree `Filling.besselDegree` of `Data.filling` and w = `Data.nominalWeight`, the
> number log deg + f Σ_{k−1 ≤ l < r} log l! lies between m(k−1) Σ_v log w(v) and mr Σ_v (log w(v) +
> 1/x), v over the f infinite places.

This declaration is shown in the original Lean. Unsupported symbol !.

**Lean declaration (line 61)**

```lean
lemma log_filling_besselDegree_mem_Icc : log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r,
  .log l ! ∈ Set.Icc (∑ v, D.m * ((D.k - 1) * log (D.nominalWeight v))) (∑ v,
  D.m * (D.r * (log (D.nominalWeight v) + D.x⁻¹))) := by
  rw [(?_ : D.filling.besselDegree = exp (∑ v, ∑ l ∈ Ico (D.k - 1) D.r,
    (∑ i ∈ range l, log (D.rowParameter v i - D.rowParameter v l) - .log l !)))]
  · simp; constructor <;> gcongr
    grw [← @range_mono (D.k - 1),
      ← (D.nominalWeight_le_w_sub 0 ‹_›).trans (c := _ - _)] <;> norm_cast
    any_goals grw [(rowParameter_sub_mem ..).2, @range_mono _ D.r, log_w_le]
    any_goals simp [(by grind : D.r - (D.k - 1) = D.m), HasLogBound.pos D]
    all_goals grind [log_nonneg, rowParameter]
  push_cast [Filling.besselDegree, (D.filling_fits.1 _).1, ↓card_rowIndex, exp_sum, exp_sub,
    weylDimensionPoly, ↓paramW_lt_iff, paramW]; congr!
  simp [prod_comm, prod_filter, reindex_equiv D.basisNumber.symm, prod_fin_eq_prod_range,
    ← mem_range, ← prod_div_distrib]
  apply prod_congr_of_eq_on_inter
  field_simp; norm_cast; simp [← prod_range_add_one_eq_factorial]
  all_goals grind [rowParameter, prod_range_reflect, Finset.prod_congr, exp_log, cast_pos]
```

## Lean context

```lean
attribute [-simp] Fintype.card_pi

open Space Fintype Matrix Grading ProbabilityTheory

open Nat Finset Real

namespace Data

variable {P} (D : Data P)
```
