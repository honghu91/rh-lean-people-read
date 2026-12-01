# Mathematical notes on `RealPair.lean`

Source file `src/New/Exchange/RealPair.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> This file: Matched real data giving the exchange identity at the top of the tower.

## `exists_rapid_with_realSlice`

> For an adapted splitting D, τ ≥ 0 smooth, compactly supported, not identically zero, and v
> rapid (`IsRapidDatum`), there
> are κ in ℂ and a rapid Λ with real slices τ(x_∞)κ·v at all x, whose slice at 0 for the
> opposite splitting is v.

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 19)**

```lean
lemma exists_rapid_with_realSlice {t'} (V' : Space E a t') (τ : _ → ℝ) (c :
  ContDiff ℝ ∞ τ) {v} (hv : IsRapidDatum v) (k : HasCompactSupport τ) (h : 0 ≤ τ) y (o : τ y ≠ 0) :
  ∃ κ Λ, IsRapidDatum Λ ∧ realSlice D.symm V' 0 Λ = v ∧ ∀ x,
  (isAdapted_homSource D V').mixedModel.slice x Λ = (τ x • (κ : ℂ)) • realWeil 1 v := by
  peel 1 (ofReal_ne_zero.2 (c.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := realMeasure _) k h o).ne').isUnit.dvd
  refine (exists_section _ (c.smul_const _) k.smul_right contDiff_const hv).imp fun _ ↦
    .imp_right fun l ↦ ⟨eq_of_integrated_zeroTerm_eq (isAdapted_homSource D.symm V') fun f ↦ ?_, l⟩
  erw [← zeroTerm_integrated, symm_homSource_zeroTerm_eq_integral,
    symm_homSource_zeroTerm_eq_integral, ← (integrated _ v).integral_comp_comm (by fun_prop),
    @isAddLeftInvariant_eq_smul _ _ _ _ _ _ _ _ volume _
    (.domSMul (μ := vacuumMeasure) (.mk (star (adaptedHomBasis b V'))))]
  simp [integral_domSMul, star, -coe_units_inv]; simp +singlePass only [mixedTerm_integrated,
    isAdapted_homSource]
  simp [(adelicSum E 1).integral_eq_integral_prod, adelicSum, realCoord.eq_unfold, l]
  repeat rw [(congrArg _ (funext (by simp; tauto))).trans (integral_prod_smul ..)]
  erw [integral_mul_const, integral_ofReal, ← this]
```

## `exists_contDiff_witt`

> Witt's theorem, smooth local form: for `J` Hermitian and a frame `x` with invertible Gram
> matrix, elements `k y` of `U J`, smooth in `y`, carry the span of `x` to that of `y` near
> `x`.

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 40)**

```lean
lemma exists_contDiff_witt {J : Matrix m m ℂ} (hJ : Jᴴ = J) {x : Matrix m b ℂ}
    (d : (xᴴ * J * x).det ≠ 0) : ∃ k : _ → U J, ContDiff ℝ ∞ (fun y ↦ (k y).1.1) ∧
      ∀ᶠ y in nhds x, ∃ c : Matrix b b ℂ, (k y).1.1 * x * c = y := by
  let w := (xᴴ * J * x)⁻¹ * xᴴ
  let L a := (a * x * w - x * w * aᴴ) * J
  let p y := 1 - (x - y) * w * J
  have ⟨_, i⟩ := (by fun_prop : ContDiff ℝ 1 L).differentiable_one 1
  open Norms.L2Operator in have hT := (HasFDerivAt.comp 1 (by simpa [L] using
    hasFDerivAt_exp_zero) i).fun_mul' ((hasFDerivAt_id 1).fun_sub i)
  have ⟨A, _, e⟩ := exists_contDiff_eventuallyEq (.to_localInverse (f' := 1) (by fun_prop)
    (hT.congr_fderiv (by simp [L]; apply sub_add_cancel)) (by simp))
  use (expU ⟨L <| A <| p ·, by simp [unitaryLie, L, w, *, conjTranspose_nonsing_inv]⟩), by fun_prop,
    .mono ((by fun_prop : Continuous p).tendsto' _ _ (by simp [L, p]) ((e.fun_comp _).trans
    (HasStrictFDerivAt.eventually_right_inverse _))) fun y e ↦ ⟨_, by
    simpa +zetaDelta [xᴴ.mul_assoc J x ▸ d] using congr($e * x)⟩
```

## `exists_stdExchange_top`

> For adapted splittings of X over W₁ (even rank) and of W₁ along a line, and rapid v, v₁,
> some x, x' satisfy `StdExchange` for (X, V' ⊕ W₁, V') with factor `equalRankThetaRatio` of v₁,
> and x' has slice v at 0 for the opposite splitting.

**Lemma**

For any parameter $t$, $t'$, parameter of type $\mathord{\text{Space}}\left(E, a, t\right)$ $W$, parameter of type $\mathord{\text{W₁.Splitting}}\left(W, \mathord{\text{Unit}}\right)$ $\mathord{\text{D₁}}$, parameter of type $\mathord{\text{Space}}\left(E, b, t'\right)$ $V'$, parameter $\mathord{\text{σ'}}$, parameter $\mu$, parameter of type $\mathord{\text{PairFock}}\,\ldots$ $v$, $\mathord{\text{v₁}}$, parameter of type $\mathord{\text{IsRapidDatum}}\left(v\right)$ $\mathord{\text{hv}}$, parameter of type $\mathord{\text{IsRapidDatum}}\left(\mathord{\text{v₁}}\right)$ $\mathord{\text{r₁}}$, assuming an instance of $\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{D₁}}\right)$ is available and $2$ divides $\mathord{\text{Fintype.card}}\left(n\right)$ (denoted by $\mathord{\text{hn}}$), There exists parameter $x$, $x'$ such that $\mathord{\text{realSlice}}\left(\mathord{\text{D.symm}}, V', 0, x'\right)$ equals $v$ and $\mathord{\text{StdExchange}}\left(X, \mathord{\text{V'.sum}}\left(\mathord{\text{W₁}}\right), V', \mu, \mathord{\text{σ'}}, x, x', \left(\mathord{\text{equalRankThetaRatio}}\left(\mathord{\text{W₁}}, \mathord{\cdot}, \mathord{\text{v₁}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, t, t',\; W : \mathord{\text{Space}}\left(E, a, t\right),\; \mathord{\text{D₁}} : \mathord{\text{W₁.Splitting}}\left(W, \mathord{\text{Unit}}\right),\; \left[\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{D₁}}\right)\right],\; V' : \mathord{\text{Space}}\left(E, b, t'\right),\; \mathord{\text{σ'}},\; \mathord{\text{hn}} : 2 \mid \mathord{\text{Fintype.card}}\left(n\right),\; \mu,\; v, \mathord{\text{v₁}} : \mathord{\text{PairFock}}\,\ldots,\; \mathord{\text{hv}} : \mathord{\text{IsRapidDatum}}\left(v\right),\; \mathord{\text{r₁}} : \mathord{\text{IsRapidDatum}}\left(\mathord{\text{v₁}}\right), \\
\exists\, x, x',\quad \mathord{\text{realSlice}}\left(\mathord{\text{D.symm}}, V', 0, x'\right) = v \land \mathord{\text{StdExchange}}\left(X, \mathord{\text{V'.sum}}\left(\mathord{\text{W₁}}\right), V', \mu, \mathord{\text{σ'}}, x, x', \left(\mathord{\text{equalRankThetaRatio}}\left(\mathord{\text{W₁}}, \mathord{\cdot}, \mathord{\text{v₁}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma exists_stdExchange_top {t t'} {W : Space E a t} (D₁ :
  W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') σ' (hn : 2 ∣ Fintype.card n) μ {v v₁ :
  PairFock ..} (hv : IsRapidDatum v) (r₁ : IsRapidDatum v₁) : ∃ x x', realSlice D.symm V' 0 x' = v ∧
  StdExchange X (V'.sum W₁) V' μ σ' x x' (equalRankThetaRatio W₁ · v₁)
```

## Lean context

```lean
open Matrix NumberField MeasureTheory Complex Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermInvolution U MatMul

variable {E n a b m} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype a] [Fintype b]
  [Fintype m] {s r} {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b) [IsBaseAdapted D]
```
