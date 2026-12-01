# Mathematical notes on `UnfoldingStages.lean`

Source file `src/New/Seesaw/UnfoldingStages.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: Function left after k unfoldings: coefficient of the definite chain; its support.

## `unfoldStage`

> The function P_k on U(Y_k)(𝔸): P₀ = 𝖶_φ is the Poincaré series of φ over the rational points
> of the Bessel subgroup, and P_{k+1} comes from P_k by the unfolding step
> `Grading.unfoldStep` at the point (ξ_k, y_k).

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 21)**

```lean
noncomputable def unfoldStage : ∀ k ≤ 2 * D.ϱ + 2, ∀ {X s} [Fintype X], Grading (D.spaceY k) D.N X s
  → _root_.G D.E (D.signsY k) → ℂ | 0, _ => (D.filling_fits.poincare
  (D.columnCoords φ) ·.ratBessel) | k + 1, l => ((D.gradingY k).unfoldStep · (rankTwist
  (D.chainChar ϑ (k + 1))) (datumY ϑ k) (unfoldStage k (by lia) (D.gradingY k)) (ξ k, y k))
```

## `unfoldStage_update`

**Lemma**

For any parameter $l$, parameter $s$, $t$, $k$, $\mathord{\text{hk}}$, assuming $k$ is less than or equal to $l$ (denoted by $h$), $\mathord{@}\mathord{\text{unfoldStage}}\left(\mathord{\text{\_}}, D, \mathord{\text{ϑ}}, \varphi, \mathord{\text{update}}\left(\xi, l, s\right), \mathord{\text{update}}\left(y, l, t\right), k, \mathord{\text{hk}}\right)$ equals $\mathord{@}\mathord{\text{unfoldStage}}\left(\mathord{\text{\_}}, D, \mathord{\text{ϑ}}, \varphi, \xi, y, k, \mathord{\text{hk}}\right)$.

$$
\begin{gathered}
\forall\, l,\; s, t, k, \mathord{\text{hk}},\; h : k \le l, \\
\mathord{@}\mathord{\text{unfoldStage}}\left(\mathord{\text{\_}}, D, \mathord{\text{ϑ}}, \varphi, \mathord{\text{update}}\left(\xi, l, s\right), \mathord{\text{update}}\left(y, l, t\right), k, \mathord{\text{hk}}\right) = \mathord{@}\mathord{\text{unfoldStage}}\left(\mathord{\text{\_}}, D, \mathord{\text{ϑ}}, \varphi, \xi, y, k, \mathord{\text{hk}}\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma unfoldStage_update {l} s t k hk (h : k ≤ l) : @unfoldStage _ D ϑ φ (update ξ l s) (update y l
  t) k hk = @unfoldStage _ D ϑ φ ξ y k hk
```

## `isGeneric_unfoldStage`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 29)**

```lean
lemma isGeneric_unfoldStage : ∀ k l,
  (D.gradingY k l).IsGeneric (unfoldStage ϑ φ ξ y k l.step (D.gradingY k))
  | 0, _ => D.filling_fits.isGeneric_poincare _ (by simp [gradingY, filling, gProd, field])
  | _ + 1, _ => isGeneric_unfoldStep (isGeneric_unfoldStage ..) rfl
```

## `unfoldStage_even`

> Let i ≤ ϱ, R a pair of steps with evaluation `Data.pairEvalY` i, and ξ, x real points. Some
> linear form t gives, for all ϑ, columns φ, y with y₀ in K(g) and g in U(X): `Data.unfoldStage`
> 2i + 2 at g·(x, y_{2i+2}) is the matrix coefficient at t, at the point R.embX g, of i + 1 paired
> lifts of φ with data `Data.evaluatedDatum`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 38)**

```lean
lemma unfoldStage_even i (h : 2 * i < 2 * D.ϱ + 1) {X q s} [Fintype X] [Fintype q]
    {Y : Grading _ _ X s} (R : ArrowPair _ q (D.gradingY _ h.le) (D.gradingY _ h) Y) (e :
  D.pairEvalY i = R.finEval) x : ∃ t, ∀ ϑ φ y, y 0 ∈ D.chosenLevel → ∀ g,
  unfoldStage ϑ φ ξ y (2 * i + 2) (by lia) Y (Y.inclX g * (x, y
  _)) = algFormCoeff 1 t (chain₂ (D.liftKernel ϑ) (evaluatedDatum ϑ y) (i + 1) φ) (R.embX g) := by
  induction' i using Nat.strongRec with i H generalizing X q s
  obtain ⟨t, a⟩ : ∃ t, ∀ ϑ φ y b g, _ = _
  swap
  choose u _ using (zeroTermFin_spec R.splitting).2
  choose _ _ using R.integral_constTermAtT_mul
  have L {i} : IsThetaLift _ _ _ _ (D.liftKernel · i |>.lift) := isThetaLift_thetaKernel (by simp)
  refine .imp (fun _ H o φ y b g ↦
    .trans ?_ (H o ..)) (integral_theta_eq_lift₂ (@L (2 * i)) L ((?z : ℂ) • ?v) t)
  simp_rw [evaluatedDatum, e, R.arrowTensor_finEval]
  simp +instances [unfoldStage, Grading.unfoldStep, *, isGeneric_unfoldStage, constTermAtT,
    ← integral_mul_const, ← mk_mul_mk, arrowProduct,
    pairWeil_integrated_all (ξ _), Std.map_integrated, boxProd_integrated]
  refine .trans congr(∫ g, $(a o φ y b g) * _ ∂_) (by rfl)
  cases i; exacts [⟨(dotProductBilin ℂ ℂ).flip _ ∘ₗ D.filling_fits.weylBesselEquiv.1.1,
    fun ϑ φ y a g ↦ by simpa [simpleRootSum_eq_zero_of_mem_besselH] using!
    (D.filling_fits.poincare_bessel_normal_form (D.centralRep (D.latticeScale 0) φ) (one_mem _) g
    (x := (_, _)) a).trans congr(_ * D.filling_fits.weylBesselEquiv.1 (conjWeylRep _ _ _
    (φ.1.1 $(inv_mul_cancel_right ..))) ⬝ᵥ _)⟩, H _ .refl _ _ (dite_eq_left (by omega)) _]
```

## `evaluatedDatum_out`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 62)**

```lean
lemma evaluatedDatum_out : evaluatedDatum ϑ (fun k ↦ (y k : _ ⧸ levelY ϑ k).out) =
  evaluatedDatum ϑ y := by
  choose u e using (QuotientGroup.mk_out_eq_mul (levelY ϑ _) <| y ·)
  simp [funext_iff, evaluatedDatum, translatedUpsilon, e, ← mk_mul_mk]
  congr! <;> simp [thetaKernelY_omega_upsilonY ϑ _ (mem_levelOf.1 (u _).2).2
    (mem_levelOf.1 (u _).2).2 fun _ ↦ (@Matrix.mul_one _ _ _ _ _ (_) _).symm]
```

## `hasNearLines_of_unfoldStage_ne_zero`

> Let φ be a ramified column and y₀ of principal level above g. If the stage-k function is
> non-zero at a point of U(Y_k), the lines of its lattice move at most k steps above Q and not
> elsewhere (`Grading.HasNearLines`).

**Lemma**

For any parameter of type $\mathord{\text{D.ramifiedColumns}}$ $\varphi$, parameter $k$, $\mathord{\text{hk}}$, $g$, assuming $y\left(0\right)$ belongs to $\mathord{\text{chosenLevel}}$ (denoted by $\mathord{\text{y₀}}$) and $\mathord{\text{unfoldStage}}\left(\mathord{\text{ϑ}}, \varphi, \xi, y, k, \mathord{\text{hk.step}}, \mathord{\text{gradingY}}\left(k, \mathord{\text{hk}}\right), g\right)$ does not equal $0$ (denoted by $e$), $\mathord{\text{D.gradingY}}\left(k\right).\mathord{\text{HasNearLines}}\left(\mathord{\text{D.ideleA}}, \mathord{\text{ϑ.Q}}, \frac{\mathord{\text{D.m}} - k + 1}{2}, k, \mathord{\text{g.2}}\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi : \mathord{\text{D.ramifiedColumns}},\; \mathord{\text{y₀}} : y\left(0\right) \in \mathord{\text{chosenLevel}},\; k, \mathord{\text{hk}}, g,\; e : \mathord{\text{unfoldStage}}\left(\mathord{\text{ϑ}}, \varphi, \xi, y, k, \mathord{\text{hk.step}}, \mathord{\text{gradingY}}\left(k, \mathord{\text{hk}}\right), g\right) \ne 0, \\
\mathord{\text{D.gradingY}}\left(k\right).\mathord{\text{HasNearLines}}\left(\mathord{\text{D.ideleA}}, \mathord{\text{ϑ.Q}}, \frac{\mathord{\text{D.m}} - k + 1}{2}, k, \mathord{\text{g.2}}\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma hasNearLines_of_unfoldStage_ne_zero (φ : D.ramifiedColumns) (y₀ :
  y 0 ∈ chosenLevel) k hk g (e : unfoldStage ϑ φ ξ y k hk.step (gradingY k hk) g ≠ 0) :
  (D.gradingY k).HasNearLines D.ideleA ϑ.Q ((D.m - k + 1) / 2) k g.2
```

## Lean context

```lean
namespace Data

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Space Grading stdLattice Prod Modulus

variable {P} {D : Data P} (ϑ : D.TameChar) (φ : D.Column) (ξ : ∀ k, GInf D.E (D.signsY k))
  (y : ∀ k, Gf D.E (D.Y k))
```
