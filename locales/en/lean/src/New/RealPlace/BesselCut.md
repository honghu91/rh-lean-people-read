# Mathematical notes on `BesselCut.lean`

Source file `src/New/RealPlace/BesselCut.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Normalise a real-place Bessel function and cut it off. A Bessel function at a real place, an
> average of a discrete series coefficient that is large at one point, inherits the coefficient's
> decay, and normalising it and multiplying by a scalar cut-off gives a continuous approximant, close
> in L² and compactly supported modulo the unipotent group, with an explicit tail bound. Averages of
> integrable discrete series coefficients over a unipotent group and their decay are known, and the
> normalisation and scalar cut-off with a tail bound are standard. Related work: Muić, Fourier
> coefficients of automorphic forms and integrable discrete series, 2015; Miličić, Asymptotic behavior
> of matrix coefficients of the discrete series, 1977; Wallach, Real Reductive Groups II, 1992.
> 
> Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
> New.Filling.FillingData).

## `IsBesselFunction.hasSchurBound_of_convolve_eq`

> Let F be Bessel, integrable on 𝖴\G₁, with F(y) = ∫ deg·ψ_λ(g⁻¹)F(yg) dg (unitary frame p, l
> = 2λ with `HCParam.HasLargeGap`, |l_a| ≤ L, rank N). Then F has continuous iterated right
> derivatives satisfying `HasSchurBound` with constant deg⁻¹‖F‖₂², for every B ≥
> (N+1)⁴(L+N+1+2(ϱ+1)²).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 27)**

```lean
lemma IsBesselFunction.hasSchurBound_of_convolve_eq (hg : l.HasLargeGap A) (hL : ∀ a, |l a| ≤ L) {F}
  (hW : IsBesselFunction (I := I) rep F) (h2 : Integrable F besselQuotMeasure) (B : ℝ) : let e :=
    (l.formalDegree * l.psiInFrame ·); convolve F e = F → (𝔰.r + 1) ^ 4 * (L +
    𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ B →
    HasSchurBound F rep B (.ofReal l.formalDegree⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  intro e fx H; obtain ⟨⟨β, hβ⟩, ⟨o, u, -⟩, k⟩ := exists_smear_dsCoeffSmooth_eq hg l.dsGenerator,
    hg.isUnitaryCasimirGe_dsAction, isIdempotentKernel_psiInFrame hg
  let π := frameEquiv (ε := ε); let γ w := (bumpDeriv.adTwist p.p⁻¹).word w β
  let S := smear l.dsCoeffSmooth.1; let X w g := l.formalDegree * S (γ w) (π g)
  have c := (fx ▸ hW.continuous_convolve k.2).comp π.3
  have hb : IsBoundedMeasurable e :=
    .of ⟨_, fun _ ↦ by grw [norm_mul, HCParam.psiInFrame, norm_dsCoeff_le_one hg]⟩ k.1
  have t w : Integrable (X w) ∧ convolve e (X w) = X w ∧ convolve F (X w) = smear _ c (γ w) ∘ π :=
    have z := measurePreserving_frameEquiv.integrable_comp_of_integrable (γ w).2.integrable; by
    rw [← show convolve e (_ ∘ π) = X w by
      ext; simp [X, S, e, π, convolve, ↓← integral_comp_frameEquiv, ← map_mul,
        mul_left_comm _ (l.formalDegree : ℂ)]; tauto, ← hb.convolve_assoc k.2 z, show convolve e e =
      e by ext; simpa [k.4] using! k.integral_inv_mul_translate _ 1, ← hW.convolve_assoc k.2 z, fx]
    use integrable_convolve k.2 z, rfl, by ext; simp [π, convolve, ← integral_comp_frameEquiv]
  use fun w ↦ ⟨_, hW.continuous_convolve (t w).1⟩, by simp [X]; erw [hβ, fx], fun w ↦ ?_
  let ⟨j, ex, a⟩ := t w; dsimp
  obtain ⟨x, -, b, s⟩ : ∃ x ∈ l.dsAction.filtration ε l.dsGenerator w.length,
      ‖x‖ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ w.length ∧ S (γ w) = x.1
  · refine w.rec ⟨_, GlModule.self_mem_filtration, u.le, hβ⟩ fun q w ⟨x, m, b, s⟩ ↦ ⟨_,
      ((isKHighest_dsGenerator hg).norm_apply_le_of_mem_filtration o (abs_lowestKType_le hg hL) m
      _).imp_right (⟨·.trans ?_, rightDeriv_smear _ _ s _⟩)⟩
    simp [inv_eq_left_inv p.2.1, p.2, l2_opNorm_single, pow_succ' _ w.length]
    grw [b]; gcongr <;> simp
  use ?_, fun g Z r h ↦ a ▸ .congr_deriv (hasDerivAt_smear _ _ c ?_) (by
    erw [(bumpDeriv.adTwist p.p⁻¹).apply_eq_sum Z]; simp [t, -smear_apply]; rfl), fun hw φ i ↦ ?_
  constructor <;> simp +contextual [hW.convolve_right j, convolve, mul_assoc, hW.2, hW.3, smul_comm
    (X w _), integral_smul, ← ContinuousLinearMap.integral_comp_comm, hW.integrable_smul j.comp_inv]
  simpa [π, frameEquiv, U.conj, mul_assoc] using (h.const_mul _).mul_const _
  grw [pow_mul', ← H, ← hw, ← b, show _ ^ 2 = (∫ g, ‖X w g‖ ^ 2) / l.formalDegree by
    simpa [X, s, π, field, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal,
    mul_pow, ← integral_comp_frameEquiv] using! congr($(hg.toL2_spec.2.2 x x 1).re),
    ← hW.lintegral_sq_convolve_convolve_le rfl ?_ hW.2 h2 j k ?_ fx hb ex i] <;> simp [convolve,
    HCParam.psiInFrame]
```

## `HasPeakAt.exists_cut_isCutPair`

> Given a peaked Bessel function (`HasPeakAt`) at x with `besselSize` x ≤ b^{5(ϱ+1)}, and
> numerical bounds
> on b, n, l, there are F, reproduced by convolution with deg·ψ_l, and V such that (F, V) satisfies
> `IsCutPair`.
> 
> Normalise a real-place Bessel function and cut it off.

**Lemma**

For any parameter of type $\mathord{\text{l.HasLargeGap}}\left(A\right)$ $\mathord{\text{hg}}$, natural number $L$, parameter $f$, parameter $n$, $Y$, $b$, $x$, parameter of type $\mathord{\text{HasPeakAt}}\left(\left(I := I\right), l, \mathord{\text{rep}}, Y, x, b^{n}\right)$ $H$, assuming For any parameter $a$, $\left\lvert l\left(a\right) \right\rvert$ is less than or equal to $L$ (denoted by $\mathord{\text{hL}}$) and $f$ is nonzero and $\mathord{\text{besselSize}}\left(x\right)$ is less than or equal to $b^{5 \cdot \mathord{\text{𝔰.n}}}$ (denoted by $\mathord{\text{hR}}$) and $2000$ is less than or equal to $b$ (denoted by $\mathord{\text{b2}}$) and $n + 99 \cdot \mathord{\text{𝔰.r}}^{2}$ is less than or equal to $\mathord{\text{𝔰.r}}^{3}$ (denoted by $\mathord{\text{hM}}$) and $\mathord{\text{𝔰.r}} + L + 1$ is less than or equal to $b^{4}$ (denoted by $\mathord{\text{hb}}$) and $3 \cdot \mathord{\text{𝔰.r}}^{3} \cdot f$ is less than or equal to $A$ (denoted by $\mathord{\text{hf}}$), There exists parameter of type $C\left(\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$ $F$, $V$ such that $\mathord{\text{convolve}}\left(F, \left(\mathord{\text{l.formalDegree}} \cdot \mathord{\text{l.psiInFrame}}\left(\mathord{\cdot}\right)\right)\right)$ equals $F$ and $\mathord{\text{IsCutPair}}\left(b, f, \mathord{\text{rep}}, \left(\mathord{\cdot}.\mathord{\text{rec}}\left(F, V\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \mathord{\text{l.HasLargeGap}}\left(A\right),\; L\in \mathbb{N},\; \mathord{\text{hL}} : \forall\, a,\quad \left\lvert l\left(a\right) \right\rvert \le L,\; f,\; \left[f\ne 0\right],\; n, Y, b, x,\; H : \mathord{\text{HasPeakAt}}\left(\left(I := I\right), l, \mathord{\text{rep}}, Y, x, b^{n}\right),\; \mathord{\text{hR}} : \mathord{\text{besselSize}}\left(x\right) \le b^{5 \cdot \mathord{\text{𝔰.n}}},\; \mathord{\text{b2}} : 2000 \le b,\; \mathord{\text{hM}} : n + 99 \cdot \mathord{\text{𝔰.r}}^{2} \le \mathord{\text{𝔰.r}}^{3},\; \mathord{\text{hb}} : \mathord{\text{𝔰.r}} + L + 1 \le b^{4},\; \mathord{\text{hf}} : 3 \cdot \mathord{\text{𝔰.r}}^{3} \cdot f \le A, \\
\exists\, F, V : C\left(\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)\right),\quad \mathord{\text{convolve}}\left(F, \left(\mathord{\text{l.formalDegree}} \cdot \mathord{\text{l.psiInFrame}}\left(\mathord{\cdot}\right)\right)\right) = F \land \mathord{\text{IsCutPair}}\left(b, f, \mathord{\text{rep}}, \left(\mathord{\cdot}.\mathord{\text{rec}}\left(F, V\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma HasPeakAt.exists_cut_isCutPair (hg : l.HasLargeGap A) {L : ℕ} (hL : ∀ a, |l a| ≤
  L) f [NeZero f] {n Y b x}
  (H : HasPeakAt (I := I) l rep Y x (b ^ n)) (hR : besselSize x ≤ b ^ (5 * 𝔰.n)) (b2 : 2000 ≤ b)
  (hM : n + 99 * 𝔰.r ^ 2 ≤ 𝔰.r ^ 3) (hb : 𝔰.r + L + 1 ≤ b ^ 4) (hf : 3 * 𝔰.r ^ 3 * f ≤ A) : ∃ F V :
  C(_, _), convolve F (l.formalDegree * l.psiInFrame ·) = F ∧ IsCutPair b f rep (·.rec F V)
```

## Lean context

```lean
open ENNReal Fintype Matrix MeasureTheory Set Norms.L2Operator

attribute [local simp] CStarRing.norm_mem_unitary_mul CStarRing.norm_mul_mem_unitary

variable {𝔰} {I : Type} {ε} [Fintype I] [p : Frame 𝔰 ε] {rep} {A : ℕ} {l : HCParam ε} {L : ℕ}
```
