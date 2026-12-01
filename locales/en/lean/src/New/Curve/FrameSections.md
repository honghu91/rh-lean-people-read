# Mathematical notes on `FrameSections.lean`

Source file `src/New/Curve/FrameSections.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Tight frames and an integral standard theta function. The lattice of the standard theta function
> has tight frames (substitutes for an orthonormal basis) of every large length, Fourier inversion
> relates the function to products of theta functions of the CM curve, the scaled function has
> integral torsion values with bounded conjugates, and jet bounds pass to its translates. Eutactic
> stars, the isogeny formula for theta functions and integrality via torsion values are known. Related
> work: Conway–Sloane, Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic
> L-functions and theta functions with CM (Lemma 3.1), 2006; Mumford, On the equations defining
> abelian varieties I, 1966.
> 
> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> This file: The jet series of a Weil vector is the Taylor series of its theta function. Curve theta
> products along tight frames: translates, jets, integral values, relation to the vacuum.

## `Space.taylor_line_eq_subst_jetSeries`

> For V with all signs 1 and f in the finite part, the Taylor series at 0 of u ↦ Θ_f(u·a·v) is
> obtained from T_a f by substituting v_i·u for each variable z_i.

**Lemma**

For any parameter $E$, $n$, parameter of type $\mathord{\text{Space}}\left(E, n, 1\right)$ $V$, parameter $f$, parameter $a$, $v$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $n$ is a finite type and $f$ belongs to $\mathord{\text{V.finitePart}}$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{taylorAtZero}}\left(\left(\mathord{\text{entireTheta}}\left(f\right) \mathbin{<\!|} a \cdot \mathord{\cdot} \cdot v\right)\right)$ equals $\mathord{\text{V.jetSeries}}\left(a, f\right).\mathord{\text{subst}}\left(\left(\mathord{\text{linearSeries}}\left(\mathord{\text{\_}} \mapsto v\left(\mathord{\cdot}\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, E, n,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; V : \mathord{\text{Space}}\left(E, n, 1\right),\; f,\; \mathord{\text{hf}} : f \in \mathord{\text{V.finitePart}},\; a, v, \\
\mathord{\text{taylorAtZero}}\left(\left(\mathord{\text{entireTheta}}\left(f\right) \mathbin{<\!|} a \cdot \mathord{\cdot} \cdot v\right)\right) = \mathord{\text{V.jetSeries}}\left(a, f\right).\mathord{\text{subst}}\left(\left(\mathord{\text{linearSeries}}\left(\mathord{\text{\_}} \mapsto v\left(\mathord{\cdot}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma Space.taylor_line_eq_subst_jetSeries {E n} [Field E] [CMType E] [WeilData E] [Fintype n] {V :
  Space E n 1} {f} (hf : f ∈ V.finitePart) a v : taylorAtZero (entireTheta f <| a • · • v) =
  (V.jetSeries a f).subst (linearSeries fun _ ↦ v ·)
```

## `Space.eq_zero_of_jetSeries_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{Space}}\left(E, n, 1\right)$ $V$, parameter $f$, parameter $a$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $f$ belongs to $\mathord{\text{V.finitePart}}$ (denoted by $\mathord{\text{hf}}$) and $a$ does not equal $0$ (denoted by $\mathord{\text{ha}}$) and $\mathord{\text{V.jetSeries}}\left(a, f\right)$ equals $0$ (denoted by $h$), $f$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; V : \mathord{\text{Space}}\left(E, n, 1\right),\; f,\; \mathord{\text{hf}} : f \in \mathord{\text{V.finitePart}},\; a,\; \mathord{\text{ha}} : a \ne 0,\; h : \mathord{\text{V.jetSeries}}\left(a, f\right) = 0, \\
f = 0
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma Space.eq_zero_of_jetSeries_eq_zero [Field E] [CMType E] [WeilData E] {V : Space E n 1} {f}
  (hf : f ∈ V.finitePart) {a} (ha : a ≠ 0) (h : V.jetSeries a f = 0) : f = 0
```

## `Space.jetSeries_eq_prod`

> Let all signs be +, f ∈ 𝒲_f, G_i entire, and Θ_f(cz) = ∏G_i(μ_{c,i}·z) for all c, z. Then
> θ(f) = ∏G_i(0), and for every c the series T_c f is the product of the Taylor series of the
> G_i at the linear forms μ_{c,i}·z.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 51)**

```lean
lemma Space.jetSeries_eq_prod [Field E] [CMType E] [WeilData E] {V : Space E n 1} {f} (hf :
  f ∈ V.finitePart) {I} [Fintype I] {G : I → _} {μ : ℂ → I → _} (hG : ∀ i, Differentiable ℂ (G i))
  (h : ∀ c z, entireTheta f (c • z) = ∏ i, G i (μ c i ⬝ᵥ z)) : V.θ f = ∏ i, G i 0 ∧ ∀ c,
  V.jetSeries c f = ∏ i, (taylorAtZero (G i)).subst (linearSeries (μ c i)) :=
  ⟨by simpa [entireTheta, realVac] using h 0 0, fun c ↦ by
  ext α
  have H {v S} (f := fun _ ↦ ()) : (truncFinset ℂ _ S).eval v = (rename f (rescale v S)).coeff
    (α.mapDomain f)
  simp [truncFinset, coeff_rename, MvPolynomial.eval_monomial]; ac_rfl
  rw [← coeff_truncFinset_of_mem, MvPolynomial.funext fun v ↦ (H.trans ?_).trans H.symm,
    coeff_truncFinset_of_mem] <;> simp
  have := (taylor_line_eq_subst_jetSeries hf c v).symm
  simp_all [← coe_substAlgHom, PowerSeries.subst, substAlgHom_comp_substAlgHom_apply, mul_comm _
    (_ ⬝ᵥ v), linearSeries, -substAlgHom_apply, substAlgHom_X, rename_eq_subst, rescale_eq_subst]
  congr; induction @univ I _ using cons_induction <;> simp (disch := fun_prop) [*, ↓prod_cons,
    smul_smul, ← sum_smul, PowerSeries.rescale_eq_subst]
  tauto⟩
```

## `Parameters.latticeModule_cmCurve`

**Lemma**

$\mathord{\text{P.cmCurve.latticeModule}}$ equals $\mathord{\text{QuadField.scaledIdeal}}\left(\mathord{\text{\_}}, \left(\mathord{\text{P.Ω₀}}, 1\right)\right)$.

$$
\mathord{\text{P.cmCurve.latticeModule}} = \mathord{\text{QuadField.scaledIdeal}}\left(\mathord{\text{\_}}, \left(\mathord{\text{P.Ω₀}}, 1\right)\right)
$$

**Lean declaration (line 72)**

```lean
lemma Parameters.latticeModule_cmCurve : P.cmCurve.latticeModule =
  QuadField.scaledIdeal _ (P.Ω₀, 1)
```

## `Parameters.omega₀_mem_cmCurve_lattice`

> The period Ω₀ lies in the lattice of the CM datum 𝓔 (`Parameters.cmCurve`).

**Lemma**

$\uparrow \mathord{\text{P.Ω₀}}$ belongs to $\mathord{\text{P.cmCurve.Λ}}$.

$$
\uparrow \mathord{\text{P.Ω₀}} \in \mathord{\text{P.cmCurve.Λ}}
$$

**Lean declaration (line 76)**

```lean
lemma Parameters.omega₀_mem_cmCurve_lattice : ↑P.Ω₀ ∈ P.cmCurve.Λ
```

## `Parameters.norm_map_psi₀`

**Lemma**

For any parameter $F$, $R$, parameter of type $F$ $\iota$, parameter $z$, assuming an instance of $\mathord{\text{NormedField}}\left(R\right)$ is available and an instance of $\mathord{\text{FunLike}}\left(F, \mathbb{C}, R\right)$ is available and an instance of $\mathord{\text{MonoidHomClass}}\left(F, \mathbb{C}, R\right)$ is available, $\left\lVert \iota\left(\mathord{\text{stdLattice.psi₀}}\left(\mathord{\text{P.E}}\left(s\right), z\right)\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, F, R,\; \left[\mathord{\text{NormedField}}\left(R\right)\right],\; \left[\mathord{\text{FunLike}}\left(F, \mathbb{C}, R\right)\right],\; \left[\mathord{\text{MonoidHomClass}}\left(F, \mathbb{C}, R\right)\right],\; \iota : F,\; z, \\
\left\lVert \iota\left(\mathord{\text{stdLattice.psi₀}}\left(\mathord{\text{P.E}}\left(s\right), z\right)\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
@[simp] lemma Parameters.norm_map_psi₀ {F R} [NormedField R] [FunLike F ℂ R] [MonoidHomClass F ℂ R]
  (ι : F) z : ‖ι (stdLattice.psi₀ (P.E s) z)‖ = 1
```

## `Parameters.exists_finitePart_of_isTightFrame`

> For V standard, (w, m) a tight frame of length M, δδ̄ = N ≠ 0, a ∈ Λ, area(C) =
> |a|²M√d/(2N): a product of degree-m_i monomials at (a/δ̄)w_i†z_k comes from some F ∈ 𝒲_f,
> compatibly with rational translations (theta values, Taylor series), integral-valued, with data
> `Space.VacuumExpansion`.
> 
> Tight frames and an integral standard theta function.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 89)**

```lean
lemma Parameters.exists_finitePart_of_isTightFrame {M N : ℕ} {I} [Fintype I] {w m} (δ : 𝓞 P.K) (h0 :
  N ≠ 0) (hN : δ * conj (δ : ℂ) = N) (hw : IsTightFrame w m M) (x : I × n → _) (hx : ∀ i,
  CMLattice.monomialDeg (x i) = m i.1) ⦃C : CMLattice P.d⦄ ⦃a⦄
  (ha : a ∈ C.Λ) (hA : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2) : ∃ F ∈ V.finitePart,
  (∀ γ, let G i := C.twistedTranslate (m i.1) (a / conj ↑δ * -∑ τ,
    Φ τ (γ i.2) * conj (Φ τ (w i.1))) (C.monomialSection (x i))
  V.θ (V.ϱ (finVec (finiteImage γ)) F) = ∏ i, G i 0 ∧ ∀ c, V.jetSeries c (V.ϱ (finVec (finiteImage
    γ)) F) = ∏ i, (taylorAtZero (G i)).subst (linearSeries fun y ↦ if y.2 = i.2 then a / conj ↑δ /
    P.areaScale * c * conj (Φ y.1 (w i.1)) else 0)) ∧ (∀ p [Fact p.Prime] [PadicPlace p] x, ‖ιₚ
  (F (finVec x))‖ ≤ 1) ∧ Nonempty (V.VacuumExpansion (algebraMap P.K _ δ) N F) := by
  generalize e : a / _ = b
  obtain ⟨⟨⟩, ⟨⟩⟩ := (div_eq_iff (by grind [Nat.cast_ne_zero])).1 e, i.1
  exact have hl i {y} h := mul_comm _ (b * _) ▸ C.5 (herm_mem_quadInt y h (hw.1 i)) ha
    let A (i : I × n) : _ →L[ℂ] ℂ := ∑ τ, (b / P.areaScale * conj (Φ τ (w i.1))) • .proj (τ, i.2)
    have B u v : (∑ i, (m i.1 • C.hermitianForm).pullForm (A i)) u v = star u ⬝ᵥ v := by
      have := by simpa [*] using (area_pos C.1).ne'
      convert congr(∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * $(hw.2 τ σ)) <;>
        simp [A, *, mul_pow, ← mul_conj', mul_sum, sum_prod_type_right, @sum_comm I]
      congr! 4
      simp [← ofReal_pow √_, field, Real.pi_nonneg, *]
    have R γ i : A i (realImage γ) = b * ∑ τ, Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
      simp [A, mul_sum, realImage, realCoord, val_scaleIdele_fst, Real.sqrt_div_self]
      have := NeZero.ne P.d; congr; simp [field, *]
    (V.exists_entireTheta_eq (b := conj (quadGen P.d) • 1) (S := ∏ i, C.monomialSection (x i) ∘ A i)
      (by simp [traceOne, quadGen, map_ofNat]) B (by exact coe_mem_Ô (algebraMap _ _ δ)) h0 ((Φ
      1).injective (by simpa)) (by rw [prod_fn]; fun_prop) fun γ hγ ↦ by simp [R, normalizedShift,
      riemannForm_pullForm, ← mul_sum, canonicalMultiplier, multiplier_eq_canonicalMultiplier,
      by simpa using (hl · <| hγ ·), ← Complex.exp_sum, hx _ ▸ thetaShift_of_mem
      (monomialSection_mem ..), ← Complex.exp_nsmul, mul_left_comm (m _ : ℂ)]).imp fun F ⟨hF, _,
      D⟩ ↦ (fun H ↦ ⟨hF, H, fun _ _ _ x ↦ (exists_finiteImage_approx hF x).elim fun γ e ↦
      (exists_forall_mul_mem_Ô (finiteImage γ)).elim fun M h ↦ by
    grw [← θ_ϱ, ← e.2, (H γ).1, map_prod, norm_prod, Finset.prod_le_one₀ (by simp) fun i _ ↦ ?_]
    grw [← hx, ← mul_zero 0, C.norm_translate_le_naiveHeight_pow (N := 0) _ _ (N * M) _ _
      (C.norm_monomialSection_le _)] <;> simp [*]
    simpa [← hN, mul_left_comm b, ← mul_sum] using! C.latticeModule.smul_mem δ (@hl _ (M * _) (by
      simpa [finiteImage, mul_left_comm] using h.2 _)), D⟩) fun γ ↦
      jetSeries_eq_prod (rho_finVec_mem_finitePart _ hF) (by fun_prop) (by
      simp [entireTheta_translate_finiteImage _ V B, *]; simp [A, sum_prod_type, mul_sum]; grind)
```

## Lean context

```lean
open Finset CMLattice Complex ComplexConjugate Fintype MeasureTheory MvPowerSeries NormedSpace
  NumberField Space WeilData

variable {P s} {E : Type} {n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε) [i : V.IsStd]

attribute [local simp] Parameters.areaScale WeilData.j dotProduct funext_iff mul_assoc
  thetaShift_prod
```
