# Mathematical notes on `FockTensor.lean`

Source file `src/Lib/Weil/Fock/FockTensor.lean`

Declarations identified: 28.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
> result; see Lib.Weil.Fock.OscillatorPair).
> 
> This file: L1 Fock space, polynomial vectors, derivative of the Heisenberg action on them. Transport
> of the coefficient model along linear or conjugate-linear isomorphisms. Tensor products of Fock
> vectors and block diagonal action over places.

## `fockSpace`

> The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y) dy, e the
> Gaussian exp(−|x|²/2), under the L¹ norm.

**Abbreviation**

Given parameter $\varepsilon$, define $\mathord{\text{fockSpace}}\left(\varepsilon\right)$ as $\mathord{\text{Model}}\left(\mathord{@}\mathord{\text{realHeis}}\left(\iota, \mathord{\text{\_}}, \varepsilon\right)\right)$.

$$
\mathord{\text{fockSpace}}\left(\varepsilon\right) = \mathord{\text{Model}}\left(\mathord{@}\mathord{\text{realHeis}}\left(\iota, \mathord{\text{\_}}, \varepsilon\right)\right)
$$

**Lean declaration (line 19)**

```lean
abbrev fockSpace ε := Model (@realHeis ι _ ε)
```

## `realWeil`

> The Weil representation of U(ε) on the Fock space 𝓕: ω₀(u)c = conj(det d) ∫ c(y) ϱ(uy)e dy,
> d the negative block of u, e the Gaussian.

**Abbreviation**

define $\mathord{\text{realWeil}}$ as $\mathord{\text{weilRep}}\left(\mathord{\text{realAction}}\left(\varepsilon\right)\right)$ with values of type $\mathord{\text{USign}}\left(\varepsilon\right) \mathbin{\text{→*}} \mathord{\text{fockSpace}}\left(\varepsilon\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{fockSpace}}\left(\varepsilon\right)$.

$$
\mathord{\text{realWeil}} = \mathord{\text{weilRep}}\left(\mathord{\text{realAction}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 23)**

```lean
abbrev realWeil : USign ε →* fockSpace ε →L[ℂ] fockSpace ε := weilRep (realAction ε)
```

## `realHeisOp`

> For x in ℂ^ι, the bounded operator on 𝓕 sending c to z ↦ β(x,z)c(z−x).

**Abbreviation**

Given parameter of type $\iota \to \mathbb{C}$ $x$, define $\mathord{\text{realHeisOp}}\left(x\right)$ as $\mathord{\text{heisOp}}\left(x\right)$ with values of type $\mathord{\text{fockSpace}}\left(\varepsilon\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{fockSpace}}\left(\varepsilon\right)$.

$$
\mathord{\text{realHeisOp}}\left(x\right) = \mathord{\text{heisOp}}\left(x\right)
$$

**Lean declaration (line 26)**

```lean
abbrev realHeisOp (x : ι → ℂ) : fockSpace ε →L[ℂ] fockSpace ε := heisOp x
```

## `vacVector`

> The Gaussian exp(−|x|²/2) regarded as an element of the space 𝓕.

**Abbreviation**

define $\mathord{\text{vacVector}}$ as $\mathord{\text{vacElem}}$ with values of type $\mathord{\text{fockSpace}}\left(\varepsilon\right)$.

$$
\mathord{\text{vacVector}} = \mathord{\text{vacElem}}
$$

**Lean declaration (line 29)**

```lean
abbrev vacVector : fockSpace ε := vacElem
```

## `realInner`

> The bounded sesquilinear form on 𝓕, conjugate-linear in the first variable, (c, c′) ↦ ∫ c̄
> c′.

This declaration is shown in the original Lean. Unsupported term ⋆.

**Lean declaration (line 33)**

```lean
abbrev realInner : fockSpace ε →L⋆[ℂ] fockSpace ε →L[ℂ] ℂ := modelInner
```

## `differentiableAt_superposition`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 35)**

```lean
lemma differentiableAt_superposition ε {E} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  P (f : E → ℂ × _ → _) {a} (hf : ∀ x, Differentiable ℂ (f · x)) (cf : Continuous f.uncurry)
  (h0 : ∀ y, f a y = (holCoord ε y.2, -(star y.2 ⬝ᵥ y.2) / 2)) (h : ∀ z (r : ℝ) y, f z (r • y) =
  (r • (f z y).1, r ^ 2 • (f z y).2)) : DifferentiableAt ℂ (fun z ↦ ∫ x, (MvPolynomial.eval (f z (1,
  x)).1 P * exp (f z (1, x)).2) • realHeisOp x (vacVector : fockSpace ε) ∂realMeasure ι) a := by
  obtain ⟨_, k, A, hk⟩ := P.continuous_eval, exists_norm_eval_le_exp P
  exact (eventually_differentiableAt_integral (((integrable_exp_mul_realVac (2 * k)).comp_smul
    one_half_pos.ne').const_mul (|A| * .exp 1 * _)) (by fun_prop) (((isCompact_closedBall 0
    1).eventually_forall_mem (fun z y ↦ k * ‖y.1‖ * (‖(f z y).1‖ - ‖y.2‖) + (f z y - f a y).2.re)
    (.Iio 4⁻¹) (by simp [*, Iio_mem_nhds])).mono fun z H x ↦ ⟨by fun_prop, by
  specialize H ((1 ⊔ ‖x‖)⁻¹ • (1, x))
  grw [norm_smul, mul_comm, norm_mul, hk]
  simp [↓h, *, norm_smul, sq, field, realVac, mul_assoc, ← Real.exp_add] at *
  gcongr 2; grind [sq_nonneg, sq, norm_sq_le_re_star_dot]⟩)).self_of_nhds
```

## `exists_hasDerivAt_realHeisOp`

> If v_P = P(ζ)exp(−|x|²/2) lies in the Fock space, then for v in ℂ^ι so does v_Q, Q = ∑_i
> (conj(ζ_i(v)) X_i − ζ_i(v) ∂_i)P, and v_Q is the derivative at t = 0 of t ↦ ϱ(tv)v_P, t
> real.

**Lemma**

For any parameter $P$, parameter $v$, $\mathord{\text{hu}}$, There exists parameter $h$ such that $\mathord{\text{HasDerivAt}}\left(\left(t\in \mathbb{R} \mapsto \mathord{\text{realHeisOp}}\left(t \cdot v, \left\langle \left(\mathord{\text{P.eval}} \mathbin{<\!|} \mathord{\text{holCoord}}\left(\varepsilon, \mathord{\cdot}\right)\right) \cdot \mathord{\text{realVac}}, \mathord{\text{hu}} \right\rangle\right)\right), \left(\left(\left\langle \left(\mathord{\text{heisDeriv}}\left(\varepsilon, v, P\right).\mathord{\text{eval}} \mathbin{<\!|} \mathord{\text{holCoord}}\left(\varepsilon, \mathord{\cdot}\right)\right) \cdot \mathord{\text{realVac}}, h \right\rangle : \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)\right), 0\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; v, \mathord{\text{hu}}, \\
\exists\, h,\quad \mathord{\text{HasDerivAt}}\left(\left(t\in \mathbb{R} \mapsto \mathord{\text{realHeisOp}}\left(t \cdot v, \left\langle \left(\mathord{\text{P.eval}} \mathbin{<\!|} \mathord{\text{holCoord}}\left(\varepsilon, \mathord{\cdot}\right)\right) \cdot \mathord{\text{realVac}}, \mathord{\text{hu}} \right\rangle\right)\right), \left(\left(\left\langle \left(\mathord{\text{heisDeriv}}\left(\varepsilon, v, P\right).\mathord{\text{eval}} \mathbin{<\!|} \mathord{\text{holCoord}}\left(\varepsilon, \mathord{\cdot}\right)\right) \cdot \mathord{\text{realVac}}, h \right\rangle : \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma exists_hasDerivAt_realHeisOp {P} v hu : ∃ h,
  HasDerivAt (fun t : ℝ ↦ realHeisOp (t • v) ⟨(P.eval <| holCoord ε ·) *
  realVac, hu⟩) (⟨((heisDeriv ε v P).eval <| holCoord ε ·) * realVac, h⟩ : fockSpace ε) 0
```

## `polyVector`

> The linear map P ↦ v_P from complex polynomials to the Fock space, v_P(x) =
> P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 77)**

```lean
def polyVector ε : MvPolynomial ι ℂ →ₗ[ℂ] @fockSpace ι _ ε := .codRestrict _ (.pi fun x ↦
    (aeval (holCoord ε x)).toLinearMap.smulRight (realVac x)) (by
  induction · using induction_on
  convert (‹_› • vacVector).2; ext; simp; aesop
  convert have D c := (IsVacuum.modelSubmodule _).smul_mem (c / 2) (exists_hasDerivAt_realHeisOp
      (holCoord ε (Pi.single ‹_› c)) ‹_›).1
    add_mem (D 1) (D I)
  ext; simp_all [heisDeriv, holCoord_eq, Finset.sum_eq_single ‹ι›]
  split <;> simp_all [units_ne_iff_eq_neg, raiseOp, lowerOp] <;> grind [I_sq])
```

## `Instance 1`

> A polynomial as the vector it gives with the vacuum.

**Typeclass instance**

provide an instance of $\mathord{\text{Coe}}\left(\mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right), \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{Coe}}\left(\mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right), \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 88)**

```lean
instance : Coe (MvPolynomial ι ℂ) (fockSpace ε)
```

## `polyVector_apply`

**Lemma**

For any parameter $P$, $x$, $\mathord{\text{polyVector}}\left(\varepsilon, P, x\right)$ equals $\mathord{\text{MvPolynomial.eval}}\left(\mathord{\text{holCoord}}\left(\varepsilon, x\right), P\right) \cdot \mathord{\text{realVac}}\left(x\right)$.

$$
\begin{gathered}
\forall\, P, x, \\
\mathord{\text{polyVector}}\left(\varepsilon, P, x\right) = \mathord{\text{MvPolynomial.eval}}\left(\mathord{\text{holCoord}}\left(\varepsilon, x\right), P\right) \cdot \mathord{\text{realVac}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
@[simp] lemma polyVector_apply P x : polyVector ε P x =
  MvPolynomial.eval (holCoord ε x) P * realVac x
```

## `polyVector_one`

> The Fock vector v_1 of the constant polynomial 1 is the Gaussian vacuum exp(−|x|²/2).

**Lemma**

$\mathord{\text{polyVector}}\left(\varepsilon, 1\right)$ equals $\mathord{\text{vacVector}}$.

$$
\mathord{\text{polyVector}}\left(\varepsilon, 1\right) = \mathord{\text{vacVector}}
$$

**Lean declaration (line 94)**

```lean
@[simp] lemma polyVector_one : polyVector ε 1 = vacVector
```

## `hasDerivAt_realHeisOp`

**Lemma**

For any parameter $v$, $P$, $\mathord{\text{HasDerivAt}}\left(t\in \mathbb{R} \mapsto \mathord{\text{realHeisOp}}\left(t \cdot v, \mathord{\text{polyVector}}\left(\varepsilon, P\right)\right), \mathord{\text{heisDeriv}}\left(\varepsilon, v, P\right), 0\right)$ holds.

$$
\begin{gathered}
\forall\, v, P, \\
\mathord{\text{HasDerivAt}}\left(t\in \mathbb{R} \mapsto \mathord{\text{realHeisOp}}\left(t \cdot v, \mathord{\text{polyVector}}\left(\varepsilon, P\right)\right), \mathord{\text{heisDeriv}}\left(\varepsilon, v, P\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma hasDerivAt_realHeisOp v P : HasDerivAt (fun t : ℝ ↦
  realHeisOp (t • v) (polyVector ε P)) (heisDeriv ε v P) 0
```

## `polyVector_injective`

**Lemma**

$\Uparrow \mathord{\text{polyVector}}\left(\varepsilon\right).\mathord{\text{Injective}}$ holds.

$$
\Uparrow \mathord{\text{polyVector}}\left(\varepsilon\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 101)**

```lean
@[simp] lemma polyVector_injective : (⇑(polyVector ε)).Injective
```

## `measurePreserving_equiv`

> Let e, e' be vacua (`Heisenberg.IsVacuum`) for Haar measures μ on W and μ' on W'. An isomorphism
> of topological groups φ : W' → W with e ∘ φ = e' carries μ' to μ.

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\varphi, \mathord{\text{μ'}}, \mu\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\varphi, \mathord{\text{μ'}}, \mu\right)
$$

**Lean declaration (line 119)**

```lean
lemma measurePreserving_equiv : MeasurePreserving φ μ' μ
```

## `map_integral_and_map_vacuum`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 126)**

```lean
lemma map_integral_and_map_vacuum : (∀ f, σ (integral μ f) = ∫ x, σ (f (φ x)) ∂μ') ∧ ∀ x, σ (e
  (φ x)) = e' x := have _ := hβ; by
  cases ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous <;> simp_all
  [integral_conj, he'.4, (measurePreserving_equiv H H' hφ).integral_comp φ.measurableEmbedding]
```

## `transport`

> For a topological isomorphism φ: W′ → W matching the vacua and, up to σ, the bicharacters,
> the continuous σ-semilinear map v ↦ σ∘v∘φ between the reproducing spaces.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 133)**

```lean
def transport : Model H →SL[σ] Model H' := have m := measurePreserving_equiv H H' hφ
  LinearMap.mkContinuous (by use! fun v ↦ ⟨_, (σ.toSemilinearMap.mkContinuous 1
                (by simp)).integrable_comp (m.integrable_comp_of_integrable v.2.1), by
              simpa [map_integral_and_map_vacuum hβ hφ, ← map_sub, hβ] using
                (congrArg σ <| v.2.2 <| φ ·)⟩ <;> aesop)
    1 fun v ↦ by erw [norm_eq, m.integral_comp φ.measurableEmbedding (‖σ <| v ·‖), norm_eq]; simp
```

## `transport_apply`

**Lemma**

For any parameter $v$, $x$, $\mathord{\text{transport}}\left(\mathord{\text{hβ}}, \mathord{\text{hφ}}, v, x\right)$ equals $\sigma\left(v\left(\varphi\left(x\right)\right)\right)$.

$$
\begin{gathered}
\forall\, v, x, \\
\mathord{\text{transport}}\left(\mathord{\text{hβ}}, \mathord{\text{hφ}}, v, x\right) = \sigma\left(v\left(\varphi\left(x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
@[simp] lemma transport_apply v x : transport hβ hφ v x = σ (v (φ x))
```

## `realBoxProd`

> For coordinates split by e with signs ε₁ and ε₂, the bounded bilinear map sending two Fock
> vectors to their external product in the Fock space of ε.

**Definition**

define $\mathord{\text{realBoxProd}}$ as $\mathord{\text{realCoordSum}}\left(\mathord{\text{he}}\right).\mathord{\text{tmul}}$ with values of type $\mathord{\text{fockSpace}}\left(\mathord{\text{ε₁}}\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{fockSpace}}\left(\mathord{\text{ε₂}}\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{fockSpace}}\left(\varepsilon\right)$.

$$
\mathord{\text{realBoxProd}} = \mathord{\text{realCoordSum}}\left(\mathord{\text{he}}\right).\mathord{\text{tmul}}
$$

**Lean declaration (line 155)**

```lean
def realBoxProd : fockSpace ε₁ →L[ℂ] fockSpace ε₂ →L[ℂ] fockSpace ε := (realCoordSum he).tmul
```

## `pi_realMeasure`

**Lemma**

$\mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{realMeasure}}\left(\iota\right)\right)$ equals $\mathord{\text{realMeasure}}\left(\mathord{\text{\_}}\right).\mathord{\text{map}}\left(\mathord{\text{MeasurableEquiv.curry}}\left(T\,\ldots\right)\right)$.

$$
\mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{realMeasure}}\left(\iota\right)\right) = \mathord{\text{realMeasure}}\left(\mathord{\text{\_}}\right).\mathord{\text{map}}\left(\mathord{\text{MeasurableEquiv.curry}}\left(T\,\ldots\right)\right)
$$

**Lean declaration (line 157)**

```lean
@[local simp] lemma pi_realMeasure : .pi (fun _ ↦ realMeasure ι) =
  (realMeasure _).map (MeasurableEquiv.curry T ..)
```

## `piTensor`

> The continuous multilinear map sending a T-indexed family of Fock vectors v_τ to the product
> function x ↦ ∏ v_τ(x_τ) in the Fock space on T × ι.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 164)**

```lean
def piTensor :
  ContinuousMultilinearMap ℂ (fun _ : T ↦ fockSpace ε) (fockSpace (ε <| @Prod.snd T _ ·)) :=
  MultilinearMap.mkContinuous (.codRestrict (.pi fun _ ↦ .compLinearMap (.mkPiAlgebra ..) fun _ ↦
  (modelEval _).1) _ fun v ↦ ⟨(integrable_map_equiv ..).1 (pi_realMeasure.subst (.fintype_prod
  (v · |>.2.1))), by simpa [realHeis] using! fun _ ↦ congr(∏ τ, $((v τ).2.2 _))⟩) 1 (by aesop)
```

## `piTensor_apply`

**Lemma**

For any parameter $x$, $\mathord{\text{piTensor}}\left(v, x\right)$ equals $\prod_{\tau} v\left(\tau, \left(x\left(\left\langle \tau, \mathord{\cdot} \right\rangle\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{piTensor}}\left(v, x\right) = \prod_{\tau} v\left(\tau, \left(x\left(\left\langle \tau, \mathord{\cdot} \right\rangle\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
@[simp] lemma piTensor_apply x : piTensor v x = ∏ τ, v τ (x ⟨τ, ·⟩)
```

## `piTensor_polyVector`

**Lemma**

For any parameter of type $T \to \mathord{\text{\_}}$ $P$, $\mathord{\text{piTensor}}\left(\left(\mathord{\text{polyVector}}\left(\varepsilon\right) \mathbin{<\!|} P\left(\mathord{\cdot}\right)\right)\right)$ equals $\prod_{\tau} \mathord{\text{rename}}\left(\left(\tau, \mathord{\cdot}\right), P\left(\tau\right)\right)$.

$$
\begin{gathered}
\forall\, P : T \to \mathord{\text{\_}}, \\
\mathord{\text{piTensor}}\left(\left(\mathord{\text{polyVector}}\left(\varepsilon\right) \mathbin{<\!|} P\left(\mathord{\cdot}\right)\right)\right) = \prod_{\tau} \mathord{\text{rename}}\left(\left(\tau, \mathord{\cdot}\right), P\left(\tau\right)\right)
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma piTensor_polyVector (P : T → _) : piTensor (polyVector ε <| P ·) = ∏ τ,
  rename (τ, ·) (P τ)
```

## `realInner_piTensor`

**Lemma**

For any parameter $w$, $\mathord{\text{realInner}}\left(\mathord{\text{piTensor}}\left(v\right), \mathord{\text{piTensor}}\left(w\right)\right)$ equals $\prod_{\tau} \mathord{\text{realInner}}\left(v\left(\tau\right), w\left(\tau\right)\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{realInner}}\left(\mathord{\text{piTensor}}\left(v\right), \mathord{\text{piTensor}}\left(w\right)\right) = \prod_{\tau} \mathord{\text{realInner}}\left(v\left(\tau\right), w\left(\tau\right)\right)
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma realInner_piTensor w : realInner (piTensor v) (piTensor w) = ∏ τ,
  realInner (v τ) (w τ)
```

## `blockMatrix`

> The ring homomorphism sending a T-indexed family of complex ι × ι matrices to the block
> diagonal matrix with rows and columns indexed by T × ι.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 180)**

```lean
abbrev blockMatrix := letI := @instDecidableEqProd ι T _ _
       (reindexRingEquiv ℂ (.prodComm ι T)).toRingHom.comp (blockDiagonalRingHom ..)
```

## `blockU`

> The homomorphism from U(ε)^T to the unitary group of the signs (τ, i) ↦ ε_i on T × ι, by
> block diagonal matrices.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 185)**

```lean
@[simps! apply_coe_val] def blockU : (T → USign ε) →* USign (ε <| @Prod.snd T _ ·) :=
  .mk' (fun u ↦ U.of IsHermInvolution.isUnit (blockMatrix (u ·)) (by
  simpa [← submatrix_mul_equiv (e₂ := .prodComm ..), -Equiv.coe_prodComm]
  using congr(blockMatrix $(funext (u · |>.2))))) fun _ _ ↦ by ext : 2; apply map_mul
```

## `realMultiplier_blockU`

**Lemma**

$\mathord{\text{realMultiplier}}\left(\mathord{\text{blockU}}\left(u\right)\right)$ equals $\prod_{\tau} \mathord{\text{realMultiplier}}\left(u\left(\tau\right)\right)$.

$$
\mathord{\text{realMultiplier}}\left(\mathord{\text{blockU}}\left(u\right)\right) = \prod_{\tau} \mathord{\text{realMultiplier}}\left(u\left(\tau\right)\right)
$$

**Lean declaration (line 190)**

```lean
lemma realMultiplier_blockU : realMultiplier (blockU u) = ∏ τ, realMultiplier (u τ)
```

## `realWeil_piTensor`

**Lemma**

$\mathord{\text{realWeil}}\left(\mathord{\text{blockU}}\left(u\right), \mathord{\text{piTensor}}\left(v\right)\right)$ equals $\mathord{\text{piTensor}}\left(\tau \mapsto \mathord{\text{realWeil}}\left(u\left(\tau\right), v\left(\tau\right)\right)\right)$.

$$
\mathord{\text{realWeil}}\left(\mathord{\text{blockU}}\left(u\right), \mathord{\text{piTensor}}\left(v\right)\right) = \mathord{\text{piTensor}}\left(\tau \mapsto \mathord{\text{realWeil}}\left(u\left(\tau\right), v\left(\tau\right)\right)\right)
$$

**Lean declaration (line 192)**

```lean
lemma realWeil_piTensor : realWeil (blockU u) (piTensor v) = piTensor fun τ ↦ realWeil (u τ)
  (v τ)
```

## `realBoxProd_polyVector`

**Lemma**

For any parameter $P$, $Q$, $\mathord{\text{realBoxProd}}\left(\mathord{\text{he}}, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right)\right)$ equals $\mathord{\text{rename}}\left(e \circ \mathord{\text{inl}}, P\right) \cdot \mathord{\text{rename}}\left(e \circ \mathord{\text{inr}}, Q\right)$.

$$
\begin{gathered}
\forall\, P, Q, \\
\mathord{\text{realBoxProd}}\left(\mathord{\text{he}}, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right)\right) = \mathord{\text{rename}}\left(e \circ \mathord{\text{inl}}, P\right) \cdot \mathord{\text{rename}}\left(e \circ \mathord{\text{inr}}, Q\right)
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
lemma realBoxProd_polyVector P Q : realBoxProd he (polyVector _ P) (polyVector _ Q) =
  rename (e ∘ inl) P * rename (e ∘ inr) Q
```

## Lean context

```lean
noncomputable section

open Complex MvPolynomial Heisenberg IsVacuum Finset Int MeasureTheory Measure Matrix Sum
  OrthogonalSum Function Fintype

variable {ι} [Fintype ι] {ε : ι → _}

attribute [irreducible] polyVector

namespace Heisenberg.IsVacuum

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [LocallyCompactSpace W]
  [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W'] [IsTopologicalAddGroup W']
  [BorelSpace W'] [SecondCountableTopology W'] {H μ e H' μ' e'} [IsAddHaarMeasure μ]
  [IsAddHaarMeasure μ'] [he : IsVacuum H μ e] [he' :
  IsVacuum H' μ' e'] {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  {φ : W' ≃ₜ+ W} (hβ : ∀ x y, σ (H.β (φ x) (φ y)) = H'.β x y) (hφ : ∀ x, e (φ x) = e' x)

include he he' hφ

variable (H H') in

omit [SecondCountableTopology W'] in

include hβ

omit [SecondCountableTopology W'] in

end Heisenberg.IsVacuum

variable {ι : _} [Fintype ι] {ε : _} {ι₁ ι₂ T : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype T] {ε₁ ε₂}
  {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε) (v : T → fockSpace ε)

attribute [local simp] modelInner_apply realVac add_div exp_add dotProduct eval_rename signMatrix
  holCoord_eq integral_map_equiv norm_eq sum_prod_type weilRep integrated_apply_eq_integral comp_def
  tmul_apply realMultiplier

attribute [local simp ←] exp_sum sum_div integral_fintype_prod_eq_prod volume_pi_pi norm_prod
```
