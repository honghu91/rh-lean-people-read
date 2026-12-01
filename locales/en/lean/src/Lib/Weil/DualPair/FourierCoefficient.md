# Mathematical notes on `FourierCoefficient.lean`

Source file `src/Lib/Weil/DualPair/FourierCoefficient.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> Part of: Fourier coefficients of theta lifts as periods over stabilisers (known result; see
> Lib.Shimura.ComplexTheta.PeriodVanishing).
> 
> This file: Real mixed model of an adapted splitting; slices factor into real and finite parts.
> Mixed-model terms of a theta kernel: equivariance, moderate growth, integrability for onto data.
> Fourier coefficient of a theta lift as sum over frames, unfolded by Witt.

## `scaleIdele_ne_zero`

**Lemma**

For any parameter $v$, $\mathord{\text{scaleIdele}}\left(E\right).1.1\left(v\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{scaleIdele}}\left(E\right).1.1\left(v\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
@[simp] lemma scaleIdele_ne_zero v : (scaleIdele E).1.1 v ≠ 0
```

## `vacuumFactor`

> For an adapted splitting, the non-zero constant c by which the mixed model sends the vacuum
> to c times a Gaussian factor times the vacuum of the smaller space.

**Definition**

define $\mathord{\text{vacuumFactor}}$ as $\mathord{\text{Units.mk0}}\left(\mathord{\text{\_}}, \mathord{\text{h.mixedTerm\_omega\_vacElem.choose\_spec.1}}\right)$.

$$
\mathord{\text{vacuumFactor}} = \mathord{\text{Units.mk0}}\left(\mathord{\text{\_}}, \mathord{\text{h.mixedTerm\_omega\_vacElem.choose\_spec.1}}\right)
$$

**Lean declaration (line 28)**

```lean
noncomputable def vacuumFactor := Units.mk0 _ h.mixedTerm_omega_vacElem.choose_spec.1
```

## `eq_of_integrated_zeroTerm_eq`

**Lemma**

For any parameter $v$, $u$, assuming For any parameter $f$, $\mathord{\text{V₀.integrated}}\left(v, \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)\right)$ equals $\mathord{\text{V₀.integrated}}\left(u, \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)\right)$ (denoted by $e$), $v$ equals $u$.

$$
\begin{gathered}
\forall\, v, u,\; e : \forall\, f,\quad \mathord{\text{V₀.integrated}}\left(v, \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)\right) = \mathord{\text{V₀.integrated}}\left(u, \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)\right), \\
v = u
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma eq_of_integrated_zeroTerm_eq {v u} (e : ∀ f, V₀.integrated v (D.zeroTerm (V.projReal f)) =
  V₀.integrated u (D.zeroTerm (V.projReal f))) :
  v = u
```

## `Space.Splitting.IsAdapted.mixedModel`

> The mixed Schrödinger–Fock model at the real places of a splitting D whose frames, in the
> basis t, are orthonormal at infinity and integral.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 44)**

```lean
@[local simp] noncomputable def Space.Splitting.IsAdapted.mixedModel :
    MixedModel (realSigns E s) (realSigns E s₀) (InfinitePlace E × p) := by
  choose T e using by simpa using h.exists_real_zeroTerm isMixedLaw_mixedTerm
  use realMatrix (D.lAdelic * t⁻¹.1ᴴ), realMatrix (D.kAdelic * t.1), realMatrix D.iAdelic,
    (T.comp <| realHeisOp <| realMatrix (D.lAdelic * t⁻¹.1ᴴ) *ᵥ ·), ⟨realMatrix (t.1ᴴ * D.lCoord),
    realMatrix _, realMatrix (t⁻¹.1 * D.kCoord), fun y ↦ Function.Injective.of_ker realVec (by
    simp_all [realVec, funext_iff])
    (by simpa [↓map_add] using! congr($D.symm.sum_frame_mul_coord_eq_one *ᵥ _))⟩
  all_goals intros; apply eq_of_integrated_zeroTerm_eq h
  erw [← (by simpa using (adelicSum E (n := p) 1).2 ⟨·, 0⟩ ⟨·, 0⟩ :)]
  simpa [← e, -Rep.mul] using fun _ ↦ D.isMixedLaw_mixedTerm (t⁻¹.1ᴴ *ᵥ _) (D.lAdelic *ᵥ t⁻¹.1ᴴ *ᵥ
    _ + D.iAdelic *ᵥ _ + D.kAdelic *ᵥ t.1 *ᵥ _) _
  simpa [← e] using h.omega_projReal_of_isMixedLaw isMixedLaw_mixedTerm _
```

## `zeroTerm_integrated`

> For a splitting D with the point 1 adapted to t, the zero term of v ⊗ f is v[0] ⊗ ev(f°),
> with v[0] the slice at 0 in the real mixed model and f° the real vacuum projection of f.

**Lemma**

For any parameter $v$, $f$, $\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V₀.integrated}}\left(\mathord{\text{h.mixedModel.slice}}\left(0, v\right), \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)\right)$.

$$
\begin{gathered}
\forall\, v, f, \\
\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V₀.integrated}}\left(\mathord{\text{h.mixedModel.slice}}\left(0, v\right), \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma zeroTerm_integrated : ∀ v f, D.zeroTerm (V.integrated v f) =
  V₀.integrated (h.mixedModel.slice 0 v) (D.zeroTerm (V.projReal f))
```

## `mixedTerm_integrated`

**Lemma**

For any parameter $x$, $v$, $f$, $\mathord{\text{D.mixedTerm}}\left(t^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(x\right), \mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V₀.integrated}}\left(\mathord{\text{h.mixedModel.slice}}\left(\mathord{\text{realCoord}}\left(x\right), v\right), \left(\mathord{\text{D.mixedTerm}}\left(\left(t^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\left(0, x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right)\right)\right), \mathord{\text{V.projReal}}\left(f\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, v, f, \\
\mathord{\text{D.mixedTerm}}\left(t^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(x\right), \mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V₀.integrated}}\left(\mathord{\text{h.mixedModel.slice}}\left(\mathord{\text{realCoord}}\left(x\right), v\right), \left(\mathord{\text{D.mixedTerm}}\left(\left(t^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\left(0, x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right)\right)\right), \mathord{\text{V.projReal}}\left(f\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma mixedTerm_integrated x v f : D.mixedTerm (t⁻¹.1ᴴ *ᵥ x) (V.integrated v f) =
  V₀.integrated (h.mixedModel.slice (realCoord x) v) (D.mixedTerm (t⁻¹.1ᴴ *ᵥ (0, x · |>.2))
  (V.projReal f))
```

## `thetaTerm`

> For split S and a rational matrix x, the term θ((ω_{a,b}(g,h)f)[x_T⁻¹x]) of the theta
> kernel, x_T the point of T, [·] being the mixed model along the isotropic subspace spanned by k.

**Definition**

define $\mathord{\text{thetaTerm}}$ as $\theta\left(\mathord{\text{\_}}, \mathord{\text{D.sourceTerm}}\left(T, \mathord{\text{T.x}}^{-1}.1 \cdot \mathord{\text{x.map}}\left(\mathord{\text{toAdele}}\right), \mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)\right)\right)$.

$$
\mathord{\text{thetaTerm}} = \theta\left(\mathord{\text{\_}}, \mathord{\text{D.sourceTerm}}\left(T, \mathord{\text{T.x}}^{-1}.1 \cdot \mathord{\text{x.map}}\left(\mathord{\text{toAdele}}\right), \mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)\right)\right)
$$

**Lean declaration (line 80)**

```lean
noncomputable def thetaTerm :=
  θ _ (D.sourceTerm T (T.x⁻¹.1 * x.map toAdele) (pairWeil S T a b (g, h) f))
```

## `HasIntegrableTerms`

> The property that h ↦ Σ_x |θ((ω_{a,b}(g,h)f)[x_T⁻¹x])·y(h)|, summed over rational matrices x,
> has finite integral over [U(T)]; by default y = 1.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 85)**

```lean
abbrev HasIntegrableTerms (y : _ → ℂ :=
  fun _ ↦ 1) := ∫⁻ h, ∑' x, ‖(delta% D.thetaTerm T a b f g x h) * y h‖ₑ ∂T.quotMeasure < ⊤
```

## `thetaTerm_ratEmbed_mul`

> For split S and a rational n′×p matrix x put T_x(h) = θ((ω_{a,b}(g,h)f)[x_T⁻¹x]), x_T the
> point of T (`Space.Splitting.thetaTerm`). Then T_{γx}(γh) = T_x(h) for every rational γ in U(T),
> embedded in the adelic group, and every adelic h.

**Lemma**

$\mathord{\text{delta}} \bmod \mathord{\text{D.thetaTerm}}\left(T, a, b, f, g, \mathord{\text{γ.1.1}} \cdot x, \mathord{\text{T.ratEmbed}}\left(\gamma\right) \cdot h\right)$ equals $\mathord{\text{delta}} \bmod \mathord{\text{D.thetaTerm}}\left(T, a, b, f, g, x, h\right)$.

$$
\mathord{\text{delta}} \bmod \mathord{\text{D.thetaTerm}}\left(T, a, b, f, g, \mathord{\text{γ.1.1}} \cdot x, \mathord{\text{T.ratEmbed}}\left(\gamma\right) \cdot h\right) = \mathord{\text{delta}} \bmod \mathord{\text{D.thetaTerm}}\left(T, a, b, f, g, x, h\right)
$$

**Lean declaration (line 91)**

```lean
lemma thetaTerm_ratEmbed_mul : (delta% D.thetaTerm T a b f g (γ.1.1 * x)
  (T.ratEmbed γ * h)) = delta% D.thetaTerm T a b f g x h
```

## `exists_tsum_thetaTerm_le`

> For split S and fixed g, there are C ≥ 0 and B such that Σ_x |θ((ω_{a,b}(g,h)f)[x_T⁻¹x])| ≤
> C‖f‖·ht(h)^B for all f and h, the sum running over rational matrices x.

**Lemma**

There exists parameter $C$, $B$ such that For any parameter $f$, $h$, $\mathord{\text{tsum}}\left(\left(\left\lVert \mathord{\text{delta}} \bmod \mathord{\text{D.thetaTerm}}\left(T, a, b, f, g, \mathord{\cdot}, h\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right)\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(\left\lvert C \right\rvert \cdot \left\lVert f \right\rVert \cdot \mathord{\text{T.height}}\left(h\right)^{B}\right)$.

$$
\exists\, C, B,\quad \forall\, f, h,\quad \mathord{\text{tsum}}\left(\left(\left\lVert \mathord{\text{delta}} \bmod \mathord{\text{D.thetaTerm}}\left(T, a, b, f, g, \mathord{\cdot}, h\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right)\right) \le \mathord{\text{.ofReal}}\left(\left\lvert C \right\rvert \cdot \left\lVert f \right\rVert \cdot \mathord{\text{T.height}}\left(h\right)^{B}\right)
$$

**Lean declaration (line 98)**

```lean
lemma exists_tsum_thetaTerm_le : ∃ C B, ∀ f h, tsum (‖delta% D.thetaTerm T a b f g · h‖ₑ) ≤
  .ofReal (|C| * ‖f‖ * T.height h ^ B)
```

## `hasIntegrableTerms_integrated_name`

> Let S be split, P ∩ P̄ = ∅, Ψ Schwartz–Bruhat above P, all moments of v finite, y·(g⁻¹x⁻¹(k,
> i))_f right invertible after φ: 𝔸_f → R ≠ 0 whenever Ψ(y) ≠ 0. For f = v⊗Ψ⊗vac, h ↦ ∑_{ξ
> rational} |θ((ω_{a,b}(g,h)f)[x_T⁻¹ξ])| has finite integral over [U(T)].

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{P.IsConjDisjoint}}$ $\mathord{\text{hP}}$, parameter $\Psi$, parameter of type $\mathord{\text{IsSchwartzBruhat}}\left(P, \Psi\right)$ $\mathord{\text{hΨ}}$, parameter $v$, $R$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+*}} R$ $\varphi$, parameter of type $\mathord{\text{IsRapidDatum}}\left(v\right)$ $\mathord{\text{hv}}$, parameter $g$, parameter of type $\forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{HasLeftInv}}\left(\left(\left(\mathord{\text{vecToMat}}\left(y\right) \cdot \mathord{\text{S.coordMatrix}}\left(g, \mathord{\text{D.k.fromCols}}\left(\mathord{\text{D.i}}\right)\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}.2\right)\right)\right).\mathord{\text{map}}\left(\varphi\right)\right), \mathord{\text{ᵀ}}\right)$ $h$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{Nontrivial}}\left(R\right)$ is available, $\mathord{\text{D.HasIntegrableTerms}}\left(T, a, b, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{name}}\left(\mathord{\text{\_}}, P, \Psi, \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)\right), g\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; \mathord{\text{hP}} : \mathord{\text{P.IsConjDisjoint}},\; \Psi,\; \mathord{\text{hΨ}} : \mathord{\text{IsSchwartzBruhat}}\left(P, \Psi\right),\; v, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{Nontrivial}}\left(R\right)\right],\; \varphi : \mathord{\text{\_}} \mathbin{\text{→+*}} R,\; \mathord{\text{hv}} : \mathord{\text{IsRapidDatum}}\left(v\right),\; g,\; h : \forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{HasLeftInv}}\left(\left(\left(\mathord{\text{vecToMat}}\left(y\right) \cdot \mathord{\text{S.coordMatrix}}\left(g, \mathord{\text{D.k.fromCols}}\left(\mathord{\text{D.i}}\right)\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}.2\right)\right)\right).\mathord{\text{map}}\left(\varphi\right)\right), \mathord{\text{ᵀ}}\right), \\
\mathord{\text{D.HasIntegrableTerms}}\left(T, a, b, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{name}}\left(\mathord{\text{\_}}, P, \Psi, \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)\right), g\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma hasIntegrableTerms_integrated_name {P} (hP : P.IsConjDisjoint) {Ψ} (hΨ : IsSchwartzBruhat P Ψ)
  {v R} [CommRing R] [Nontrivial R] (φ : _ →+* R) (hv : IsRapidDatum v) {g} (h : ∀ y, Ψ y ≠ 0 →
  HasLeftInv ((vecToMat y * (S.coordMatrix g (D.k.fromCols D.i)).map (·.2)).map φ)ᵀ) :
  D.HasIntegrableTerms T a b (integrated _ v (name _ P Ψ (vacElem _))) g
```

## `Instance 1`

> What acts on columns acts on frames.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 139)**

```lean
instance (priority := low) {M R} [Monoid M] [MulAction M (m → R)] : MulAction M (Matrix m p R) :=
  (Equiv.piComm _).mulAction M
```

## `centreCoeff_integral_eq_tsum`

> For continuous y with absolutely convergent unfolded theta integral at g
> (`Space.Splitting.HasIntegrableTerms`), the Fourier coefficient at ȷβ and g of its lift from U(V) to
> U(W) is the sum, over rational x with xᴴJx = β, of the integrals of the x-term times y.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 147)**

```lean
lemma centreCoeff_integral_eq_tsum β (hy : Continuous y := by fun_prop) :
  D.centreCoeff (H.j • β) (∫ h, pairTheta W V a b f ⟨·, h⟩ * y h ∂V.quotMeasure) g = ∑' x :
  {x | xᴴ * V.J * x = β}, ∫ h, (delta% D.thetaTerm V a b f g x.1 h) * y h ∂V.quotMeasure := by
  rw [isDualFamily_ratMatrices.tsum_coeff_eq_quotMean (fun x ↦ -H.j • (xᴴ * V.J * x) + H.j • β)
    (by simp [neg_add_eq_zero]) (hasSum_integral_of_lintegral hi).summable]
  simp_rw [centreCoeff, pairTheta, ← (D.hasSum_theta_sourceTerm ..).tsum_eq, ← tsum_mul_right,
    ← integral_const_mul, ← tsum_mul_left, isDualFamily_ratMatrices.2]
  congr with z; rw [(hasSum_integral_of_lintegral (by
    simp_all [← ofReal_norm])).tsum_eq]; congr! 4 with _ h
  erw [← one_mul h, ← Prod.mk_mul_mk, ← rep_apply_apply, sourceTerm_radicalElt,
    gram_at_point_eq_map]
  simp [trace_mul_comm z, ← mul_assoc, ← map_mul, ↓map_smul', field, mul_comm _ H.j]
```

## `centreCoeff_eq_integral_stabilizer`

> Unfolding: let y be continuous, left Γ-invariant, satisfying
> `Space.Splitting.HasIntegrableTerms`, x₀ rational with invertible Gram matrix β, S the rational
> stabiliser of x₀. The x₀-term times y is S-invariant, integrable modulo S, with integral the Fourier
> coefficient at ȷβ and g of y's lift.
> 
> Known result: Fourier coefficients of theta lifts as periods over stabilisers.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 166)**

```lean
lemma centreCoeff_eq_integral_stabilizer {x₀} (h₀ : IsUnit (x₀ᴴ * V.J * x₀)) {S : Subgroup _} (hS :
  ∀ k, k ∈ S ↔ ∃ γ, γ.1.1 * x₀ = x₀ ∧ V.ratEmbed γ = k) (hy : Continuous y := by fun_prop)
  (hΓ : V.Γ.FixesLeft y := by simp) : let F h := D.thetaTerm V a b f g x₀ h * y h
  S.FixesLeft F ∧ Integrable F S.qms ∧ D.centreCoeff (H.j • (x₀ᴴ * V.J * x₀))
        (∫ h, pairTheta W V a b f ⟨·, h⟩ * y h ∂V.quotMeasure) g = ∫ h, F h ∂S.qms :=
  (integral_tsum_orbit V.ratEmbed_injective (by rfl) (by fun_prop) (by
  intros; erw [thetaTerm_ratEmbed_mul]; tauto) (S.ext hS).symm fun z ↦ ⟨fun e ↦ V.witt
  (.of_isUnit_gram (e ▸ h₀)) (.of_isUnit_gram h₀) e,
  (·.choose_spec ▸ (U.gram_invariant ..).symm)⟩).imp (by bound)
  (· (.inl hi) |>.imp_right (D.centreCoeff_integral_eq_tsum hi _ ▸ ·.2))
```

## Lean context

```lean
section

open Matrix NumberField WeilData Space Splitting Prod MatMul Heisenberg IsVacuum

variable {E} [Field E] [CMType E] [WeilData E] {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p]
  {s s₀} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {t} (h : D.IsAdapted 1 t)

include h

attribute [local simp↓] realVec_realMatrix_mulVec integrated_realHeisOp mixedTerm fst_sum
  conjTranspose_nonsing_inv adelicHeis star_mulVec_dotProduct

end

namespace Space.Splitting

open Complex Matrix ENNReal ContinuousLinearMap MeasureTheory MatMul

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₀ p} [Fintype n] [Fintype n'] [Fintype n₀] [Fintype p] {s s' s₀} {S : Space E n s} {S₀ :
  Space E n₀ s₀} (D : S.Splitting S₀ p) (T : Space E n' s') (a b f g γ) (x : Matrix n' p E) (h)

variable {E n n₀ : _} {m} {p : _} [Field E] [CMType E] [H : WeilData E] [Fintype n] [Fintype n₀]
  [Fintype m] [Fintype p] {s s₀ : _} {t} {W : Space E n s} {W₀ : Space E n₀ s₀} (D :
  W.Splitting W₀ p) {V : Space E m t} {a b f g : _} {y} (hi : D.HasIntegrableTerms V a b f g y)

include hi
```
