# Mathematical notes on `OrthogonalSum.lean`

Source file `src/Lib/Weil/Construction/OrthogonalSum.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Tensor products of Heisenberg vacuum models; Wiener amalgam bound for coefficients.

## `OrthogonalSum`

> An isomorphism φ: W₁ × W₂ → W of topological groups under which the bicharacter of H and the
> function e are the products of those of the factors (β₁β₂, e₁e₂).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 23)**

```lean
structure OrthogonalSum H H₁ H₂ (e : W → ℂ) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  equiv : W₁ × W₂ ≃ₜ+ W
  beta_equiv x y : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  vac_equiv x : e (equiv x) = e₁ x.1 * e₂ x.2
```

## `IsVacuum.wiener_bound`

> Wiener-type bound: T bounded, κ: W₁ → W a continuous homomorphism, u(0) ≠ 0, ‖Tρ(z+κx)u‖ =
> ‖g(t(z)+x)‖, g integrable. Some compact B ⊆ W₁ and M give ∑_i ‖Tρ(κφ(i))v‖ ≤ #φ⁻¹(B)·M·‖v‖
> for all homomorphisms φ: I → W₁ and all v.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 37)**

```lean
lemma IsVacuum.wiener_bound [LocallyCompactSpace W]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u} (hu : u 0 ≠ 0) (κ : _ →ₜ+ W) {g :
  _ → X} (hg : Integrable g μ₁) (t : W → _) (h : ∀ z x, ‖T (heisOp (z + κ x) u)‖ₑ = ‖g
  (t z + x)‖ₑ) : ∃ B, IsCompact B ∧ ∃ M : NNReal, ∀ {I} [AddGroup I] (φ : I →+ _) v,
  ∑' i, ‖T (heisOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by
  obtain ⟨m, K, k, o⟩ := (continuous u).enorm.comp κ.2.neg, exists_compact_mem_nhds (0 : W₁)
  let ⟨r, hr⟩ := exists_nat_mul_gt ((setLIntegral_pos_iff m.measurable).2
    (μ₁.measure_pos_of_mem_nhds ((m.continuousAt.eventually_ne (by simpa)).and o))).ne' one_ne_top
  refine ⟨_, k.neg.add k, r * ‖hg.toL1‖₊ + 1, fun φ v ↦ ?_⟩
  cases e : encard _ <;> by_cases v = 0 <;> simp [*]
  grw [← le_self_add, mul_assoc, mul_assoc, show _ * ‖v‖ₑ = ∫⁻ z, ∫⁻ x, ‖v z‖ₑ * ‖T (heisOp (z + κ
    x) u)‖ₑ ∂μ₁ ∂μ by simp [*, v.2.1, ↓lintegral_const_mul', mul_comm, lintegral_add_left_eq_self
    (‖g ·‖ₑ), ← Integrable.enorm_toL1]; exact mul_comm .., lintegral_lintegral_swap (by fun_prop),
    ← nsmul_eq_mul,
    ← mul_smul_comm, ← μ₁.restrict_le_self, ← lintegral_smul_measure, ← sum_restrict_le (fun i ↦
    measurable_sub_const (φ i) k.measurableSet) fun _ ↦ e ▸ encard_le_encard_of_injOn (fun γ h ↦
    ⟨_, neg_mem_neg.2 h, _, (Classical.epsilon_spec_aux ⟨0⟩ _ ⟨_, h⟩ :), by simp; rfl⟩)
    sub_left_injective.injOn, lintegral_sum_measure, ← ENNReal.tsum_mul_left]; gcongr
  grw [← (measurePreserving_add_left ..).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft (φ i)), ← one_mul ‖_‖ₑ, hr, mul_assoc, lintegral_mul_const_le]
  gcongr; simp [preimage]
  simpa [norm_smul, ← ofReal_norm, add_left_comm] using (heisRep.map_integrated_eq_integral
    (T ∘L heisOp ..) v (heisOp _ u) ▸ enorm_integral_le_lintegral_enorm _ :)
```

## `Rep.left`

> From a Heisenberg representation R of H and a decomposition φ, the representation of H₁ on
> the same space sending x to R(φ(x,0)).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 65)**

```lean
@[local simp] def Rep.left : H₁.Rep X := ⟨(R.ρ <| S.equiv ⟨·, 0⟩), by simp, by simp, by fun_prop⟩
```

## `Rep.right`

> From a Heisenberg representation R of H and a decomposition φ, the representation of H₂ on
> the same space sending x to R(φ(0,x)).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 69)**

```lean
@[local simp] def Rep.right : H₂.Rep X := ⟨(R.ρ <| S.equiv ⟨0, ·⟩), by simp, by simp, by fun_prop⟩
```

## `OrthogonalSum.tmul`

> The bounded bilinear map between reproducing spaces sending (v₁, v₂) to ∫ v₁(x) ϱ(φ(x,0)) (∫
> v₂(y) ϱ(φ(0,y))vac dy) dx, ϱ the Heisenberg representation of the sum.

**Definition**

define $\mathord{\text{OrthogonalSum.tmul}}$ as $\left(\mathord{\text{heisRep.left}}\left(S\right).\mathord{\text{integrated.flip}} \circ L\left(\mathord{\text{heisRep.right}}\left(S\right).\mathord{\text{integrated.flip}}, \mathord{\text{vacElem}}\right)\right).\mathord{\text{flip}}$ with values of type $\mathord{\text{Model}}\left(\mathord{\text{H₁}}\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{Model}}\left(\mathord{\text{H₂}}\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{Model}}\left(H\right)$.

$$
\mathord{\text{OrthogonalSum.tmul}} = \left(\mathord{\text{heisRep.left}}\left(S\right).\mathord{\text{integrated.flip}} \circ L\left(\mathord{\text{heisRep.right}}\left(S\right).\mathord{\text{integrated.flip}}, \mathord{\text{vacElem}}\right)\right).\mathord{\text{flip}}
$$

**Lean declaration (line 73)**

```lean
noncomputable def OrthogonalSum.tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisRep.left S).integrated.flip ∘L (heisRep.right S).integrated.flip vacElem).flip
```

## `OrthogonalSum.isVacuum`

**Lemma**

$\mathord{\text{H.IsVacuum}}\left(\mathord{\text{μ₁.prod}}\left(\mathord{\text{μ₂}}\right).\mathord{\text{map}}\left(\mathord{\text{S.equiv}}\right), e\right)$ holds.

$$
\mathord{\text{H.IsVacuum}}\left(\mathord{\text{μ₁.prod}}\left(\mathord{\text{μ₂}}\right).\mathord{\text{map}}\left(\mathord{\text{S.equiv}}\right), e\right)
$$

**Lean declaration (line 76)**

```lean
lemma OrthogonalSum.isVacuum : H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e
```

## `OrthogonalSum.measurePreserving_equiv`

**Lemma**

assuming an instance of $\mathord{\text{LocallyCompactSpace}}\left(W\right)$ is available, $\mathord{\text{MeasurePreserving}}\left(\mathord{\text{S.equiv}}, \mathord{\text{μ₁.prod}}\left(\mathord{\text{μ₂}}\right), \mu\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{LocallyCompactSpace}}\left(W\right)\right], \\
\mathord{\text{MeasurePreserving}}\left(\mathord{\text{S.equiv}}, \mathord{\text{μ₁.prod}}\left(\mathord{\text{μ₂}}\right), \mu\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma OrthogonalSum.measurePreserving_equiv [LocallyCompactSpace W] :
    MeasurePreserving S.equiv (μ₁.prod μ₂) μ
```

## `OrthogonalSum.integral_eq_integral_prod`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 88)**

```lean
lemma OrthogonalSum.integral_eq_integral_prod [LocallyCompactSpace W]
    (f : W → X) : ∫ x, f x ∂μ = ∫ x, f
  (S.equiv x) ∂μ₁.prod μ₂ := S.measurePreserving_equiv.2 ▸ S.equiv.isClosedEmbedding.integral_map f
```

## `OrthogonalSum.tmul_apply`

**Lemma**

$\mathord{\text{S.tmul}}\left(v, w, x\right)$ equals $v\left(\mathord{\text{S.equiv.symm}}\left(x\right).1\right) \cdot w\left(\mathord{\text{S.equiv.symm}}\left(x\right).2\right)$.

$$
\mathord{\text{S.tmul}}\left(v, w, x\right) = v\left(\mathord{\text{S.equiv.symm}}\left(x\right).1\right) \cdot w\left(\mathord{\text{S.equiv.symm}}\left(x\right).2\right)
$$

**Lean declaration (line 94)**

```lean
@[local simp] lemma OrthogonalSum.tmul_apply : S.tmul v w x =
  v (S.equiv.symm x).1 * w (S.equiv.symm x).2
```

## `OrthogonalSum.weilRep_tmul`

**Lemma**

For any parameter $G$, $\mathord{\text{G₁}}$, $\mathord{\text{G₂}}$, parameter $A$, $\mathord{\text{A₁}}$, $\mathord{\text{A₂}}$, parameter of type $G$ $g$, parameter of type $\mathord{\text{G₁}}$ $\mathord{\text{g₁}}$, parameter of type $\mathord{\text{G₂}}$ $\mathord{\text{g₂}}$, parameter $v$, $w$, assuming an instance of $\mathord{\text{LocallyCompactSpace}}\left(W\right)$ is available and $G$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{DistribMulAction}}\left(G, W\right)$ is available and an instance of $\mathord{\text{ContinuousSMul}}\left(G, W\right)$ is available and $\mathord{\text{G₁}}$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(\mathord{\text{G₁}}\right)$ is available and an instance of $\mathord{\text{DistribMulAction}}\left(\mathord{\text{G₁}}, \mathord{\text{W₁}}\right)$ is available and an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{G₁}}, \mathord{\text{W₁}}\right)$ is available and $\mathord{\text{G₂}}$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(\mathord{\text{G₂}}\right)$ is available and an instance of $\mathord{\text{DistribMulAction}}\left(\mathord{\text{G₂}}, \mathord{\text{W₂}}\right)$ is available and an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{G₂}}, \mathord{\text{W₂}}\right)$ is available and $\Delta\left(A, g\right)$ equals $\Delta\left(\mathord{\text{A₁}}, \mathord{\text{g₁}}\right) \cdot \Delta\left(\mathord{\text{A₂}}, \mathord{\text{g₂}}\right)$ (denoted by $\mathord{\text{hΔ}}$) and For any parameter $x$, $g \cdot \mathord{\text{S.equiv}}\left(x\right)$ equals $\mathord{\text{S.equiv}}\left(\left(\mathord{\text{g₁}} \cdot \mathord{\text{x.1}}, \mathord{\text{g₂}} \cdot \mathord{\text{x.2}}\right)\right)$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{weilRep}}\left(A, g, \mathord{\text{S.tmul}}\left(v, w\right)\right)$ equals $\mathord{\text{S.tmul}}\left(\mathord{\text{weilRep}}\left(\mathord{\text{A₁}}, \mathord{\text{g₁}}, v\right), \mathord{\text{weilRep}}\left(\mathord{\text{A₂}}, \mathord{\text{g₂}}, w\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{LocallyCompactSpace}}\left(W\right)\right],\; G, \mathord{\text{G₁}}, \mathord{\text{G₂}},\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{DistribMulAction}}\left(G, W\right)\right],\; \left[\mathord{\text{ContinuousSMul}}\left(G, W\right)\right],\; \left[\mathord{\text{Group}}\left(\mathord{\text{G₁}}\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\mathord{\text{G₁}}\right)\right],\; \left[\mathord{\text{DistribMulAction}}\left(\mathord{\text{G₁}}, \mathord{\text{W₁}}\right)\right],\; \left[\mathord{\text{ContinuousSMul}}\left(\mathord{\text{G₁}}, \mathord{\text{W₁}}\right)\right],\; \left[\mathord{\text{Group}}\left(\mathord{\text{G₂}}\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\mathord{\text{G₂}}\right)\right],\; \left[\mathord{\text{DistribMulAction}}\left(\mathord{\text{G₂}}, \mathord{\text{W₂}}\right)\right],\; \left[\mathord{\text{ContinuousSMul}}\left(\mathord{\text{G₂}}, \mathord{\text{W₂}}\right)\right],\; A, \mathord{\text{A₁}}, \mathord{\text{A₂}},\; g : G,\; \mathord{\text{g₁}} : \mathord{\text{G₁}},\; \mathord{\text{g₂}} : \mathord{\text{G₂}},\; \mathord{\text{hΔ}} : \Delta\left(A, g\right) = \Delta\left(\mathord{\text{A₁}}, \mathord{\text{g₁}}\right) \cdot \Delta\left(\mathord{\text{A₂}}, \mathord{\text{g₂}}\right),\; \mathord{\text{ha}} : \forall\, x,\quad g \cdot \mathord{\text{S.equiv}}\left(x\right) = \mathord{\text{S.equiv}}\left(\left(\mathord{\text{g₁}} \cdot \mathord{\text{x.1}}, \mathord{\text{g₂}} \cdot \mathord{\text{x.2}}\right)\right),\; v, w, \\
\mathord{\text{weilRep}}\left(A, g, \mathord{\text{S.tmul}}\left(v, w\right)\right) = \mathord{\text{S.tmul}}\left(\mathord{\text{weilRep}}\left(\mathord{\text{A₁}}, \mathord{\text{g₁}}, v\right), \mathord{\text{weilRep}}\left(\mathord{\text{A₂}}, \mathord{\text{g₂}}, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma OrthogonalSum.weilRep_tmul [LocallyCompactSpace W]
    {G G₁ G₂} [Group G] [TopologicalSpace G] [DistribMulAction G W]
  [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁] [DistribMulAction G₁ W₁] [ContinuousSMul G₁
  W₁] [Group G₂] [TopologicalSpace G₂] [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] A A₁ A₂ {g :
  G} {g₁ : G₁} {g₂ : G₂} (hΔ : Δ A g = Δ A₁ g₁ * Δ A₂ g₂) (ha : ∀ x, g • S.equiv x = S.equiv (g₁ •
  x.1, g₂ • x.2)) v w : weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w)
```

## `Rep.integrated_tmul`

**Lemma**

assuming an instance of $\mathord{\text{LocallyCompactSpace}}\left(W\right)$ is available, $\mathord{\text{R.integrated}}\left(\mathord{\text{S.tmul}}\left(v, w\right), f\right)$ equals $\mathord{\text{R.left}}\left(S\right).\mathord{\text{integrated}}\left(v, \mathord{\text{R.right}}\left(S\right).\mathord{\text{integrated}}\left(w, f\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{LocallyCompactSpace}}\left(W\right)\right], \\
\mathord{\text{R.integrated}}\left(\mathord{\text{S.tmul}}\left(v, w\right), f\right) = \mathord{\text{R.left}}\left(S\right).\mathord{\text{integrated}}\left(v, \mathord{\text{R.right}}\left(S\right).\mathord{\text{integrated}}\left(w, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma Rep.integrated_tmul [LocallyCompactSpace W] : R.integrated (S.tmul v w) f =
  (R.left S).integrated v ((R.right S).integrated w f)
```

## `OrthogonalSum.tmul_vacElem`

**Lemma**

$\mathord{\text{S.tmul}}\left(\mathord{\text{vacElem}}, \mathord{\text{vacElem}}\right)$ equals $\mathord{\text{vacElem}}$.

$$
\mathord{\text{S.tmul}}\left(\mathord{\text{vacElem}}, \mathord{\text{vacElem}}\right) = \mathord{\text{vacElem}}
$$

**Lean declaration (line 117)**

```lean
lemma OrthogonalSum.tmul_vacElem : S.tmul vacElem vacElem = vacElem
```

## `OrthogonalSum.heisOp_tmul`

**Lemma**

$\mathord{\text{heisOp}}\left(x, \mathord{\text{S.tmul}}\left(v, w\right)\right)$ equals $\mathord{\text{S.tmul}}\left(\mathord{\text{heisOp}}\left(\mathord{\text{S.equiv.symm}}\left(x\right).1, v\right), \mathord{\text{heisOp}}\left(\mathord{\text{S.equiv.symm}}\left(x\right).2, w\right)\right)$.

$$
\mathord{\text{heisOp}}\left(x, \mathord{\text{S.tmul}}\left(v, w\right)\right) = \mathord{\text{S.tmul}}\left(\mathord{\text{heisOp}}\left(\mathord{\text{S.equiv.symm}}\left(x\right).1, v\right), \mathord{\text{heisOp}}\left(\mathord{\text{S.equiv.symm}}\left(x\right).2, w\right)\right)
$$

**Lean declaration (line 120)**

```lean
lemma OrthogonalSum.heisOp_tmul : heisOp x (S.tmul v w) = S.tmul (heisOp (S.equiv.symm x).1 v)
  (heisOp (S.equiv.symm x).2 w)
```

## Lean context

```lean
namespace Heisenberg

open MeasureTheory Heisenberg.Rep IsVacuum Measure ENNReal Set MultiplierAction

variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ} {W₁ : Type _} [AddCommGroup W₁]
  [TopologicalSpace W₁] {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁]
  [BorelSpace W₁] [SecondCountableTopology W₁] [LocallyCompactSpace W₁] {μ₁ : Measure W₁}
  [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ} {W₂ : Type _} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] [LocallyCompactSpace W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure]
  {e₂ : W₂ → ℂ} {X : Type _} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] (S : H.OrthogonalSum H₁ H₂ e)
  [he : H.IsVacuum μ e] (v : Heisenberg.IsVacuum.Model H₁) (w : Heisenberg.IsVacuum.Model H₂)
  (x : W) (f : X)

attribute [local simp] IsVacuum.ext_iff OrthogonalSum.beta_equiv weilRep
  integrated_apply_eq_integral

attribute [local simp ←] integral_smul map_add map_sub integral_prod_mul

omit [CompleteSpace X] in

omit [LocallyCompactSpace W₁] [μ₁.IsAddHaarMeasure] [LocallyCompactSpace W₂]
  [μ₂.IsAddHaarMeasure] in

omit [LocallyCompactSpace W₁] [μ₁.IsAddHaarMeasure] [LocallyCompactSpace W₂]
  [μ₂.IsAddHaarMeasure] in

omit [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] in
```
