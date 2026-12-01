# Mathematical notes on `LocalThetaCorrespondence.lean`

Source file `src/Lib/DiscreteSeries/Theta/LocalThetaCorrespondence.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Theta correspondence of discrete series for real unitary dual pairs, and joint
> harmonics. Only matched parameters with large gaps are treated, on Fock space. The joint harmonic
> exists and is unique up to scalar, its projection is fixed by the partner's projector, and the
> projection of every polynomial vector is a compactly supported smoothing of it under the second
> group. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
> Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
> (1989); A. Paul, Howe correspondence for real unitary groups, J. Funct. Anal. 159 (1998).
> 
> This file: Local theta correspondence: positivity, fixed by partner projector, generation by the
> joint harmonic.

## `swap`

> If π, π' is an oscillator pair for T, then π', π is one for the data `FockDualPair.swap` T: rows
> and columns exchanged, sign −σ, integers γ', γ.

**Lemma**

$\mathord{\text{OscillatorPair}}\left(\mathord{\text{T.swap}}, \mathord{\text{π'}}, \pi\right)$ holds.

$$
\mathord{\text{OscillatorPair}}\left(\mathord{\text{T.swap}}, \mathord{\text{π'}}, \pi\right)
$$

**Lean declaration (line 27)**

```lean
lemma swap : OscillatorPair T.swap π' π
```

## `re_inner_integratedRep_pos`

> For an oscillator pair π, π' on Fock space and a joint harmonic Φ of parameters λ, λ', the
> real part of ⟨Φ, π(e_λ)Φ⟩ is positive.

**Lemma**

$0$ is less than $\mathord{\text{realInner}}\left(\Phi, \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \Phi\right)\right).\mathord{\text{re}}$.

$$
0 < \mathord{\text{realInner}}\left(\Phi, \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \Phi\right)\right).\mathord{\text{re}}
$$

**Lean declaration (line 33)**

```lean
lemma re_inner_integratedRep_pos : 0 < (realInner Φ (integratedRep π l.dsKernel Φ)).re
```

## `isDerivedAction_integratedRep`

**Lemma**

$\mathord{\text{IsDerivedAction}}\left(\mathord{\text{π'}}, \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}\right).1 \circ \mathord{\text{ₗ}}\left(\mathord{\text{polyVector}}, \eta\right), \mathord{\text{T.swap.oscRows}}\right)$ holds.

$$
\mathord{\text{IsDerivedAction}}\left(\mathord{\text{π'}}, \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}\right).1 \circ \mathord{\text{ₗ}}\left(\mathord{\text{polyVector}}, \eta\right), \mathord{\text{T.swap.oscRows}}\right)
$$

**Lean declaration (line 37)**

```lean
lemma isDerivedAction_integratedRep :
  IsDerivedAction π' ((integratedRep π l.dsKernel).1 ∘ₗ polyVector η) T.swap.oscRows
```

## `integratedRep_fix`

> Let π, π′ be an oscillator pair of ranks n, n′ ≥ 1, Φ a joint harmonic for matching λ, λ′.
> If ‖g‖^{nn′}f(g) is integrable on U(diag ε′) and ∫ f(y)e_{λ′}(y⁻¹g) dy = e_{λ′}(g) for all
> g, then π′(f) fixes π(e_λ)Φ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 50)**

```lean
lemma integratedRep_fix {f : _ → ℂ} (hf : Integrable fun g ↦ f g * ‖g.1.1‖ ^ card I) (hr : ∀ g, ∫ y,
    f y * l'.dsKernel (y⁻¹ * g) =
  l'.dsKernel g) : letI v := integratedRep π l.dsKernel Φ; integratedRep π' f v = v := by
  obtain ⟨q, Q, -, u, -, w, -⟩ := hp.swap, hΦ.swap, hΦ.2
  have := sum_congr _ _ w.1
  apply fun κ k ↦ integratedRep_fix_of_isKHighest Q.hasLargeGap q.unitary_rep
    (hp.isDerivedAction_integratedRep hΦ) hf u ((congrArg _ (eq_sub_of_add_eq' (c := κ • Φ)
    k)).trans (by simp [integratedRep_dsKernel_casimir hΦ.hasLargeGap hp.unitary_rep hp.derives,
    sub_smul])) (le_sub_left_of_add_le (a := κ) ((le_total ..).elim id (eq_casimirValue_of_ge
    hΦ.hasLargeGap hp.unitary_rep (T.swap_swap ▸ q.isDerivedAction_integratedRep Q) w
    (.trans (congrArg _ k.symm) (by simp [integratedRep_dsKernel_casimir Q.hasLargeGap q.unitary_rep
    q.derives, add_smul])) · ((q.re_inner_integratedRep_pos Q).ne ∘ by aesop) |>.le))) hr
  simp [↓casimir.eq_1, oscRows, ↓swap_oscRows_E, @eq_comm ℤˣ, apply_ite (raiseOp ..),
    apply_ite (lowerOp ..), ← smul_sum, ← Int.cast_mul, (canonical_commutation ..).2.2]
  rw [@sum_comm C _ C]
  simp_all [oscRows, ← smul_sum, ← sum_smul, ← eq_sub_iff_add_eq, @sum_comm R _ C,
    -LinearMap.coe_add, (canonical_commutation ..).2.1]
  match_scalars <;> simp; norm_cast
```

## `exists_bump_integratedRep_eq`

> For an oscillator pair π, π' on Fock space, a joint harmonic Φ of parameters λ, λ' and any
> polynomial P, there is a compactly supported smooth α on the second group with π(e_λ)P =
> π'(α)π(e_λ)Φ.

**Lemma**

For any parameter $P$, There exists parameter of type $\mathord{\text{Bumps}}\left(\mathord{\text{ε'}}\right)$ $\alpha$ such that $\mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \mathord{\text{polyVector}}\left(\eta, P\right)\right)$ equals $\mathord{\text{integratedRep}}\left(\mathord{\text{π'}}, \left(\mathord{\text{α.1.1}}\left(\mathord{\cdot}^{-1}\right)\right), \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \Phi\right)\right)$.

$$
\begin{gathered}
\forall\, P, \\
\exists\, \alpha : \mathord{\text{Bumps}}\left(\mathord{\text{ε'}}\right),\quad \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \mathord{\text{polyVector}}\left(\eta, P\right)\right) = \mathord{\text{integratedRep}}\left(\mathord{\text{π'}}, \left(\mathord{\text{α.1.1}}\left(\mathord{\cdot}^{-1}\right)\right), \mathord{\text{integratedRep}}\left(\pi, \mathord{\text{l.dsKernel}}, \Phi\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma exists_bump_integratedRep_eq P : ∃ α : Bumps ε', integratedRep π l.dsKernel (polyVector η P) =
  integratedRep π' (α.1.1 ·⁻¹) (integratedRep π l.dsKernel Φ)
```

## Lean context

```lean
namespace OscillatorPair

variable {R C I} [Fintype R] [Fintype C] [Fintype I] {η} {ε ε' l l' Φ} {T :
  @FockDualPair R C ε ε' I} {π π'}
  (hp : OscillatorPair (η := η) T π π') [Nonempty R] (hΦ : IsJointHarmonic T l l' Φ)

open Finset MeasureTheory Fintype GlModule Matrix.Norms.L2Operator

include hp

omit [Nonempty R] in

include hΦ

variable [Nonempty C]

attribute [-simp] nsmul_eq_mul zsmul_eq_mul ite_smul in

attribute [local simp] E smul_smul glOp DFunLike.ite_apply in
```
