# Mathematical notes on `Edge.lean`

Source file `src/Lib/Weil/Lift/Edge.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Joint harmonics and global theta lifts between discrete series types. Here the
> parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
> to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
> duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
> Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.
> 
> This file: Theta lifts with joint harmonic data carry discrete series forms to the corresponding
> type.

## `IsHalfEdge`

> e is a cusp kernel of order 0; ∫ ⟨Φ, Ω(x,1)Φ⟩ ē(x)/e(1) dx ≠ 0; for theta kernels over Ω,
> lifts of forms of type e by Φ⊗f with a level have type e', and lifts by v⊗f, v polynomial,
> are R(α_v) of them, α_v in C_c.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 29)**

```lean
structure IsHalfEdge where
  isCuspKernel_source : IsCuspKernel 0 e
  inner_ne_zero : ∫ x, realInner Φ (Ω (x, 1) Φ) * (conj (e x) / e 1) ≠ 0
  lift_isForm_and_eq_realConv : ∀ v ∈ range (polyVector _), ∃ α : C_c(_, ℂ), ∀ {V : Space E ι η} {S
    T y f} (Θ : ThetaKernel _ S T), (∀ x y v f, Θ.ω ((x, 1), y, 1) (V.integrated v f) =
    V.integrated (Ω (x, y) v) f) → S.IsForm e y → let F := S.lift Θ (V.integrated Φ f) y; (∀ K :
      OpenSubgroup _, HasLevel F K → T.IsForm e' F) ∧ S.lift Θ (V.integrated v f) y = realConv α F
```

## `IsEdge`

> Φ is a half edge for Ω with kernels e, e', and also for Ω with its two groups exchanged with
> kernels conj(e'), conj(e).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 39)**

```lean
structure IsEdge extends IsHalfEdge Ω e e' Φ where
  swapped : IsHalfEdge (Ω ·.swap) (star e') (star e) Φ
```

## `negIf`

> The element −l if the Boolean d is true, and l otherwise.

**Abbreviation**

Given parameter $\alpha$, an instance of $\mathord{\text{Neg}}\left(\alpha\right)$ is available, parameter $d$, parameter of type $\alpha$ $l$, define $\mathord{\text{negIf}}\left(\alpha, d, l\right)$ as $\mathord{\text{cond}}\left(d, -l, l\right)$.

$$
\mathord{\text{negIf}}\left(\alpha, d, l\right) = \mathord{\text{cond}}\left(d, -l, l\right)
$$

**Lean declaration (line 43)**

```lean
abbrev negIf {α} [Neg α] d (l : α) := cond d (-l) l
```

## `ParamsCorrespond`

> The parameters l (signs s) and l' (signs t) correspond: at each infinite place w, l'_w and
> −l_w match for signs t, s and weights γ_w, −γ'_w (`IsMatch`).

**Definition**

Given parameter $s$, $t$, define $\mathord{\text{ParamsCorrespond}}\left(s, t\right)$ as $\forall\, w,\quad \mathord{\text{IsMatch}}\left(\mathord{\text{.std}}\left(t, s, \gamma\left(w\right), -\mathord{\text{γ'}}\left(w\right)\right), l'\left(w\right), -l\left(w\right)\right)$.

$$
\mathord{\text{ParamsCorrespond}}\left(s, t\right) = \forall\, w,\quad \mathord{\text{IsMatch}}\left(\mathord{\text{.std}}\left(t, s, \gamma\left(w\right), -\mathord{\text{γ'}}\left(w\right)\right), l'\left(w\right), -l\left(w\right)\right)
$$

**Lean declaration (line 47)**

```lean
def ParamsCorrespond s t := ∀ w, IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w)
```

## `jointHarmonic`

> The product over the infinite places w of chosen joint harmonic polynomials (`IsJointHarmonic`;
> arbitrary where none exists) for signs t, s and parameters l'_w, −l_w, each in the variables of
> w.

**Definition**

Given type $E$, $n$, $n'$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, $n$ is a finite type, $n'$ is a finite type, parameter of type $\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z}$ $\gamma$, $\mathord{\text{γ'}}$, parameter of type $\mathord{\text{\_}} \to n \to \mathbb{Z}$ $l$, parameter of type $\mathord{\text{\_}} \to n' \to \mathbb{Z}$ $l'$, parameter $s$, $t$, define $\mathord{\text{jointHarmonic}}\left(E, n, n', \gamma, \mathord{\text{γ'}}, l, l', s, t\right)$ as $\prod_{w} \mathord{\text{epsilon}}\left(\mathord{\text{IsJointHarmonic}}\left(\mathord{\text{.std}}\left(t, s, \gamma\left(w\right), -\mathord{\text{γ'}}\left(w\right)\right), l'\left(w\right), -l\left(w\right)\right)\right).\mathord{\text{rename}}\left(\left(w, \mathord{\cdot}\right)\right)$.

$$
\mathord{\text{jointHarmonic}}\left(E, n, n', \gamma, \mathord{\text{γ'}}, l, l', s, t\right) = \prod_{w} \mathord{\text{epsilon}}\left(\mathord{\text{IsJointHarmonic}}\left(\mathord{\text{.std}}\left(t, s, \gamma\left(w\right), -\mathord{\text{γ'}}\left(w\right)\right), l'\left(w\right), -l\left(w\right)\right)\right).\mathord{\text{rename}}\left(\left(w, \mathord{\cdot}\right)\right)
$$

**Lean declaration (line 52)**

```lean
def jointHarmonic {E n n' : Type} [Field E] [NumberField E] [Fintype n] [Fintype n']
    (γ γ' : InfinitePlace E → ℤ) (l : _ → n → ℤ) (l' : _ → n' → ℤ) s t := ∏ w,
  (epsilon (IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w))).rename (w, ·)
```

## `integral_piTensor_eq_integratedRep`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 61)**

```lean
lemma integral_piTensor_eq_integratedRep {A} (hu : ∀ w, IsUnitaryRep A (π w) realInner) (k : _ →
  _ → ℂ) (a : ∀ w, Continuous (k w)) (hk : ∀ w, Integrable fun g ↦ k w g * ‖g.1.1‖ ^ A) (v : _ →
  fockSpace η) {X} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (T : _ →L[ℂ] X) :
  let F (x : GInf E s) := T (piTensor fun w ↦ k w (x w) • π w (x w) (v w))
  Integrable F ∧ ∫ x, F x = T (piTensor fun w ↦
    integratedRep (π w) (k w) (v w)) := have := (hu · |>.1)
  (fun I ↦ ⟨T.integrable_comp I, T.integral_comp_comm I ▸ congrArg T (ext fun z ↦
    ((modelEval z).integral_comp_comm I).symm.trans (congr(∏ w, $(map_integratedRep (hu w) (hk w)
                  (modelEval _) _)) ▸ integral_fintype_prod_eq_prod _ :))⟩) (.mono' (.const_mul
                  (.fintype_prod fun w ↦ (integrable_smul_rep (hu w) (hk w) _).norm) _)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ ↦ piTensor.le_opNorm _))
```

## `isHalfEdge_of_oscillatorPair`

> Let n, n' ≥ 1, (π_w, π'_w) oscillator pairs, Φ_w joint harmonics of parameters l_w, l'_w,
> and let Ω act on pure tensors through ⊗π_w and ⊗π'_w. Then the tensor product of the Fock
> vectors of the Φ_w is a half edge e_{−l} → e_{l'}.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $T$, parameter of type $\forall\, w,\quad \mathord{\text{OscillatorPair}}\left(T\left(w\right), \pi\left(w\right), \mathord{\text{π'}}\left(w\right)\right)$ $\mathord{\text{hp}}$, parameter of type $\forall\, w,\quad \mathord{\text{IsJointHarmonic}}\left(T\left(w\right), l\left(w\right), l'\left(w\right), \Phi\left(w\right)\right)$ $\mathord{\text{hΦ}}$, assuming For any parameter $v$, (For any parameter $x$, $\Omega\left(\left(x, 1\right), \mathord{\text{piTensor}}\left(v\right)\right)$ equals $\mathord{\text{piTensor}}\left(w \mapsto \pi\left(w, x\left(w\right), v\left(w\right)\right)\right)$) and (For any parameter $y$, $\Omega\left(\left(1, y\right), \mathord{\text{piTensor}}\left(v\right)\right)$ equals $\mathord{\text{piTensor}}\left(w \mapsto \mathord{\text{π'}}\left(w, y\left(w\right), v\left(w\right)\right)\right)$) (denoted by $\mathord{\text{hΩ}}$), $\mathord{\text{IsHalfEdge}}\left(\Omega, \mathord{\text{typeKernel}}\left(-l, s\right), \mathord{\text{typeKernel}}\left(l', t\right), \left(\mathord{\text{piTensor}}\left(\left(\mathord{\text{polyVector}}\left(\eta\right) \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, T : \mathord{\text{\_}} \to \mathord{\text{\_}},\; \mathord{\text{hp}} : \forall\, w,\quad \mathord{\text{OscillatorPair}}\left(T\left(w\right), \pi\left(w\right), \mathord{\text{π'}}\left(w\right)\right),\; \mathord{\text{hΦ}} : \forall\, w,\quad \mathord{\text{IsJointHarmonic}}\left(T\left(w\right), l\left(w\right), l'\left(w\right), \Phi\left(w\right)\right),\; \mathord{\text{hΩ}} : \forall\, v,\quad \left(\forall\, x,\quad \Omega\left(\left(x, 1\right), \mathord{\text{piTensor}}\left(v\right)\right) = \mathord{\text{piTensor}}\left(w \mapsto \pi\left(w, x\left(w\right), v\left(w\right)\right)\right)\right) \land \left(\forall\, y,\quad \Omega\left(\left(1, y\right), \mathord{\text{piTensor}}\left(v\right)\right) = \mathord{\text{piTensor}}\left(w \mapsto \mathord{\text{π'}}\left(w, y\left(w\right), v\left(w\right)\right)\right)\right), \\
\mathord{\text{IsHalfEdge}}\left(\Omega, \mathord{\text{typeKernel}}\left(-l, s\right), \mathord{\text{typeKernel}}\left(l', t\right), \left(\mathord{\text{piTensor}}\left(\left(\mathord{\text{polyVector}}\left(\eta\right) \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma isHalfEdge_of_oscillatorPair {T : _ → _} (hp : ∀ w, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w, IsJointHarmonic (T w) (l w) (l' w) (Φ w)) (hΩ : ∀ v, (∀ x, Ω (x, 1) (piTensor v)
    = piTensor fun w ↦ π w (x w) (v w)) ∧ ∀ y, Ω (1, y) (piTensor v) = piTensor fun w ↦ π' w (y w)
  (v w)) : IsHalfEdge Ω (typeKernel (-l) s) (typeKernel l' t) (piTensor (polyVector η <| Φ ·))
```

## `isEdge_of_isJointHarmonic`

> In positive ranks, if each Φ_w is a joint harmonic (`IsJointHarmonic`) with parameters l'_w,
> −l_w for `FockDualPair.std` t s γ_w (−γ'_w), the Fock vector of ∏_w Φ_w (separate variables per
> place) is a `IsEdge` for `realPairWeil` γ γ' with kernels `typeKernel` of l, l'.
> 
> Known result: Joint harmonics and global theta lifts between discrete series types.

**Lemma**

For any parameter of type $\forall\, w,\quad \mathord{\text{IsJointHarmonic}}\left(\mathord{\text{.std}}\left(t, s, \gamma\left(w\right), -\mathord{\text{γ'}}\left(w\right)\right), l'\left(w\right), -l\left(w\right), \Phi\left(w\right)\right)$ $\mathord{\text{hΦ}}$, $\mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), \mathord{\text{typeKernel}}\left(l, s\right), \mathord{\text{typeKernel}}\left(l', t\right), \uparrow \left(\prod_{w} \mathord{\text{rename}}\left(\left(w, \mathord{\cdot}\right), \Phi\left(w\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hΦ}} : \forall\, w,\quad \mathord{\text{IsJointHarmonic}}\left(\mathord{\text{.std}}\left(t, s, \gamma\left(w\right), -\mathord{\text{γ'}}\left(w\right)\right), l'\left(w\right), -l\left(w\right), \Phi\left(w\right)\right), \\
\mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), \mathord{\text{typeKernel}}\left(l, s\right), \mathord{\text{typeKernel}}\left(l', t\right), \uparrow \left(\prod_{w} \mathord{\text{rename}}\left(\left(w, \mathord{\cdot}\right), \Phi\left(w\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma isEdge_of_isJointHarmonic (hΦ : ∀ w, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (Φ
  w)) : IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) ↑(∏ w, rename (w, ·) (Φ w))
```

## `ParamsCorrespond.isEdge_jointHarmonic`

> Let n, n' ≥ 1. If l, l' correspond for the weights γ, γ' and signs s, t, the Fock vector of
> the product `jointHarmonic` of joint harmonics is an edge e_l → e_{l'} for the real Weil
> representation of weights γ, γ'.

**Lemma**

For any parameter of type $\mathord{\text{ParamsCorrespond}}\left(\gamma, \mathord{\text{γ'}}, l, l', s, t\right)$ $h$, $\mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), \mathord{\text{typeKernel}}\left(l, s\right), \mathord{\text{typeKernel}}\left(l', t\right), \mathord{\text{jointHarmonic}}\left(\gamma, \mathord{\text{γ'}}, l, l', s, t\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{ParamsCorrespond}}\left(\gamma, \mathord{\text{γ'}}, l, l', s, t\right), \\
\mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), \mathord{\text{typeKernel}}\left(l, s\right), \mathord{\text{typeKernel}}\left(l', t\right), \mathord{\text{jointHarmonic}}\left(\gamma, \mathord{\text{γ'}}, l, l', s, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma ParamsCorrespond.isEdge_jointHarmonic (h : ParamsCorrespond γ γ' l l' s t) :
  IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) (jointHarmonic γ γ' l l' s t)
```

## Lean context

```lean
noncomputable section

open NumberField MeasureTheory Matrix ComplexConjugate MvPolynomial Fintype Norms.L2Operator
  Classical Complex CompactlySupported Set Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [Fintype n'] [Fintype ι] {s : n → _} {t : n' → _} (γ γ' : InfinitePlace E → ℤ)
  (l : _ → n → ℤ) (l' : _ → n' → ℤ) {η : ι → _}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

variable {γ γ' l l' Ω} {π π' Φ : _ → _} [Nonempty n] [Nonempty n']

attribute [local simp] realConv rep_apply_apply realPairWeil pairHomInf realWeil_piTensor mul_assoc
  ContinuousMultilinearMap.map_smul_univ

omit [WeilData E] in
```
