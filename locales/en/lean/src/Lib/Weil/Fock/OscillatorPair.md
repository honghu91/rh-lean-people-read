# Mathematical notes on `OscillatorPair.lean`

Source file `src/Lib/Weil/Fock/OscillatorPair.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Known result: the Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). The
> space here is the L¹ (Feichtinger) space of vacuum coefficients instead of the Hilbert Fock space.
> No kernel formula is proved, only the derivative and coefficients between harmonic polynomials, with
> weighted moments in place of Schwartz seminorms. Source: M. G. Davidson, The harmonic representation
> of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
> Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
> Groups and Segal Algebras, LNM 1382 (1989).
> 
> This file: Derivative of oscillator representation on polynomial vectors is the quadratic
> creation-annihilation operator. Real unitary dual pair on Fock space: unitarity, derivative,
> positivity on harmonics.

## `hasDerivAt_realWeil`

> If γ is a curve in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, then t ↦
> ω₀(γ(t))v_P has derivative v_Q in 𝓕 at 0, where Q is the polynomial `weilDeriv` ε Y P.
> 
> Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q).

**Lemma**

For any type $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $\varepsilon$, parameter of type $\mathbb{R} \to \mathord{\text{\_}}$ $\gamma$, parameter $Y$, parameter of type $\mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), Y, 0\right)$ $h$, parameter $P$, assuming $\iota$ is a finite type and $\gamma\left(0\right)$ equals $1$ (denoted by $\mathord{\text{h0}}$), $\mathord{\text{HasDerivAt}}\left(t \mapsto \mathord{\text{realWeil}}\left(\gamma\left(t\right), \mathord{\text{polyVector}}\left(\varepsilon, P\right)\right), \mathord{\text{weilDeriv}}\left(\varepsilon, Y, P\right), 0\right)$ holds.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{Type}},\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \varepsilon : \iota \to \mathord{\text{\_}},\; \gamma : \mathbb{R} \to \mathord{\text{\_}},\; Y,\; \mathord{\text{h0}} : \gamma\left(0\right) = 1,\; h : \mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), Y, 0\right),\; P, \\
\mathord{\text{HasDerivAt}}\left(t \mapsto \mathord{\text{realWeil}}\left(\gamma\left(t\right), \mathord{\text{polyVector}}\left(\varepsilon, P\right)\right), \mathord{\text{weilDeriv}}\left(\varepsilon, Y, P\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma hasDerivAt_realWeil {ι : Type} [Fintype ι] {ε : ι → _} {γ : ℝ → _} {Y} (h0 : γ 0 = 1) (h :
    HasDerivAt (γ · |>.1.1) Y 0) P :
  HasDerivAt (fun t ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0
```

## `pairHom`

> The homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ, that is x ↦ hxg⁻¹ on R×C matrices, from U(ε′) × U(ε)
> to the unitary group of the signs ε_rε′_c.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 67)**

```lean
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kron IsHermInvolution.mul_self (by simp [signMatrix, pairSign, diagonal]; aesop)
```

## `norm_pairHom_le`

> For g in U(ε′) and h in U(ε), the ℓ² operator norm of the matrix of x ↦ hxg⁻¹ is at most
> ‖g‖·‖h‖.

**Lemma**

For any parameter $g$, $h$, $\left\lVert \mathord{\text{pairHom}}\left(\varepsilon, \mathord{\text{ε'}}, \left(g, h\right)\right).1.1 \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{g.1.1}} \right\rVert \cdot \left\lVert \mathord{\text{h.1.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, g, h, \\
\left\lVert \mathord{\text{pairHom}}\left(\varepsilon, \mathord{\text{ε'}}, \left(g, h\right)\right).1.1 \right\rVert \le \left\lVert \mathord{\text{g.1.1}} \right\rVert \cdot \left\lVert \mathord{\text{h.1.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma norm_pairHom_le g h : ‖(pairHom ε ε' (g, h)).1.1‖ ≤ ‖g.1.1‖ * ‖h.1.1‖
```

## `detTwist`

> For a homomorphism f: U(ε) → U(ε′) and an integer γ, the representation g ↦ det(g)^γ
> ω₀(f(g)) of U(ε) on the Fock space of ε′.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 84)**

```lean
@[simps] noncomputable def detTwist := MonoidHom.mk ⟨fun g ↦
  g.1.1.det ^ γ • realWeil (f g), by simp⟩ (by simp [mul_zpow, mul_comm])
```

## `isUnitaryRep_detTwist`

> For a continuous homomorphism f: U(ε) → U(ε′) with ‖f(g)‖ ≤ a‖g‖, ε′ indexed by C, the Fock
> representation g ↦ det(g)^γ ω(f(g)) is strongly continuous, of norm O(‖g‖^{|C|}), and
> preserves the positive definite hermitian form ∫ c̄c′.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 92)**

```lean
lemma isUnitaryRep_detTwist {a} (hn : ∀ {g}, ‖(f g).1.1‖ ≤ a * ‖g.1.1‖) (hf : Continuous f := by
  rw [continuous_U_iff_matrix]; fun_prop [kroneckerMap]) : IsUnitaryRep (Fintype.card C) (detTwist f
  γ) realInner := ⟨by simp; fun_prop (disch := simp), by simp [field, ← mul_zpow, RCLike.mul_conj],
  conj_modelInner, fun _ ↦ by simp_intro _ [modelInner_self]; positivity ∘ mt
  eq_zero_of_modelInner_self, _, fun _ ↦ by simp [norm_smul, weilRep]; grw [norm_integrated_flip_le,
  mul_comm, realAction, norm_realMultiplier_le, hn, mul_pow, mul_assoc]⟩
```

## `isDerivedAction_detTwist`

**Lemma**

For any parameter $\rho$, parameter $F$, parameter of type $\mathord{\text{ℤˣ}}$ $c$, assuming $\mathord{\text{ρ.ρ}}$ equals $\mathord{\text{weilDeriv}}\left(\mathord{\text{ε'}}\right) \circ \mathord{\text{ₗ}}\left(F\right) + \left(\gamma : \mathbb{C}\right) \cdot \mathord{\text{traceLinearMap}}\,\ldots.\mathord{\text{smulRight}}\left(1\right)$ (denoted by $\mathord{\text{hρ}}$) and For any parameter $Y$, $f\left(\mathord{\text{expU}}\left(Y\right)\right)$ equals $c \cdot F\left(\mathord{\text{NormedSpace.exp}}\left(c \cdot \mathord{\text{Y.1}}\right)\right)$ (denoted by $h$), $\mathord{\text{IsDerivedAction}}\left(\mathord{\text{detTwist}}\left(f, \gamma\right), \mathord{\text{polyVector}}\left(\mathord{\text{ε'}}\right), \rho\right)$ holds.

$$
\begin{gathered}
\forall\, \rho,\; F,\; c : \mathord{\text{ℤˣ}},\; \mathord{\text{hρ}} : \mathord{\text{ρ.ρ}} = \mathord{\text{weilDeriv}}\left(\mathord{\text{ε'}}\right) \circ \mathord{\text{ₗ}}\left(F\right) + \left(\gamma : \mathbb{C}\right) \cdot \mathord{\text{traceLinearMap}}\,\ldots.\mathord{\text{smulRight}}\left(1\right),\; h : \forall\, Y,\quad f\left(\mathord{\text{expU}}\left(Y\right)\right) = c \cdot F\left(\mathord{\text{NormedSpace.exp}}\left(c \cdot \mathord{\text{Y.1}}\right)\right), \\
\mathord{\text{IsDerivedAction}}\left(\mathord{\text{detTwist}}\left(f, \gamma\right), \mathord{\text{polyVector}}\left(\mathord{\text{ε'}}\right), \rho\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma isDerivedAction_detTwist {ρ} F (c : ℤˣ) (hρ : ρ.ρ =
  weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap ..).smulRight 1) (h : ∀ Y, f (expU Y) =
  c • F (NormedSpace.exp (c • Y.1))) : IsDerivedAction (detTwist f γ) (polyVector ε') ρ
```

## `realInner_detTwist_pos`

> Suppose z and f(z) are positive definite, diag(d) commutes with f(z), and P ≠ 0 is killed by
> ∂_i∂_j whenever d_i = d_j and ε′_i ≠ ε′_j. Then ⟨v_P, π(z)v_P⟩ is a positive real, π being
> the twisted action `detTwist` f γ.

**Lemma**

For any parameter $\kappa$, parameter of type $C \to \kappa$ $d$, parameter $P$, $z$, if ($P$ does not equal $0$ and ($\mathord{\text{z.1.1.PosDef}}$ holds and ($f\left(z\right).1.1.\mathord{\text{PosDef}}$ holds and ((For any parameter $i$, $j$, if $d\left(i\right)$ does not equal $d\left(j\right)$, then $f\left(z\right).1\left(i, j\right)$ equals $0$) and (For any parameter $i$, $j$, if ($d\left(i\right)$ equals $d\left(j\right)$ and $\mathord{\text{ε'}}\left(i\right)$ does not equal $\mathord{\text{ε'}}\left(j\right)$), then $\mathord{\text{pderiv}}\left(i, \mathord{\text{pderiv}}\left(j, P\right)\right)$ equals $0$))))), then $0$ is less than $\mathord{\text{realInner}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{detTwist}}\left(f, \gamma, z, P\right)\right)$.

$$
\begin{gathered}
\forall\, \kappa,\; d : C \to \kappa,\; P, z, \\
P \ne 0 \land \mathord{\text{z.1.1.PosDef}} \land f\left(z\right).1.1.\mathord{\text{PosDef}} \land \left(\forall\, i, j,\quad d\left(i\right) \ne d\left(j\right) \Longrightarrow f\left(z\right).1\left(i, j\right) = 0\right) \land \left(\forall\, i, j,\quad d\left(i\right) = d\left(j\right) \land \mathord{\text{ε'}}\left(i\right) \ne \mathord{\text{ε'}}\left(j\right) \Longrightarrow \mathord{\text{pderiv}}\left(i, \mathord{\text{pderiv}}\left(j, P\right)\right) = 0\right)\;\Longrightarrow \\
0 < \mathord{\text{realInner}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{detTwist}}\left(f, \gamma, z, P\right)\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma realInner_detTwist_pos {κ} (d : C → κ) {P z} : P ≠ 0 ∧ z.1.1.PosDef ∧ (f z).1.1.PosDef ∧ (∀ i
  j, d i ≠ d j → (f z).1 i j = 0) ∧ (∀ i j, d i = d j ∧ ε' i ≠ ε' j → pderiv i (pderiv j P) = 0) →
  0 < realInner (polyVector _ P) (detTwist f γ z P)
```

## `OscillatorRep`

> π is a continuous unitary representation of U(ε) on Fock space, of norm O(‖g‖^{|R||C|}),
> with derivative `oscRows` on polynomials, and ⟨v_P, π(z)v_P⟩ > 0 for z positive definite, P
> ≠ 0 satisfying `IsHarmonic`.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 127)**

```lean
structure OscillatorRep where
  unitary_rep : IsUnitaryRep (Fintype.card ι) π realInner
  derives : IsDerivedAction π (polyVector η) T.oscRows
  inner_pos P z : P ≠ 0 → T.IsHarmonic P → z.1.1.PosDef → 0 < realInner P (π z P)
```

## `OscillatorPair`

> Commuting representations π of U(ε) and π′ of U(ε′) on one Fock space, each a `OscillatorRep`:
> π for the rows of T, π′ for the columns (`FockDualPair.swap`).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 134)**

```lean
structure OscillatorPair π' extends OscillatorRep T π where
  column_rep : OscillatorRep T.swap π'
  commute g h : Commute (π g) (π' h)
```

## `oscillatorPair_detTwist`

> On the Fock space of R×C matrices with signs ε_rε′_c, the representations h ↦ (det h)^γ
> ω(x ↦ hx) of U(ε) and g ↦ (det g)^γ′ ω(x ↦ xg⁻¹) of U(ε′) form a `OscillatorPair` with σ = 1 and
> constants γ, γ′ + |R| (`FockDualPair.std`).

**Lemma**

For any parameter $\mathord{\text{γ'}}$, $\mathord{\text{OscillatorPair}}\left(\mathord{\text{.std}}\left(\varepsilon, \mathord{\text{ε'}}, \gamma, \mathord{\text{γ'}}\right), \mathord{\text{detTwist}}\left(\mathord{\text{pairHom}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{.inr}}\,\ldots\right), \gamma\right), \mathord{\text{detTwist}}\left(\mathord{\text{pairHom}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{.inl}}\,\ldots\right), \mathord{\text{γ'}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{γ'}}, \\
\mathord{\text{OscillatorPair}}\left(\mathord{\text{.std}}\left(\varepsilon, \mathord{\text{ε'}}, \gamma, \mathord{\text{γ'}}\right), \mathord{\text{detTwist}}\left(\mathord{\text{pairHom}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{.inr}}\,\ldots\right), \gamma\right), \mathord{\text{detTwist}}\left(\mathord{\text{pairHom}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{.inl}}\,\ldots\right), \mathord{\text{γ'}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma oscillatorPair_detTwist {γ'} : OscillatorPair (.std ε ε' γ γ') (detTwist ((pairHom ..).comp
  (.inr ..)) γ) (detTwist ((pairHom ..).comp (.inl ..)) γ')
```

## `principalMinor_kronecker_one`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 151)**

```lean
lemma principalMinor_kronecker_one g p [@DecidablePred (R × C) p] : principalMinor (g ⊗ₖ 1) p = ∏ c,
  principalMinor g (p ⟨·, c⟩) := by
  erw [kronecker_one, ← principalMinor_submatrix (.prodComm ..), principalMinor_blockDiagonal]; rfl
```

## Lean context

```lean
open Finset Matrix Heisenberg.IsVacuum Norms.L2Operator

open MvPolynomial ComplexOrder Kronecker MatrixOrder Fintype Algebra.TensorProduct
  NonUnitalStarAlgHom

variable {R C : Type} [Fintype R] [Fintype C] (ε : R → _) (ε' : C → _)

attribute [local simp] pairHom pairSign smul_smul kroneckerBilinear canonical_commutation

variable {ε ε'} (f : USign ε →* USign ε') (γ : ℤ)

variable {f γ}

variable {ι} [Fintype ι] {η : ι → _} (T : FockDualPair ε ε' ι) (π :
  USign ε →* fockSpace η →L[ℂ] fockSpace η)
```
