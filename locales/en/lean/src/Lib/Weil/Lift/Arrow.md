# Mathematical notes on `Arrow.lean`

Source file `src/Lib/Weil/Lift/Arrow.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
> Lib.Weil.Lift.Edge).
> 
> This file: Theta lift on forms: equivariance, adjoint, matched real data lift types to types.

## `formLift`

> A chosen bilinear map (φ, y) ↦ L_φ y to forms of type e' on T, equal to `Space.lift`
> when y is rapid and its lift is such a form.

**Definition**

define $\mathord{\text{formLift}}$ as $\mathord{\text{K.liftBilin.compl₂}}\left(\mathord{\text{S.rapidFunctions.1.subtype.leftInverse}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{Submodule.subtype}}, \mathord{\text{\_}}\right)\right).\mathord{\text{compr₂}}\left(\mathord{\text{Submodule.subtype}}\left(\mathord{\text{\_}}\right).\mathord{\text{leftInverse}}\right)$ with values of type $X \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{S.Form}}\left(e\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{T.Form}}\left(e'\right)$.

$$
\mathord{\text{formLift}} = \mathord{\text{K.liftBilin.compl₂}}\left(\mathord{\text{S.rapidFunctions.1.subtype.leftInverse}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{Submodule.subtype}}, \mathord{\text{\_}}\right)\right).\mathord{\text{compr₂}}\left(\mathord{\text{Submodule.subtype}}\left(\mathord{\text{\_}}\right).\mathord{\text{leftInverse}}\right)
$$

**Lean declaration (line 19)**

```lean
def formLift : X →ₗ[ℂ] S.Form e →ₗ[ℂ] T.Form e' := (K.liftBilin.compl₂
  (S.rapidFunctions.1.subtype.leftInverse ∘ₗ Submodule.subtype _)).compr₂ (Submodule.subtype
  _).leftInverse
```

## `IsArrow`

> For the kernel K, the datum φ is an arrow e → e': forms of type e on S are rapid, and their
> lifts by φ are forms of type e' on T.

**Definition of the proposition**

For any parameter $\varphi$, For any parameter of type $\mathord{\text{S.Form}}\left(e\right)$ $y$, $\uparrow y$ belongs to $\mathord{\text{S.rapidFunctions}}$ and $\mathord{\text{T.IsForm}}\left(e', \mathord{\text{lift}}\left(K, \varphi, y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi, \\
\forall\, y : \mathord{\text{S.Form}}\left(e\right), \\
\uparrow y \in \mathord{\text{S.rapidFunctions}} \land \mathord{\text{T.IsForm}}\left(e', \mathord{\text{lift}}\left(K, \varphi, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
def IsArrow φ := ∀ y : S.Form e, ↑y ∈ S.rapidFunctions ∧ T.IsForm e' (lift K φ y)
```

## `conjForm`

> Complex conjugation F ↦ conj(F), as a conjugate-linear map from forms of type e to forms of
> type e', when e' is the conjugate of e.

This declaration is shown in the original Lean. Unsupported symbol ▸.

**Lean declaration (line 31)**

```lean
def conjForm (h : e' = star e) : S.Form e →ₗ⋆[ℂ] S.Form e' :=
  (starLinearEquiv _).1.restrict fun _ ↦ h ▸ .conj
```

## `coe_conjForm`

**Lemma**

For any parameter $h$, parameter of type $\mathord{\text{S.Form}}\left(e\right)$ $y$, $\left(\mathord{\text{conjForm}}\left(h, y\right) : \mathord{\text{S.Form}}\left(e'\right)\right)$ equals $\left(\mathord{\text{conj}} \mathbin{<\!|} y\left(\mathord{\cdot}\right)\right)$.

$$
\begin{gathered}
\forall\, h,\; y : \mathord{\text{S.Form}}\left(e\right), \\
\left(\mathord{\text{conjForm}}\left(h, y\right) : \mathord{\text{S.Form}}\left(e'\right)\right) = \left(\mathord{\text{conj}} \mathbin{<\!|} y\left(\mathord{\cdot}\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma coe_conjForm h (y : S.Form e) : (conjForm h y : S.Form e') = (conj <| y ·)
```

## `IsEdge.isArrow`

> Let Φ be an edge e → e' for the real Weil representation of weights γ, γ', a, b characters
> of these weights, and f ∈ 𝒲_f. Then for ω_{a,b}, Φ ⊗ f is an arrow e → e' and, for the
> swapped pair, ē' → ē.
> 
> Known result: Joint harmonics and global theta lifts between discrete series types.

**Lemma**

For any parameter $\gamma$, $\mathord{\text{γ'}}$, $\Phi$, $\psi$, $\mathord{\text{ψ'}}$, $f$, parameter of type $\mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), e, e', \Phi\right)$ $h$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $a$, $b$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{a.HasWeight}}\left(\gamma, \psi\right)$ is available and an instance of $\mathord{\text{b.HasWeight}}\left(\mathord{\text{γ'}}, \mathord{\text{ψ'}}\right)$ is available and $f$ belongs to $\mathord{\text{S.hom}}\left(T\right).\mathord{\text{finitePart}}$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{IsArrow}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right), e, e', \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \Phi, f\right)\right)$ holds and $\mathord{\text{IsArrow}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right).\mathord{\text{swap}}, \mathord{\text{star}}\left(e'\right), \mathord{\text{star}}\left(e\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \Phi, f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \gamma, \mathord{\text{γ'}}, \Phi, \psi, \mathord{\text{ψ'}}, f,\; h : \mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), e, e', \Phi\right),\; a, b : \mathord{\text{AutChar}}\left(E\right),\; \left[\mathord{\text{a.HasWeight}}\left(\gamma, \psi\right)\right],\; \left[\mathord{\text{b.HasWeight}}\left(\mathord{\text{γ'}}, \mathord{\text{ψ'}}\right)\right],\; \mathord{\text{hf}} : f \in \mathord{\text{S.hom}}\left(T\right).\mathord{\text{finitePart}}, \\
\mathord{\text{IsArrow}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right), e, e', \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \Phi, f\right)\right) \land \mathord{\text{IsArrow}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right).\mathord{\text{swap}}, \mathord{\text{star}}\left(e'\right), \mathord{\text{star}}\left(e\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \Phi, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma IsEdge.isArrow [WeilData E] {γ γ' Φ ψ ψ' f} (h : IsEdge (realPairWeil γ γ') e e' Φ) (a b :
  AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ'] (hf : f ∈ (S.hom T).finitePart) :
  IsArrow (pairThetaKer S T a b) e e' (integrated _ Φ f) ∧ IsArrow (pairThetaKer S T a b).swap
  (star e') (star e) (integrated _ Φ f)
```

## `eq_formLift_of_coe_eq`

**Lemma**

For any parameter $y$, parameter $z$, assuming $\mathord{\text{z.1}}$ equals $\mathord{\text{lift}}\left(K, \mathord{\text{φ'}}, \mathord{\text{y.1}}\right)$ (denoted by $a$), $z$ equals $\mathord{\text{formLift}}\left(K, e, e', \mathord{\text{φ'}}, y\right)$.

$$
\begin{gathered}
\forall\, y,\; z,\; a : \mathord{\text{z.1}} = \mathord{\text{lift}}\left(K, \mathord{\text{φ'}}, \mathord{\text{y.1}}\right), \\
z = \mathord{\text{formLift}}\left(K, e, e', \mathord{\text{φ'}}, y\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma eq_formLift_of_coe_eq {y} z (a : z.1 = lift K φ' y.1) : z = formLift K e e' φ' y
```

## `coe_formLift`

> If φ is an arrow e → e' from S to T, then for every form y of type e on S, `formLift` of φ
> and y equals, as a function, the theta lift `Space.lift` of y.

**Lemma**

For any parameter $y$, $\mathord{\text{formLift}}\left(K, e, e', \varphi, y\right)$ equals $\mathord{\text{lift}}\left(K, \varphi, y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{formLift}}\left(K, e, e', \varphi, y\right) = \mathord{\text{lift}}\left(K, \varphi, y\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma coe_formLift y : formLift K e e' φ y = lift K φ y
```

## `formRep_formLift`

> If φ is an arrow e → e', then for k, k' in the finite groups of S, T and a form y of type e,
> the right translate by k' of L_φ y equals L_{ω(k,k')φ} applied to the translate of y by k.

**Lemma**

For any parameter $k$, $k'$, $y$, $\mathord{\text{T.formRep}}\left(\mathord{\text{\_}}, k', \mathord{\text{formLift}}\left(K, e, \mathord{\text{\_}}, \varphi, y\right)\right)$ equals $\mathord{\text{formLift}}\left(K, e, e', \mathord{\text{K.ω}}\left(\left(\left(1, k\right), 1, k'\right), \varphi\right), \mathord{\text{S.formRep}}\left(e, k, y\right)\right)$.

$$
\begin{gathered}
\forall\, k, k', y, \\
\mathord{\text{T.formRep}}\left(\mathord{\text{\_}}, k', \mathord{\text{formLift}}\left(K, e, \mathord{\text{\_}}, \varphi, y\right)\right) = \mathord{\text{formLift}}\left(K, e, e', \mathord{\text{K.ω}}\left(\left(\left(1, k\right), 1, k'\right), \varphi\right), \mathord{\text{S.formRep}}\left(e, k, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma formRep_formLift k k' y : T.formRep _ k' (formLift K e _ φ y) =
  formLift K e e' (K.ω ((1, k), 1, k') φ) (S.formRep e k y)
```

## `formRep_formLift_of_eq_smul`

**Lemma**

For any parameter $k$, $k'$, complex number $c$, parameter $y$, assuming $\mathord{\text{K.ω}}\left(\left(\left(1, k\right), 1, k'\right), \varphi\right)$ equals $c \cdot \mathord{\text{φ'}}$ (denoted by $H$), $\mathord{\text{T.formRep}}\left(\mathord{\text{\_}}, k', \mathord{\text{formLift}}\left(K, e, \mathord{\text{\_}}, \varphi, y\right)\right)$ equals $c \cdot \mathord{\text{formLift}}\left(K, e, e', \mathord{\text{φ'}}, \mathord{\text{S.formRep}}\left(e, k, y\right)\right)$.

$$
\begin{gathered}
\forall\, k, k',\; c\in \mathbb{C},\; H : \mathord{\text{K.ω}}\left(\left(\left(1, k\right), 1, k'\right), \varphi\right) = c \cdot \mathord{\text{φ'}},\; y, \\
\mathord{\text{T.formRep}}\left(\mathord{\text{\_}}, k', \mathord{\text{formLift}}\left(K, e, \mathord{\text{\_}}, \varphi, y\right)\right) = c \cdot \mathord{\text{formLift}}\left(K, e, e', \mathord{\text{φ'}}, \mathord{\text{S.formRep}}\left(e, k, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma formRep_formLift_of_eq_smul {k k'} {c : ℂ} (H : K.ω ((1, k), 1, k') φ = c • φ') y :
  T.formRep _ k' (formLift K e _ φ y) =
  c • formLift K e e' φ' (S.formRep e k y)
```

## `integral_mul_formLift_swap`

> Lift and descent are transposes: if φ is an arrow e → e' and, for the swapped pair, an arrow
> ε' → ε, then ∫_{[T]} z·L_φ y = ∫_{[S]} y·D_φ z for forms y of type e and z of type ε'.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 80)**

```lean
lemma integral_mul_formLift_swap y z : ∫ g, z g * formLift K e e' φ y g ∂T.quotMeasure = ∫ g,
  y g * formLift K.swap ε' ε φ z g ∂S.quotMeasure :=
  by simp [coe_formLift, K.integral_lift_eq_integral_descent, h _, h' _, *]
```

## `inner_formLift_adjoint`

> If φ is an arrow e → e' and, for the swapped pair, an arrow between the conjugate types,
> then ⟨x, L_φ y⟩ = ⟨conj(D_φ conj(x)), y⟩: the adjoint of the lift is the conjugate of the
> descent.

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 87)**

```lean
lemma inner_formLift_adjoint b b' x y : ⟪formLift K e e' φ y, x⟫_ℂ = ⟪y,
  conjForm b' (formLift K.swap ε' ε φ (conjForm b x))⟫_ℂ := star_inj.1 (by simp [inner, petersson,
  ← integral_conj, mul_comm, ← h.integral_mul_formLift_swap h'])
```

## Lean context

```lean
noncomputable section

open ComplexConjugate Space InnerProductSpace Submodule LinearMap

variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {s t X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] [CompleteSpace X] {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T)
  (e e') {φ φ'}

variable {K e e'}

namespace IsArrow

variable (h : IsArrow K e e' φ) {ε ε'} (h' : IsArrow K.swap ε' ε φ)

include h

attribute [irreducible] formLift

include h'
```
