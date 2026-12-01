# Mathematical notes on `Lift.lean`

Source file `src/Lib/Weil/DualPair/Lift.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: Moderate growth of theta kernels; lifts converge, are equivariant, adjoint to
> descents.

## `Space.lift`

> The theta lift from S with datum φ: the function h ↦ ∫_{[S]} θ(ω(g, h)φ) y(g) dg on the
> group of the second space.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 22)**

```lean
def Space.lift φ (y : _ → ℂ) h := ∫ g, K.θ (K.ω (g, h) φ) * y g ∂S.quotMeasure
```

## `Space.ModerateWeight`

> A continuous function M of moderate growth on the adelic group of S, and a continuous map j
> to that of T with ht(j g) ≤ C·ht(g) for some C.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 27)**

```lean
structure Space.ModerateWeight where
  (weightFn : C(G E s, ℂ)) (groupMap : C(G E s, G E t)) isModerate : S.IsModerate weightFn
  height_le : ∃ C, ∀ g, T.height (groupMap g) ≤ S.height g * C
```

## `lift_mul_right`

**Lemma**

For any parameter $h$, $k$, $\mathord{\text{lift}}\left(K, \varphi, y, h \cdot k\right)$ equals $\mathord{\text{lift}}\left(K, \mathord{\text{K.ω}}\left(\left(1, k\right), \varphi\right), y, h\right)$.

$$
\begin{gathered}
\forall\, h, k, \\
\mathord{\text{lift}}\left(K, \varphi, y, h \cdot k\right) = \mathord{\text{lift}}\left(K, \mathord{\text{K.ω}}\left(\left(1, k\right), \varphi\right), y, h\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma lift_mul_right h k : lift K φ y (h * k) = lift K (K.ω (1, k) φ) y h
```

## `swap`

> The theta kernel for (T, S) obtained from K by exchanging the two groups: the representation
> (h, g) ↦ ω(g, h) with the same functional θ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 41)**

```lean
@[simps] abbrev swap : ThetaKernel X T S :=
  ⟨K.ω.comp MulEquiv.prodComm.toMonoidHom, K.θ, by simp; fun_prop, by simp_all [K.4]⟩
```

## `theta_rat_mul`

**Lemma**

For any parameter $h$, For any parameter $\gamma$, if $\gamma$ belongs to $\mathord{\text{S.Γ}}$, then For any parameter $g$, $\mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(\gamma \cdot g, h\right), \varphi\right)\right)$ equals $\mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right)$.

$$
\begin{gathered}
\forall\, h, \\
\forall\, \gamma, \\
\gamma \in \mathord{\text{S.Γ}}\;\Longrightarrow \\
\forall\, g, \\
\mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(\gamma \cdot g, h\right), \varphi\right)\right) = \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma theta_rat_mul {h} : ∀ γ ∈ S.Γ, ∀ g, K.θ (K.ω (γ * g, h) φ) = K.θ (K.ω (g, h) φ)
```

## `isAutomorphic`

**Lemma**

For any parameter of type $\mathord{\text{OpenSubgroup}}\left(\mathord{\text{\_}}\right)$ $L$, parameter $h$, assuming For any parameter $k$, if $k$ belongs to $L$, then $\mathord{\text{K.ω}}\left(\left(\left(1, k\right), 1\right), \varphi\right)$ equals $\varphi$ (denoted by $a$), $\mathord{\text{S.IsAutomorphic}}\left(\left(\mathord{\text{K.θ}} \mathbin{<\!|} \mathord{\text{K.ω}}\left(\left\langle \mathord{\cdot}, h \right\rangle, \varphi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, L : \mathord{\text{OpenSubgroup}}\left(\mathord{\text{\_}}\right),\; a : \forall\, k,\quad k \in L \Longrightarrow \mathord{\text{K.ω}}\left(\left(\left(1, k\right), 1\right), \varphi\right) = \varphi,\; h, \\
\mathord{\text{S.IsAutomorphic}}\left(\left(\mathord{\text{K.θ}} \mathbin{<\!|} \mathord{\text{K.ω}}\left(\left\langle \mathord{\cdot}, h \right\rangle, \varphi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma isAutomorphic (L : OpenSubgroup _) (a : ∀ k ∈ L, K.ω ((1, k), 1) φ = φ) h : S.IsAutomorphic
  (K.θ <| K.ω ⟨·, h⟩ φ)
```

## `moderate_growth`

> Moderate growth of a theta kernel for S, T on a Banach space X: there are a real C and a
> natural number A with |θ(ω(g, h)φ)| ≤ C‖φ‖(ht(g)·ht(h))^A for all g, h and all φ in X.
> 
> Known result: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay.

**Lemma**

There exists parameter $C$, $A$ such that For any parameter $g$, $h$, $\varphi$, $\left\lVert \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right) \right\rVert$ is less than or equal to $C \cdot \left\lVert \varphi \right\rVert \cdot \left(\mathord{\text{S.height}}\left(g\right) \cdot \mathord{\text{T.height}}\left(h\right)\right)^{A}$.

$$
\exists\, C, A,\quad \forall\, g, h, \varphi,\quad \left\lVert \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right) \right\rVert \le C \cdot \left\lVert \varphi \right\rVert \cdot \left(\mathord{\text{S.height}}\left(g\right) \cdot \mathord{\text{T.height}}\left(h\right)\right)^{A}
$$

**Lean declaration (line 56)**

```lean
lemma moderate_growth : ∃ C A, ∀ g h φ, ‖K.θ (K.ω (g, h) φ)‖ ≤
  C * ‖φ‖ * (S.height g * T.height h) ^ A
```

## `isModerate`

**Lemma**

For any parameter $\varphi$, $h$, $\mathord{\text{S.IsModerate}}\left(\left(\mathord{\text{K.θ}} \mathbin{<\!|} \mathord{\text{K.ω}}\left(\left\langle \mathord{\cdot}, h \right\rangle, \varphi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi, h, \\
\mathord{\text{S.IsModerate}}\left(\left(\mathord{\text{K.θ}} \mathbin{<\!|} \mathord{\text{K.ω}}\left(\left\langle \mathord{\cdot}, h \right\rangle, \varphi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma isModerate φ h : S.IsModerate (K.θ <| K.ω ⟨·, h⟩ φ)
```

## `fixesLeft_lift`

**Lemma**

$\mathord{\text{T.Γ.FixesLeft}}\left(\mathord{\text{lift}}\left(K, \varphi, y\right)\right)$ holds.

$$
\mathord{\text{T.Γ.FixesLeft}}\left(\mathord{\text{lift}}\left(K, \varphi, y\right)\right)
$$

**Lean declaration (line 71)**

```lean
lemma fixesLeft_lift : T.Γ.FixesLeft (lift K φ y)
```

## `lift_equivariant`

**Lemma**

For any parameter of type $\mathord{\text{S.IsAutomorphic}}\left(y\right)$ $\mathord{\text{hy}}$, parameter $\varphi$, $k$, $l$, $h$, $\mathord{\text{lift}}\left(K, \varphi, y, h \cdot l\right)$ equals $\mathord{\text{lift}}\left(K, \mathord{\text{K.ω}}\left(\left(k, l\right), \varphi\right), \left(y \mathbin{<\!|} \mathord{\cdot} \cdot k\right), h\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : \mathord{\text{S.IsAutomorphic}}\left(y\right),\; \varphi, k, l, h, \\
\mathord{\text{lift}}\left(K, \varphi, y, h \cdot l\right) = \mathord{\text{lift}}\left(K, \mathord{\text{K.ω}}\left(\left(k, l\right), \varphi\right), \left(y \mathbin{<\!|} \mathord{\cdot} \cdot k\right), h\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma lift_equivariant (hy : S.IsAutomorphic y) φ k l h : lift K φ y (h * l) =
  lift K (K.ω (k, l) φ) (y <| · * k) h
```

## `lift_omega_left`

**Lemma**

For any parameter of type $\mathord{\text{S.IsAutomorphic}}\left(y\right)$ $\mathord{\text{hy}}$, parameter $k$, $\mathord{\text{lift}}\left(K, \mathord{\text{K.ω}}\left(\left(k, 1\right), \varphi\right), y\right)$ equals $\mathord{\text{lift}}\left(K, \varphi, \left(y \mathbin{<\!|} \mathord{\cdot} \cdot k^{-1}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : \mathord{\text{S.IsAutomorphic}}\left(y\right),\; k, \\
\mathord{\text{lift}}\left(K, \mathord{\text{K.ω}}\left(\left(k, 1\right), \varphi\right), y\right) = \mathord{\text{lift}}\left(K, \varphi, \left(y \mathbin{<\!|} \mathord{\cdot} \cdot k^{-1}\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma lift_omega_left (hy : S.IsAutomorphic y) k : lift K (K.ω (k, 1) φ) y =
  lift K φ (y <| · * k⁻¹)
```

## `exists_norm_theta_mul_le`

**Lemma**

There exists parameter $C$, $A$ such that For any parameter $\varphi$, $g$, $h$, $\left\lVert \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right) \cdot y\left(g\right) \right\rVert$ is less than or equal to $\mathord{\text{T.height}}\left(h\right)^{A} \cdot \left\lvert C \right\rvert \cdot \left\lVert \varphi \right\rVert$.

$$
\exists\, C, A,\quad \forall\, \varphi, g, h,\quad \left\lVert \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right) \cdot y\left(g\right) \right\rVert \le \mathord{\text{T.height}}\left(h\right)^{A} \cdot \left\lvert C \right\rvert \cdot \left\lVert \varphi \right\rVert
$$

**Lean declaration (line 84)**

```lean
lemma exists_norm_theta_mul_le : ∃ C A, ∀ φ g h, ‖K.θ (K.ω (g, h) φ) * y g‖ ≤
  T.height h ^ A * |C| * ‖φ‖
```

## `integrable_theta_mul`

**Lemma**

For any parameter $\varphi$, $h$, $\mathord{\text{Integrable}}\left(g \mapsto \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right) \cdot y\left(g\right), \mathord{\text{S.quotMeasure}}\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi, h, \\
\mathord{\text{Integrable}}\left(g \mapsto \mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(g, h\right), \varphi\right)\right) \cdot y\left(g\right), \mathord{\text{S.quotMeasure}}\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma integrable_theta_mul φ h : Integrable (fun g ↦ K.θ (K.ω (g, h) φ) * y g) S.quotMeasure
```

## `liftBilin`

> The theta lift (φ, y) ↦ `Space.lift` K φ y as a ℂ-bilinear map from X and rapidly
> decaying automorphic functions for S to functions on the group of T.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 93)**

```lean
def liftBilin : X →ₗ[ℂ] S.rapidFunctions.1 →ₗ[ℂ] G E t → ℂ := by
  refine' .mk₂ ℂ (lift K · ·) .. <;> simp [add_mul, funext_iff, mul_add, integral_add,
    integrable_theta_mul]
  ac_nf; simp
```

## `exists_clm_lift`

> For y automorphic of rapid decay for S and each h in the group of T, the value at h of the
> theta lift of y is a continuous linear functional of the datum φ.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \to X \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$ $L$ such that For any parameter $\varphi$, $h$, $\mathord{\text{lift}}\left(K, \varphi, y, h\right)$ equals $L\left(h, \varphi\right)$.

$$
\exists\, L : \mathord{\text{\_}} \to X \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\quad \forall\, \varphi, h,\quad \mathord{\text{lift}}\left(K, \varphi, y, h\right) = L\left(h, \varphi\right)
$$

**Lean declaration (line 100)**

```lean
lemma exists_clm_lift : ∃ L : _ → X →L[ℂ] ℂ, ∀ φ h, lift K φ y h = L h φ
```

## `integrable_prod_weightFn`

> Let y and F be automorphic of rapid decay for S and U, and w = (M, j) a `Space.ModerateWeight`
> from U to T. Then (u, g) ↦ M(u)F(u)θ(ω(g, j u)φ)y(g) is integrable for the product of the
> quotient measures.

**Lemma**

For any parameter $m$, parameter $u$, $F$, parameter of type $\mathord{\text{Space}}\left(E, m, u\right)$ $U$, parameter of type $\mathord{\text{U.ModerateWeight}}\left(T\right)$ $w$, parameter $\varphi$, assuming $m$ is a finite type and $F$ belongs to $\mathord{\text{U.rapidFunctions}}$ (denoted by $r$), $\mathord{\text{Integrable}}\left(p \mapsto \left(\Uparrow \mathord{\text{w.weightFn}} \cdot F\right)\left(\mathord{\text{p.1}}\right) \cdot \left(\mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(\mathord{\text{p.2}}, \mathord{\text{w.groupMap}}\left(\mathord{\text{p.1}}\right)\right), \varphi\right)\right) \cdot y\left(\mathord{\text{p.2}}\right)\right), \mathord{\text{U.quotMeasure.prod}}\left(\mathord{\text{S.quotMeasure}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; u, F,\; U : \mathord{\text{Space}}\left(E, m, u\right),\; w : \mathord{\text{U.ModerateWeight}}\left(T\right),\; r : F \in \mathord{\text{U.rapidFunctions}},\; \varphi, \\
\mathord{\text{Integrable}}\left(p \mapsto \left(\Uparrow \mathord{\text{w.weightFn}} \cdot F\right)\left(\mathord{\text{p.1}}\right) \cdot \left(\mathord{\text{K.θ}}\left(\mathord{\text{K.ω}}\left(\left(\mathord{\text{p.2}}, \mathord{\text{w.groupMap}}\left(\mathord{\text{p.1}}\right)\right), \varphi\right)\right) \cdot y\left(\mathord{\text{p.2}}\right)\right), \mathord{\text{U.quotMeasure.prod}}\left(\mathord{\text{S.quotMeasure}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma integrable_prod_weightFn {m} [Fintype m] {u F} {U : Space E m u} (w : U.ModerateWeight T) (r :
  F ∈ U.rapidFunctions) φ : Integrable (fun p ↦ (⇑w.weightFn * F) p.1 *
  (K.θ ((K.ω (p.2, w.groupMap p.1)) φ) * y p.2)) (U.quotMeasure.prod S.quotMeasure)
```

## `integral_lift_eq_integral_descent`

> The theta lifts in the two directions are transposes: for y, y' automorphic of rapid decay
> for S, T, ∫_{[T]} y'·(lift of y by φ) = ∫_{[S]} y·(lift of y' by φ along the swapped
> kernel).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 117)**

```lean
lemma integral_lift_eq_integral_descent (hr' : y' ∈ T.rapidFunctions) :
    ∫ h, y' h * lift K φ y h ∂T.quotMeasure = ∫ g, y g * lift K.swap φ y' g ∂S.quotMeasure := by
  simp; rw [integral_integral_swap]; ac_rfl
  simpa using! K.integrable_prod_weightFn hr ⟨1, .id _, ⟨1, 0, by simp⟩, 1, by simp⟩ hr' φ
```

## Lean context

```lean
noncomputable section

attribute [-instance] Prod.isMulCommutative CommMonoid.toCommSemigroup

open MeasureTheory Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type _} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {S : Space E n s}
  {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ} (K : ThetaKernel X S T)
  (hr : y ∈ S.rapidFunctions)

variable (S T) in

attribute [local simp] lift mul_pow rep_apply_apply le_of_lt

attribute [local simp ←] integral_const_mul mul_assoc

omit [CompleteSpace X] in

namespace ThetaKernel

omit [CompleteSpace X] in

omit [CompleteSpace X] in

section

omit [CompleteSpace X]

end

include hr
```
