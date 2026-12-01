# Mathematical notes on `BumpConvolution.lean`

Source file `src/Lib/DiscreteSeries/CuspKernel/BumpConvolution.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of real and complex analysis (textbook or folklore).
> 
> Part of: Schur orthogonality; coefficients of integrable discrete series are cusp forms (known
> result; see Lib.DiscreteSeries.CuspKernel.CircleMean).
> 
> This file: Convolution with compactly supported smooth functions is smooth; derivatives fall on the
> bump.

## `Bumps`

> The complex subspace of smooth complex functions on U(diag ε) that have compact support.

**Abbreviation**

define $\mathord{\text{Bumps}}$ as $\left\langle \left\langle \left\langle \left\{ \beta \;\middle|\; \mathord{\text{HasCompactSupport}}\left(\mathord{\text{β.1}}\right) \right\}, \mathord{\text{.add}} \right\rangle, \mathord{\text{.zero}} \right\rangle, \mathord{\text{\_}} \mapsto \mathord{\text{.smul\_left}} \right\rangle$ with values of type $\mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{SmoothU}}\left(\varepsilon, \mathbb{C}\right)\right)$.

$$
\mathord{\text{Bumps}} = \left\langle \left\langle \left\langle \left\{ \beta \;\middle|\; \mathord{\text{HasCompactSupport}}\left(\mathord{\text{β.1}}\right) \right\}, \mathord{\text{.add}} \right\rangle, \mathord{\text{.zero}} \right\rangle, \mathord{\text{\_}} \mapsto \mathord{\text{.smul\_left}} \right\rangle
$$

**Lean declaration (line 19)**

```lean
abbrev Bumps : Submodule ℂ (SmoothU ε ℂ) :=
  ⟨⟨⟨{β | HasCompactSupport β.1}, .add⟩, .zero⟩, fun _ ↦ .smul_left⟩
```

## `bumpDeriv`

> The gl_n(ℂ)-module of compactly supported smooth complex functions on U(diag ε) under right
> derivatives, a submodule of `rightDeriv`.

**Definition**

define $\mathord{\text{bumpDeriv}}$ as $\mathord{\text{rightDeriv}}\,\ldots.\mathord{\text{restrictTo}}\left(\mathord{\text{Bumps}}\left(\varepsilon\right), \mathord{\text{\_}}, f \mapsto \left(\mathord{\text{.intro}}\left(\mathord{\cdot}, \mathord{\text{\_}}, h \mapsto \mathord{\text{rightDeriv\_comp\_clm}}\left(\left(f := f\right), 0, \mathord{\text{notMem\_tsupport\_iff\_eventuallyEq.1}}\left(h\right)\right).\mathord{\text{eq\_of\_nhds}}\right)\right)\right)$.

$$
\mathord{\text{bumpDeriv}} = \mathord{\text{rightDeriv}}\,\ldots.\mathord{\text{restrictTo}}\left(\mathord{\text{Bumps}}\left(\varepsilon\right), \mathord{\text{\_}}, f \mapsto \left(\mathord{\text{.intro}}\left(\mathord{\cdot}, \mathord{\text{\_}}, h \mapsto \mathord{\text{rightDeriv\_comp\_clm}}\left(\left(f := f\right), 0, \mathord{\text{notMem\_tsupport\_iff\_eventuallyEq.1}}\left(h\right)\right).\mathord{\text{eq\_of\_nhds}}\right)\right)\right)
$$

**Lean declaration (line 26)**

```lean
def bumpDeriv := (rightDeriv ..).restrictTo (Bumps ε) fun _ f ↦ (.intro · fun _ h ↦
  (rightDeriv_comp_clm (f := f) 0 (notMem_tsupport_iff_eventuallyEq.1 h)).eq_of_nhds)
```

## `integrable_bump_inv_smul`

**Lemma**

$\mathord{\text{Integrable}}\left(y \mapsto \mathord{\text{α.1.1}}\left(y^{-1}\right) \cdot F\left(y\right)\right)$ holds.

$$
\mathord{\text{Integrable}}\left(y \mapsto \mathord{\text{α.1.1}}\left(y^{-1}\right) \cdot F\left(y\right)\right)
$$

**Lean declaration (line 31)**

```lean
lemma integrable_bump_inv_smul : Integrable fun y ↦ α.1.1 y⁻¹ • F y
```

## `smear`

> For continuous F : U(diag ε) → E, the linear map sending a compactly supported smooth α to
> the function g ↦ ∫ α(y⁻¹)F(gy) dy.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 36)**

```lean
@[simps] def smear : Bumps ε →ₗ[ℂ] USign ε → E := by
  use! fun α g ↦ ∫ y, α.1.1 y⁻¹ • F (g * y) <;> simp [add_smul, integral_add, mul_smul,
    fun g ↦ (integrable_bump_inv_smul (F <| g * ·) ·), integral_smul, funext_iff]
```

## `hasDerivAt_smear`

> Derivatives of a convolution fall on the test function: if a curve γ in U(diag ε) has γ'(t)
> = γ(t)X, then `smear` α along γ has derivative at t the value at γ(t) of
> `smear` (Xα), Xα the right derivative.

**Lemma**

For any parameter of type $\mathbb{R} \to \mathord{\text{USign}}\left(\varepsilon\right)$ $\gamma$, parameter $t$, $X$, parameter of type $\mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), \gamma\left(t\right).1 \cdot X, t\right)$ $h$, $\mathord{\text{HasDerivAt}}\left(\left(\mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \alpha\right) \mathbin{<\!|} \gamma\left(\mathord{\cdot}\right)\right), \mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \mathord{\text{bumpDeriv}}\left(X, \alpha\right), \gamma\left(t\right)\right), t\right)$ holds.

$$
\begin{gathered}
\forall\, \gamma : \mathbb{R} \to \mathord{\text{USign}}\left(\varepsilon\right),\; t, X,\; h : \mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), \gamma\left(t\right).1 \cdot X, t\right), \\
\mathord{\text{HasDerivAt}}\left(\left(\mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \alpha\right) \mathbin{<\!|} \gamma\left(\mathord{\cdot}\right)\right), \mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \mathord{\text{bumpDeriv}}\left(X, \alpha\right), \gamma\left(t\right)\right), t\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma hasDerivAt_smear {γ : ℝ → USign ε} {t X} (h : HasDerivAt (γ · |>.1.1) ((γ t).1 * X) t) :
    HasDerivAt (smear F hF α <| γ ·) (smear F hF (bumpDeriv X α) (γ t)) t
```

## `rightDeriv_smear`

**Lemma**

For any parameter $\alpha$, $f$, parameter $X$, assuming $\mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \alpha\right)$ equals $\mathord{\text{f.1}}$ (denoted by $e$), $\mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \mathord{\text{bumpDeriv}}\left(X, \alpha\right)\right)$ equals $\mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1$.

$$
\begin{gathered}
\forall\, \alpha, f,\; e : \mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \alpha\right) = \mathord{\text{f.1}},\; X, \\
\mathord{\text{smear}}\left(F, \mathord{\text{hF}}, \mathord{\text{bumpDeriv}}\left(X, \alpha\right)\right) = \mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma rightDeriv_smear {α f} (e : smear F hF α = f.1) X : smear F hF (bumpDeriv X α) =
  (rightDeriv ε E X f).1
```

## Lean context

```lean
noncomputable section

open MeasureTheory ContinuousLinearMap Set Matrix Norms.L2Operator

variable {n} [Fintype n] (ε : n → _) {E} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {ε} (F : USign ε → E) (α : Bumps ε) (hF : Continuous F := by fun_prop)

include hF
```
