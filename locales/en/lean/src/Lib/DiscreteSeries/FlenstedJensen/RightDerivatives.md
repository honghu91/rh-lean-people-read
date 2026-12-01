# Mathematical notes on `RightDerivatives.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series (known
> result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> This file: Smooth functions on U(p,q) as gl_n-module by right derivatives; chain rule.

## `SmoothMat`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 21)**

```lean
def SmoothMat : Submodule ℂ (Matrix n n ℂ → E) := by
  use! {f | ContDiff ℝ ∞ f}, (·.out.add), contDiff_const (n := ∞); simp; fun_prop
```

## `SmoothMat.differentiable`

**Lemma**

For any parameter of type $\mathord{\text{SmoothMat}}\left(n, E\right)$ $f$, $\mathord{\text{Differentiable}}\left(\mathbb{R}, \mathord{\text{f.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, f : \mathord{\text{SmoothMat}}\left(n, E\right), \\
\mathord{\text{Differentiable}}\left(\mathbb{R}, \mathord{\text{f.1}}\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma SmoothMat.differentiable (f : SmoothMat n E) : Differentiable ℝ f.1
```

## `expU_zero`

**Lemma**

$\mathord{\text{expU}}\left(0\right)$ equals $\left(1 : U\left(J\right)\right)$.

$$
\mathord{\text{expU}}\left(0\right) = \left(1 : U\left(J\right)\right)
$$

**Lean declaration (line 29)**

```lean
@[simp] lemma expU_zero : expU 0 = (1 : U J)
```

## `U.continuous_mat`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\left(\mathord{\cdot}.1.1 : U\left(J\right) \to \mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\left(\mathord{\cdot}.1.1 : U\left(J\right) \to \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 31)**

```lean
@[fun_prop] lemma U.continuous_mat : Continuous (·.1.1 : U J → _)
```

## `continuous_expU`

**Lemma**

assuming an instance of $\mathord{\text{IsHermInvolution}}\left(J\right)$ is available, $\mathord{\text{Continuous}}\left(\mathord{\text{expU}}\left(\left(J := J\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsHermInvolution}}\left(J\right)\right], \\
\mathord{\text{Continuous}}\left(\mathord{\text{expU}}\left(\left(J := J\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
@[fun_prop] lemma continuous_expU [IsHermInvolution J] : Continuous (expU (J := J))
```

## `hasDerivAt_expU`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 36)**

```lean
lemma hasDerivAt_expU (Y : unitaryLie J) g t : let γ (t : ℝ) := (g * expU (t • Y)).1.1
        HasDerivAt γ (γ t * Y) t := by simp [mul_assoc, (hasDerivAt_exp_smul_const ..).const_mul]
```

## `SmoothU`

> The space of smooth E-valued functions on U(J) for J=diag(ε), ε a vector of signs.

**Abbreviation**

define $\mathord{\text{SmoothU}}$ as $\left(\mathord{\text{.funLeft}}\left(\mathbb{C}, E, \left(\left(\mathord{\cdot}.1.1 : \mathord{\text{USign}}\left(\varepsilon\right) \to \mathord{\text{\_}}\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{SmoothMat}}\,\ldots.\mathord{\text{subtype}}\right)\right).\mathord{\text{range}}$.

$$
\mathord{\text{SmoothU}} = \left(\mathord{\text{.funLeft}}\left(\mathbb{C}, E, \left(\left(\mathord{\cdot}.1.1 : \mathord{\text{USign}}\left(\varepsilon\right) \to \mathord{\text{\_}}\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{SmoothMat}}\,\ldots.\mathord{\text{subtype}}\right)\right).\mathord{\text{range}}
$$

**Lean declaration (line 43)**

```lean
abbrev SmoothU := (.funLeft ℂ E (·.1.1 : USign ε → _) ∘ₗ (SmoothMat ..).subtype).range
```

## `GlModule.onRange`

> For a linear map ι whose kernel is stable under ρ, a gl_n(ℂ)-module structure on the range
> of ι, together with the proof that ι is equivariant.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 50)**

```lean
@[irreducible] def GlModule.onRange {N} [AddCommGroup N] [Module ℂ N] (ι : M →ₗ[ℂ] N) (h : ∀ X x, ι
  x = 0 → ι (ρ X x) = 0) : {σ : GlModule n _ // ∀ X x, σ X (ι.rangeRestrict x) = ι.rangeRestrict (ρ
  X x)} := by use! fun X ↦
  ι.quotKerEquivRange.conj (ι.ker.mapQ _ _ (h X)) <;> aesop (add simp [map_bracket,
  DFunLike.ext_iff, LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image])
```

## `unitaryLiePart`

> For signs ε, J = diag(ε) and a complex matrix X, the element ½(X − J⁻¹X*J) of the Lie
> algebra of U(J).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 58)**

```lean
def unitaryLiePart : unitaryLie (signMatrix ε) := ⟨(2⁻¹ : ℝ) • (X - (signMatrix ε)⁻¹ * Xᴴ *
  signMatrix ε), by simp [unitaryLie, isHermitian.inv.eq, isHermitian.eq]⟩
```

## `eq_unitaryLiePart_add_I_smul`

**Lemma**

For any parameter $X$, $X$ equals $\mathord{\text{unitaryLiePart}}\left(\varepsilon, X\right) + I \cdot \mathord{\text{unitaryLiePart}}\left(\varepsilon, -I \cdot X\right)$.

$$
\begin{gathered}
\forall\, X, \\
X = \mathord{\text{unitaryLiePart}}\left(\varepsilon, X\right) + I \cdot \mathord{\text{unitaryLiePart}}\left(\varepsilon, -I \cdot X\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma eq_unitaryLiePart_add_I_smul X : X =
  unitaryLiePart ε X + I • unitaryLiePart ε (-I • X)
```

## `rightDerivMat`

> The gl_n(ℂ)-module of smooth E-valued functions on all matrices: Y in the Lie algebra of
> U(diag ε) differentiates along the field x ↦ xY, extended complex linearly.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 66)**

```lean
def rightDerivMat : GlModule n (SmoothMat n E) := let r X : End ℂ (SmoothMat n E) := (by
    use! fun f ↦ ⟨_, (contDiff_infty_iff_fderiv.1 f.2).2.clm_apply ((mul ℝ _).flip
    (unitaryLiePart ε X).1).contDiff⟩ <;> aesop (add simp [fderiv_add, fderiv_const_smul,
      (SmoothMat.differentiable _ _)])); by
    refine ⟨⟨⟨fun X ↦ r X + I • r (-I • X), ?_⟩, fun ⟨_, _⟩ ↦ ?_⟩, fun _ _ ↦ .trans ?_ (lie_def ..)⟩
    all_goals intros; ext f; simp +decide [r, lieBracket, -flip_apply, ← fderiv_apply_lieBracket
      (contDiffAt (n := ∞) f.2)]; simp [unitaryLiePart, mk_eq_add_mul_I, add_smul, smul_sub,
      mul_smul, smul_smul I, @smul_comm ℂ]; module
```

## `rightDeriv`

> The gl_n(ℂ)-module of smooth E-valued functions on U(diag ε) under complexified right
> derivatives.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 77)**

```lean
def rightDeriv : GlModule n (SmoothU ε E) := ((rightDerivMat ε E).onRange _ fun X f h ↦
  funext fun g ↦ by have k Y := ((SmoothMat.differentiable f _).hasFDerivAt.comp_hasDerivAt _
  (hasDerivAt_expU Y g 0)).deriv.symm.trans congr(deriv ($h ∘ _) _); simp_all [rightDerivMat]).1
```

## `SmoothU.continuous`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 83)**

```lean
@[fun_prop] lemma SmoothU.continuous : ∀ f : SmoothU ε E, Continuous f.1
  | ⟨_, F, rfl⟩ => (SmoothMat.differentiable F).continuous.comp continuous_mat
```

## `hasDerivAt_curve`

> Chain rule along a curve γ in U(J): if γ'(t) = γ(t)X, then for smooth f the derivative of f
> ∘ γ at t is the right derivative of f along X at γ(t).

**Lemma**

For any parameter $f$, parameter of type $\mathbb{R} \to \mathord{\text{USign}}\left(\varepsilon\right)$ $\gamma$, parameter $t$, parameter of type $\mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), \gamma\left(t\right).1 \cdot X, t\right)$ $h$, $\mathord{\text{HasDerivAt}}\left(\left(\mathord{\text{f.1}} \mathbin{<\!|} \gamma\left(\mathord{\cdot}\right)\right), \mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1\left(\gamma\left(t\right)\right), t\right)$ holds.

$$
\begin{gathered}
\forall\, f,\; \gamma : \mathbb{R} \to \mathord{\text{USign}}\left(\varepsilon\right),\; t,\; h : \mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right), \gamma\left(t\right).1 \cdot X, t\right), \\
\mathord{\text{HasDerivAt}}\left(\left(\mathord{\text{f.1}} \mathbin{<\!|} \gamma\left(\mathord{\cdot}\right)\right), \mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1\left(\gamma\left(t\right)\right), t\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma hasDerivAt_curve f {γ : ℝ → USign ε} {t} (h : HasDerivAt (γ · |>.1.1) ((γ t).1 * X) t) :
    HasDerivAt (f.1 <| γ ·) ((rightDeriv ε E X f).1 (γ t)) t
```

## `hasDerivAt_rightDeriv_expU`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 95)**

```lean
lemma hasDerivAt_rightDeriv_expU f g Y t : let γ (t : ℝ) := g * expU (t • Y)
  HasDerivAt (f.1 <| γ ·) ((rightDeriv ε E Y f).1 (γ t)) t :=
  hasDerivAt_curve f (hasDerivAt_expU ..)
```

## `rightDeriv_eq_fderiv`

**Lemma**

For any parameter $f$, $F$, $g$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}}$ $D$, parameter of type $\mathord{\text{HasFDerivAt}}\left(F, D, \mathord{\text{g.1.1}}\right)$ $\mathord{\text{hF}}$, parameter $X$, assuming For any parameter $g$, $F\left(\mathord{\text{g.1.1}}\right)$ equals $\mathord{\text{f.1}}\left(g\right)$ (denoted by $h$), $\mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1\left(g\right)$ equals $D\left(g \cdot X\right)$.

$$
\begin{gathered}
\forall\, f, F, g,\; D : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}},\; \mathord{\text{hF}} : \mathord{\text{HasFDerivAt}}\left(F, D, \mathord{\text{g.1.1}}\right),\; h : \forall\, g,\quad F\left(\mathord{\text{g.1.1}}\right) = \mathord{\text{f.1}}\left(g\right),\; X, \\
\mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1\left(g\right) = D\left(g \cdot X\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma rightDeriv_eq_fderiv {f F g} {D : _ →L[ℂ] _} (hF : HasFDerivAt F D g.1.1) (h : ∀ g, F g.1.1 =
  f.1 g) X : (rightDeriv ε E X f).1 g = D (g * X)
```

## `rightDeriv_comp_clm`

**Lemma**

For any parameter $f$, $f'$, $g$, parameter of type $E \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$ $L$, assuming $\mathord{\text{f'.1}}$ equals $\mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(g\right)\right]\left(L\right) \circ \mathord{\text{f.1}}$ (denoted by $h$), $\mathord{\text{rightDeriv}}\left(\varepsilon, \mathbb{C}, X, f'\right).1$ equals $\mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(g\right)\right]\left(L\right) \circ \mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1$.

$$
\begin{gathered}
\forall\, f, f', g,\; L : E \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\; h : \mathord{\text{f'.1}} = \mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(g\right)\right]\left(L\right) \circ \mathord{\text{f.1}}, \\
\mathord{\text{rightDeriv}}\left(\varepsilon, \mathbb{C}, X, f'\right).1 = \mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(g\right)\right]\left(L\right) \circ \mathord{\text{rightDeriv}}\left(\varepsilon, E, X, f\right).1
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma rightDeriv_comp_clm {f f' g} (L : E →L[ℂ] ℂ) (h : f'.1 =ᶠ[𝓝 g] L ∘ f.1) :
  (rightDeriv ε ℂ X f').1 =ᶠ[𝓝 g] L ∘ (rightDeriv ε E X f).1
```

## `one_le_cast_card`

**Lemma**

For any parameter $n$, assuming $n$ is a finite type and an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $\left(1 : \mathbb{R}\right)$ is less than or equal to $\mathord{\text{Fintype.card}}\left(n\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Nonempty}}\left(n\right)\right], \\
\left(1 : \mathbb{R}\right) \le \mathord{\text{Fintype.card}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma one_le_cast_card n [Fintype n] [Nonempty n] : (1 : ℝ) ≤
  Fintype.card n
```

## Lean context

```lean
noncomputable section

open Complex Matrix NormedSpace Topology U Norms.L2Operator VectorField ContDiff Ring Module

section

variable {n} [Fintype.{0} n] {ε : n → ℤˣ} {J X : Matrix n n ℂ} {E M : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [AddCommGroup M] [Module ℂ M] (ρ : GlModule n M)

variable (n E) in

open SmoothMat IsHermInvolution ContinuousLinearMap

variable (ε X E)

attribute [local simp] mul_add add_mul det_ne_zero mul_sub sub_mul mul_assoc

attribute [local instance] LieRing.ofAssociativeRing

variable {ε X E}
```
