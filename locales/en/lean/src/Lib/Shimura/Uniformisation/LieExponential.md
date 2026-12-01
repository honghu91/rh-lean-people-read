# Mathematical notes on `LieExponential.lean`

Source file `src/Lib/Shimura/Uniformisation/LieExponential.lean`

Declarations identified: 51.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Theta functions on complex tori, Riemann form, semicharacters, Heisenberg translations,
> basic API. Exponential map of a compact commutative complex Lie group has lattice kernel.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulCommClass}}\left(\mathbb{C}, \mathbb{R}, \mathbb{C}\right)$.

$$
\mathord{\text{SMulCommClass}}\left(\mathbb{C}, \mathbb{R}, \mathbb{C}\right)
$$

**Lean declaration (line 18)**

```lean
instance : SMulCommClass ℂ ℝ ℂ
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousAdd}}\left(\mathbb{C}\right)$.

$$
\mathord{\text{ContinuousAdd}}\left(\mathbb{C}\right)
$$

**Lean declaration (line 20)**

```lean
instance : ContinuousAdd ℂ
```

## `coe_fourierChar_eq_exp`

> The standard additive character of the reals, as a complex exponential.

**Lemma**

For any parameter $t$, $\mathord{\text{𝐞}}\left(t\right)$ equals $\mathord{\text{exp}}\left(2 \cdot \pi \cdot I \cdot t\right)$.

$$
\begin{gathered}
\forall\, t, \\
\mathord{\text{𝐞}}\left(t\right) = \mathord{\text{exp}}\left(2 \cdot \pi \cdot I \cdot t\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma coe_fourierChar_eq_exp t : 𝐞 t = exp (2 * π * I * t)
```

## `FinComplexSpace`

> A finite-dimensional complex normed space.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 27)**

```lean
class FinComplexSpace V extends NormedAddCommGroup V, NormedSpace ℂ V, Module.Finite ℂ V
```

## `Instance 3`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 31)**

```lean
instance : FinComplexSpace ℂ where
```

## `Instance 4`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 33)**

```lean
instance {ι V} [Fintype ι] [FinComplexSpace V] : FinComplexSpace (ι → V) where
```

## `RealComplexForm`

> The continuous complex-valued forms B(u, v) on V that are real-linear in u and
> complex-linear in v.

**Abbreviation**

Given parameter $V$, an instance of $\mathord{\text{FinComplexSpace}}\left(V\right)$ is available, define $\mathord{\text{RealComplexForm}}\left(V\right)$ as $V \mathbin{\text{→L}_{\mathbb{R}}} V \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$.

$$
\mathord{\text{RealComplexForm}}\left(V\right) = V \mathbin{\text{→L}_{\mathbb{R}}} V \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}
$$

**Lean declaration (line 37)**

```lean
abbrev RealComplexForm V [FinComplexSpace V] := V →L[ℝ] V →L[ℂ] ℂ
```

## `Instance 5`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 41)**

```lean
instance : FinComplexSpace (V × V') where
```

## `abbrev`

> A lattice of full rank.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 44)**

```lean
class abbrev IsFullRankLattice := DiscreteTopology L, IsZLattice ℝ L
```

## `LatticeForm`

> The type `RealComplexForm` V of forms on V, tagged with a subgroup L of V (the lattice) that
> `RealComplexForm.thetaSpace` and `RealComplexForm.dualLattice` read from the type; no condition is
> imposed.

**Abbreviation**

Given parameter of type $\mathord{\text{Submodule}}\left(\mathbb{Z}, V\right)$ $\mathord{\text{\_}}$, define $\mathord{\text{LatticeForm}}\left(\mathord{\text{\_}}\right)$ as $\mathord{\text{RealComplexForm}}\left(V\right)$.

$$
\mathord{\text{LatticeForm}}\left(\mathord{\text{\_}}\right) = \mathord{\text{RealComplexForm}}\left(V\right)
$$

**Lean declaration (line 51)**

```lean
abbrev LatticeForm (_ : Submodule ℤ V) := RealComplexForm V
```

## `RealComplexForm.pullForm`

> The pull-back (u, v) ↦ B(φu, φv) of B along a continuous complex-linear map φ from V' to V.

**Definition**

define $\mathord{\text{RealComplexForm.pullForm}}$ as $\mathord{\text{φ.precomp}}\left(\mathbb{C}\right).\mathord{\text{restrictScalars}}\left(\mathbb{R}\right) \circ L\left(B\right) \circ L\left(\mathord{\text{φ.restrictScalars}}, \mathbb{R}\right)$.

$$
\mathord{\text{RealComplexForm.pullForm}} = \mathord{\text{φ.precomp}}\left(\mathbb{C}\right).\mathord{\text{restrictScalars}}\left(\mathbb{R}\right) \circ L\left(B\right) \circ L\left(\mathord{\text{φ.restrictScalars}}, \mathbb{R}\right)
$$

**Lean declaration (line 54)**

```lean
@[simps! apply_apply] def RealComplexForm.pullForm :=
  (φ.precomp ℂ).restrictScalars ℝ ∘L B ∘L φ.restrictScalars ℝ
```

## `RealComplexForm.thetaSpace`

> The complex vector space of entire functions f on V with f(z + l) = χ(l)·exp(B(l, z) + B(l,
> l)/2)·f(z) for all l in L and all z.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 59)**

```lean
def RealComplexForm.thetaSpace (B : LatticeForm L) :=
  ofLinearComb (R := ℂ) {f | Differentiable ℂ f ∧ ∀ l ∈ L, ∀ z, f (z +
  l) = χ l * (B l z + B l l / 2).exp * f z} ⟨0, by simp⟩ (by simp +contextual [field]; fun_prop)
```

## `RealComplexForm.riemannForm`

> The Riemann form of B: the real bilinear form (u, v) ↦ Im(B(u, v) − B(v, u))/(2π) on V, as
> an additive map in B.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 65)**

```lean
def RealComplexForm.riemannForm : RealComplexForm V →+ LinearMap.BilinForm ℝ V := .mk' (fun B ↦ by
  apply mk₂ ℝ fun u v ↦ (B u v - B v u).im / (2 * π) <;> simp <;> grind) (by simp [ext_iff₂]; grind)
```

## `RealComplexForm.riemannPhase`

> The complex number exp(2πi E(u, v)) of modulus one, where E is the Riemann form
> `RealComplexForm.riemannForm` of B.

**Abbreviation**

define $\mathord{\text{RealComplexForm.riemannPhase}}$ as $\mathord{\text{𝐞}}\left(\mathord{\text{B.riemannForm}}\left(u, v\right)\right)$ with values of type $\mathbb{C}$.

$$
\mathord{\text{RealComplexForm.riemannPhase}} = \mathord{\text{𝐞}}\left(\mathord{\text{B.riemannForm}}\left(u, v\right)\right)
$$

**Lean declaration (line 70)**

```lean
abbrev RealComplexForm.riemannPhase : ℂ := 𝐞 (B.riemannForm u v)
```

## `riemannForm_def`

**Lemma**

$\mathord{\text{B.riemannForm}}\left(u, v\right)$ equals $\frac{\left(B\left(u, v\right) - B\left(v, u\right)\right).\mathord{\text{im}}}{2 \cdot \pi}$.

$$
\mathord{\text{B.riemannForm}}\left(u, v\right) = \frac{\left(B\left(u, v\right) - B\left(v, u\right)\right).\mathord{\text{im}}}{2 \cdot \pi}
$$

**Lean declaration (line 72)**

```lean
lemma riemannForm_def : B.riemannForm u v = (B u v - B v u).im / (2 * π)
```

## `IsAppellHumbert`

> Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and χ(l + m) =
> χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 76)**

```lean
@[mk_iff] class IsAppellHumbert (B : LatticeForm L) (χ : V → ℂ) where
  re_symm u v : (B u v).re = (B v u).re
  norm_eq_one : ∀ l ∈ L, ‖χ l‖ = 1
  semicharacter : ∀ᵉ (l ∈ L) (m ∈ L), χ (l + m) = χ l * χ m * exp (π * I * B.riemannForm m l)
```

## `IsPosRiemann`

> The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 82)**

```lean
@[mk_iff pr_iff] class IsPosRiemann where riemannForm_pos : ∀ u ≠ 0, 0 < B.riemannForm u (I • u)
```

## `RealComplexForm.thetaShift`

> Twisted translation by a: the complex-linear map sending a function f on V to z ↦ exp(−B(a,
> z) − B(a, a)/2)·f(z + a).

**Definition**

Given parameter $a$, define $\mathord{\text{RealComplexForm.thetaShift}}\left(a\right)$ as $\left(z \mapsto \left(-\left(B\left(a, z\right) + \frac{B\left(a, a\right)}{2}\right)\right).\mathord{\text{exp}}\right) \cdot \mathord{\text{funLeft}}\left(\mathbb{C}, \mathbb{C}, \left(\mathord{\cdot} + a\right)\right)$.

$$
\mathord{\text{RealComplexForm.thetaShift}}\left(a\right) = \left(z \mapsto \left(-\left(B\left(a, z\right) + \frac{B\left(a, a\right)}{2}\right)\right).\mathord{\text{exp}}\right) \cdot \mathord{\text{funLeft}}\left(\mathbb{C}, \mathbb{C}, \left(\mathord{\cdot} + a\right)\right)
$$

**Lean declaration (line 86)**

```lean
@[simps! -isSimp apply] def RealComplexForm.thetaShift a := (fun z ↦
  (-(B a z + B a a / 2)).exp) • funLeft ℂ ℂ (· + a)
```

## `RealComplexForm.dualLattice`

> The dual of L for the Riemann form E of B: the subgroup of all v in V with E(v, l) an
> integer for every l in L.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 91)**

```lean
def RealComplexForm.dualLattice (B : LatticeForm L) := (B.riemannForm.dualSubmodule L).copy
  {v | ∀ l ∈ L, ∃ n : ℤ, B.riemannForm v l = n} (by simp [BilinForm.dualSubmodule, eq_comm])
```

## `differentiable_of_symm`

**Lemma**

assuming For any parameter $u$, $v$, $B\left(u, v\right)$ equals $B\left(v, u\right)$ (denoted by $s$), $\mathord{\text{Differentiable}}\left(\mathbb{C}, B\right)$ holds.

$$
\begin{gathered}
\forall\, s : \forall\, u, v,\quad B\left(u, v\right) = B\left(v, u\right), \\
\mathord{\text{Differentiable}}\left(\mathbb{C}, B\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
@[fun_prop] lemma differentiable_of_symm (s : ∀ u v, B u v = B v u) : Differentiable ℂ B
```

## `differentiable_thetaShift`

**Lemma**

For any parameter $f$, if $\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)$ holds, then $\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{B.thetaShift}}\left(u, f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)\;\Longrightarrow \\
\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{B.thetaShift}}\left(u, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
@[fun_prop, local simp] lemma differentiable_thetaShift {f} : Differentiable ℂ f →
    Differentiable ℂ (B.thetaShift u f)
```

## `riemannForm_pullForm`

**Lemma**

For any parameter $u$, $v$, $\mathord{\text{riemannForm}}\left(\mathord{\text{B.pullForm}}\left(\varphi\right), u, v\right)$ equals $\mathord{\text{B.riemannForm}}\left(\varphi\left(u\right), \varphi\left(v\right)\right)$.

$$
\begin{gathered}
\forall\, u, v, \\
\mathord{\text{riemannForm}}\left(\mathord{\text{B.pullForm}}\left(\varphi\right), u, v\right) = \mathord{\text{B.riemannForm}}\left(\varphi\left(u\right), \varphi\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma riemannForm_pullForm u v : riemannForm (B.pullForm φ) u v = B.riemannForm (φ u) (φ v)
```

## `riemannForm_swap`

**Lemma**

$\mathord{\text{B.riemannForm}}\left(v, u\right)$ equals $-\mathord{\text{B.riemannForm}}\left(u, v\right)$.

$$
\mathord{\text{B.riemannForm}}\left(v, u\right) = -\mathord{\text{B.riemannForm}}\left(u, v\right)
$$

**Lean declaration (line 113)**

```lean
lemma riemannForm_swap : B.riemannForm v u = -B.riemannForm u v
```

## `riemannForm_self`

**Lemma**

$\mathord{\text{B.riemannForm}}\left(u, u\right)$ equals $0$.

$$
\mathord{\text{B.riemannForm}}\left(u, u\right) = 0
$$

**Lean declaration (line 115)**

```lean
@[simp] lemma riemannForm_self : B.riemannForm u u = 0
```

## `eq_zero_of_exp_eq_one`

**Lemma**

For any parameter $W$, parameter of type $W \mathbin{\text{→ₗ}_{\mathbb{R}}} \mathbb{R}$ $\varphi$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(W\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{R}, W\right)$ is available, if (For any parameter $x$, $\mathord{\text{𝐞}}\left(\varphi\left(x\right)\right).1$ equals $1$), then $\varphi$ equals $0$.

$$
\begin{gathered}
\forall\, W,\; \left[\mathord{\text{AddCommGroup}}\left(W\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{R}, W\right)\right],\; \varphi : W \mathbin{\text{→ₗ}_{\mathbb{R}}} \mathbb{R}, \\
\left(\forall\, x,\quad \mathord{\text{𝐞}}\left(\varphi\left(x\right)\right).1 = 1\right)\;\Longrightarrow \\
\varphi = 0
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma eq_zero_of_exp_eq_one {W} [AddCommGroup W] [Module ℝ W] (φ : W →ₗ[ℝ] ℝ) : (∀ x,
  (𝐞 (φ x)).1 = 1) → φ = 0
```

## `thetaShift_zero`

**Lemma**

$\mathord{\text{B.thetaShift}}\left(0, f\right)$ equals $f$.

$$
\mathord{\text{B.thetaShift}}\left(0, f\right) = f
$$

**Lean declaration (line 121)**

```lean
@[simp] lemma thetaShift_zero : B.thetaShift 0 f = f
```

## `thetaShift_mul`

**Lemma**

$\left(B + B'\right).\mathord{\text{thetaShift}}\left(u, f \cdot g\right)$ equals $\mathord{\text{B.thetaShift}}\left(u, f\right) \cdot \mathord{\text{B'.thetaShift}}\left(u, g\right)$.

$$
\left(B + B'\right).\mathord{\text{thetaShift}}\left(u, f \cdot g\right) = \mathord{\text{B.thetaShift}}\left(u, f\right) \cdot \mathord{\text{B'.thetaShift}}\left(u, g\right)
$$

**Lean declaration (line 123)**

```lean
@[simp] lemma thetaShift_mul : (B + B').thetaShift u (f * g) =
  B.thetaShift u f * B'.thetaShift u g
```

## `thetaShift_pow`

**Lemma**

$\left(n \cdot B\right).\mathord{\text{thetaShift}}\left(u, f^{n}\right)$ equals $\mathord{\text{B.thetaShift}}\left(u, f\right)^{n}$.

$$
\left(n \cdot B\right).\mathord{\text{thetaShift}}\left(u, f^{n}\right) = \mathord{\text{B.thetaShift}}\left(u, f\right)^{n}
$$

**Lean declaration (line 126)**

```lean
@[simp] lemma thetaShift_pow : (n • B).thetaShift u (f ^ n) = B.thetaShift u f ^ n
```

## `isPosRiemann_of_re_pos`

**Lemma**

assuming For any parameter $u$, if $u$ does not equal $0$, then $0$ is less than $B\left(u, u\right).\mathord{\text{re}}$ (denoted by $h$), $\mathord{\text{IsPosRiemann}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, u,\quad u \ne 0 \Longrightarrow 0 < B\left(u, u\right).\mathord{\text{re}}, \\
\mathord{\text{IsPosRiemann}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma isPosRiemann_of_re_pos (h : ∀ u ≠ 0, 0 < (B u u).re) : IsPosRiemann B
```

## `IsPosRiemann.nsmul`

**Lemma**

For any parameter of type $\mathord{\text{IsPosRiemann}}\left(B\right)$ $h$, parameter $n$, if $n$ does not equal $0$, then $\mathord{\text{IsPosRiemann}}\left(n \cdot B\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPosRiemann}}\left(B\right),\; n, \\
n \ne 0\;\Longrightarrow \\
\mathord{\text{IsPosRiemann}}\left(n \cdot B\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma IsPosRiemann.nsmul (h : IsPosRiemann B) {n} : n ≠ 0 →
  IsPosRiemann (n • B)
```

## `Instance 6`

**Typeclass instance**

Given an instance of $\mathord{\text{IsPosRiemann}}\left(B\right)$ is available, $n$ is nonzero, provide an instance of $\mathord{\text{IsPosRiemann}}\left(n \cdot B\right)$.

$$
\mathord{\text{IsPosRiemann}}\left(n \cdot B\right)
$$

**Lean declaration (line 134)**

```lean
instance [h : IsPosRiemann B] [NeZero n] : IsPosRiemann (n • B)
```

## `IsAppellHumbert.poincareTerm`

> The term exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of the Poincaré series at (x, y), for
> l in L.

**Definition**

Given parameter of type $\mathord{\text{IsAppellHumbert}}\left(B, \chi\right)$ $\mathord{\text{\_}}$, parameter $x$, $y$, parameter of type $L$ $l$, define $\mathord{\text{IsAppellHumbert.poincareTerm}}\left(\mathord{\text{\_}}, x, y, l\right)$ as $\frac{\left(B\left(x, y - x + l\right) - B\left(l, y\right) - \frac{B\left(l, l\right)}{2}\right).\mathord{\text{exp}}}{\chi\left(l\right)}$.

$$
\mathord{\text{IsAppellHumbert.poincareTerm}}\left(\mathord{\text{\_}}, x, y, l\right) = \frac{\left(B\left(x, y - x + l\right) - B\left(l, y\right) - \frac{B\left(l, l\right)}{2}\right).\mathord{\text{exp}}}{\chi\left(l\right)}
$$

**Lean declaration (line 141)**

```lean
def IsAppellHumbert.poincareTerm (_ : IsAppellHumbert B χ) x y (l : L) :=
  (B x (y - x + l) - B l y - B l l / 2).exp / χ l
```

## `IsAppellHumbert.poincareSeries`

> The Poincaré series K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of
> Appell–Humbert data (B, χ).

**Definition**

Given parameter $x$, $y$, define $\mathord{\text{IsAppellHumbert.poincareSeries}}\left(x, y\right)$ as $\mathord{\text{tsum}}\left(\mathord{\text{hB.poincareTerm}}\left(x, y\right)\right)$.

$$
\mathord{\text{IsAppellHumbert.poincareSeries}}\left(x, y\right) = \mathord{\text{tsum}}\left(\mathord{\text{hB.poincareTerm}}\left(x, y\right)\right)
$$

**Lean declaration (line 146)**

```lean
def IsAppellHumbert.poincareSeries x y := tsum (hB.poincareTerm x y)
```

## `mem_dualLattice_nsmul`

**Lemma**

$a$ belongs to $\left(\left(m : \mathbb{N}\right) \cdot B\right).\mathord{\text{dualLattice}}$ if and only if $m \cdot a$ belongs to $\mathord{\text{B.dualLattice}}$.

$$
a \in \left(\left(m : \mathbb{N}\right) \cdot B\right).\mathord{\text{dualLattice}} \iff m \cdot a \in \mathord{\text{B.dualLattice}}
$$

**Lean declaration (line 148)**

```lean
lemma mem_dualLattice_nsmul : a ∈ ((m : ℕ) • B).dualLattice ↔ m • a ∈ B.dualLattice
```

## `IsAppellHumbert.sub_eq_riemannForm`

**Lemma**

$B\left(u, v\right) - B\left(v, u\right)$ equals $2 \cdot \pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(u, v\right)$.

$$
B\left(u, v\right) - B\left(v, u\right) = 2 \cdot \pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(u, v\right)
$$

**Lean declaration (line 155)**

```lean
lemma IsAppellHumbert.sub_eq_riemannForm :
  B u v - B v u = 2 * π * I * B.riemannForm u v
```

## `IsAppellHumbert.thetaShift_thetaShift`

**Lemma**

For any parameter $u$, $v$, $\mathord{\text{B.thetaShift}}\left(u, \mathord{\text{B.thetaShift}}\left(v, f\right)\right)$ equals $\mathord{\text{exp}}\left(\pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(u, v\right)\right) \cdot \mathord{\text{B.thetaShift}}\left(u + v, f\right)$.

$$
\begin{gathered}
\forall\, u, v, \\
\mathord{\text{B.thetaShift}}\left(u, \mathord{\text{B.thetaShift}}\left(v, f\right)\right) = \mathord{\text{exp}}\left(\pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(u, v\right)\right) \cdot \mathord{\text{B.thetaShift}}\left(u + v, f\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma IsAppellHumbert.thetaShift_thetaShift u v : B.thetaShift u (B.thetaShift v f) = exp (π * I *
  B.riemannForm u v) • B.thetaShift (u + v) f
```

## `IsAppellHumbert.add`

**Lemma**

if $\mathord{\text{IsAppellHumbert}}\left(B', \mathord{\text{χ'}}\right)$ holds, then $\mathord{\text{IsAppellHumbert}}\left(B + B', \chi \cdot \mathord{\text{χ'}}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsAppellHumbert}}\left(B', \mathord{\text{χ'}}\right)\;\Longrightarrow \\
\mathord{\text{IsAppellHumbert}}\left(B + B', \chi \cdot \mathord{\text{χ'}}\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma IsAppellHumbert.add : IsAppellHumbert B' χ' → IsAppellHumbert (B + B') (χ * χ')
```

## `IsAppellHumbert.neg`

**Lemma**

$\mathord{\text{IsAppellHumbert}}\left(-B, \chi^{-1}\right)$ holds.

$$
\mathord{\text{IsAppellHumbert}}\left(-B, \chi^{-1}\right)
$$

**Lean declaration (line 163)**

```lean
lemma IsAppellHumbert.neg : IsAppellHumbert (-B) χ⁻¹
```

## `IsAppellHumbert.nsmul`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAppellHumbert}}\left(n \cdot B, \chi^{n}\right)$.

$$
\mathord{\text{IsAppellHumbert}}\left(n \cdot B, \chi^{n}\right)
$$

**Lean declaration (line 165)**

```lean
instance IsAppellHumbert.nsmul : IsAppellHumbert (n • B) (χ ^ n)
```

## `IsAppellHumbert.shift`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 167)**

```lean
instance IsAppellHumbert.shift a (C : RealComplexForm V := B) : IsAppellHumbert B fun l ↦
  χ l * C.riemannPhase l a := by simp_all
```

## `IsAppellHumbert.thetaShift_comm`

**Lemma**

For any parameter $u$, $v$, $\mathord{\text{B.thetaShift}}\left(u, \mathord{\text{B.thetaShift}}\left(v, f\right)\right)$ equals $\mathord{\text{B.riemannPhase}}\left(u, v\right) \cdot \mathord{\text{B.thetaShift}}\left(v, \mathord{\text{B.thetaShift}}\left(u, f\right)\right)$.

$$
\begin{gathered}
\forall\, u, v, \\
\mathord{\text{B.thetaShift}}\left(u, \mathord{\text{B.thetaShift}}\left(v, f\right)\right) = \mathord{\text{B.riemannPhase}}\left(u, v\right) \cdot \mathord{\text{B.thetaShift}}\left(v, \mathord{\text{B.thetaShift}}\left(u, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma IsAppellHumbert.thetaShift_comm u v : B.thetaShift u (B.thetaShift v f) =
    B.riemannPhase u v • B.thetaShift v (B.thetaShift u f)
```

## `IsAppellHumbert.ne_zero`

**Lemma**

if $l$ belongs to $L$, then $\chi\left(l\right)$ does not equal $0$.

$$
\begin{gathered}
l \in L\;\Longrightarrow \\
\chi\left(l\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma IsAppellHumbert.ne_zero : l ∈ L → χ l ≠ 0
```

## `IsAppellHumbert.le_dualLattice`

**Lemma**

$L$ is less than or equal to $\mathord{\text{B.dualLattice}}$.

$$
L \le \mathord{\text{B.dualLattice}}
$$

**Lean declaration (line 175)**

```lean
lemma IsAppellHumbert.le_dualLattice : L ≤ B.dualLattice
```

## `IsAppellHumbert.exp_riemannForm_pow_eq_one`

**Lemma**

For any parameter $n$, $m$, $b$, if $n \cdot a$ belongs to $L$ and $m \cdot b$ belongs to $L$, then $\mathord{\text{exp}}\left(\pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(a, b\right)\right)^{2 \cdot n \cdot m}$ equals $1$.

$$
\begin{gathered}
\forall\, n, m, b, \\
n \cdot a \in L\;\Longrightarrow \\
m \cdot b \in L\;\Longrightarrow \\
\mathord{\text{exp}}\left(\pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(a, b\right)\right)^{2 \cdot n \cdot m} = 1
\end{gathered}
$$

**Lean declaration (line 179)**

```lean
lemma IsAppellHumbert.exp_riemannForm_pow_eq_one {n m b} : n • a ∈ L → m • b ∈ L →
  exp (π * I * B.riemannForm a b) ^ (2 * n * m) = 1
```

## `IsAppellHumbert.of_riemannForm_eq`

**Lemma**

For any parameter of type $\mathord{\text{IsAppellHumbert}}\left(B', \mathord{\text{χ'}}\right)$ $h$, assuming $\mathord{\text{B.riemannForm}}$ equals $\mathord{\text{B'.riemannForm}}$ (denoted by $e$) and For any parameter $l$, if $l$ belongs to $L$, then $\chi\left(l\right)$ equals $\mathord{\text{χ'}}\left(l\right)$ (denoted by $k$), if $f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$, then $z \mapsto \frac{B'\left(z, z\right) - B\left(z, z\right)}{2}.\mathord{\text{exp}} \cdot f\left(z\right)$ belongs to $\mathord{\text{B'.thetaSpace}}\left(\mathord{\text{χ'}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsAppellHumbert}}\left(B', \mathord{\text{χ'}}\right),\; e : \mathord{\text{B.riemannForm}} = \mathord{\text{B'.riemannForm}},\; k : \forall\, l,\quad l \in L \Longrightarrow \chi\left(l\right) = \mathord{\text{χ'}}\left(l\right), \\
f \in \mathord{\text{B.thetaSpace}}\left(\chi\right)\;\Longrightarrow \\
\left(z \mapsto \frac{B'\left(z, z\right) - B\left(z, z\right)}{2}.\mathord{\text{exp}} \cdot f\left(z\right)\right) \in \mathord{\text{B'.thetaSpace}}\left(\mathord{\text{χ'}}\right)
\end{gathered}
$$

**Lean declaration (line 183)**

```lean
lemma IsAppellHumbert.of_riemannForm_eq (h : IsAppellHumbert B' χ') (e : B.riemannForm =
  B'.riemannForm) (k : ∀ l ∈ L, χ l = χ' l) : f ∈
  B.thetaSpace χ → (fun z ↦ ((B' z z - B z z) / 2).exp * f z) ∈ B'.thetaSpace χ'
```

## `IsAppellHumbert.thetaShift_add_mem`

**Lemma**

For any parameter $u$, if $l$ belongs to $L$, then $\mathord{\text{B.thetaShift}}\left(u + l, f\right)$ equals $\left(\mathord{\text{exp}}\left(-\left(\pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(u, l\right)\right)\right) \cdot \chi\left(l\right)\right) \cdot \mathord{\text{B.thetaShift}}\left(u, f\right)$.

$$
\begin{gathered}
\forall\, u, \\
l \in L\;\Longrightarrow \\
\mathord{\text{B.thetaShift}}\left(u + l, f\right) = \left(\mathord{\text{exp}}\left(-\left(\pi \cdot I \cdot \mathord{\text{B.riemannForm}}\left(u, l\right)\right)\right) \cdot \chi\left(l\right)\right) \cdot \mathord{\text{B.thetaShift}}\left(u, f\right)
\end{gathered}
$$

**Lean declaration (line 193)**

```lean
lemma IsAppellHumbert.thetaShift_add_mem u : l ∈ L → B.thetaShift (u + l) f =
  (exp (-(π * I * B.riemannForm u l)) * χ l) • B.thetaShift u f
```

## `IsAppellHumbert.thetaShift_mem`

**Lemma**

For any parameter $a$, $\mathord{\text{B.thetaShift}}\left(a, f\right)$ belongs to $\mathord{\text{B.thetaSpace}}\left(l \mapsto \chi\left(l\right) \cdot \mathord{\text{B.riemannPhase}}\left(l, a\right)\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{B.thetaShift}}\left(a, f\right) \in \mathord{\text{B.thetaSpace}}\left(l \mapsto \chi\left(l\right) \cdot \mathord{\text{B.riemannPhase}}\left(l, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 197)**

```lean
lemma IsAppellHumbert.thetaShift_mem a : B.thetaShift a f ∈ B.thetaSpace fun l ↦
  χ l * B.riemannPhase l a
```

## `IsAppellHumbert.thetaShiftEnd`

> For Appell–Humbert data and a in the dual lattice of L, the twisted translation `thetaShift` by
> a, as an endomorphism of the theta functions of type (B, χ).

**Abbreviation**

Given parameter of type $\mathord{\text{B.dualLattice}}$ $a$, define $\mathord{\text{IsAppellHumbert.thetaShiftEnd}}\left(a\right)$ as $\mathord{\text{B.thetaShift}}\left(a\right).\mathord{\text{restrict}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{hB.thetaShift\_mem\_of\_dual}}\left(\mathord{\text{a.2}}\right)\right)$.

$$
\mathord{\text{IsAppellHumbert.thetaShiftEnd}}\left(a\right) = \mathord{\text{B.thetaShift}}\left(a\right).\mathord{\text{restrict}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{hB.thetaShift\_mem\_of\_dual}}\left(\mathord{\text{a.2}}\right)\right)
$$

**Lean declaration (line 205)**

```lean
abbrev IsAppellHumbert.thetaShiftEnd (a : B.dualLattice) := (B.thetaShift a).restrict fun _ ↦
  hB.thetaShift_mem_of_dual a.2
```

## `thetaSpace.mul`

**Lemma**

if $g$ belongs to $\mathord{\text{B'.thetaSpace}}\left(\mathord{\text{χ'}}\right)$, then $f \cdot g$ belongs to $\left(B + B'\right).\mathord{\text{thetaSpace}}\left(\chi \cdot \mathord{\text{χ'}}\right)$.

$$
\begin{gathered}
g \in \mathord{\text{B'.thetaSpace}}\left(\mathord{\text{χ'}}\right)\;\Longrightarrow \\
f \cdot g \in \left(B + B'\right).\mathord{\text{thetaSpace}}\left(\chi \cdot \mathord{\text{χ'}}\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma thetaSpace.mul : g ∈ B'.thetaSpace χ' → f * g ∈ (B + B').thetaSpace (χ * χ')
```

## `thetaSpace.pow`

**Lemma**

For any parameter $n$, $f^{n}$ belongs to $\left(n \cdot B\right).\mathord{\text{thetaSpace}}\left(\chi^{n}\right)$.

$$
\begin{gathered}
\forall\, n, \\
f^{n} \in \left(n \cdot B\right).\mathord{\text{thetaSpace}}\left(\chi^{n}\right)
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma thetaSpace.pow n : f ^ n ∈ (n • B).thetaSpace (χ ^ n)
```

## `exists_lie_exponential`

> Exponential map: a compact abelian group G with a chart at 0 in V in which addition is
> analytic has a homomorphism e : V → G, analytic at 0 with derivative 1, image of finite
> index, kernel a lattice; homomorphisms from complex spaces, continuous and differentiable at
> 0, factor linearly through e.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 222)**

```lean
lemma exists_lie_exponential {G V} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [FinComplexSpace V] {φ ψ} (h0 : φ 0 = 0) (hs : ∀ᶠ x in 𝓝 0, ψ (φ x) =
  x) (hc : ∀ᶠ x in 𝓝 0, ContinuousAt φ x) (H : φ ∘ ψ =ᶠ[𝓝 0] id) (hg : ContinuousAt ψ 0) (hφ :
  AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) : ∃ e : V →+ G,
  IsFullRankLattice e.ker.toIntSubmodule ∧ ψ ∘ φ ∘ e =ᶠ[𝓝 0] e ∧ AnalyticAt ℂ (φ ∘ e) 0 ∧
  HasFDerivAt (φ ∘ e) (.id ℂ V) 0 ∧ e.range.FiniteIndex ∧ ∀ {P} [FinComplexSpace P] (γ : P →+ G),
  ContinuousAt γ 0 → DifferentiableAt ℂ (φ ∘ γ) 0 → ∃ F : P →L[ℂ] V, ∀ z, e (F z) = γ z := by
  obtain ⟨o, u, C, _, c, s⟩ := h0 ▸ hs.self_of_nhds, tendsto_norm_atTop_atTop.comp
    (tendsto_natCast_atTop_iff.2 (of_le _)), exists_mem_nhds_isClosed_subset (hs.and hc)
  obtain ⟨hψ, E⟩ := hg.fst'.fun_add hg.snd' (by aesop : C ∈ _), hφ.hasStrictFDerivAt.congr_fderiv
    (g' := .coprod 1 1) (by ext1 <;> simpa using! HasFDerivAt.unique (.comp 0
    (by exact hφ.differentiableAt.hasFDerivAt) (ContinuousLinearMap.hasFDerivAt _)) ((hasFDerivAt_id
    0).congr_of_eventuallyEq (H.mono (by aesop))))
  let T v x := ∃ b : ℕ → _, Tendsto (fun n ↦ @n.cast ℝ _ • b n) (of atTop).1 (𝓝 v) ∧ Tendsto
    (fun n ↦ n • ψ (b n)) (of atTop).1 (𝓝 x)
  have B {v w x y} : T v x → T w y → T ..
    | ⟨_, h, i⟩, ⟨_, k, j⟩ => have := (lim_zero _ u h).prodMk_nhds (lim_zero _ u k)
      ⟨_, by simpa [*] using (hasFDerivWithinAt_univ.2 (E.hasFDerivAt.restrictScalars ℝ)).lim this
               univ_mem (h.prodMk_nhds k), (i.add j).congr' (.mono (this hψ) (by grind [smul_add]))⟩
  have Q {ε} hε : ∀ᶠ v in _, ∀ {x}, T v x → ψ (φ x) = x ∧ ‖φ x - v‖ ≤ ε * ‖v‖
  choose r hr H using Metric.mem_nhds_iff.1 ((E.isLittleO.def hε).and (continuousAt_snd hψ))
  have Y {b} (n : ℕ) : let v := (n : ℝ) • b; (1 + ε) * ‖v‖ < r → ‖φ (n • ψ b) - v‖ ≤ ε * ‖v‖ ∧
      n • ψ b ∈ C := n.rec (by simp [*, mem_of_mem_nhds]) fun n ih ↦ by simpa [add_smul,
    SameRay.norm_add] using (fun hn ↦ (ih (hn.trans_le' (by bound))).rec fun i a ↦ by
    simpa [mul_add, ← sub_sub, o, (s a).1] using (@H ((φ (n • ψ b), 0), φ (n • ψ b), b) (by
      simp [dist_eq_norm]; grw [← hn, norm_le_norm_sub_add, i, ← sub_nonneg]; ring; bound)).imp_left
      (norm_sub_le_of_le i))
  exact ((tendsto_norm_zero.const_mul _).eventually_lt_const (by simpa)).eventually_nhds.mono fun v
    k _ ⟨b, h, i⟩ ↦ (s (c.mem_of_tendsto i (.mono (h k) (Y · · |>.2)))).imp_right fun a ↦ .mono (h
    k) (Y · · |>.1) |> le_of_tendsto_of_tendsto (.norm (.sub (.comp a i) h)) (h.norm.const_mul _)
  choose f hf using (⟨_, _, (hasFDerivAt_id 0).lim _ u, le_nhds_lim (.map ..)⟩ : ∀ {v}, ∃ x, T v x)
  have Z {v x} (h : T v x) : -@f (-v) = x
  grind [by simpa using (Q one_pos).self_of_nhds (add_neg_cancel v ▸ B h hf)]
  let e := AddMonoidHom.mk' @f fun _ _ ↦ Z hf ▸ Z (B hf hf)
  obtain ⟨L, D : HasFDerivAt (φ ∘ e) (.id ℂ _) 0⟩ := (Q one_pos).mono fun v h ↦ (@h (e v) hf).1,
    .of_isLittleO (.of_bound (@Q · · |>.mono fun v h ↦ by simpa [h0] using! (h hf).2))
  have a := analyticAt_of_eventually_differentiable (f := φ ∘ e) (.mp (D.continuousAt (by simpa [*]
    using! hφ.eventually_analyticAt.curry_nhds)) (L.mono fun x _ k ↦ add_zero x ▸
    (differentiableAt_comp_add_left x).1 (.congr_of_eventuallyEq (.comp 0 (by simpa [*] using
    k.self_of_nhds.curry_right.differentiableAt) D.differentiableAt) (L.mono (by grind)))))
  have M := map_congr L ▸ le_map_of_right_inverse hs (.mono_right (by simpa using! hc.self_of_nhds)
    (a.hasStrictFDerivAt.map_nhds_eq_of_surj (by simp [D.fderiv])).ge)
  use e, {toDiscreteTopology := ((Metric.mem_nhdsWithin_iff.1 (D.eventually_ne ⟨1, .id⟩)).elim
    fun _ h ↦ .of_forall_le_norm h.1 fun y k ↦ by_contra (h.2 ⟨by simpa using ·, by simpa⟩ (congrArg
    φ y.2))), span_top := eq_top_iff'.2 fun v ↦ by_contra (exists_le_ker_of_notMem · |>.rec fun l
    ⟨_, k⟩ ↦ (mapClusterPt_zero_atTop_nsmul (e v)).frequently (M (image_mem_map
    (l.toContinuousLinearMap.2.abs.continuousAt (gt_mem_nhds (by simpa : _ < |l v|))))) (.mono
    (mem_atTop 1) fun n a ⟨b, c, h⟩ ↦ by simp_all [l.sub_mem_ker_iff.1 (k (subset_span (by simp [h]
    : b - n • v ∈ _)))]))}, L, a, D, ⟨(quotient_finite_of_isOpen _ (isOpen_of_mem_nhds _ (M
    range_mem_map))).card_pos.ne'⟩, fun γ h k ↦ ⟨_, fun z ↦ Z hf ▸ Z ⟨_,
    (k.hasFDerivAt.restrictScalars ℝ).lim z u, EventuallyEq.tendsto ((u.eventually_ne_atTop 0).mp
    (.mono (u.inv_tendsto_atTop.zero_smul_const z (h (γ.map_zero ▸ hs))) (by simp_all [← map_nsmul,
    ← smul_assoc])))⟩⟩
```

## Lean context

```lean
noncomputable section

section

open Complex LinearMap Submodule FourierTransform

open scoped Real

attribute [instance 100] FinComplexSpace.toNormedAddCommGroup FinComplexSpace.toNormedSpace

variable {V V'} [FinComplexSpace V] [FinComplexSpace V'] (L : Submodule ℤ V)

variable {L} (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

attribute [local simp] isAppellHumbert_iff exp_add exp_neg mul_add mul_pow ofLinearComb
  exp_eq_one_iff thetaSpace mul_div Real.pi_pos add_div pr_iff exp_sub funext_iff fieldEq
  riemannForm add_right_comm thetaShift_apply

attribute [local simp ←] exp_nsmul zsmul_eq_mul'

variable {B B' f g} (n : ℕ)

variable {B B' : LatticeForm L} {χ χ' l m a} [hB : IsAppellHumbert B χ] (ha :
  a ∈ B.dualLattice) (hf : f ∈ B.thetaSpace χ)

include hB

attribute [-simp] riemannForm ofReal_div

include hf

omit hB in lemma thetaShift_of_mem : l ∈ L → B.thetaShift l f = χ l • f := by aesop

include ha in lemma IsAppellHumbert.thetaShift_mem_of_dual : B.thetaShift a f ∈ B.thetaSpace χ :=
  (thetaShift_mem hf a).imp_right (forall₂_imp (ha · · |>.rec (by simp_all [riemannForm_swap a])))

omit hB

end

open Filter Topology Submodule AddSubgroup tangentConeAt Ultrafilter
```
