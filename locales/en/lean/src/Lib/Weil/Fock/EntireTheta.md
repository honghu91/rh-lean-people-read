# Mathematical notes on `EntireTheta.lean`

Source file `src/Lib/Weil/Fock/EntireTheta.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
> result; see Lib.Weil.Fock.OscillatorPair).
> 
> This file: Theta function of a real vacuum datum is entire and determines the datum.

## `Space.continuous_realVec`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{realVec}} : \mathord{\text{\_}} \to n \to \mathord{\text{𝔸}}\left(E\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{realVec}} : \mathord{\text{\_}} \to n \to \mathord{\text{𝔸}}\left(E\right)\right)\right)
$$

**Lean declaration (line 14)**

```lean
@[fun_prop] lemma Space.continuous_realVec : Continuous (realVec : _ → n → 𝔸 E)
```

## `Space.entireTheta`

> For f in 𝒮(V), the function Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2) of a real vector y in Fock
> coordinates, placed in the adelic vectors with finite part zero.

**Definition**

Given parameter of type $\mathord{\text{𝒮}}\left(V\right)$ $f$, parameter $y$, define $\mathord{\text{Space.entireTheta}}\left(f, y\right)$ as $\frac{f\left(\mathord{\text{realVec}}\left(y\right)\right)}{\mathord{\text{realVac}}\left(y\right)}$.

$$
\mathord{\text{Space.entireTheta}}\left(f, y\right) = \frac{f\left(\mathord{\text{realVec}}\left(y\right)\right)}{\mathord{\text{realVac}}\left(y\right)}
$$

**Lean declaration (line 18)**

```lean
noncomputable def Space.entireTheta (f : 𝒮 V) y := f (realVec y) / realVac y
```

## `Space.eq_zero_of_realVec`

> An element f of 𝒮(V) whose values f(y) = θ(ϱ(y)f) vanish at all adelic vectors y with finite
> part zero is zero.

**Lemma**

assuming For any parameter $y$, $f\left(\mathord{\text{realVec}}\left(y\right)\right)$ equals $0$ (denoted by $h$), $f$ equals $0$.

$$
\begin{gathered}
\forall\, h : \forall\, y,\quad f\left(\mathord{\text{realVec}}\left(y\right)\right) = 0, \\
f = 0
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma Space.eq_zero_of_realVec (h : ∀ y, f (realVec y) = 0) : f = 0
```

## `Space.entireTheta_eq_integral`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 28)**

```lean
lemma Space.entireTheta_eq_integral (hs : s = 1) (h : V.projReal f = f) y : entireTheta f y = ∫ w,
  (∑ p, y p * conj (w p)).exp * (realVac w * f (realVec w)) ∂realMeasure _ := by
  rw [entireTheta, ← θ_ϱ, ← h, ← integrated_realHeisOp, theta_integrated,
    ← MeasureTheory.integral_div]
  simp_all [beta_mul_realVac, holCoord_eq, dotProduct]; grind [realVac, exp_ne_zero]
```

## `Space.differentiable_entireTheta`

> For V with all signs positive and f a real vacuum, that is, fixed by inserting the Gaussian
> as real datum, the theta function Θ_f(y) = f(y)·exp(|y|²/2) on real vectors is entire.

**Lemma**

assuming $s$ equals $1$ (denoted by $\mathord{\text{hs}}$) and $\mathord{\text{V.projReal}}\left(f\right)$ equals $f$ (denoted by $h$), $\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{entireTheta}}\left(f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s = 1,\; h : \mathord{\text{V.projReal}}\left(f\right) = f, \\
\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{entireTheta}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
@[fun_prop] lemma Space.differentiable_entireTheta (hs : s = 1) (h : V.projReal f = f) :
  Differentiable ℂ (entireTheta f)
```

## Lean context

```lean
open Complex ComplexConjugate Matrix Prod

variable {E} [Field E] [CMType E] [WeilData E] {n} [Fintype n] {s} {V : Space E n s} {f : 𝒮 V}

omit [Fintype n] in
```
