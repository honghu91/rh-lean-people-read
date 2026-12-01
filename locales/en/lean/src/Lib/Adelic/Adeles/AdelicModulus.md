# Mathematical notes on `AdelicModulus.lean`

Source file `src/Lib/Adelic/Adeles/AdelicModulus.lean`

Declarations identified: 14.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Haar modulus of ideles and adelic matrices is the adelic absolute value.

## `v_uniformizer_inv_mul_le_one_iff`

**Lemma**

For any parameter $y$, $v\left(\mathord{\text{uniformizer}}\left(w\right).1^{-1} \cdot y\right)$ is less than or equal to $1$ if and only if $v\left(y\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, y, \\
v\left(\mathord{\text{uniformizer}}\left(w\right).1^{-1} \cdot y\right) \le 1 \iff v\left(y\right) < 1
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma v_uniformizer_inv_mul_le_one_iff {y} : v ((uniformizer w).1⁻¹ * y) ≤ 1 ↔
  v y < 1
```

## `norm_locField_eq_q_zpow`

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(w\right)$ $x$, if $x$ does not equal $0$, then $\left\lVert x \right\rVert$ equals $\mathord{\text{w.q}}^{v\left(x\right).\mathord{\text{log}}}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{LocField}}\left(w\right), \\
x \ne 0\;\Longrightarrow \\
\left\lVert x \right\rVert = \mathord{\text{w.q}}^{v\left(x\right).\mathord{\text{log}}}
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma norm_locField_eq_q_zpow {x : LocField w} : x ≠ 0 → ‖x‖ = w.q ^ (v x).log
```

## `eq_norm_inv_of_uniformizer`

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathbb{R}$ $\chi$, parameter $x$, assuming For any parameter $x$, if $v\left(\mathord{\text{x.1}}\right)$ equals $\mathord{\text{exp}}\left(-1\right)$, then $\chi\left(x\right)$ equals $\mathord{\text{w.q}}$ (denoted by $h$), $\chi\left(x\right)$ equals $\left\lVert \mathord{\text{x.1}} \right\rVert^{-1}$.

$$
\begin{gathered}
\forall\, \chi : \mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathbb{R},\; h : \forall\, x,\quad v\left(\mathord{\text{x.1}}\right) = \mathord{\text{exp}}\left(-1\right) \Longrightarrow \chi\left(x\right) = \mathord{\text{w.q}},\; x, \\
\chi\left(x\right) = \left\lVert \mathord{\text{x.1}} \right\rVert^{-1}
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma eq_norm_inv_of_uniformizer (χ : (LocField w)ˣ →* ℝ) (h : ∀ {x}, v x.1 = exp (-1) → χ x = w.q)
  {x} : χ x = ‖x.1‖⁻¹
```

## `isValuationPair_Ohat`

**Lemma**

$\mathord{\text{IsValuationPair}}\left(\mathord{\text{Ô}}\left(E\right)\right)$ holds.

$$
\mathord{\text{IsValuationPair}}\left(\mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 27)**

```lean
lemma isValuationPair_Ohat : IsValuationPair (Ô E)
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, provide an instance of $\mathord{\text{IsStarStable}}\left(\mathord{\text{Ô}}\left(E\right)\right)$.

$$
\mathord{\text{IsStarStable}}\left(\mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 30)**

```lean
instance [IsCMField E] : IsStarStable (Ô E)
```

## `finIdeleAbs`

> The module |x| of a finite idele x: the adelic absolute value of the idele with finite part
> x and component 1 at infinity.

**Definition**

define $\mathord{\text{finIdeleAbs}}$ as $\mathord{@}\mathord{\text{ideleAbs}}\left(E\right).\mathord{\text{comp}}\left(\mathord{\text{finIdeleIncl}}\right)$.

$$
\mathord{\text{finIdeleAbs}} = \mathord{@}\mathord{\text{ideleAbs}}\left(E\right).\mathord{\text{comp}}\left(\mathord{\text{finIdeleIncl}}\right)
$$

**Lean declaration (line 34)**

```lean
noncomputable def finIdeleAbs := (@ideleAbs E).comp finIdeleIncl
```

## `finIdeleAbs_principalIdele`

> The product formula, finite part: for x in E^×, the product of the normalised absolute
> values |x|_w over the finite places is |N_{E/ℚ}(x)|⁻¹.

**Lemma**

For any parameter $x$, $\mathord{\text{finIdeleAbs}}\left(\mathord{\text{principalIdele}}\left(\left(x : \mathord{\text{Eˣ}}\right)\right)\right)$ equals $\left\lvert \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{x.1}}\right) \right\rvert^{-1}$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{finIdeleAbs}}\left(\mathord{\text{principalIdele}}\left(\left(x : \mathord{\text{Eˣ}}\right)\right)\right) = \left\lvert \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{x.1}}\right) \right\rvert^{-1}
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
@[simp] lemma finIdeleAbs_principalIdele x : finIdeleAbs (principalIdele (x : Eˣ)) =
  |Algebra.norm ℚ x.1|⁻¹
```

## `finIdeleAbs_locIdele`

**Lemma**

For any parameter $x$, $\mathord{\text{finIdeleAbs}}\left(\mathord{\text{locIdele}}\left(w, x\right)\right)$ equals $\left\lVert \mathord{\text{x.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{finIdeleAbs}}\left(\mathord{\text{locIdele}}\left(w, x\right)\right) = \left\lVert \mathord{\text{x.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
@[simp] lemma finIdeleAbs_locIdele x : finIdeleAbs (locIdele w x) = ‖x.1‖
```

## `genIndex_eq_inv_finIdeleAbs`

> For a finite idele a of a number field E, the inverse of the factor by which a scales
> additive Haar measure on the finite adeles equals |a|⁻¹, where |a| = `finIdeleAbs` a is the
> adelic absolute value.

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $a$, $\mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right)$ equals $\mathord{\text{finIdeleAbs}}\left(a\right)^{-1}$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right), \\
\mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right) = \mathord{\text{finIdeleAbs}}\left(a\right)^{-1}
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma genIndex_eq_inv_finIdeleAbs (a : (𝔸f E)ˣ) : genIndex a.1 = (finIdeleAbs a)⁻¹
```

## `genIndex_eq_inv_norm`

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right)$ $a$, $\mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right)$ equals $\left\lVert \mathord{\text{a.1}} \right\rVert^{-1}$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right), \\
\mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right) = \left\lVert \mathord{\text{a.1}} \right\rVert^{-1}
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.1 = ‖a.1‖⁻¹
```

## `map_mulVec_haar_finAdele`

**Lemma**

For any parameter $\mu$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $a$, assuming an instance of $\mathord{\text{IsAddHaarMeasure}}\left(\mu\right)$ is available, $\mathord{\text{μ.map}}\left(\left(\mathord{\text{a.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{finIdeleAbs}}\left(\mathord{\text{a.det}}\right)^{-1}\right) \cdot \mu$.

$$
\begin{gathered}
\forall\, \mu,\; \left[\mathord{\text{IsAddHaarMeasure}}\left(\mu\right)\right],\; a : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right), \\
\mathord{\text{μ.map}}\left(\left(\mathord{\text{a.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{finIdeleAbs}}\left(\mathord{\text{a.det}}\right)^{-1}\right) \cdot \mu
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma map_mulVec_haar_finAdele μ [IsAddHaarMeasure μ] (a : GL n (𝔸f E)) :
    μ.map (a.1 *ᵥ ·) = ENNReal.ofReal (finIdeleAbs a.det)⁻¹ • μ
```

## `volume_map_mulVec_adele`

> For a in GL_n of the adeles of E, the map x ↦ ax pushes the Haar measure on adelic n-vectors
> forward to |det a|⁻¹ times itself, with the adelic absolute value.

**Lemma**

$\mathord{\text{volume.map}}\left(\left(\mathord{\text{a.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{a.det}}\right)^{-1}\right) \cdot \mathord{\text{volume}}$.

$$
\mathord{\text{volume.map}}\left(\left(\mathord{\text{a.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{a.det}}\right)^{-1}\right) \cdot \mathord{\text{volume}}
$$

**Lean declaration (line 73)**

```lean
lemma volume_map_mulVec_adele : volume.map (a.1 *ᵥ ·) = ENNReal.ofReal (ideleAbs a.det)⁻¹ •
  volume
```

## `det_star`

**Lemma**

assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, $\mathord{\text{star}}\left(a\right).\mathord{\text{det}}$ equals $\mathord{\text{star}}\left(\mathord{\text{a.det}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right], \\
\mathord{\text{star}}\left(a\right).\mathord{\text{det}} = \mathord{\text{star}}\left(\mathord{\text{a.det}}\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
@[simp] lemma det_star [IsCMField E] : (star a).det = star a.det
```

## `volume_map_mul_mul_adele`

> For a in GL_n(𝔸) and b in GL_1(𝔸), the map x ↦ axb on n×1 adelic matrices pushes the
> standard measure forward to |det(b)^n det a|⁻¹ times itself, with |·| the module of an
> idele.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(\mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right)$ $b$, $\mathord{\text{volume.map}}\left(\left(\alpha := \mathord{\text{Matrix}}\left(n, \mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right)\right), \left(\mathord{\text{a.1}} \cdot \mathord{\cdot} \cdot \mathord{\text{b.1}}\right)\right)$ equals $\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{b.det}}^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \mathord{\text{a.det}}\right)^{-1}\right) \cdot \mathord{\text{volume}}$.

$$
\begin{gathered}
\forall\, b : \mathord{\text{GL}}\left(\mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right), \\
\mathord{\text{volume.map}}\left(\left(\alpha := \mathord{\text{Matrix}}\left(n, \mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right)\right), \left(\mathord{\text{a.1}} \cdot \mathord{\cdot} \cdot \mathord{\text{b.1}}\right)\right) = \mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{b.det}}^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \mathord{\text{a.det}}\right)^{-1}\right) \cdot \mathord{\text{volume}}
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma volume_map_mul_mul_adele (b : GL Unit (𝔸 E)) : volume.map (α := Matrix n Unit (𝔸 E))
  (a.1 * · * b.1) = ENNReal.ofReal (ideleAbs (b.det ^ Fintype.card n * a.det))⁻¹ • volume
```

## Lean context

```lean
open LinearMap RingHom Subgroup Units Algebra Matrix MeasureTheory NumberField Valued WithZero
  MeasureTheory.Measure FinitePlace Valuation.IsRankOneDiscrete Valuation.IsUniformizer

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] {w : FinPlace E} (a : GL n (𝔸 E))
```
