# Mathematical notes on `Valuation.lean`

Source file `src/Lib/General/NumberTheory/Valuation.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Inertia at p fixes roots of unity of order prime to p. l-adic valuation on the algebraic
> closure; normalised lengths over integer rings.

## `apply_eq_self_of_mem_inertiaGroup`

**Lemma**

For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, parameter $\zeta$, assuming $f$ is nonzero and it is not the case that $p$ divides $f$ (denoted by $h$) and $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right)$ (denoted by $m$), if $\zeta^{f}$ equals $1$, then $g\left(\zeta\right)$ equals $\zeta$.

$$
\begin{gathered}
\forall\, \left[f\ne 0\right],\; g : \mathord{\text{Gp}}\left(p\right),\; h : \neg p \mid f,\; m : g \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right),\; \zeta, \\
\zeta^{f} = 1\;\Longrightarrow \\
g\left(\zeta\right) = \zeta
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma apply_eq_self_of_mem_inertiaGroup [NeZero f] {g : Gp p} (h : ¬p ∣ f) (m :
  g ∈ inertiaGroup _ (intQpBar p)) ζ : ζ ^ f = 1 → g ζ = ζ
```

## `Instance 1`

**Typeclass instance**

Given $f$ is nonzero, provide an instance of $p^{f} - 1\ne 0$.

$$
p^{f} - 1\ne 0
$$

**Lean declaration (line 16)**

```lean
instance [NeZero f] : NeZero (p ^ f - 1)
```

## `not_dvd_pow_sub_one`

**Lemma**

assuming $f$ is nonzero, it is not the case that $p$ divides $p^{f} - 1$.

$$
\begin{gathered}
\forall\, \left[f\ne 0\right], \\
\neg p \mid p^{f} - 1
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma not_dvd_pow_sub_one [NeZero f] : ¬p ∣ p ^ f - 1
```

## `ellVal_le_add_iff`

**Lemma**

assuming $\left\lVert y \right\rVert$ is less than or equal to $1$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{ellVal}}\left(x\right)$ is less than or equal to $c + \mathord{\text{ellVal}}\left(y\right)$ if and only if $\mathord{\text{ℓ}}^{-\mathord{\text{c.toReal}}} \cdot \left\lVert y \right\rVert$ is less than or equal to $\left\lVert x \right\rVert$.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : \left\lVert y \right\rVert \le 1, \\
\mathord{\text{ellVal}}\left(x\right) \le c + \mathord{\text{ellVal}}\left(y\right) \iff \mathord{\text{ℓ}}^{-\mathord{\text{c.toReal}}} \cdot \left\lVert y \right\rVert \le \left\lVert x \right\rVert
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) : ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖
```

## `ellVal_le_iff`

**Lemma**

$\mathord{\text{ellVal}}\left(x\right)$ is less than or equal to $c$ if and only if $\mathord{\text{ℓ}}^{-\mathord{\text{c.toReal}}}$ is less than or equal to $\left\lVert x \right\rVert$.

$$
\mathord{\text{ellVal}}\left(x\right) \le c \iff \mathord{\text{ℓ}}^{-\mathord{\text{c.toReal}}} \le \left\lVert x \right\rVert
$$

**Lean declaration (line 26)**

```lean
lemma ellVal_le_iff : ellVal x ≤ c ↔
  ℓ ^ (-c.toReal) ≤ ‖x‖
```

## `dvd_iff_ellVal_le`

**Lemma**

For any parameter of type $\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right)$ $x$, $y$, $x$ divides $y$ if and only if $\mathord{\text{ellVal}}\left(\mathord{\text{x.1}}\right)$ is less than or equal to $\mathord{\text{ellVal}}\left(\mathord{\text{y.1}}\right)$.

$$
\begin{gathered}
\forall\, x, y : \mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), \\
x \mid y \iff \mathord{\text{ellVal}}\left(\mathord{\text{x.1}}\right) \le \mathord{\text{ellVal}}\left(\mathord{\text{y.1}}\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.1 ≤ ellVal y.1
```

## `ellVal_le_ellVal`

**Lemma**

assuming $\left\lVert y \right\rVert$ is less than or equal to $\left\lVert x \right\rVert$ (denoted by $h$), $\mathord{\text{ellVal}}\left(x\right)$ is less than or equal to $\mathord{\text{ellVal}}\left(y\right)$.

$$
\begin{gathered}
\forall\, h : \left\lVert y \right\rVert \le \left\lVert x \right\rVert, \\
\mathord{\text{ellVal}}\left(x\right) \le \mathord{\text{ellVal}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma ellVal_le_ellVal (h : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y
```

## `ellVal_mul_le`

**Lemma**

$\mathord{\text{ellVal}}\left(x \cdot y\right)$ is less than or equal to $\mathord{\text{ellVal}}\left(x\right) + \mathord{\text{ellVal}}\left(y\right)$.

$$
\mathord{\text{ellVal}}\left(x \cdot y\right) \le \mathord{\text{ellVal}}\left(x\right) + \mathord{\text{ellVal}}\left(y\right)
$$

**Lean declaration (line 35)**

```lean
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y
```

## `ellVal_pow`

**Lemma**

$\mathord{\text{ellVal}}\left(y^{k}\right)$ equals $k \cdot \mathord{\text{ellVal}}\left(y\right)$.

$$
\mathord{\text{ellVal}}\left(y^{k}\right) = k \cdot \mathord{\text{ellVal}}\left(y\right)
$$

**Lean declaration (line 39)**

```lean
@[simp] lemma ellVal_pow : ellVal (y ^ k) = k * ellVal y
```

## `ellVal_natCast`

**Lemma**

assuming $f$ does not equal $0$ (denoted by $h$), $\mathord{@}\mathord{\text{ellVal}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, f\right)$ equals $\mathord{\text{padicValNat}}\left(\mathord{\text{ℓ}}, f\right)$.

$$
\begin{gathered}
\forall\, h : f \ne 0, \\
\mathord{@}\mathord{\text{ellVal}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, f\right) = \mathord{\text{padicValNat}}\left(\mathord{\text{ℓ}}, f\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma ellVal_natCast (h : f ≠ 0) : @ellVal ℓ _ f =
  padicValNat ℓ f
```

## `ellVal_ell`

**Lemma**

$\mathord{@}\mathord{\text{ellVal}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{ℓ}}\right)$ equals $1$.

$$
\mathord{@}\mathord{\text{ellVal}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{ℓ}}\right) = 1
$$

**Lean declaration (line 45)**

```lean
@[simp] lemma ellVal_ell : @ellVal ℓ _ ℓ = 1
```

## `isUnit_iff_norm_eq_one`

**Lemma**

$\mathord{\text{IsUnit}}\left(x\right)$ holds if and only if $\left\lVert \mathord{\text{x.1}} \right\rVert$ equals $1$.

$$
\mathord{\text{IsUnit}}\left(x\right) \iff \left\lVert \mathord{\text{x.1}} \right\rVert = 1
$$

**Lean declaration (line 49)**

```lean
lemma isUnit_iff_norm_eq_one :
  IsUnit x ↔ ‖x.1‖ = 1
```

## `normLength`

> Normalised length: the additive map sending n to n·v(ϖ), ϖ a uniformiser of O and v(ℓ) = 1,
> so that O mod ℓ has length 1.

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 54)**

```lean
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ := .ENatMap
    ⟨⟨(· * (-logb ℓ ‖(exists_irreducible O).choose.1‖).toNNReal), by simp⟩, by simp [add_mul]⟩
```

## `normLength_addVal`

**Lemma**

$\mathord{\text{O.normLength}}\left(\mathord{\text{addVal}}\left(O, x\right)\right)$ equals $\mathord{\text{ellVal}}\left(\mathord{\text{x.1}}\right)$.

$$
\mathord{\text{O.normLength}}\left(\mathord{\text{addVal}}\left(O, x\right)\right) = \mathord{\text{ellVal}}\left(\mathord{\text{x.1}}\right)
$$

**Lean declaration (line 57)**

```lean
@[simp] lemma normLength_addVal : O.normLength (addVal O x) = ellVal x.1
```

## `normLength_natCast_mul`

**Lemma**

For any parameter $g$, $\mathord{\text{O.normLength}}\left(k \cdot g\right)$ equals $k \cdot \mathord{\text{O.normLength}}\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{O.normLength}}\left(k \cdot g\right) = k \cdot \mathord{\text{O.normLength}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma normLength_natCast_mul g : O.normLength (k * g) =
  k * O.normLength g
```

## `normLength_mono`

**Lemma**

$\mathord{\text{Monotone}}\left(\mathord{\text{O.normLength}}\right)$ holds.

$$
\mathord{\text{Monotone}}\left(\mathord{\text{O.normLength}}\right)
$$

**Lean declaration (line 65)**

```lean
@[gcongr] lemma normLength_mono : Monotone O.normLength
```

## `eventually_primitiveRoot`

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 67)**

```lean
lemma eventually_primitiveRoot [NeZero k] : ∀ᶠ O : CoeffRing ℓ in .atTop, ∃ ζ :
    ↑O, IsPrimitiveRoot ζ k := HasEnoughRootsOfUnity.prim.elim fun _ h ↦ (eventually_mem
    (h.isOfFinOrder out).norm_eq_one.le).mono fun _ ↦ (⟨⟨_, ·⟩, .coe_submonoidClass_iff.1 h⟩)
```

## `Instance 2`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 71)**

```lean
noncomputable instance : PadicIntegerRing O ℓ where
  finiteQuotient _ := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.2 ‹_›)
```

## Lean context

```lean
open ENNReal IsDiscreteValuationRing NeZero Real ZMod

variable {p} [ThePrime p] {f ℓ : ℕ} [ThePrime ℓ] {x y : PadicAlgCl ℓ} {c : NNReal}

attribute [local simp] ofReal_add_le ofReal_le_ofReal ne logb_mul logb_pow ellVal

variable {O : CoeffRing ℓ} (x : ↑O) (k : ℕ)

namespace CoeffRing
```
