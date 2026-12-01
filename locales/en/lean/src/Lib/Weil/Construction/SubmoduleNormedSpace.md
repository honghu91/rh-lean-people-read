# Mathematical notes on `SubmoduleNormedSpace.lean`

Source file `src/Lib/Weil/Construction/SubmoduleNormedSpace.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Elementary identities for the Heisenberg bicharacter and the vacuum function. Heisenberg
> representation twisted by a group element preserving the cocycle. Shortcut instance: a complex
> subspace of a normed space is normed.

## `β_ne_zero`

**Lemma**

$\mathord{\text{H.β}}\left(x, y\right)$ does not equal $0$.

$$
\mathord{\text{H.β}}\left(x, y\right) \ne 0
$$

**Lean declaration (line 20)**

```lean
@[simp] lemma β_ne_zero : H.β x y ≠ 0
```

## `β_zero_left`

**Lemma**

$\mathord{\text{H.β}}\left(0, y\right)$ equals $1$.

$$
\mathord{\text{H.β}}\left(0, y\right) = 1
$$

**Lean declaration (line 22)**

```lean
@[simp] lemma β_zero_left : H.β 0 y = 1
```

## `β_mul_β`

**Lemma**

$\mathord{\text{H.β}}\left(x, y\right) \cdot \mathord{\text{H.β}}\left(y, x\right)$ equals $1$.

$$
\mathord{\text{H.β}}\left(x, y\right) \cdot \mathord{\text{H.β}}\left(y, x\right) = 1
$$

**Lean declaration (line 24)**

```lean
@[simp] lemma β_mul_β : H.β x y * H.β y x = 1
```

## `β_zero_right`

**Lemma**

$\mathord{\text{H.β}}\left(y, 0\right)$ equals $1$.

$$
\mathord{\text{H.β}}\left(y, 0\right) = 1
$$

**Lean declaration (line 26)**

```lean
@[simp] lemma β_zero_right : H.β y 0 = 1
```

## `β_neg_left`

**Lemma**

$\mathord{\text{H.β}}\left(-x, y\right)$ equals $\mathord{\text{H.β}}\left(y, x\right)$.

$$
\mathord{\text{H.β}}\left(-x, y\right) = \mathord{\text{H.β}}\left(y, x\right)
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma β_neg_left : H.β (-x) y = H.β y x
```

## `β_neg_right`

**Lemma**

$\mathord{\text{H.β}}\left(x, -y\right)$ equals $\mathord{\text{H.β}}\left(y, x\right)$.

$$
\mathord{\text{H.β}}\left(x, -y\right) = \mathord{\text{H.β}}\left(y, x\right)
$$

**Lean declaration (line 30)**

```lean
@[simp] lemma β_neg_right : H.β x (-y) = H.β y x
```

## `conj_β`

**Lemma**

$\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{H.β}}\left(x, y\right)\right)$ equals $\mathord{\text{H.β}}\left(y, x\right)$.

$$
\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{H.β}}\left(x, y\right)\right) = \mathord{\text{H.β}}\left(y, x\right)
$$

**Lean declaration (line 32)**

```lean
@[simp] lemma conj_β : starRingEnd ℂ (H.β x y) = H.β y x
```

## `Rep.rho_zero_apply`

**Lemma**

$\mathord{\text{R.ρ}}\left(0, w\right)$ equals $w$.

$$
\mathord{\text{R.ρ}}\left(0, w\right) = w
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma Rep.rho_zero_apply : R.ρ 0 w = w
```

## `IsVacuum.integral_norm_sq_eq_one`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 36)**

```lean
lemma IsVacuum.integral_norm_sq_eq_one (he :
  H.IsVacuum μ e) : ∫ x, ‖e x‖ ^ 2 ∂μ = 1 := by simpa [he.2, he.3, he.4,
  ← Complex.ofReal_inj, ← integral_complex_ofReal, ← Complex.mul_conj'] using he.5 0 0
```

## `IsVacuum.norm_le_one`

**Lemma**

For any parameter of type $\mathord{\text{H.IsVacuum}}\left(\mu, e\right)$ $\mathord{\text{he}}$, $\left\lVert e\left(x\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, \mathord{\text{he}} : \mathord{\text{H.IsVacuum}}\left(\mu, e\right), \\
\left\lVert e\left(x\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1
```

## `Heisenberg.Rep.moveBy`

> For a Heisenberg representation ρ, an action A of G on W preserving β, and g in G, the
> Heisenberg representation x ↦ ρ(gx) on the same space.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 51)**

```lean
@[simps] def Heisenberg.Rep.moveBy (g : G) : H.Rep X :=
  ⟨(R.ρ <| g • ·), by simp [A.1], by simp, by fun_prop⟩
```

## `Heisenberg.Rep.moveBy_one`

**Lemma**

$\mathord{\text{R.moveBy}}\left(A, 1\right)$ equals $R$.

$$
\mathord{\text{R.moveBy}}\left(A, 1\right) = R
$$

**Lean declaration (line 54)**

```lean
@[simp] lemma Heisenberg.Rep.moveBy_one : R.moveBy A 1 = R
```

## `Instance 1`

**Typeclass instance**

Given parameter $E$, an instance of $\mathord{\text{NormedAddCommGroup}}\left(E\right)$ is available, an instance of $\mathord{\text{NormedSpace}}\left(\mathbb{C}, E\right)$ is available, parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, E\right)$ $V$, provide an instance of $\mathord{@}\mathord{\text{NormedSpace}}\left(\mathbb{C}, V, \mathord{\text{\_}}, \mathord{\text{NormedAddCommGroup.toSeminormedAddCommGroup}}\right)$.

$$
\mathord{@}\mathord{\text{NormedSpace}}\left(\mathbb{C}, V, \mathord{\text{\_}}, \mathord{\text{NormedAddCommGroup.toSeminormedAddCommGroup}}\right)
$$

**Lean declaration (line 56)**

```lean
noncomputable instance {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Submodule ℂ E) :
    @NormedSpace ℂ V _ NormedAddCommGroup.toSeminormedAddCommGroup
```

## Lean context

```lean
attribute [simp] Heisenberg.norm_eq_one Heisenberg.self_eq_one Heisenberg.Rep.norm_map
  Heisenberg.Rep.mul Heisenberg.MultiplierAction.Δ_one Heisenberg.MultiplierAction.Δ_inv

attribute [fun_prop] Heisenberg.cont Heisenberg.Rep.cont

variable {W} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} {X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] (R : H.Rep X) (x y w) {_ : MeasurableSpace W} {μ e}

namespace Heisenberg

end Heisenberg

variable {W : _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W] {μ e
  X : _} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X) {G} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] [ContinuousSMul G W] {c} (A : H.MultiplierAction μ e G c)
```
