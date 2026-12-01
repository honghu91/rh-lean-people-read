# Mathematical notes on `FockVacuum.lean`

Source file `src/Lib/Weil/Fock/FockVacuum.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
> result; see Lib.Weil.Fock.OscillatorPair).
> 
> This file: Sign projections, real multiplier as conjugate determinant of negative block, its norm
> bound. The Gaussian is a reproducing vacuum; integrability and polynomial growth bounds.

## `posProj_mul_self`

**Lemma**

$\mathord{\text{posProj}}\left(\varepsilon\right) \cdot \mathord{\text{posProj}}\left(\varepsilon\right)$ equals $\mathord{\text{posProj}}\left(\varepsilon\right)$ and ($\mathord{\text{posProj}}\left(\varepsilon, \mathord{\text{ᴴ}}\right)$ equals $\mathord{\text{posProj}}\left(\varepsilon\right)$ and $\mathord{\text{signMatrix}}\left(\varepsilon, \mathord{\text{ᴴ}}\right)$ equals $\mathord{\text{signMatrix}}\left(\varepsilon\right)$).

$$
\mathord{\text{posProj}}\left(\varepsilon\right) \cdot \mathord{\text{posProj}}\left(\varepsilon\right) = \mathord{\text{posProj}}\left(\varepsilon\right) \land \mathord{\text{posProj}}\left(\varepsilon, \mathord{\text{ᴴ}}\right) = \mathord{\text{posProj}}\left(\varepsilon\right) \land \mathord{\text{signMatrix}}\left(\varepsilon, \mathord{\text{ᴴ}}\right) = \mathord{\text{signMatrix}}\left(\varepsilon\right)
$$

**Lean declaration (line 17)**

```lean
@[simp] lemma posProj_mul_self : posProj ε * posProj ε = posProj ε ∧ (posProj ε)ᴴ = posProj ε ∧
  (signMatrix ε)ᴴ = signMatrix ε
```

## `signMatrix_eq_posProj_sub`

**Lemma**

$\mathord{\text{signMatrix}}\left(\varepsilon\right)$ equals $\mathord{\text{posProj}}\left(\varepsilon\right) - \left(1 - \mathord{\text{posProj}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{signMatrix}}\left(\varepsilon\right) = \mathord{\text{posProj}}\left(\varepsilon\right) - \left(1 - \mathord{\text{posProj}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 21)**

```lean
lemma signMatrix_eq_posProj_sub : signMatrix ε = posProj ε - (1 - posProj ε)
```

## `principalMinor_sign_eq_det`

**Lemma**

For any parameter $u$, $\mathord{\text{principalMinor}}\left(u, \left(\varepsilon\left(\mathord{\cdot}\right) = -1\right)\right)$ equals $\left(\mathord{\text{posProj}}\left(\varepsilon\right) + \left(1 - \mathord{\text{posProj}}\left(\varepsilon\right)\right) \cdot u\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, u, \\
\mathord{\text{principalMinor}}\left(u, \left(\varepsilon\left(\mathord{\cdot}\right) = -1\right)\right) = \left(\mathord{\text{posProj}}\left(\varepsilon\right) + \left(1 - \mathord{\text{posProj}}\left(\varepsilon\right)\right) \cdot u\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma principalMinor_sign_eq_det u : principalMinor u (ε · = -1) = (posProj ε + (1 - posProj ε) *
  u).det
```

## `realMultiplier`

> For u in the unitary group U(ε), the complex conjugate of the determinant of the
> negative–negative block d of u.

**Definition**

define $\mathord{\text{realMultiplier}}$ as $\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}, \left(\mathord{\text{principalMinor}}\left(u, \left(\varepsilon\left(\mathord{\cdot}\right) = -1\right)\right)\right)\right)$.

$$
\mathord{\text{realMultiplier}} = \mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}, \left(\mathord{\text{principalMinor}}\left(u, \left(\varepsilon\left(\mathord{\cdot}\right) = -1\right)\right)\right)\right)
$$

**Lean declaration (line 30)**

```lean
noncomputable def realMultiplier := starRingEnd _ (principalMinor u (ε · = -1))
```

## `norm_realMultiplier_le`

**Lemma**

$\left\lVert \mathord{\text{realMultiplier}}\left(u\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{u.1.1}} \right\rVert^{\mathord{\text{Fintype.card}}\left(\iota\right)}$.

$$
\left\lVert \mathord{\text{realMultiplier}}\left(u\right) \right\rVert \le \left\lVert \mathord{\text{u.1.1}} \right\rVert^{\mathord{\text{Fintype.card}}\left(\iota\right)}
$$

**Lean declaration (line 32)**

```lean
lemma norm_realMultiplier_le : ‖realMultiplier u‖ ≤ ‖u.1.1‖ ^ Fintype.card
  ι
```

## `beta_mul_realVac`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 44)**

```lean
lemma beta_mul_realVac : (realHeis ε).β y x * realVac (x - y) = realVac x * realVac y * exp
  (star (holCoord ε y) ⬝ᵥ holCoord ε x) := by simp [posProj, dotProduct]; grind [conj_conj]
```

## `integrable_exp_mul_realVac`

> For every real C, the function u ↦ exp(C‖u‖) exp(−|u|²/2) on ℂ^ι, with ‖u‖ the maximum norm
> and |u| the Euclidean norm, is integrable for the normalised Lebesgue measure `realMeasure`.

**Lemma**

For any parameter $C$, $\mathord{\text{Integrable}}\left(u \mapsto \left(C \cdot \left\lVert u \right\rVert\right).\mathord{\text{exp}} \cdot \left\lVert \mathord{\text{realVac}}\left(u\right) \right\rVert, \mathord{\text{realMeasure}}\left(\iota\right)\right)$ holds.

$$
\begin{gathered}
\forall\, C, \\
\mathord{\text{Integrable}}\left(u \mapsto \left(C \cdot \left\lVert u \right\rVert\right).\mathord{\text{exp}} \cdot \left\lVert \mathord{\text{realVac}}\left(u\right) \right\rVert, \mathord{\text{realMeasure}}\left(\iota\right)\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma integrable_exp_mul_realVac C : Integrable (fun u ↦ (C * ‖u‖).exp * ‖realVac u‖) (realMeasure
  ι)
```

## `isVacuum_realVac`

**Typeclass instance**

provide an instance of $\mathord{\text{realHeis}}\left(\varepsilon\right).\mathord{\text{IsVacuum}}\left(\mathord{\text{realMeasure}}\left(\iota\right), \mathord{\text{realVac}}\right)$.

$$
\mathord{\text{realHeis}}\left(\varepsilon\right).\mathord{\text{IsVacuum}}\left(\mathord{\text{realMeasure}}\left(\iota\right), \mathord{\text{realVac}}\right)
$$

**Lean declaration (line 54)**

```lean
instance isVacuum_realVac :
  (realHeis ε).IsVacuum (realMeasure ι) realVac
```

## `norm_holCoord`

**Lemma**

$\left\lVert \mathord{\text{holCoord}}\left(\varepsilon, y\right) \right\rVert$ equals $\left\lVert y \right\rVert$ and (For any parameter $i$, $\left\lVert \mathord{\text{holCoord}}\left(\varepsilon, y, i\right) \right\rVert$ equals $\left\lVert y\left(i\right) \right\rVert$).

$$
\left\lVert \mathord{\text{holCoord}}\left(\varepsilon, y\right) \right\rVert = \left\lVert y \right\rVert \land \left(\forall\, i,\quad \left\lVert \mathord{\text{holCoord}}\left(\varepsilon, y, i\right) \right\rVert = \left\lVert y\left(i\right) \right\rVert\right)
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma norm_holCoord : ‖holCoord ε y‖ = ‖y‖ ∧ ∀ i, ‖holCoord ε y i‖ = ‖y i‖
```

## `exists_norm_eval_le_exp`

**Lemma**

There exists parameter $k$, $C$ such that For any parameter $l$, $\left\lVert \mathord{\text{eval}}\left(l, P\right) \right\rVert$ is less than or equal to $\left\lvert C \right\rvert \cdot \mathord{\text{.exp}}\left(\left(k : \mathbb{N}\right) \cdot \left\lVert l \right\rVert\right)$.

$$
\exists\, k, C,\quad \forall\, l,\quad \left\lVert \mathord{\text{eval}}\left(l, P\right) \right\rVert \le \left\lvert C \right\rvert \cdot \mathord{\text{.exp}}\left(\left(k : \mathbb{N}\right) \cdot \left\lVert l \right\rVert\right)
$$

**Lean declaration (line 64)**

```lean
lemma exists_norm_eval_le_exp : ∃ k C, ∀ l, ‖eval l P‖ ≤ |C| * .exp ((k : ℕ) * ‖l‖)
```

## Lean context

```lean
open Matrix Fintype Norms.L2Operator Sgn MeasureTheory Complex ComplexOrder Finset MvPolynomial

section

variable {ι} [Fintype ι] {ε : ι → _} (u : USign ε)

attribute [local simp] posProj signMatrix

omit [Fintype ι] in

attribute [simp] signMatrix_mul_self

end

variable {ι} [Fintype ι] {ε : ι → _} (x y) (P : MvPolynomial ι ℂ)

attribute [local simp] holCoord_eq realHeis realVac sum_div signMatrix_eq_posProj_sub

attribute [local simp ←] exp_add sum_neg_distrib integral_const_mul sum_add_distrib sum_sub_distrib
```
