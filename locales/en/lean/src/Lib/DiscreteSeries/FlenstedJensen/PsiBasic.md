# Mathematical notes on `PsiBasic.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/PsiBasic.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
> (known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> This file: Basic properties of the coefficient: polar formula, inversion, conjugation, values on
> K.

## `weightMinors_unitary_inv`

**Lemma**

For any parameter $w$, $\mathord{\text{weightMinors}}\left(w, \mathord{\text{g.1.1}}^{-1}\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{weightMinors}}\left(w, g\right)\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{weightMinors}}\left(w, \mathord{\text{g.1.1}}^{-1}\right) = \mathord{\text{conj}}\left(\mathord{\text{weightMinors}}\left(w, g\right)\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma weightMinors_unitary_inv w : weightMinors w g.1.1⁻¹ = conj (weightMinors w
  g)
```

## `Instance 1`

**Typeclass instance**

Given parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $J$, provide an instance of $\mathord{\text{SigmaCompactSpace}}\left(U\left(J\right)\right)$.

$$
\mathord{\text{SigmaCompactSpace}}\left(U\left(J\right)\right)
$$

**Lean declaration (line 19)**

```lean
instance {J : Matrix n n ℂ} : SigmaCompactSpace (U J)
```

## `dsCoeff_one`

> The function ψ_λ takes the value 1 at the identity matrix.

**Lemma**

$\mathord{\text{l.dsCoeff}}\left(1\right)$ equals $1$.

$$
\mathord{\text{l.dsCoeff}}\left(1\right) = 1
$$

**Lean declaration (line 22)**

```lean
@[simp] lemma dsCoeff_one : l.dsCoeff 1 = 1
```

## `dsCoeff_polar`

> For a parameter l = 2λ, p, q in K and z in U(diag ε) positive definite, ψ_λ(pzq⁻¹) = c_Λ⁻¹ ∫_K
> m_Λ(pu) conj(m_Λ(qu)) / m_{−μ}(u*zu) du, c_Λ = ∫_K |m_Λ|², Haar probability on K.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 28)**

```lean
lemma dsCoeff_polar (p q : maxCompactU ε) {z : USign ε} (hz : z.1.1.PosDef) :
  l.dsCoeff (p * z * q⁻¹ :) = (∫ u, weightMinors l.lowestKType (p * u.1) * conj (weightMinors
  l.lowestKType (q * u)) / weightMinors (-paramAddRho l) (u.1.1.1ᴴ * z * u) ∂haarK ε) /
  l.lowestKType.kTypeNormSq := by
    rw [dsCoeff_eq_flenstedJensen hg (mem_maxCompactU.1 (p * q⁻¹).2),
      flenstedJensen, ← integral_mul_left_eq_self _ q]
    · simp [mul_assoc]
    simpa [mul_assoc] using hz.isAccretive.conjTranspose_mul_mul (k := ↑q⁻¹)
```

## `dsCoeff_inv`

> For a parameter λ of gap h and g in U(diag ε), ψ_λ(g⁻¹) is the complex conjugate of ψ_λ(g).

**Lemma**

$\mathord{\text{l.dsCoeff}}\left(\uparrow g^{-1}\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{l.dsCoeff}}\left(g\right)\right)$.

$$
\mathord{\text{l.dsCoeff}}\left(\uparrow g^{-1}\right) = \mathord{\text{conj}}\left(\mathord{\text{l.dsCoeff}}\left(g\right)\right)
$$

**Lean declaration (line 38)**

```lean
lemma dsCoeff_inv : l.dsCoeff ↑g⁻¹ = conj (l.dsCoeff g)
```

## `dsCoeff_neg`

> For a parameter λ of gap h and g in U(diag ε), ψ_{−λ}(g) is the complex conjugate of ψ_λ(g).

**Lemma**

$\left(-l\right).\mathord{\text{dsCoeff}}\left(g\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{l.dsCoeff}}\left(g\right)\right)$.

$$
\left(-l\right).\mathord{\text{dsCoeff}}\left(g\right) = \mathord{\text{conj}}\left(\mathord{\text{l.dsCoeff}}\left(g\right)\right)
$$

**Lean declaration (line 45)**

```lean
@[simp] lemma dsCoeff_neg : (-l).dsCoeff g = conj (l.dsCoeff g)
```

## `dsCoeff_of_mem_maxCompactU`

> For a parameter λ of gap h and k in K = U(diag ε) ∩ U(n), ψ_λ(k) = m_Λ(k), the product of
> principal minors of weight Λ = λ + ρ − 2ρ_c.

**Lemma**

For any parameter $k$, assuming $k$ belongs to $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{l.dsCoeff}}\left(k\right)$ equals $\mathord{\text{weightMinors}}\left(\mathord{\text{l.lowestKType}}, k\right)$.

$$
\begin{gathered}
\forall\, k,\; \mathord{\text{hk}} : k \in \mathord{\text{maxCompactU}}\left(\varepsilon\right), \\
\mathord{\text{l.dsCoeff}}\left(k\right) = \mathord{\text{weightMinors}}\left(\mathord{\text{l.lowestKType}}, k\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma dsCoeff_of_mem_maxCompactU {k} (hk : k ∈ maxCompactU ε) : l.dsCoeff k =
  weightMinors l.lowestKType k
```

## Lean context

```lean
open Matrix MeasureTheory ComplexConjugate ComplexOrder U

variable {n} [Fintype n] {ε l h} (hg : @HasGap n _ ε l h) (g : USign ε)

attribute [local simp] flenstedJensen dsCoeff ne_of_gt

attribute [local simp↓ ←] maxCompactU.coe_inv principalMinor_coe_inv integral_conj

include hg
```
