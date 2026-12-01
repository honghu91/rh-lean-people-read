# Mathematical notes on `FlenstedJensenInvariance.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/FlenstedJensenInvariance.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
> (known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> This file: Flensted-Jensen integral is analytic and independent of the accretive splitting.

## `twoRho_lt_twoRho`

**Lemma**

For any parameter $l$, parameter of type $n$ $a$, $b$, assuming $l\left(a\right)$ is less than $l\left(b\right)$ (denoted by $o$), $\mathord{\text{twoRho}}\left(l, \top, a\right)$ is less than $\mathord{\text{twoRho}}\left(l, \top, b\right)$.

$$
\begin{gathered}
\forall\, l,\; a, b : n,\; o : l\left(a\right) < l\left(b\right), \\
\mathord{\text{twoRho}}\left(l, \top, a\right) < \mathord{\text{twoRho}}\left(l, \top, b\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma twoRho_lt_twoRho {l} {a b : n} (o : l a < l b) : twoRho l ⊤ a < twoRho l ⊤ b
```

## `analyticAt_matrix_inv`

**Lemma**

assuming $\mathord{\text{s.det}}$ does not equal $0$ (denoted by $h$), $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \left(\mathord{\cdot}^{-1}\right), s\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{s.det}} \ne 0, \\
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \left(\mathord{\cdot}^{-1}\right), s\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
@[fun_prop] lemma analyticAt_matrix_inv (h : s.det ≠ 0) : AnalyticAt ℂ (·⁻¹) s
```

## `fderiv_eq_of_borel_equivariant`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 21)**

```lean
lemma fderiv_eq_of_borel_equivariant {f o w D i j} (hf : HasFDerivAt (𝕜 := ℂ) f D s) (hY : o j ≤
  o i) (m : ε i = ε j) (c : _ → _) (h : ∀ᶠ x in nhds s, ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-o) b →
  x = c b → f x = diagChar w b * f s)
  (e : ∀ t : ℂ, s + t • v = c (1 + t • single i j 1) := by simp [mul_add, add_mul, -smul_single])
  : D v = ite (i = j) (w i : ℂ) 0 * f s := by simpa [single, ite_and, comm] using
  ((hf.hasLineDerivAt v).unique (((HasDerivAt.fun_finsetProd fun _ _ ↦ (hasDerivAt_zpow _ _ (by
  simp)).comp 0 ((hasDerivAt_mul_const _).const_add _)).mul_const _).congr_of_eventuallyEq (.mp
  (ContinuousAt.eventually_ne (by fun_prop) (by simp)) (.mono (Continuous.tendsto' (by fun_prop) _ s
  (by simp) h) fun t ↦ (· _ (by simp; grind) ⟨by simp; grind, ·⟩ (e t))))))
```

## `isAnalyticFamily_flenstedJensen`

**Lemma**

For any parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, parameter $a$, parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, a, \mathord{\text{g.1.1}}\right)$ $h$, assuming $a\left(g\right)$ equals $\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right)$ (denoted by $e$), $\mathord{\text{IsAnalyticFamily}}\left(x,\;k : \mathord{\text{maxCompactU}}\left(\varepsilon\right) \mapsto \frac{\mathord{\text{weightMinors}}\left(\mathord{\text{l.lowestKType}}, a\left(x\right) \cdot k\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{weightMinors}}\left(\mathord{\text{l.lowestKType}}, k\right)\right)}{\mathord{\text{weightMinors}}\left(-\mathord{\text{paramAddRho}}\left(l\right), \mathord{\text{k.1.1.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \left(a\left(x\right)^{-1} \cdot x\right) \cdot k\right)}, g\right)$ holds.

$$
\begin{gathered}
\forall\, l : \mathord{\text{HCParam}}\left(\varepsilon\right),\; a,\; h : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, a, \mathord{\text{g.1.1}}\right),\; e : a\left(g\right) = \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right), \\
\mathord{\text{IsAnalyticFamily}}\left(x,\;k : \mathord{\text{maxCompactU}}\left(\varepsilon\right) \mapsto \frac{\mathord{\text{weightMinors}}\left(\mathord{\text{l.lowestKType}}, a\left(x\right) \cdot k\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{weightMinors}}\left(\mathord{\text{l.lowestKType}}, k\right)\right)}{\mathord{\text{weightMinors}}\left(-\mathord{\text{paramAddRho}}\left(l\right), \mathord{\text{k.1.1.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \left(a\left(x\right)^{-1} \cdot x\right) \cdot k\right)}, g\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma isAnalyticFamily_flenstedJensen (l : HCParam ε) {a} (h : AnalyticAt ℂ a g.1.1) (e : a g =
  blockDiagPart ε g) : IsAnalyticFamily (fun x (k : maxCompactU
  ε) ↦ weightMinors l.lowestKType (a x * k) * conj (weightMinors l.lowestKType k) / weightMinors
  (-paramAddRho l) (k.1.1.1ᴴ * ((a x)⁻¹ * x) * k)) g
```

## `HCParam.analyticAt_dsCoeff`

> For every integer vector l = 2λ, the function ψ_λ on complex n×n matrices is complex
> analytic at every point g of U(diag ε).

**Lemma**

$\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{l.dsCoeff}}, g\right)$ holds.

$$
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{l.dsCoeff}}, g\right)
$$

**Lean declaration (line 42)**

```lean
lemma HCParam.analyticAt_dsCoeff : AnalyticAt ℂ l.dsCoeff g
```

## `HCParam.HasGap.paramAddRho_lt_iff`

**Lemma**

For any parameter $i$, $j$, $\mathord{\text{paramAddRho}}\left(l, i\right)$ is less than $\mathord{\text{paramAddRho}}\left(l, j\right)$ if and only if $l\left(i\right)$ is less than $l\left(j\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\mathord{\text{paramAddRho}}\left(l, i\right) < \mathord{\text{paramAddRho}}\left(l, j\right) \iff l\left(i\right) < l\left(j\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma HCParam.HasGap.paramAddRho_lt_iff {i j} : paramAddRho l i < paramAddRho l j ↔
  l i < l j
```

## `HCParam.HasGap.isKDominant_neg_paramAddRho`

**Lemma**

$\mathord{\text{IsKDominant}}\left(1, l, -\mathord{\text{paramAddRho}}\left(l\right)\right)$ holds.

$$
\mathord{\text{IsKDominant}}\left(1, l, -\mathord{\text{paramAddRho}}\left(l\right)\right)
$$

**Lean declaration (line 52)**

```lean
lemma HCParam.HasGap.isKDominant_neg_paramAddRho :
  IsKDominant 1 l (-paramAddRho l)
```

## `HCParam.HasGap.isKDominant_lowestKType`

> If l = 2λ is a parameter of gap h, then Λ = λ + ρ − 2ρ_c is K-dominant: Λ_j ≤ Λ_i whenever
> ε_i = ε_j and l_i > l_j.

**Lemma**

$\mathord{\text{IsKDominant}}\left(\varepsilon, -l, \mathord{\text{l.lowestKType}}\right)$ holds.

$$
\mathord{\text{IsKDominant}}\left(\varepsilon, -l, \mathord{\text{l.lowestKType}}\right)
$$

**Lean declaration (line 57)**

```lean
lemma HCParam.HasGap.isKDominant_lowestKType : IsKDominant ε (-l) l.lowestKType
```

## `flenstedJensen_eq_of_accretive`

> Let l be a parameter of some gap (hypothesis `hg`), a and b block diagonal for ε with a⁻¹g and
> b⁻¹g of positive definite hermitian part. Then Ξ(b, b⁻¹g) = Ξ(a, a⁻¹g), Ξ = `flenstedJensen` (for
> any matrix g).

**Lemma**

For any parameter $g$, $a$, $b$, parameter of type $\left(a^{-1} \cdot g\right).\mathord{\text{IsAccretive}}$ $\mathord{\text{h1}}$, parameter of type $\left(b^{-1} \cdot g\right).\mathord{\text{IsAccretive}}$ $\mathord{\text{h2}}$, assuming $a$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$ (denoted by $\mathord{\text{ha}}$) and $b$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$ (denoted by $\mathord{\text{hb}}$), $\mathord{\text{l.flenstedJensen}}\left(b, b^{-1} \cdot g\right)$ equals $\mathord{\text{l.flenstedJensen}}\left(a, a^{-1} \cdot g\right)$.

$$
\begin{gathered}
\forall\, g, a, b,\; \mathord{\text{ha}} : a \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right),\; \mathord{\text{h1}} : \left(a^{-1} \cdot g\right).\mathord{\text{IsAccretive}},\; \mathord{\text{hb}} : b \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right),\; \mathord{\text{h2}} : \left(b^{-1} \cdot g\right).\mathord{\text{IsAccretive}}, \\
\mathord{\text{l.flenstedJensen}}\left(b, b^{-1} \cdot g\right) = \mathord{\text{l.flenstedJensen}}\left(a, a^{-1} \cdot g\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma flenstedJensen_eq_of_accretive {g a b} (ha : a ∈ blockDiagAlg ε) (h1 :
  (a⁻¹ * g).IsAccretive) (hb : b ∈ blockDiagAlg ε) (h2 : (b⁻¹ * g).IsAccretive) :
  l.flenstedJensen b (b⁻¹ * g) = l.flenstedJensen a (a⁻¹ * g)
```

## `dsCoeff_eq_flenstedJensen`

> Independence of the splitting: for a parameter l = 2λ of some gap, g in U(diag ε) and a
> block diagonal matrix a such that a⁻¹g has positive definite hermitian part, ψ_λ(g) is the
> normalised integral `HCParam.flenstedJensen` at (a, a⁻¹g).

**Lemma**

For any parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $g$, parameter $a$, parameter of type $\left(a^{-1} \cdot g\right).\mathord{\text{IsAccretive}}$ $h$, assuming $a$ belongs to $\mathord{\text{blockDiagAlg}}\left(\varepsilon\right)$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{l.dsCoeff}}\left(g\right)$ equals $\mathord{\text{l.flenstedJensen}}\left(a, a^{-1} \cdot g\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{USign}}\left(\varepsilon\right),\; a,\; \mathord{\text{ha}} : a \in \mathord{\text{blockDiagAlg}}\left(\varepsilon\right),\; h : \left(a^{-1} \cdot g\right).\mathord{\text{IsAccretive}}, \\
\mathord{\text{l.dsCoeff}}\left(g\right) = \mathord{\text{l.flenstedJensen}}\left(a, a^{-1} \cdot g\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma dsCoeff_eq_flenstedJensen {g : USign ε} {a} (ha : a ∈ blockDiagAlg ε) (h :
  (a⁻¹ * g).IsAccretive) : l.dsCoeff g = l.flenstedJensen a (a⁻¹ * g)
```

## Lean context

```lean
open Matrix MeasureTheory Finset ComplexConjugate ComplexOrder Norms.L2Operator ContinuousMap

variable {n} [Fintype n] (ε) {l h} (hg : @HasGap n _ ε l h) {s v : Matrix n n ℂ}

attribute [local simp] add_mul Fintype.sum_prod_type diagChar twoRho mem_blockDiagAlg le_of_lt
  conj_weightMinors BlockTriangular

variable {ε} (g : USign ε)

include hg

grind_pattern twoRho_lt_twoRho => paramAddRho l a, paramAddRho l b
```
