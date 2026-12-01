# Mathematical notes on `RepresentationDefs.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/RepresentationDefs.lean`

Declarations identified: 51.
Declarations shown in the original Lean: 20.

See the Lean context at the end for file-level parameters and notation.

> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
> (known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic vectors
> (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).
> 
> This file: Parameters, lowest K-type, Flensted-Jensen integral, coefficient, degree and kernel for
> U(p,q). Holomorphic functions of weight u on G·B, highest coefficient, dominance, torus.
> gl_n-modules, unitarisable Banach representations, derivatives, K-highest vectors, Casimir elements,
> root cone.

## `unitaryLie`

> The Lie algebra of U(J): the real vector space of complex matrices X with X*J + JX = 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 22)**

```lean
def unitaryLie := (⟨⟨⟨{X | Xᴴ * J + J * X = 0}, by grind [conjTranspose_add, add_mul, mul_add]⟩, by
    simp⟩, by simp_all [star, ← smul_add]⟩ : Submodule ℝ _)
```

## `expU`

> For X with X*J+JX=0, the matrix exponential exp X as an element of the group U(J).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 27)**

```lean
@[simps! coe_val] def expU {J} (X : @unitaryLie n _ J) : U J := ⟨X.1.isUnit_exp.unit, by
  simpa [U, ← exp_conjTranspose] using! SemiconjBy.exp_neg_mul_mul_exp_eq_self
    (neg_mul _ J ▸ eq_neg_of_add_eq_zero_right X.2 :)⟩
```

## `weightMinors`

> The function m_l(g): the product over t ∈ ℤ of the principal minor of g on {i : l_i ≥ t},
> each factor with t ≤ 0 divided by det g.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 33)**

```lean
def weightMinors g := ∏ᶠ t, principalMinor g (t ≤ l ·) / ite (t ≤ 0) g.det 1
```

## `gapThreshold`

> For an index set of size n and a natural number A, the real number 500n³+A.

**Abbreviation**

Given parameter $n$, $n$ is a finite type, natural number $A$, define $\mathord{\text{gapThreshold}}\left(n, A\right)$ as $500 \cdot \mathord{\text{card}}\left(n\right)^{3} + A$ with values of type $\mathbb{R}$.

$$
\mathord{\text{gapThreshold}}\left(n, A\right) = 500 \cdot \mathord{\text{card}}\left(n\right)^{3} + A
$$

**Lean declaration (line 36)**

```lean
abbrev gapThreshold n [Fintype n] (A : ℕ) : ℝ := 500 * card n ^ 3 + A
```

## `twoRho`

> The vector with i-th entry #{j : r(i,j), l_j < l_i} − #{j : r(i,j), l_i < l_j}: the sum of
> the roots selected by r that are positive for l.

**Definition**

Given parameter $r$, an instance of $\mathord{\text{DecidableRel}}\left(r\right)$ is available, parameter $i$, define $\mathord{\text{twoRho}}\left(r, i\right)$ as $\left(\#\left\{ j \;\middle|\; r\left(i, j\right) \land l\left(j\right) < l\left(i\right) \right\} - \#\left\{ j \;\middle|\; r\left(i, j\right) \land l\left(i\right) < l\left(j\right) \right\} : \mathbb{Z}\right)$.

$$
\mathord{\text{twoRho}}\left(r, i\right) = \left(\#\left\{ j \;\middle|\; r\left(i, j\right) \land l\left(j\right) < l\left(i\right) \right\} - \#\left\{ j \;\middle|\; r\left(i, j\right) \land l\left(i\right) < l\left(j\right) \right\} : \mathbb{Z}\right)
$$

**Lean declaration (line 40)**

```lean
def twoRho r [DecidableRel r] i := (#{j | r i j ∧ l j < l i} - #{j | r i j ∧ l i < l j} : ℤ)
```

## `paramAddRho`

> The integer vector μ with entries (l_i + 2ρ_i)/2 rounded down, ρ the half sum of roots
> positive for l; it is λ+ρ for a parameter l = 2λ.

**Definition**

Given parameter $i$, define $\mathord{\text{paramAddRho}}\left(i\right)$ as $\frac{l\left(i\right) + \mathord{\text{twoRho}}\left(l, \top, i\right)}{2}$.

$$
\mathord{\text{paramAddRho}}\left(i\right) = \frac{l\left(i\right) + \mathord{\text{twoRho}}\left(l, \top, i\right)}{2}
$$

**Lean declaration (line 44)**

```lean
def paramAddRho i := (l i + twoRho l ⊤ i) / 2
```

## `weylDimensionPoly`

> For l = 2λ, the product of λ_i − λ_j over all pairs of indices with λ_j < λ_i, divided by
> ∏_{i<n} i!.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 48)**

```lean
def weylDimensionPoly := (∏ i, ∏ j with l j < l i, (l i - l j : ℝ) / 2) / ∏ i ∈ range (card n),
  ↑i.factorial
```

## `maxCompactU`

> The subgroup U(diag ε)∩U(n) of U(diag ε), consisting of the elements that are unitary
> matrices.

**Definition**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, define $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ as $U\left(1\right).\mathord{\text{subgroupOf}}\left(U\left(\mathord{\text{signMatrix}}\left(\varepsilon\right)\right)\right)$.

$$
\mathord{\text{maxCompactU}}\left(\varepsilon\right) = U\left(1\right).\mathord{\text{subgroupOf}}\left(U\left(\mathord{\text{signMatrix}}\left(\varepsilon\right)\right)\right)
$$

**Lean declaration (line 53)**

```lean
def maxCompactU (ε : n → ℤˣ) := (U 1).subgroupOf (U (signMatrix ε))
```

## `Instance 1`

**Typeclass instance**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, provide an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{maxCompactU}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(\mathord{\text{maxCompactU}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 55)**

```lean
instance (ε : n → ℤˣ) : CompactSpace (maxCompactU ε)
```

## `haarK`

> The Haar measure of total mass one on the compact group K=U(diag ε)∩U(n).

**Definition**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, define $\mathord{\text{haarK}}\left(\varepsilon\right)$ as $\mathord{\text{.haarMeasure}}\left(\top\right)$ with values of type $\mathord{\text{MeasureTheory.Measure}}\left(\mathord{\text{maxCompactU}}\left(\varepsilon\right)\right)$.

$$
\mathord{\text{haarK}}\left(\varepsilon\right) = \mathord{\text{.haarMeasure}}\left(\top\right)
$$

**Lean declaration (line 59)**

```lean
def haarK (ε : n → ℤˣ) : MeasureTheory.Measure (maxCompactU ε) := .haarMeasure ⊤
```

## `entryMask`

> For a relation r on indices, the continuous complex-linear map on matrices keeping entry
> (i,j) when r(i,j) holds and replacing it by zero otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 63)**

```lean
@[simp] def entryMask r [DecidableRel r] := (⟨⟨(of fun i j ↦ if r i j then · i j
  else 0), by aesop⟩, by aesop⟩ : Matrix n n ℂ →ₗ[ℂ] _).toContinuousLinearMap
```

## `blockDiagPart`

> For signs ε and a matrix g, the matrix keeping the entries g_ij with ε_i=ε_j and having zero
> elsewhere.

**Definition**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, define $\mathord{\text{blockDiagPart}}\left(\varepsilon\right)$ as $\mathord{\text{entryMask}}\left(\left(\varepsilon\left(\mathord{\cdot}\right) = \varepsilon\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{blockDiagPart}}\left(\varepsilon\right) = \mathord{\text{entryMask}}\left(\left(\varepsilon\left(\mathord{\cdot}\right) = \varepsilon\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 68)**

```lean
def blockDiagPart (ε : n → ℤˣ) := entryMask (ε · = ε ·)
```

## `HCParam`

> Integer vectors indexed by n, attached to the signs ε; they serve as doubled Harish-Chandra
> parameters l = 2λ and as integral weights of U(diag ε).

**Abbreviation**

Given type $n$, parameter of type $n \to \mathord{\text{ℤˣ}}$ $\mathord{\text{\_}}$, define $\mathord{\text{HCParam}}\left(n, \mathord{\text{\_}}\right)$ as $n \to \mathbb{Z}$.

$$
\mathord{\text{HCParam}}\left(n, \mathord{\text{\_}}\right) = n \to \mathbb{Z}
$$

**Lean declaration (line 72)**

```lean
abbrev HCParam {n : Type*} (_ : n → ℤˣ) := n → ℤ
```

## `toHCParam`

> The integer vector l, regarded as a doubled parameter or weight for the signs ε.

**Abbreviation**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, parameter of type $n \to \mathbb{Z}$ $l$, define $\mathord{\text{toHCParam}}\left(\varepsilon, l\right)$ as $l$ with values of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$.

$$
\mathord{\text{toHCParam}}\left(\varepsilon, l\right) = l
$$

**Lean declaration (line 75)**

```lean
abbrev toHCParam (ε : n → ℤˣ) (l : n → ℤ) : HCParam ε := l
```

## `HCParam.compactForm`

> The same integer vector l, regarded for the signs all equal to 1, that is for the compact
> group U(n).

**Abbreviation**

Given parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, define $\mathord{\text{HCParam.compactForm}}\left(l\right)$ as $\mathord{\text{toHCParam}}\left(1, l\right)$.

$$
\mathord{\text{HCParam.compactForm}}\left(l\right) = \mathord{\text{toHCParam}}\left(1, l\right)
$$

**Lean declaration (line 79)**

```lean
abbrev HCParam.compactForm (l : HCParam ε) := toHCParam 1 l
```

## `HCParam.kTypeNormSq`

> For an integral weight l, the number c_l = ∫_K |m_l(k)|² dk, with K = U(diag ε) ∩ U(n) of
> mass one and m_l = `weightMinors`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 83)**

```lean
abbrev HCParam.kTypeNormSq (l : HCParam ε) := ∫ k, ‖weightMinors l k‖ ^ 2 ∂haarK ε
```

## `HCParam.HasGap`

> l = 2λ is a parameter of gap h: λ has distinct entries in (n−1)/2 + ℤ, and |λ_i − λ_j| ≥ h
> whenever ε_i ≠ ε_j.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 87)**

```lean
class HCParam.HasGap (l : HCParam ε) (h : outParam ℝ) where
  injective : l.Injective
  parity i : Even (l i + card n - 1)
  gap i j : ε i ≠ ε j → 2 * h ≤ |l i - l j|
```

## `HCParam.HasLargeGap`

> l = 2λ is a parameter of gap 500n³ + A, where n is the size of the index set.

**Abbreviation**

Given parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, parameter $A$, define $\mathord{\text{HCParam.HasLargeGap}}\left(l, A\right)$ as $\mathord{\text{l.HasGap}}\left(\mathord{\text{gapThreshold}}\left(n, A\right)\right)$.

$$
\mathord{\text{HCParam.HasLargeGap}}\left(l, A\right) = \mathord{\text{l.HasGap}}\left(\mathord{\text{gapThreshold}}\left(n, A\right)\right)
$$

**Lean declaration (line 93)**

```lean
abbrev HCParam.HasLargeGap (l : HCParam ε) A := l.HasGap (gapThreshold n A)
```

## `HCParam.lowestKType`

> For a parameter l = 2λ, the weight Λ = λ + ρ − 2ρ_c, with ρ, ρ_c the half sums of all and of
> the compact roots positive for λ.

**Definition**

Given parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, define $\mathord{\text{HCParam.lowestKType}}\left(l\right)$ as $i \mapsto \mathord{\text{paramAddRho}}\left(l, i\right) - \mathord{\text{twoRho}}\left(l, \left(\varepsilon\left(\mathord{\cdot}\right) = \varepsilon\left(\mathord{\cdot}\right)\right), i\right)$ with values of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$.

$$
\mathord{\text{HCParam.lowestKType}}\left(l\right) = i \mapsto \mathord{\text{paramAddRho}}\left(l, i\right) - \mathord{\text{twoRho}}\left(l, \left(\varepsilon\left(\mathord{\cdot}\right) = \varepsilon\left(\mathord{\cdot}\right)\right), i\right)
$$

**Lean declaration (line 97)**

```lean
def HCParam.lowestKType (l : HCParam ε) : HCParam ε := fun i ↦
  paramAddRho l i - twoRho l (ε · = ε ·) i
```

## `HCParam.casimirValue`

> For l = 2λ, the real number c(λ) = |λ|² − |ρ|², with ρ the half sum of the roots positive
> for λ.

**Definition**

Given parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, define $\mathord{\text{HCParam.casimirValue}}\left(l\right)$ as $\sum_{i} \frac{\left(l\left(i\right)^{2} - \mathord{\text{twoRho}}\left(l, \top, i\right)^{2} : \mathbb{R}\right)}{4}$.

$$
\mathord{\text{HCParam.casimirValue}}\left(l\right) = \sum_{i} \frac{\left(l\left(i\right)^{2} - \mathord{\text{twoRho}}\left(l, \top, i\right)^{2} : \mathbb{R}\right)}{4}
$$

**Lean declaration (line 102)**

```lean
def HCParam.casimirValue (l : HCParam ε) := ∑ i, (l i ^ 2 - twoRho l ⊤ i ^ 2 : ℝ) / 4
```

## `HCParam.flenstedJensen`

> Flensted-Jensen's integral, normalised: c_Λ⁻¹ ∫_K m_Λ(gk) conj(m_Λ(k)) / m_{−μ}(k*zk) dk for
> matrices g, z, with μ = λ + ρ, c_Λ = ∫_K |m_Λ|², l = 2λ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 106)**

```lean
def HCParam.flenstedJensen (l : HCParam ε) (g z : Matrix n n ℂ) :=
    (∫ k, weightMinors l.lowestKType (g * k) * conj (weightMinors l.lowestKType k) / weightMinors
  (-paramAddRho l) (k.1.1.1ᴴ * z * k) ∂haarK ε) / l.lowestKType.kTypeNormSq
```

## `HCParam.dsCoeff`

> The function ψ_λ on matrices: the normalised Flensted-Jensen integral `HCParam.flenstedJensen`
> at (a, a⁻¹g), with a the block diagonal part of g for the signs ε.

**Definition**

Given parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $g$, define $\mathord{\text{HCParam.dsCoeff}}\left(l, g\right)$ as $\mathord{\text{l.flenstedJensen}}\left(\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right), \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right)^{-1} \cdot g\right)$.

$$
\mathord{\text{HCParam.dsCoeff}}\left(l, g\right) = \mathord{\text{l.flenstedJensen}}\left(\mathord{\text{blockDiagPart}}\left(\varepsilon, g\right), \mathord{\text{blockDiagPart}}\left(\varepsilon, g\right)^{-1} \cdot g\right)
$$

**Lean declaration (line 112)**

```lean
def HCParam.dsCoeff (l : HCParam ε) (g : Matrix n n ℂ) :=
  l.flenstedJensen (blockDiagPart ε g) ((blockDiagPart ε g)⁻¹ * g)
```

## `HCParam.formalDegree`

> The degree deg_λ: the inverse of the integral of |ψ_λ(g)|² over U(diag ε), for l = 2λ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 118)**

```lean
def HCParam.formalDegree := (∫ g : USign ε, ‖l.dsCoeff g‖ ^ 2)⁻¹
```

## `HCParam.dsKernel`

> The function e_λ on U(diag ε) given by e_λ(g) = deg_λ times the complex conjugate of ψ_λ(g),
> for l = 2λ.

**Definition**

Given parameter of type $\mathord{\text{USign}}\left(\varepsilon\right)$ $g$, define $\mathord{\text{HCParam.dsKernel}}\left(g\right)$ as $\mathord{\text{l.formalDegree}} \cdot \mathord{\text{conj}}\left(\mathord{\text{l.dsCoeff}}\left(g\right)\right)$.

$$
\mathord{\text{HCParam.dsKernel}}\left(g\right) = \mathord{\text{l.formalDegree}} \cdot \mathord{\text{conj}}\left(\mathord{\text{l.dsCoeff}}\left(g\right)\right)
$$

**Lean declaration (line 122)**

```lean
def HCParam.dsKernel (g : USign ε) := l.formalDegree * conj (l.dsCoeff g)
```

## `negCount`

> The number of indices i with sign a_i = −1.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 127)**

```lean
@[local simp] def negCount := card {x // a x = -1}
```

## `negCount_neg_add`

**Lemma**

$\mathord{\text{negCount}}\left(-a\right) + \mathord{\text{negCount}}\left(a\right)$ equals $\mathord{\text{card}}\left(\alpha\right)$.

$$
\mathord{\text{negCount}}\left(-a\right) + \mathord{\text{negCount}}\left(a\right) = \mathord{\text{card}}\left(\alpha\right)
$$

**Lean declaration (line 129)**

```lean
lemma negCount_neg_add : negCount (-a) + negCount a =
  card α
```

## `negCount_sumElim`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 132)**

```lean
@[simp] lemma negCount_sumElim : negCount (a ⊕ᵥ b) = negCount a + negCount b :=
  (card_congr subtypeSum).trans card_sum
```

## `negCount_one_and_neg_one`

**Lemma**

$\mathord{\text{negCount}}\left(\left(1 : \alpha \to \mathord{\text{ℤˣ}}\right)\right)$ equals $0$ and $\mathord{\text{negCount}}\left(\left(-1 : \alpha \to \mathord{\text{\_}}\right)\right)$ equals $\mathord{\text{card}}\left(\alpha\right)$.

$$
\mathord{\text{negCount}}\left(\left(1 : \alpha \to \mathord{\text{ℤˣ}}\right)\right) = 0 \land \mathord{\text{negCount}}\left(\left(-1 : \alpha \to \mathord{\text{\_}}\right)\right) = \mathord{\text{card}}\left(\alpha\right)
$$

**Lean declaration (line 135)**

```lean
@[simp] lemma negCount_one_and_neg_one : negCount (1 : α → ℤˣ) = 0 ∧ negCount (-1 : α → _) =
  card α
```

## `exists_equiv_of_card_neg`

**Lemma**

For any parameter $a$, assuming $\mathord{\text{card}}\left(\alpha\right)$ equals $\mathord{\text{card}}\left(\beta\right)$ (denoted by $h$) and $\mathord{\text{negCount}}\left(a\right)$ equals $\mathord{\text{negCount}}\left(b\right)$ (denoted by $h'$), There exists parameter of type $\alpha \simeq \beta$ $e$ such that $b \circ e$ equals $a$.

$$
\begin{gathered}
\forall\, a,\; h : \mathord{\text{card}}\left(\alpha\right) = \mathord{\text{card}}\left(\beta\right),\; h' : \mathord{\text{negCount}}\left(a\right) = \mathord{\text{negCount}}\left(b\right), \\
\exists\, e : \alpha \simeq \beta,\quad b \circ e = a
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma exists_equiv_of_card_neg {a} (h : card α = card β) (h' : negCount a = negCount b) : ∃ e :
    α ≃ β, b ∘ e = a
```

## `diagChar`

> For an integer vector w and a complex square matrix b, the product over i of the diagonal
> entries b_ii raised to the power w_i.

**Definition**

Given parameter of type $n \to \mathbb{Z}$ $w$, parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $b$, define $\mathord{\text{diagChar}}\left(w, b\right)$ as $\prod_{i} b\left(i, i\right)^{w\left(i\right)}$.

$$
\mathord{\text{diagChar}}\left(w, b\right) = \prod_{i} b\left(i, i\right)^{w\left(i\right)}
$$

**Lean declaration (line 144)**

```lean
def diagChar (w : n → ℤ) (b : Matrix n n ℂ) := ∏ i, b i i ^ w i
```

## `IsBorelMatrix`

> The matrix b is invertible and upper triangular for the order o: b_ij = 0 whenever o_j <
> o_i.

**Definition of the proposition**

For any parameter of type $n \to \mathbb{Z}$ $o$, parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $b$, $\mathord{\text{b.BlockTriangular}}\left(o\right)$ holds and $\mathord{\text{b.det}}$ does not equal $0$.

$$
\begin{gathered}
\forall\, o : n \to \mathbb{Z},\; b : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right), \\
\mathord{\text{b.BlockTriangular}}\left(o\right) \land \mathord{\text{b.det}} \ne 0
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
def IsBorelMatrix (o : n → ℤ) (b : Matrix n n ℂ) := b.BlockTriangular o ∧ b.det ≠ 0
```

## `IsKDominant`

> The weight w is K-dominant for the order o: w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j.

**Definition of the proposition**

For any parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, parameter of type $n \to \mathbb{Z}$ $o$, $w$, For any parameter $i$, $j$, if $\varepsilon\left(i\right)$ equals $\varepsilon\left(j\right)$ and $o\left(i\right)$ is less than $o\left(j\right)$, then $w\left(j\right)$ is less than or equal to $w\left(i\right)$.

$$
\begin{gathered}
\forall\, \varepsilon : n \to \mathord{\text{ℤˣ}},\; o, w : n \to \mathbb{Z}, \\
\forall\, i, j, \\
\varepsilon\left(i\right) = \varepsilon\left(j\right)\;\Longrightarrow \\
o\left(i\right) < o\left(j\right)\;\Longrightarrow \\
w\left(j\right) \le w\left(i\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
def IsKDominant (ε : n → ℤˣ) (o w : n → ℤ) := ∀ i j, ε i = ε j → o i < o j → w j ≤ w i
```

## `IsPosFirstOrder`

> The order o has distinct values and puts every index of sign +1 before every index of sign
> −1.

**Definition of the proposition**

For any parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, parameter of type $n \to \mathbb{Z}$ $o$, $\mathord{\text{o.Injective}}$ holds and (For any parameter $i$, $j$, if $\varepsilon\left(i\right)$ equals $1$ and $\varepsilon\left(j\right)$ equals $-1$, then $o\left(i\right)$ is less than $o\left(j\right)$).

$$
\begin{gathered}
\forall\, \varepsilon : n \to \mathord{\text{ℤˣ}},\; o : n \to \mathbb{Z}, \\
\mathord{\text{o.Injective}} \land \left(\forall\, i, j,\quad \varepsilon\left(i\right) = 1 \Longrightarrow \varepsilon\left(j\right) = -1 \Longrightarrow o\left(i\right) < o\left(j\right)\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
def IsPosFirstOrder (ε : n → ℤˣ) (o : n → ℤ) := o.Injective ∧ ∀ i j, ε i = 1 → ε j = -1 → o i < o j
```

## `HasHolGap`

> The condition on signs ε, integer vector w and natural number γ that w_i + γ ≤ w_j whenever
> ε_i = +1 and ε_j = −1.

**Definition of the proposition**

For any parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, parameter of type $n \to \mathbb{Z}$ $w$, natural number $\gamma$, For any parameter $i$, $j$, if $\varepsilon\left(i\right)$ equals $1$ and $\varepsilon\left(j\right)$ equals $-1$, then $w\left(i\right) + \gamma$ is less than or equal to $w\left(j\right)$.

$$
\begin{gathered}
\forall\, \varepsilon : n \to \mathord{\text{ℤˣ}},\; w : n \to \mathbb{Z},\; \gamma\in \mathbb{N}, \\
\forall\, i, j, \\
\varepsilon\left(i\right) = 1\;\Longrightarrow \\
\varepsilon\left(j\right) = -1\;\Longrightarrow \\
w\left(i\right) + \gamma \le w\left(j\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
def HasHolGap (ε : n → ℤˣ) (w : n → ℤ) (γ : ℕ) := ∀ i j, ε i = 1 → ε j = -1 → w i + γ ≤ w j
```

## `blockDiagAlg`

> The algebra of complex matrices commuting with diag(ε), that is the block diagonal matrices
> for the signs ε.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 163)**

```lean
def blockDiagAlg (ε : n → ℤˣ) := Subalgebra.centralizer ℂ {signMatrix ε}
```

## `IsHolOfWeight`

> F on U(diag ε)^Φ is holomorphic of weight u: some F' is analytic at all hb with F'(hb) = b^u
> F(h), for b invertible o-triangular and h, b commuting with diag(ε').

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 171)**

```lean
def IsHolOfWeight (u : Φ → _) (F : _ → ℂ) (ε' : n → ℤˣ := 1) := ∃ F', ∀ h b : Φ → _,
  (∀ τ, IsBorelMatrix o (b τ)) →
  (∀ τ, ↑(h τ : USign ε) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') → letI z τ := h τ * b τ
  AnalyticAt ℂ F' z ∧ F' z = (∏ τ, diagChar (u τ) (b τ)) * F h
```

## `holMinors`

> For signs ε, weight o and matrix b, the quotient m_{o+c·1₊}(b)/m_{c·1₊}(b) of products of
> principal minors, with c = 2∑|o_j| and 1₊ indicating sign +1.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 178)**

```lean
def holMinors := letI c i := ite (ε i = 1) (2 * ∑ j, |o j|) 0
         weightMinors (fun i ↦ o i + c i) b / weightMinors c b
```

## `holMinorsPi`

> For weights u_τ and a tuple h in U(diag ε)^Φ, the product over τ of the quotients of minors
> `holMinors` of weight u_τ at h_τ.

**Definition**

Given parameter of type $\Phi \to \mathord{\text{\_}}$ $u$, parameter of type $\Phi \to \mathord{\text{USign}}\left(\varepsilon\right)$ $h$, define $\mathord{\text{holMinorsPi}}\left(u, h\right)$ as $\prod_{\tau} \mathord{\text{holMinors}}\left(\varepsilon, u\left(\tau\right), h\left(\tau\right)\right)$.

$$
\mathord{\text{holMinorsPi}}\left(u, h\right) = \prod_{\tau} \mathord{\text{holMinors}}\left(\varepsilon, u\left(\tau\right), h\left(\tau\right)\right)
$$

**Lean declaration (line 183)**

```lean
def holMinorsPi (u : Φ → _) (h : Φ → USign ε) := ∏ τ, holMinors ε (u τ) (h τ)
```

## `diagTorus`

> For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as an element
> of U(diag ε).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 187)**

```lean
def diagTorus (t : n → Circle) : USign ε := ⟨IsUnit.unit (a := diagonal (t ·))
  (by simp [Pi.isUnit_iff]), by simp [U, signMatrix, field, ← Circle.coe_inv_eq_conj]⟩
```

## `GlModule`

> A gl_n(ℂ)-module structure on a complex vector space M: a linear map from n×n matrices to
> endomorphisms of M that respects commutators.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 192)**

```lean
structure GlModule (n M) [Fintype n] [AddCommGroup M] [Module ℂ M] where
  ρ : Matrix n n ℂ →ₗ[ℂ] End ℂ M
  map_bracket X Y : ρ (X * Y - Y * X) = ρ X * ρ Y - ρ Y * ρ X
```

## `IsUnitaryRep`

> The representation π of U(J) on X is strongly continuous with ‖π(g)‖ ≤ c‖g‖^A, and the
> bounded form B is hermitian, positive definite and π-invariant.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 201)**

```lean
structure IsUnitaryRep (B : X →L⋆[ℂ] X →L[ℂ] ℂ) where
  continuous x : Continuous (π · x)
  invariant g x y : B (π g x) (π g y) = B x y
  conj_symm x y : starRingEnd ℂ (B x y) = B y x
  pos : ∀ x ≠ 0, 0 < (B x x).re
  growth : ∃ c, ∀ g, ‖π g‖ ≤ c * ‖g.1.1‖ ^ A
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{GlModule}}\left(n, M\right), \mathord{\text{\_}} \mapsto \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right) \to \mathord{\text{End}}\left(\mathbb{C}, M\right)\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{GlModule}}\left(n, M\right), \mathord{\text{\_}} \mapsto \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right) \to \mathord{\text{End}}\left(\mathbb{C}, M\right)\right)
$$

**Lean declaration (line 208)**

```lean
instance : CoeFun (GlModule n M) fun _ ↦ Matrix n n ℂ → End ℂ M
```

## `GlModule.E`

> For a gl_n-module and indices a, b, the endomorphism by which the elementary matrix E_{ab}
> acts.

**Abbreviation**

Given parameter $a$, $b$, define $\mathord{\text{GlModule.E}}\left(a, b\right)$ as $\rho\left(\mathord{\text{.single}}\left(a, b, 1\right)\right)$.

$$
\mathord{\text{GlModule.E}}\left(a, b\right) = \rho\left(\mathord{\text{.single}}\left(a, b, 1\right)\right)
$$

**Lean declaration (line 212)**

```lean
abbrev GlModule.E a b := ρ (.single a b 1)
```

## `GlModule.restrictTo`

> For a gl_n(ℂ)-module and a subspace stable under all X, the gl_n(ℂ)-module structure on that
> subspace obtained by restricting the action.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 216)**

```lean
def GlModule.restrictTo p (h : ∀ X, p ∈ (ρ X).invtSubmodule) : GlModule n p := by
  use! (.restrict _ <| h ·) <;> aesop (add simp map_bracket)
```

## `IsDerivedAction`

> The gl_n-module ρ on M is the derivative of π along ι: d/dt π(exp tY)ιv at t = 0 equals
> ι(ρ(Y)v) for Y in Lie U(J), v in M.

**Definition**

define $\mathord{\text{IsDerivedAction}}$ as $\forall\, Y, v,\quad \mathord{\text{HasDerivAt}}\left(t\in \mathbb{R} \mapsto \pi\left(\mathord{\text{expU}}\left(t \cdot Y\right), \iota\left(v\right)\right), \iota\left(\rho\left(Y, v\right)\right), 0\right)$.

$$
\mathord{\text{IsDerivedAction}} = \forall\, Y, v,\quad \mathord{\text{HasDerivAt}}\left(t\in \mathbb{R} \mapsto \pi\left(\mathord{\text{expU}}\left(t \cdot Y\right), \iota\left(v\right)\right), \iota\left(\rho\left(Y, v\right)\right), 0\right)
$$

**Lean declaration (line 221)**

```lean
def IsDerivedAction := ∀ Y v, HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0
```

## `GlModule.IsCompactPrimitive`

> The vector x is killed by the compact raising operators for l: E_ab x = 0 whenever ε_a = ε_b
> and l_b < l_a.

**Definition of the proposition**

For any parameter $x$, For any parameter $a$, $b$, if $\varepsilon\left(a\right)$ equals $\varepsilon\left(b\right)$ and $l\left(b\right)$ is less than $l\left(a\right)$, then $\mathord{\text{ρ.E}}\left(a, b, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, x, \\
\forall\, a, b, \\
\varepsilon\left(a\right) = \varepsilon\left(b\right)\;\Longrightarrow \\
l\left(b\right) < l\left(a\right)\;\Longrightarrow \\
\mathord{\text{ρ.E}}\left(a, b, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 225)**

```lean
@[simp] abbrev GlModule.IsCompactPrimitive x := ∀ a b, ε a = ε b → l b < l a → ρ.E a b x = 0
```

## `HCParam.IsKHighest`

> The vector x is K-highest of weight ν: E_aa x = ν_a x for all a, and E_ab x = 0 whenever ε_a
> = ε_b and l_b < l_a.

**Definition of the proposition**

For any parameter of type $n \to \mathbb{Z}$ $\nu$, parameter $x$, (For any parameter $a$, $\mathord{\text{ρ.E}}\left(a, a, x\right)$ equals $\left(\nu\left(a\right) : \mathbb{C}\right) \cdot x$) and $\mathord{\text{ρ.IsCompactPrimitive}}\left(l, x\right)$ holds.

$$
\begin{gathered}
\forall\, \nu : n \to \mathbb{Z},\; x, \\
\left(\forall\, a,\quad \mathord{\text{ρ.E}}\left(a, a, x\right) = \left(\nu\left(a\right) : \mathbb{C}\right) \cdot x\right) \land \mathord{\text{ρ.IsCompactPrimitive}}\left(l, x\right)
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
def HCParam.IsKHighest (ν : n → ℤ) x := (∀ a, ρ.E a a x = (ν a : ℂ) • x) ∧ ρ.IsCompactPrimitive l x
```

## `HCParam.rootCone`

> The set of integer vectors β with ⟨o, β⟩ ≤ 0 for every integer vector o such that o_i < o_j
> whenever l_i > l_j.

This declaration is shown in the original Lean. Expected }, found ⬝.

**Lean declaration (line 233)**

```lean
def HCParam.rootCone := {β | ∀ o, (∀ i j, l j < l i → o i < o j) → o ⬝ᵥ β ≤ (0 : ℤ)}
```

## `GlModule.IsCoeffMap`

> The maps c(g) : M → X form a coefficient map for ρ: for Y in Lie U(J), the derivative of t ↦
> c(g exp tY)v is c(g exp tY)(ρ(Y)v).

**Definition**

Given parameter of type $U\left(J\right) \to M \mathbin{\text{→ₗ}_{\mathbb{C}}} X$ $c$, define $\mathord{\text{GlModule.IsCoeffMap}}\left(c\right)$ as $\forall\, g, Y, v, t,\quad \mathord{\text{HasDerivAt}}\left(t\in \mathbb{R} \mapsto c\left(g \cdot \mathord{\text{expU}}\left(t \cdot Y\right), v\right), c\left(g \cdot \mathord{\text{expU}}\left(t \cdot Y\right), \rho\left(Y, v\right)\right), t\right)$.

$$
\mathord{\text{GlModule.IsCoeffMap}}\left(c\right) = \forall\, g, Y, v, t,\quad \mathord{\text{HasDerivAt}}\left(t\in \mathbb{R} \mapsto c\left(g \cdot \mathord{\text{expU}}\left(t \cdot Y\right), v\right), c\left(g \cdot \mathord{\text{expU}}\left(t \cdot Y\right), \rho\left(Y, v\right)\right), t\right)
$$

**Lean declaration (line 237)**

```lean
def GlModule.IsCoeffMap (c : U J → M →ₗ[ℂ] X) := ∀ g Y v t, HasDerivAt (fun t : ℝ ↦
  c (g * expU (t • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t
```

## `GlModule.casimir`

> For a relation r on indices, the endomorphism Σ E_ab E_ba of a gl_n-module, summed over the
> pairs (a,b) with r(a,b).

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 242)**

```lean
def GlModule.casimir r [DecidableRel r] := ∑ a, ∑ b with r a b, ρ.E a b * ρ.E b a
```

## `GlModule.casimirK`

**Abbreviation**

Given parameter of type $n \to \mathord{\text{ℤˣ}}$ $\varepsilon$, parameter of type $\mathord{\text{GlModule}}\left(n, M\right)$ $\rho$, define $\mathord{\text{GlModule.casimirK}}\left(\varepsilon, \rho\right)$ as $\mathord{\text{ρ.casimir}}\left(\left(\varepsilon\left(\mathord{\cdot}\right) = \varepsilon\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{GlModule.casimirK}}\left(\varepsilon, \rho\right) = \mathord{\text{ρ.casimir}}\left(\left(\varepsilon\left(\mathord{\cdot}\right) = \varepsilon\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 244)**

```lean
abbrev GlModule.casimirK (ε : n → ℤˣ) (ρ : GlModule n M) := ρ.casimir (ε · = ε ·)
```

## Lean context

```lean
noncomputable section

open Finset _root_.Int _root_.Matrix _root_.Module ComplexConjugate Equiv Fintype

variable {n : Type} [Fintype n] (J : Matrix n n ℂ) (l : n → ℤ) {ε : n → ℤˣ}

open Norms.Operator in

variable (l : HCParam ε) {α β} [Fintype α] [Fintype β] (a : α → ℤˣ) {b : β → ℤˣ}

open Norms.L2Operator

variable {Φ : Type} (ε : n → ℤˣ) (o : n → ℤ) [Fintype Φ] (b : Matrix n n ℂ)

variable {X M} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M] {J : Matrix n
  n ℂ} (A) (π : U J →* X →L[ℂ] X) {ε : n → ℤˣ} (l : HCParam ε) (ι : M →ₗ[ℂ] X) (ρ : GlModule n M)
```
