# Mathematical notes on `HaarUnique.lean`

Source file `src/Lib/General/LinearAlgebra/HaarUnique.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> General lemmas of real and complex analysis (textbook or folklore).
> 
> This file: Complex Gaussian integral for matrices of positive real part; linear change of variables.
> Determinant is monotone in the semidefinite order; matrix Bessel inequality for contractions.
> Reindexing, currying and flipping product measures preserve measure. Haar measures giving one
> function integral one are equal.

## `Matrix.IsAccretive`

> The complex matrix A is accretive: its hermitian part is positive definite, A + A* > 0.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(\iota, \iota, \mathbb{C}\right)$ $A$, define $\mathord{\text{Matrix.IsAccretive}}\left(A\right)$ as $\left(A + \mathord{\text{Aᴴ}}\right).\mathord{\text{PosDef}}$.

$$
\mathord{\text{Matrix.IsAccretive}}\left(A\right) = \left(A + \mathord{\text{Aᴴ}}\right).\mathord{\text{PosDef}}
$$

**Lean declaration (line 18)**

```lean
def Matrix.IsAccretive (A : Matrix ι ι ℂ) := (A + Aᴴ).PosDef
```

## `Matrix.PosDef.isAccretive`

**Lemma**

For any parameter of type $\mathord{\text{A.PosDef}}$ $h$, $\mathord{\text{A.IsAccretive}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{A.PosDef}}, \\
\mathord{\text{A.IsAccretive}}
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma Matrix.PosDef.isAccretive (h : A.PosDef) : A.IsAccretive
```

## `Matrix.IsAccretive.det_ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{A.IsAccretive}}$ $h$, $\mathord{\text{A.det}}$ does not equal $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{A.IsAccretive}}, \\
\mathord{\text{A.det}} \ne 0
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma Matrix.IsAccretive.det_ne_zero (h : A.IsAccretive) : A.det ≠ 0
```

## `realMeasure`

> Lebesgue measure on ℂ^ι divided by π to the power of the number of coordinates.

**Definition**

Given parameter $\iota$, $\iota$ is a finite type, define $\mathord{\text{realMeasure}}\left(\iota\right)$ as $\left(\mathord{\text{NNReal.pi}}^{-1}\right)^{\mathord{\text{Fintype.card}}\left(\iota\right)} \cdot \mathord{\text{volume}}$ with values of type $\mathord{\text{Measure}}\left(\iota \to \mathbb{C}\right)$.

$$
\mathord{\text{realMeasure}}\left(\iota\right) = \left(\mathord{\text{NNReal.pi}}^{-1}\right)^{\mathord{\text{Fintype.card}}\left(\iota\right)} \cdot \mathord{\text{volume}}
$$

**Lean declaration (line 27)**

```lean
noncomputable def realMeasure ι [Fintype ι] : Measure (ι → ℂ) :=
  NNReal.pi⁻¹ ^ Fintype.card ι • volume
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{realMeasure}}\left(\iota\right).\mathord{\text{IsAddHaarMeasure}}$.

$$
\mathord{\text{realMeasure}}\left(\iota\right).\mathord{\text{IsAddHaarMeasure}}
$$

**Lean declaration (line 30)**

```lean
instance : (realMeasure ι).IsAddHaarMeasure
```

## `map_mulVec_haar`

**Lemma**

For any parameter of type $\mathord{\text{Measure}}\left(\iota \to \mathbb{C}\right)$ $\mu$, parameter $u$, assuming an instance of $\mathord{\text{μ.IsAddHaarMeasure}}$ is available and $\mathord{\text{det}}\left(u\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{μ.map}}\left(\left(u \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{ENNReal.ofReal}}\left(\left\lVert \mathord{\text{u.det}} \right\rVert^{2}\right)^{-1} \cdot \mu$.

$$
\begin{gathered}
\forall\, \mu : \mathord{\text{Measure}}\left(\iota \to \mathbb{C}\right),\; \left[\mathord{\text{μ.IsAddHaarMeasure}}\right],\; u,\; h : \mathord{\text{det}}\left(u\right) \ne 0, \\
\mathord{\text{μ.map}}\left(\left(u \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{ENNReal.ofReal}}\left(\left\lVert \mathord{\text{u.det}} \right\rVert^{2}\right)^{-1} \cdot \mu
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma map_mulVec_haar {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {u} (h : det u ≠ 0) : μ.map (u *ᵥ
  ·) = (ENNReal.ofReal (‖u.det‖ ^ 2))⁻¹ • μ
```

## `lintegral_eq_det_mul`

> Linear change of variables on ℂ^ι: for a complex square matrix u with det u ≠ 0 and any g :
> ℂ^ι → [0, ∞], ∫ g(y) dy = |det u|² ∫ g(uy) dy (lower Lebesgue integrals).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 38)**

```lean
lemma lintegral_eq_det_mul u (h : u.det ≠ 0) (g : (ι → ℂ) → _) : ∫⁻ y, g y = .ofReal (‖u.det‖ ^ 2)
    * ∫⁻ y, g (u *ᵥ y) := by simp [← (Continuous.measurableEmbedding (by fun_prop)
  (mulVec_injective_of_det_ne_zero h)).lintegral_map, map_mulVec_haar, ENNReal.mul_inv_cancel_left,
  h]
```

## `star_dot_self_eq_sum`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 43)**

```lean
lemma star_dot_self_eq_sum : star x ⬝ᵥ x = ∑ i, ‖x i‖ ^ 2 := by simp [dotProduct, conj_mul']
```

## `star_dot_self_eq_norm_sq`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 45)**

```lean
lemma star_dot_self_eq_norm_sq :
    star x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := mod_cast by simp [star_dot_self_eq_sum, norm_sq_eq_of_L2]
```

## `norm_sq_le_re_star_dot`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 48)**

```lean
lemma norm_sq_le_re_star_dot : ‖x‖ ^ 2 ≤ (star x ⬝ᵥ x).re := by
  grw [(antilipschitzWith_toLp 2 _).le_mul_norm] <;> simp [star_dot_self_eq_norm_sq, sq]
```

## `integral_gauss`

> Complex Gaussian integral: if A + A* is positive definite, then for every vector a the
> integral of exp(−x*A(x − a)) over x in ℂ^ι, for Lebesgue measure divided by π^|ι|, equals
> (det A)⁻¹.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 54)**

```lean
lemma integral_gauss (hA : A.IsAccretive) a : ∫ x, exp (-(star x ⬝ᵥ A *ᵥ (x - a))) ∂realMeasure ι =
  A.det⁻¹ := by
  have ⟨_, ⟨B, rfl⟩, hB⟩ := isStrictlyPositive_iff_eq_star_mul_self.1 hA.isStrictlyPositive
  have k := ((imaginaryPart A).2.conjugate' B⁻¹).isHermitian
  obtain ⟨p, d, rfl, h⟩ : ∃ p d, A = (p : GL ι ℂ)ᴴ * diagonal d * p.1 ∧ ∀ i, 0 < (d i).re :=
    ⟨Unitary.toUnits k.eigenvectorUnitary⁻¹ * B, I • _ + ofReal 2⁻¹ • 1, by
    erw [← diagonal_add, diagonal_smul, ← k.conjStarAlgAut_star_eigenvectorUnitary]
    simp [mul_assoc, ← star_eq_conjTranspose, mul_add, add_mul, ← hB, smul_smul, imaginaryPart,
      ← mul_assoc _ (star _), ← star_mul]; module⟩
  simp [← mulVec_mulVec, ← star_mulVec_dotProduct]
  convert (congr(∏ i, $(GaussianFourier.integral_cexp_neg_mul_sum_add _ (d i • (p *ᵥ a) i •
   ![1, -I]) ▸ volume_preserving_equiv_pi.integral_comp' _)) ▸ integral_fintype_prod_volume_eq_prod
   _) ▸ ((map_mulVec_haar (μ := realMeasure ι) p.det_ne_zero).trans (smul_smul ..) ▸ integral_map
    (by fun_prop) (by fun_prop)).symm.trans (integral_smul_measure ..)
    using 1 <;> simp [-sum_add_distrib, ← exp_sum, field, dotProduct, mulVec_sub, mul_pow,
    re_eq_add_conj, im_eq_sub_conj, ← sum_neg_distrib] <;> grind [I_sq, mul_conj']
```

## `norm_det_le_norm_det_of_posSemidef`

**Lemma**

For any parameter of type $\mathord{\text{P.PosSemidef}}$ $\mathord{\text{hP}}$, parameter of type $\left(Q - P\right).\mathord{\text{PosSemidef}}$ $h$, $\left\lVert \mathord{\text{P.det}} \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{Q.det}} \right\rVert$.

$$
\begin{gathered}
\forall\, \mathord{\text{hP}} : \mathord{\text{P.PosSemidef}},\; h : \left(Q - P\right).\mathord{\text{PosSemidef}}, \\
\left\lVert \mathord{\text{P.det}} \right\rVert \le \left\lVert \mathord{\text{Q.det}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma norm_det_le_norm_det_of_posSemidef (hP : P.PosSemidef) (h : (Q - P).PosSemidef) :
    ‖P.det‖ ≤ ‖Q.det‖
```

## `norm_det_sq_le_of_posSemidef`

> Cauchy–Schwarz inequality for determinants: if the complex block matrix with rows (P, A) and
> (B, Q), all blocks square of the same size, is positive semidefinite, then |det A|² ≤ |det
> P|·|det Q|.

**Lemma**

For any parameter $B$, parameter of type $\mathord{\text{fromBlocks}}\left(P, A, B, Q\right).\mathord{\text{PosSemidef}}$ $h$, $\left\lVert \mathord{\text{A.det}} \right\rVert^{2}$ is less than or equal to $\left\lVert \mathord{\text{P.det}} \right\rVert \cdot \left\lVert \mathord{\text{Q.det}} \right\rVert$.

$$
\begin{gathered}
\forall\, B,\; h : \mathord{\text{fromBlocks}}\left(P, A, B, Q\right).\mathord{\text{PosSemidef}}, \\
\left\lVert \mathord{\text{A.det}} \right\rVert^{2} \le \left\lVert \mathord{\text{P.det}} \right\rVert \cdot \left\lVert \mathord{\text{Q.det}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma norm_det_sq_le_of_posSemidef {B} (h : (fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖
```

## `posSemidef_bessel`

> Bessel's inequality for complex matrices: if E has operator norm at most 1, then X(1 −
> EEᴴ)Xᴴ is positive semidefinite for every X.

**Lemma**

For any parameter $m$, $n$, parameter of type $\mathord{\text{Matrix}}\left(\iota, n, \mathbb{C}\right)$ $E$, parameter of type $\mathord{\text{Matrix}}\left(m, \iota, \mathbb{C}\right)$ $X$, assuming $m$ is a finite type and $n$ is a finite type and $\left\lVert E \right\rVert$ is less than or equal to $1$ (denoted by $h$), $\left(X \cdot \left(1 - E \cdot \mathord{\text{Eᴴ}}\right) \cdot \mathord{\text{Xᴴ}}\right).\mathord{\text{PosSemidef}}$ holds.

$$
\begin{gathered}
\forall\, m, n,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; E : \mathord{\text{Matrix}}\left(\iota, n, \mathbb{C}\right),\; h : \left\lVert E \right\rVert \le 1,\; X : \mathord{\text{Matrix}}\left(m, \iota, \mathbb{C}\right), \\
\left(X \cdot \left(1 - E \cdot \mathord{\text{Eᴴ}}\right) \cdot \mathord{\text{Xᴴ}}\right).\mathord{\text{PosSemidef}}
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma posSemidef_bessel {m n} [Fintype m] [Fintype n] {E : Matrix ι n ℂ} (h : ‖E‖ ≤ 1)
    (X : Matrix m ι ℂ) : (X * (1 - E * Eᴴ) * Xᴴ).PosSemidef
```

## `measurePreserving_sigma`

> For a bijection e from the disjoint union of finite sets n_i onto Y, the regrouping map α^Y
> → ∏_i α^(n_i), x ↦ (x(e(i,j)))_{i,j}, preserves the product volume measures.

**Lemma**

For any parameter of type $\mathord{\text{Sigma}}\left(n\right) \simeq Y$ $e$, $\mathord{\text{MeasurePreserving}}\left(x : \mathord{\text{\_}} \to \alpha,\;i, j \mapsto x\left(e\left(\left\langle i, j \right\rangle\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{Sigma}}\left(n\right) \simeq Y, \\
\mathord{\text{MeasurePreserving}}\left(x : \mathord{\text{\_}} \to \alpha,\;i, j \mapsto x\left(e\left(\left\langle i, j \right\rangle\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma measurePreserving_sigma (e : Sigma n ≃ Y) : MeasurePreserving fun (x : _ → α) i j ↦ x
    (e ⟨i, j⟩)
```

## `measurePreserving_curry`

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\mathord{\text{MeasurableEquiv.curry}}\left(\iota, Y, \alpha\right)\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\mathord{\text{MeasurableEquiv.curry}}\left(\iota, Y, \alpha\right)\right)
$$

**Lean declaration (line 105)**

```lean
lemma measurePreserving_curry :
    MeasurePreserving (MeasurableEquiv.curry ι Y α)
```

## `measurePreserving_flip`

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\mathord{@}\mathord{\text{flip}}\left(\iota, Y, \alpha\right)\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\mathord{@}\mathord{\text{flip}}\left(\iota, Y, \alpha\right)\right)
$$

**Lean declaration (line 108)**

```lean
lemma measurePreserving_flip : MeasurePreserving (@flip ι Y α)
```

## `addHaar_eq_of_integral_eq_one`

> Two Haar measures μ, ν on a second countable locally compact additive group are equal if
> some real function f has integral 1 for both.

**Lemma**

For any parameter $G$, parameter of type $\mathord{\text{Measure}}\left(G\right)$ $\mu$, $\nu$, parameter of type $G \to \mathbb{R}$ $f$, assuming an instance of $\mathord{\text{AddGroup}}\left(G\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{IsTopologicalAddGroup}}\left(G\right)$ is available and an instance of $\mathord{\text{LocallyCompactSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{SecondCountableTopology}}\left(G\right)$ is available and an instance of $\mathord{\text{MeasurableSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{BorelSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{μ.IsAddHaarMeasure}}$ is available and an instance of $\mathord{\text{ν.IsAddHaarMeasure}}$ is available, if $\mathord{\text{integral}}\left(\nu, f\right)$ equals $1$ and $\mathord{\text{integral}}\left(\mu, f\right)$ equals $1$, then $\mu$ equals $\nu$.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{AddGroup}}\left(G\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{IsTopologicalAddGroup}}\left(G\right)\right],\; \left[\mathord{\text{LocallyCompactSpace}}\left(G\right)\right],\; \left[\mathord{\text{SecondCountableTopology}}\left(G\right)\right],\; \left[\mathord{\text{MeasurableSpace}}\left(G\right)\right],\; \left[\mathord{\text{BorelSpace}}\left(G\right)\right],\; \mu, \nu : \mathord{\text{Measure}}\left(G\right),\; \left[\mathord{\text{μ.IsAddHaarMeasure}}\right],\; \left[\mathord{\text{ν.IsAddHaarMeasure}}\right],\; f : G \to \mathbb{R}, \\
\mathord{\text{integral}}\left(\nu, f\right) = 1\;\Longrightarrow \\
\mathord{\text{integral}}\left(\mu, f\right) = 1\;\Longrightarrow \\
\mu = \nu
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma addHaar_eq_of_integral_eq_one {G} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ ν : Measure G} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {f : G → ℝ} : integral ν f = 1 →
    integral μ f = 1 → μ = ν
```

## Lean context

```lean
open CStarAlgebra Complex ComplexOrder Finset Matrix MatrixOrder MeasureTheory PiLp

variable {ι} [Fintype ι] (x : ι → ℂ) {A P Q : Matrix ι ι ℂ} {Y α} {n : ι → _} [Fintype Y]
  [∀ i, Fintype (n i)] [MeasureSpace α] [SigmaFinite (@volume α _)]

omit [Fintype ι] in

open Norms.L2Operator in
```
