# Mathematical notes on `BranchingVector.lean`

Source file `src/Lib/GLn/Branching/BranchingVector.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Branching from GL(n+1) to GL(n) with multiplicity one (known result; see
> Lib.GLn.Branching.Branching).
> 
> Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
> result; see Lib.Adelic.CuspForms.DeltaForms).
> 
> This file: Norm on Weyl's lattice, Zariski density of U(n), hook number clears denominators. Cartan
> multiplication: integral, isometric, equivariant, split; submultiplicativity of norms. Denominator
> of the branching vector bounded by the columns of height at least q.

## `weylNormSq`

> For a complex coordinate vector ξ, the real part of ξ* G ξ, where G is the integer Gram
> matrix.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 23)**

```lean
noncomputable def weylNormSq := (star ξ ⬝ᵥ (weylGram n κ).map (↑) *ᵥ ξ).re
```

## `weylNormSq_nonneg`

**Lemma**

$0$ is less than or equal to $\mathord{\text{weylNormSq}}\left(\xi\right)$.

$$
0 \le \mathord{\text{weylNormSq}}\left(\xi\right)
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma weylNormSq_nonneg : 0 ≤ weylNormSq ξ
```

## `weylNormSq_smul`

**Lemma**

For any complex number $t$, $\mathord{\text{weylNormSq}}\left(t \cdot \xi\right)$ equals $\left\lVert t \right\rVert^{2} \cdot \mathord{\text{weylNormSq}}\left(\xi\right)$.

$$
\begin{gathered}
\forall\, t\in \mathbb{C}, \\
\mathord{\text{weylNormSq}}\left(t \cdot \xi\right) = \left\lVert t \right\rVert^{2} \cdot \mathord{\text{weylNormSq}}\left(\xi\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma weylNormSq_smul (t : ℂ) :
  weylNormSq (t • ξ) = ‖t‖ ^ 2 * weylNormSq ξ
```

## `weylNormSq_comp_smul`

**Lemma**

For any parameter $F$, parameter of type $F$ $\sigma$, parameter $t$, assuming an instance of $\mathord{\text{FunLike}}\left(F, \mathbb{C}, \mathbb{C}\right)$ is available and an instance of $\mathord{\text{MulHomClass}}\left(F, \mathbb{C}, \mathbb{C}\right)$ is available, $\mathord{\text{weylNormSq}}\left(\sigma \circ \left(t \cdot \xi\right)\right)$ equals $\left\lVert \sigma\left(t\right) \right\rVert^{2} \cdot \mathord{\text{weylNormSq}}\left(\sigma \circ \xi\right)$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{FunLike}}\left(F, \mathbb{C}, \mathbb{C}\right)\right],\; \left[\mathord{\text{MulHomClass}}\left(F, \mathbb{C}, \mathbb{C}\right)\right],\; \sigma : F,\; t, \\
\mathord{\text{weylNormSq}}\left(\sigma \circ \left(t \cdot \xi\right)\right) = \left\lVert \sigma\left(t\right) \right\rVert^{2} \cdot \mathord{\text{weylNormSq}}\left(\sigma \circ \xi\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
@[simp] lemma weylNormSq_comp_smul {F} [FunLike F ℂ ℂ] [MulHomClass F ℂ ℂ] (σ : F) t :
  weylNormSq (σ ∘ (t • ξ)) = ‖σ t‖ ^ 2 * weylNormSq (σ ∘ ξ)
```

## `analyticOnNhd_evalMat`

**Lemma**

For any parameter $P$, $\mathord{\text{AnalyticOnNhd}}\left(\mathbb{C}, \left(\mathord{@}\mathord{\text{evalMat}}\left(\Phi, \mathbb{C}, \mathord{\text{\_}}, n, \mathord{\cdot}, P\right)\right), \top\right)$ holds.

$$
\begin{gathered}
\forall\, P, \\
\mathord{\text{AnalyticOnNhd}}\left(\mathbb{C}, \left(\mathord{@}\mathord{\text{evalMat}}\left(\Phi, \mathbb{C}, \mathord{\text{\_}}, n, \mathord{\cdot}, P\right)\right), \top\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma analyticOnNhd_evalMat {P} : AnalyticOnNhd ℂ (@evalMat Φ ℂ _ n · P) ⊤
```

## `zariski_dense_unitary`

> Zariski density of ∏_τ U(n_τ): a complex polynomial P in the entries of a tuple of square
> matrices that vanishes at all tuples of unitary matrices vanishes at every tuple x.

**Lemma**

For any parameter $x$, $P$, assuming For any parameter $g$, if (For any parameter $\tau$, $g\left(\tau, \mathord{\text{ᴴ}}\right) \cdot g\left(\tau\right)$ equals $1$), then $\mathord{@}\mathord{\text{evalMat}}\left(\Phi, \mathbb{C}, \mathord{\text{\_}}, n, g, P\right)$ equals $0$ (denoted by $h$), $\mathord{\text{evalMat}}\left(x, P\right)$ equals $0$.

$$
\begin{gathered}
\forall\, x, P,\; h : \forall\, g,\quad \left(\forall\, \tau,\quad g\left(\tau, \mathord{\text{ᴴ}}\right) \cdot g\left(\tau\right) = 1\right) \Longrightarrow \mathord{@}\mathord{\text{evalMat}}\left(\Phi, \mathbb{C}, \mathord{\text{\_}}, n, g, P\right) = 0, \\
\mathord{\text{evalMat}}\left(x, P\right) = 0
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma zariski_dense_unitary x P (h : ∀ g, (∀ τ, (g τ)ᴴ * g τ = 1) → @evalMat Φ ℂ _ n g P = 0) :
  evalMat x P = 0
```

## `posDef_cauchy_schwarz`

This declaration is shown in the original Lean. Expected ‖, found ⬝.

**Lean declaration (line 49)**

```lean
lemma posDef_cauchy_schwarz {ι} [Fintype ι] {M} (h : PosDef M) (x :
  ι → ℂ) y : ‖star x ⬝ᵥ M *ᵥ y‖ ^ 2 ≤
  (star y ⬝ᵥ M *ᵥ y).re * (star x ⬝ᵥ M *ᵥ x).re := by simpa only [dotProduct_comm, norm_inner_symm,
  sq] using! (@inner_mul_inner_self_le _ _ _ (_) (M.toInnerProductSpace h.posSemidef) y x)
```

## `coe_weylNormSq`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 54)**

```lean
lemma coe_weylNormSq : weylNormSq ξ = star ξ ⬝ᵥ weylGramOver *ᵥ ξ :=
  Complex.ext rfl (weylGram_posDef.posSemidef.dotProduct_mulVec_nonneg ξ).2
```

## `star_weylEval`

**Lemma**

For any parameter $y$, $\mathord{\text{star}}\left(\mathord{\text{weylEval}}\left(n, \kappa, y\right)\right)$ equals $\mathord{\text{weylEval}}\left(n, \kappa, \left(\mathord{\text{star}}\left(y\right) : \mathord{\text{\_}} \to \mathbb{C}\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{star}}\left(\mathord{\text{weylEval}}\left(n, \kappa, y\right)\right) = \mathord{\text{weylEval}}\left(n, \kappa, \left(\mathord{\text{star}}\left(y\right) : \mathord{\text{\_}} \to \mathbb{C}\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma star_weylEval y : star (weylEval n κ y) =
  weylEval n κ (star y : _ → ℂ)
```

## `weylNormSq_weylEval_permArray`

> For bijections e_τ from the rows n_τ onto {0, …, |n_τ| − 1}, the evaluation vector at the
> permutation array `permArray` of e has squared norm 1 for the Gram form `weylNormSq`.

**Lemma**

For any parameter of type $\forall\, \tau,\quad n\left(\tau\right) \simeq \mathord{\text{Fin}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right)$ $e$, $\mathord{\text{weylNormSq}}\left(\mathord{\text{weylEval}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, e : \forall\, \tau,\quad n\left(\tau\right) \simeq \mathord{\text{Fin}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right), \\
\mathord{\text{weylNormSq}}\left(\mathord{\text{weylEval}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma weylNormSq_weylEval_permArray (e : ∀ τ, n τ ≃ Fin (rankAt n τ)) : weylNormSq (weylEval n κ
  (permArray e)) = 1
```

## `exists_toPoly_eq_hookNumber_smul`

> The hook number clears denominators: over any commutative ring, for every semi-invariant f
> in `nablaFam`, the multiple of f by the hook number `hookNumber` lies in the image of
> `toPoly`.

**Lemma**

For any parameter $f$, assuming $f$ belongs to $\mathord{\text{nablaFam}}\left(R, n, \kappa\right)$ (denoted by $\mathord{\text{hf}}$), There exists parameter $\zeta$ such that $\mathord{\text{toPoly}}\left(n, \kappa, \zeta\right)$ equals $\mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(n\right)\right) \cdot f$.

$$
\begin{gathered}
\forall\, f,\; \mathord{\text{hf}} : f \in \mathord{\text{nablaFam}}\left(R, n, \kappa\right), \\
\exists\, \zeta,\quad \mathord{\text{toPoly}}\left(n, \kappa, \zeta\right) = \mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(n\right)\right) \cdot f
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma exists_toPoly_eq_hookNumber_smul {f} (hf : f ∈ nablaFam R n κ) : ∃ ζ, toPoly n κ ζ =
  hookNumber κ (rankAt n) • f
```

## `cm_mulVec_weylEval`

> Over any commutative ring, the matrix of coordinates of the products of basis minor products
> for κ and κ' sends the evaluation vector ev_y for κ + κ' to the tensor product ev_y ⊗ ev_y
> of those for κ and κ'.

**Lemma**

For any parameter $y$, $\mathord{\text{comulMatrix}}\left(R, n, \kappa, \mathord{\text{κ'}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \mathord{\text{\_}}, y\right)$ equals $\mathord{\text{vecMulVec}}\left(\mathord{\text{weylEval}}\left(n, \mathord{\text{\_}}, y\right), \mathord{\text{weylEval}}\left(n, \mathord{\text{\_}}, y\right)\right).\mathord{\text{vec}}$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{comulMatrix}}\left(R, n, \kappa, \mathord{\text{κ'}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \mathord{\text{\_}}, y\right) = \mathord{\text{vecMulVec}}\left(\mathord{\text{weylEval}}\left(n, \mathord{\text{\_}}, y\right), \mathord{\text{weylEval}}\left(n, \mathord{\text{\_}}, y\right)\right).\mathord{\text{vec}}
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma cm_mulVec_weylEval y : comulMatrix R n κ κ' *ᵥ weylEval n _ y =
  (vecMulVec (weylEval n _ y) (weylEval n _ y)).vec
```

## `vecMul_comulMatrix_eq_iff`

> Over an infinite domain, the row vector a ⊗ b times the multiplication matrix equals x
> exactly when the product of the polynomials with coordinates a (basis for κ) and b (basis
> for κ') has coordinates x (basis for κ + κ').

**Lemma**

For any parameter $a$, $b$, $x$, $\mathord{\text{vecMulVec}}\left(b, a\right).\mathord{\text{vec}}\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{comulMatrix}}\left(R, n, \kappa, \mathord{\text{\_}}\right)$ equals $x$ if and only if $\mathord{\text{nablaCombination}}\left(\kappa, a\right) \cdot \mathord{\text{nablaCombination}}\left(\mathord{\text{κ'}}, b\right)$ equals $\mathord{\text{nablaCombination}}\left(\mathord{\text{\_}}, x\right)$.

$$
\begin{gathered}
\forall\, a, b, x, \\
\mathord{\text{vecMulVec}}\left(b, a\right).\mathord{\text{vec}}\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{comulMatrix}}\left(R, n, \kappa, \mathord{\text{\_}}\right) = x \iff \mathord{\text{nablaCombination}}\left(\kappa, a\right) \cdot \mathord{\text{nablaCombination}}\left(\mathord{\text{κ'}}, b\right) = \mathord{\text{nablaCombination}}\left(\mathord{\text{\_}}, x\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma vecMul_comulMatrix_eq_iff {a b x} : (vecMulVec b a).vec ᵥ* comulMatrix R n κ _ = x ↔
    nablaCombination κ a * nablaCombination κ' b = nablaCombination _
  x
```

## `comulMatrix_isometry_and_equivariant`

> Over an infinite domain, let C express products of basis elements of weights κ, κ' in the
> basis of weight κ+κ'. Then Cᵀ(G_κ⊗G_κ')C = G_{κ+κ'} for the Gram matrices, and
> (S_κ(g)⊗S_κ'(g))C = C·S_{κ+κ'}(g) for all tuples g of square matrices.
> 
> Known result: Dual of a Weyl module by Jacobi's complementary minors; Cartan component.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 109)**

```lean
lemma comulMatrix_isometry_and_equivariant (g : ∀ τ,
  Matrix (n τ) (n τ) R) : let C := comulMatrix R n κ κ'
  Cᵀ * ((weylGram n κ).map (↑) ⊗ₖ (weylGram n κ').map (@Int.cast R _) * C) = weylGramOver ∧
    schur κ g ⊗ₖ schur κ' g * C =
    C * schur (κ + κ') g := by constructor <;> exact toLin'.injective (ext_weylEval 0
  (by simp [cm_mulVec_weylEval, vecMul_comulMatrix_eq_iff, nablaCombination_weylGramOver_mulVec,
  pow_add, schur_mulVec_weylEval_of_detExp_zero]))
```

## `hasLeftInv_comulMatrix`

> The integer matrix whose row (p, q) lists the coordinates of the product of the basis minor
> products b_p for κ and b_q for κ', in the basis for κ + κ', has an integer left inverse.

**Lemma**

$\mathord{\text{HasLeftInv}}\left(\mathord{\text{comulMatrix}}\left(\mathbb{Z}, n, \kappa, \mathord{\text{κ'}}\right)\right)$ holds.

$$
\mathord{\text{HasLeftInv}}\left(\mathord{\text{comulMatrix}}\left(\mathbb{Z}, n, \kappa, \mathord{\text{κ'}}\right)\right)
$$

**Lean declaration (line 119)**

```lean
lemma hasLeftInv_comulMatrix : HasLeftInv (comulMatrix ℤ n κ κ')
```

## `_root_.weylNormSq_le_mul_of_toPoly_eq`

> If the polynomial attached by the Gram matrix to the complex vector ζ of weight κ+κ' is the
> product of those attached to ξ (weight κ) and η (weight κ'), then ‖ζ‖² ≤ ‖ξ‖²‖η‖² for the
> Gram norms.

**Lemma**

For any parameter $\xi$, $\eta$, $\zeta$, assuming $\mathord{\text{toPoly}}\left(n, \kappa + \mathord{\text{κ'}}, \zeta\right)$ equals $\mathord{\text{toPoly}}\left(n, \kappa, \xi\right) \cdot \mathord{\text{toPoly}}\left(n, \mathord{\text{κ'}}, \eta\right)$ (denoted by $h$), $\mathord{\text{weylNormSq}}\left(\zeta\right)$ is less than or equal to $\mathord{\text{weylNormSq}}\left(\xi\right) \cdot \mathord{\text{weylNormSq}}\left(\eta\right)$.

$$
\begin{gathered}
\forall\, \xi, \eta, \zeta,\; h : \mathord{\text{toPoly}}\left(n, \kappa + \mathord{\text{κ'}}, \zeta\right) = \mathord{\text{toPoly}}\left(n, \kappa, \xi\right) \cdot \mathord{\text{toPoly}}\left(n, \mathord{\text{κ'}}, \eta\right), \\
\mathord{\text{weylNormSq}}\left(\zeta\right) \le \mathord{\text{weylNormSq}}\left(\xi\right) \cdot \mathord{\text{weylNormSq}}\left(\eta\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma _root_.weylNormSq_le_mul_of_toPoly_eq {ξ η ζ} (h : toPoly n (κ + κ') ζ = toPoly n κ ξ * toPoly
  n κ' η) : weylNormSq ζ ≤ weylNormSq ξ * weylNormSq η
```

## `newRowOrder`

> The numbering of the rows N_τ by 0, …, |N_τ|−1 that gives the added row the number i_τ and
> keeps the rows of n_τ in their fixed order.

**Definition**

Given parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $i$, parameter $\tau$, define $\mathord{\text{newRowOrder}}\left(i, \tau\right)$ as $\mathord{\text{finCongr}}\left(\mathord{\text{rankAt\_eq\_succ}}\left(\iota, \tau\right)\right).\mathord{\text{trans}}\left(\mathord{\text{finSuccEquiv'}}\left(i\left(\tau\right)\right)\right).\mathord{\text{trans}}\left(\mathord{\text{rowPos}}\,\ldots.\mathord{\text{symm.optionCongr}}\right).\mathord{\text{trans}}\left(\mathord{\text{.optionEquivSumPUnit}}\left(\mathord{\text{\_}}\right)\right).\mathord{\text{trans}}\left(\iota\left(\tau\right)\right).\mathord{\text{symm}}$.

$$
\mathord{\text{newRowOrder}}\left(i, \tau\right) = \mathord{\text{finCongr}}\left(\mathord{\text{rankAt\_eq\_succ}}\left(\iota, \tau\right)\right).\mathord{\text{trans}}\left(\mathord{\text{finSuccEquiv'}}\left(i\left(\tau\right)\right)\right).\mathord{\text{trans}}\left(\mathord{\text{rowPos}}\,\ldots.\mathord{\text{symm.optionCongr}}\right).\mathord{\text{trans}}\left(\mathord{\text{.optionEquivSumPUnit}}\left(\mathord{\text{\_}}\right)\right).\mathord{\text{trans}}\left(\iota\left(\tau\right)\right).\mathord{\text{symm}}
$$

**Lean declaration (line 149)**

```lean
noncomputable def newRowOrder (i : ∀ _, _) τ :=
  (((((finCongr (rankAt_eq_succ ι τ)).trans (finSuccEquiv'
  (i τ))).trans (rowPos ..).symm.optionCongr).trans (.optionEquivSumPUnit _)).trans (ι τ)).symm
```

## `branchVector`

> The product over τ and h < |N_τ| of the leading h×h minors to the power γ_τ(h) with the added
> row first, and to the power κ_τ(h) with it last.

**Definition**

Given parameter $\gamma$, $\kappa$, define $\mathord{\text{branchVector}}\left(\gamma, \kappa\right)$ as $\mathord{\text{weylKernel}}\left(N, \gamma, \mathord{\text{permArray}}\left(\mathord{\text{newRowOrder}}\left(\iota, 0\right)\right)\right) \cdot \mathord{\text{weylKernel}}\left(\left(R := R\right), N, \kappa, \mathord{\text{permArray}}\left(\mathord{\text{newRowOrder}}\left(\iota, \top\right)\right)\right)$.

$$
\mathord{\text{branchVector}}\left(\gamma, \kappa\right) = \mathord{\text{weylKernel}}\left(N, \gamma, \mathord{\text{permArray}}\left(\mathord{\text{newRowOrder}}\left(\iota, 0\right)\right)\right) \cdot \mathord{\text{weylKernel}}\left(\left(R := R\right), N, \kappa, \mathord{\text{permArray}}\left(\mathord{\text{newRowOrder}}\left(\iota, \top\right)\right)\right)
$$

**Lean declaration (line 155)**

```lean
noncomputable def branchVector γ κ := weylKernel N γ (permArray (newRowOrder ι 0)) * weylKernel
  (R := R) N κ (permArray (newRowOrder ι ⊤))
```

## `rowSubst_branchVector`

**Lemma**

For any parameter $s$, $\mathord{\text{rowSubst}}\left(\mathord{\text{blockScalar}}\left(\iota, 1, s\right), \mathord{\text{branchVector}}\left(R, \iota, \gamma, \mathord{\text{κ'}}\right)\right)$ equals $\left(\prod_{\tau} s\left(\tau\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(N\right), \gamma, \left(\tau, 0\right)\right)}\right) \cdot \mathord{\text{branchVector}}\left(R, \iota, \gamma, \mathord{\text{κ'}}\right)$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{rowSubst}}\left(\mathord{\text{blockScalar}}\left(\iota, 1, s\right), \mathord{\text{branchVector}}\left(R, \iota, \gamma, \mathord{\text{κ'}}\right)\right) = \left(\prod_{\tau} s\left(\tau\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(N\right), \gamma, \left(\tau, 0\right)\right)}\right) \cdot \mathord{\text{branchVector}}\left(R, \iota, \gamma, \mathord{\text{κ'}}\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma rowSubst_branchVector s : rowSubst (blockScalar ι 1 s) (branchVector R ι γ κ') =
  (∏ τ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) • branchVector R ι γ κ'
```

## `exists_smul_weylKernel_mul_eq_toPoly`

> Let κ₀(h) = κ'(h)+γ(h) for 0<h<|n_τ|, κ'(i) = 0 for i<q, and f number the rows with `rowPos` ≤
> f+1. Some integer c>0, at most L^{3L} whenever L ≥ ∑_τ∑_{q≤h<|n_τ|} hκ₀(h), and integer
> vector η satisfy c·K_γ·K_{κ'} = `toPoly` η, kernels `weylKernel` at the permutation arrays of f and
> `rowPos`.

**Lemma**

For any parameter $\mathord{\text{κ₀}}$, $q$, parameter of type $\forall\, \tau,\quad \mathord{\text{\_}} \simeq \mathord{\text{Fin}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right)$ $f$, assuming For any parameter $\tau$, $a$, $\mathord{\text{rowPos}}\left(n, \tau, a\right).1$ is less than or equal to $f\left(\tau, a\right) + 1$ (denoted by $p$) and For any parameter $\tau$, For any parameter $i$, if $i$ is less than $q$, then $\mathord{\text{κ'}}\left(\tau, i\right)$ equals $0$ (denoted by $\mathord{\text{hq}}$) and For any parameter $\tau$, For any parameter $h$, if $h$ belongs to $\mathord{\text{Ioo}}\left(0, \mathord{\text{rankAt}}\left(n, \tau\right)\right)$, then $\mathord{\text{κ₀}}\left(\tau, h\right)$ equals $\left(\mathord{\text{κ'}} + \gamma\right)\left(\tau, h\right)$ (denoted by $\mathord{\text{h₀}}$), There exists integer $c$ such that $0$ is less than $c$ and ((For any parameter $L$, if $\sum_{\tau} \sum_{h \in \mathord{\text{Ico}}\left(q, \mathord{\text{rankAt}}\left(n, \tau\right)\right)} h \cdot \mathord{\text{κ₀}}\left(\tau, h\right)$ is less than or equal to $L$, then $c$ is less than or equal to $\left(L^{L}\right)^{3}$) and (There exists parameter $\eta$ such that $c \cdot \left(\mathord{\text{weylKernel}}\left(n, \gamma, \mathord{\text{permArray}}\left(f\right)\right) \cdot \mathord{\text{weylKernel}}\left(n, \mathord{\text{κ'}}, \mathord{\text{permArray}}\left(\mathord{\text{rowPos}}\left(n\right)\right)\right) : \mathord{\text{MatrixPoly}}\left(\mathord{\text{\_}}, \mathbb{Z}\right)\right)$ equals $\mathord{\text{toPoly}}\left(n, \mathord{\text{κ₀}}, \eta\right)$)).

$$
\begin{gathered}
\forall\, \mathord{\text{κ₀}}, q,\; f : \forall\, \tau,\quad \mathord{\text{\_}} \simeq \mathord{\text{Fin}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right),\; p : \forall\, \tau, a,\quad \mathord{\text{rowPos}}\left(n, \tau, a\right).1 \le f\left(\tau, a\right) + 1,\; \mathord{\text{hq}} : \forall\, \tau,\quad \forall\, i,\quad i < q \Longrightarrow \mathord{\text{κ'}}\left(\tau, i\right) = 0,\; \mathord{\text{h₀}} : \forall\, \tau,\quad \forall\, h,\quad h \in \mathord{\text{Ioo}}\left(0, \mathord{\text{rankAt}}\left(n, \tau\right)\right) \Longrightarrow \mathord{\text{κ₀}}\left(\tau, h\right) = \left(\mathord{\text{κ'}} + \gamma\right)\left(\tau, h\right), \\
\exists\, c\in \mathbb{Z},\quad 0 < c \land \left(\forall\, L,\quad \sum_{\tau} \sum_{h \in \mathord{\text{Ico}}\left(q, \mathord{\text{rankAt}}\left(n, \tau\right)\right)} h \cdot \mathord{\text{κ₀}}\left(\tau, h\right) \le L \Longrightarrow c \le \left(L^{L}\right)^{3}\right) \land \left(\exists\, \eta,\quad c \cdot \left(\mathord{\text{weylKernel}}\left(n, \gamma, \mathord{\text{permArray}}\left(f\right)\right) \cdot \mathord{\text{weylKernel}}\left(n, \mathord{\text{κ'}}, \mathord{\text{permArray}}\left(\mathord{\text{rowPos}}\left(n\right)\right)\right) : \mathord{\text{MatrixPoly}}\left(\mathord{\text{\_}}, \mathbb{Z}\right)\right) = \mathord{\text{toPoly}}\left(n, \mathord{\text{κ₀}}, \eta\right)\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma exists_smul_weylKernel_mul_eq_toPoly {κ₀ q} (f : ∀ τ, _ ≃ Fin (rankAt n τ)) (p : ∀ τ a,
  (rowPos n τ a).1 ≤ f τ a + 1) (hq : ∀ τ, ∀ i < q, κ' τ i = 0) (h₀ : ∀ τ, ∀ h ∈ Ioo 0 (rankAt n τ),
  κ₀ τ h = (κ' + γ) τ h) : ∃ c : ℤ, 0 < c ∧
  (∀ L, ∑ τ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → c ≤ (L ^ L) ^ 3) ∧ ∃ η, c • (weylKernel n γ
  (permArray f) * weylKernel n κ' (permArray (rowPos n)) : MatrixPoly _ ℤ) = toPoly n κ₀ η
```

## Lean context

```lean
open MvPolynomial Matrix Complex ComplexOrder Norms.L2Operator NormedSpace ComplexStarModule Finset

section

variable {Φ R} [CommRing R] [Fintype Φ] {n} [∀ τ : Φ, Fintype (n τ)] {κ} (ξ : WeylIndexFam n κ → ℂ)

namespace PolyRep

open Kronecker SetLike

variable {Φ R : Type} [CommRing R] [Fintype Φ] {n : Φ → _} [∀ τ, Fintype (n τ)] {κ : _} {κ'}

attribute [scoped simp] vecMulVec_apply kronecker_mulVec_vec mul_vecMulVec vecMulVec_mul
  vecMul_transpose vec_dotProduct_vec star_vec vecMulVec_mulVec

attribute [local simp] weylKernel highestPoly tableauPoly mulVec_transpose

variable (R n κ κ') in noncomputable def comulMatrix := of fun (p, q) k ↦ (↑(Function.invFun
  (nablaCombination (κ + κ')) (nablaBasis ℤ n κ p * nablaBasis ℤ n κ' q) k) : R)

variable [IsDomain R] [Infinite R]

end PolyRep

end

namespace PolyRep

attribute [-simp] zsmul_eq_mul

variable {Φ : Type} (R : Type) [CommRing R] [Fintype Φ] {n N : Φ → _} [∀ τ, Fintype (n τ)]
  [∀ τ, Fintype (N τ)] (ι : ∀ τ, n τ ⊕ Unit ≃ N τ) {γ κ' : Φ → ℕ → ℕ}
```
