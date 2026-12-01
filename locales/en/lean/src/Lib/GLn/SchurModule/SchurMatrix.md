# Mathematical notes on `SchurMatrix.lean`

Source file `src/Lib/GLn/SchurModule/SchurMatrix.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
> (known result; see Lib.GLn.SchurModule.MinorBasis).
> 
> This file: Universal basis, Schur matrices with functoriality and base change, Weyl character
> formula.

## `prod_tableauPoly_mem_nabla`

**Lemma**

For any parameter of type $\Phi \to \mathbb{N}$ $M$, parameter of type $\forall\, \tau,\quad \mathord{\text{Tableau}}\left(n'\left(\tau\right), M\left(\tau\right), \kappa\left(\tau\right)\right)$ $T$, $\prod_{\tau} \mathord{\text{tableauPoly}}\left(R, \mathord{\text{.mk}}\left(\tau\right), T\left(\tau\right)\right)$ belongs to $\mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, \mathord{\text{diagramWeight}}\left(M, \kappa\right)\right)$.

$$
\begin{gathered}
\forall\, M : \Phi \to \mathbb{N},\; T : \forall\, \tau,\quad \mathord{\text{Tableau}}\left(n'\left(\tau\right), M\left(\tau\right), \kappa\left(\tau\right)\right), \\
\prod_{\tau} \mathord{\text{tableauPoly}}\left(R, \mathord{\text{.mk}}\left(\tau\right), T\left(\tau\right)\right) \in \mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, \mathord{\text{diagramWeight}}\left(M, \kappa\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma prod_tableauPoly_mem_nabla {M : Φ → ℕ} {T : ∀ τ, Tableau (n' τ) (M τ) (κ τ)} : ∏ τ,
  tableauPoly R (.mk τ) (T τ) ∈ nabla R fst (diagramWeight M κ)
```

## `isStdTableauSet_epsilon`

**Lemma**

For any parameter $k$, $\mathord{\text{IsStdTableauSet}}\left(\mathord{\text{epsilon}}\left(\mathord{@}\mathord{\text{IsStdTableauSet}}\left(\iota, M, k\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{IsStdTableauSet}}\left(\mathord{\text{epsilon}}\left(\mathord{@}\mathord{\text{IsStdTableauSet}}\left(\iota, M, k\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma isStdTableauSet_epsilon {k} : IsStdTableauSet (epsilon (@IsStdTableauSet ι M k))
```

## `linearIndependent_nablaBasis`

> Over any commutative ring R, the minor products b_i indexed by families of chosen standard
> fillings are linearly independent.
> 
> Known result: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character.

**Lemma**

$\mathord{\text{LinearIndependent}}\left(R, \mathord{\text{nablaBasis}}\left(R, n, \kappa\right)\right)$ holds.

$$
\mathord{\text{LinearIndependent}}\left(R, \mathord{\text{nablaBasis}}\left(R, n, \kappa\right)\right)
$$

**Lean declaration (line 42)**

```lean
lemma linearIndependent_nablaBasis : LinearIndependent R (nablaBasis R n κ)
```

## `isRegular_detPow`

**Lemma**

For any parameter $e$, $\mathord{\text{IsRegular}}\left(\mathord{\text{detPow}}\left(R, n, e\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e, \\
\mathord{\text{IsRegular}}\left(\mathord{\text{detPow}}\left(R, n, e\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma isRegular_detPow {e} : IsRegular (detPow R n e)
```

## `PolyRep.rowSubst_minor`

**Lemma**

For any parameter $\tau$, $I$, $\mathord{\text{rowSubst}}\left(z, \left(\mathord{\text{minor}}\left(R, \left(\left\langle \tau, I\left(\mathord{\cdot}\right) \right\rangle\right)\right)\right)\right)$ equals $\mathord{\text{det}}\left(z\left(\tau\right).\mathord{\text{submatrix}}\left(I, \mathord{\text{rowPos}}\left(n, \tau\right).\mathord{\text{symm}}\right)\right) \cdot \mathord{\text{minor}}\left(R, \left(\left\langle \tau, \mathord{\text{rowPos}}\left(n, \tau\right).\mathord{\text{symm}}\left(\mathord{\cdot}\right) \right\rangle\right)\right)$.

$$
\begin{gathered}
\forall\, \tau, I, \\
\mathord{\text{rowSubst}}\left(z, \left(\mathord{\text{minor}}\left(R, \left(\left\langle \tau, I\left(\mathord{\cdot}\right) \right\rangle\right)\right)\right)\right) = \mathord{\text{det}}\left(z\left(\tau\right).\mathord{\text{submatrix}}\left(I, \mathord{\text{rowPos}}\left(n, \tau\right).\mathord{\text{symm}}\right)\right) \cdot \mathord{\text{minor}}\left(R, \left(\left\langle \tau, \mathord{\text{rowPos}}\left(n, \tau\right).\mathord{\text{symm}}\left(\mathord{\cdot}\right) \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma PolyRep.rowSubst_minor τ I : rowSubst z (minor R (⟨τ, I ·⟩)) =
  det ((z τ).submatrix I (rowPos n τ).symm) •
  minor R (⟨τ, (rowPos n τ).symm ·⟩)
```

## `rowSubst_detPow`

**Lemma**

$\mathord{\text{rowSubst}}\left(g, \mathord{\text{detPow}}\left(R, n, e\right)\right)$ equals $\left(\prod_{\tau} g\left(\tau\right).\mathord{\text{det}}^{e\left(\tau\right)}\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)$.

$$
\mathord{\text{rowSubst}}\left(g, \mathord{\text{detPow}}\left(R, n, e\right)\right) = \left(\prod_{\tau} g\left(\tau\right).\mathord{\text{det}}^{e\left(\tau\right)}\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)
$$

**Lean declaration (line 60)**

```lean
@[simp] lemma rowSubst_detPow : rowSubst g (detPow R n e) = (∏ τ,
  (g τ).det ^ e τ) • detPow R n e
```

## `nabla_le_span_nablaBasis_mul_detPow`

> Every Borel semi-invariant polynomial whose weight is that of κ increased by e_τ on the
> first |n_τ| columns at each place τ is an R-linear combination of the products b_i · ∏_τ
> det(y_τ)^{e_τ}, b_i the basis minor products for κ.

**Lemma**

$\mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, \left(\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right) + \sum_{\tau} e\left(\tau\right) \cdot \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right).\mathord{\text{sum}}\left(\left(\mathord{\text{.single}}\left(\left\langle \tau, \mathord{\cdot} \right\rangle, 1\right)\right)\right)\right)\right)$ is less than or equal to $\left(\mathord{\text{Fintype.linearCombination}}\left(R, \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, \mathord{\cdot}\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)\right)\right)\right).\mathord{\text{range}}$.

$$
\mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, \left(\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right) + \sum_{\tau} e\left(\tau\right) \cdot \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right).\mathord{\text{sum}}\left(\left(\mathord{\text{.single}}\left(\left\langle \tau, \mathord{\cdot} \right\rangle, 1\right)\right)\right)\right)\right) \le \left(\mathord{\text{Fintype.linearCombination}}\left(R, \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, \mathord{\cdot}\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)\right)\right)\right).\mathord{\text{range}}
$$

**Lean declaration (line 66)**

```lean
lemma nabla_le_span_nablaBasis_mul_detPow : nabla R fst (diagramWeight (rankAt n) κ + ∑ τ,
  e τ • (range (rankAt n τ)).sum (.single ⟨τ, ·⟩ 1)) ≤
  (Fintype.linearCombination R (nablaBasis R n κ · * detPow R n e)).range
```

## `PolyRep.nablaCombination_injective`

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{\text{nablaCombination}}\left(\left(R := R\right), \left(n := n\right), \kappa\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{\text{nablaCombination}}\left(\left(R := R\right), \left(n := n\right), \kappa\right)\right)
$$

**Lean declaration (line 78)**

```lean
lemma PolyRep.nablaCombination_injective : Injective (nablaCombination (R := R) (n := n) κ)
```

## `span_nablaBasis`

> Over any commutative ring R, the minor products b_i indexed by families of chosen standard
> fillings span exactly the module of Borel semi-invariant polynomials whose weight is built
> from κ using heights below |n_τ|.

**Lemma**

$\mathord{\text{nablaCombination}}\left(\kappa\right).\mathord{\text{range}}$ equals $\mathord{\text{nablaFam}}\left(R, n, \kappa\right)$.

$$
\mathord{\text{nablaCombination}}\left(\kappa\right).\mathord{\text{range}} = \mathord{\text{nablaFam}}\left(R, n, \kappa\right)
$$

**Lean declaration (line 84)**

```lean
lemma span_nablaBasis : (nablaCombination κ).range = nablaFam R n κ
```

## `sum_coords_nablaBasis`

**Lemma**

assuming $f$ belongs to $\mathord{\text{nablaFam}}\left(R, n, \kappa\right)$ (denoted by $h$), $\sum_{i} \mathord{\text{invFun}}\left(\mathord{\text{nablaCombination}}\left(\kappa\right), f, i\right) \cdot \mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)$ equals $f$.

$$
\begin{gathered}
\forall\, h : f \in \mathord{\text{nablaFam}}\left(R, n, \kappa\right), \\
\sum_{i} \mathord{\text{invFun}}\left(\mathord{\text{nablaCombination}}\left(\kappa\right), f, i\right) \cdot \mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right) = f
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma sum_coords_nablaBasis (h : f ∈ nablaFam R n κ) : ∑ i,
  invFun (nablaCombination κ) f i • nablaBasis R n κ i = f
```

## `PolyRep.linearIndependent_nablaBasis_mul_detPow`

> Over any commutative ring R and for any exponents e_τ, the polynomials b_i · ∏_τ
> det(y_τ)^{e_τ}, with b_i the basis minor products for κ, are linearly independent over R.

**Lemma**

$\mathord{\text{LinearIndependent}}\left(R, \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, \mathord{\cdot}\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)\right)\right)$ holds.

$$
\mathord{\text{LinearIndependent}}\left(R, \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, \mathord{\cdot}\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)\right)\right)
$$

**Lean declaration (line 93)**

```lean
lemma PolyRep.linearIndependent_nablaBasis_mul_detPow : LinearIndependent R (nablaBasis R n κ · *
  detPow R n e)
```

## `PolyRep.coord_mem_of_coeff_mem`

> If f = Σ_j x_j b_j · ∏_τ det_τ^{e_τ}, with b_j the basis minor products, and all
> coefficients of f lie in an additive subgroup A of R, then every x_i lies in A.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to R$ $x$, parameter $i$, assuming $\sum_{j} x\left(j\right) \cdot \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)\right)$ equals $f$ (denoted by $H$) and For any parameter $d$, $\mathord{\text{f.coeff}}\left(d\right)$ belongs to $A$ (denoted by $h$), $x\left(i\right)$ belongs to $A$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{\_}} \to R,\; H : \sum_{j} x\left(j\right) \cdot \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) \cdot \mathord{\text{detPow}}\left(R, n, e\right)\right) = f,\; h : \forall\, d,\quad \mathord{\text{f.coeff}}\left(d\right) \in A,\; i, \\
x\left(i\right) \in A
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma PolyRep.coord_mem_of_coeff_mem {x : _ → R} (H : ∑ j,
  x j • (nablaBasis R n κ j * detPow R n e) = f) (h : ∀ d, f.coeff d ∈ A) i : x i ∈ A
```

## `FitsRanks.refl`

**Lemma**

$\mathord{\text{FitsRanks}}\left(n, n, \kappa\right)$ holds.

$$
\mathord{\text{FitsRanks}}\left(n, n, \kappa\right)
$$

**Lean declaration (line 107)**

```lean
@[simp] lemma FitsRanks.refl : FitsRanks n n κ
```

## `schurDetExp_self`

**Lemma**

$\mathord{\text{schurDetExp}}\left(n, n, \kappa\right)$ equals $0$.

$$
\mathord{\text{schurDetExp}}\left(n, n, \kappa\right) = 0
$$

**Lean declaration (line 110)**

```lean
@[simp] lemma schurDetExp_self : schurDetExp n n κ = 0
```

## `PolyRep.schur_eq_of_expansion`

**Lemma**

For any parameter $z$, assuming For any parameter $i$, $\sum_{j} M\left(i, j\right) \cdot \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right)$ equals $\mathord{\text{rowSubst}}\left(z, \mathord{\text{nablaBasis}}\left(R, n', \kappa, i\right)\right)$ (denoted by $h$), $\mathord{\text{schur}}\left(\kappa, z\right)$ equals $M$.

$$
\begin{gathered}
\forall\, z,\; h : \forall\, i,\quad \sum_{j} M\left(i, j\right) \cdot \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right) = \mathord{\text{rowSubst}}\left(z, \mathord{\text{nablaBasis}}\left(R, n', \kappa, i\right)\right), \\
\mathord{\text{schur}}\left(\kappa, z\right) = M
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma PolyRep.schur_eq_of_expansion {z} (h : ∀ i, ∑ j, M i j • (nablaBasis R n κ j * detPow R n
  (schurDetExp n n' κ)) = rowSubst z (nablaBasis R n' κ i)) : schur κ z = M
```

## `schur_diagonal_eq_prod`

**Lemma**

$\mathord{\text{schur}}\left(\kappa, \left(\mathord{\text{diagonal}} \mathbin{<\!|} x\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{diagonal}}\left(i \mapsto \prod_{\tau} \prod_{h} \prod_{j} \prod_{s} x\left(\tau, i\left(\tau\right).1\left(h, j, s\right)\right)\right)$.

$$
\mathord{\text{schur}}\left(\kappa, \left(\mathord{\text{diagonal}} \mathbin{<\!|} x\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{diagonal}}\left(i \mapsto \prod_{\tau} \prod_{h} \prod_{j} \prod_{s} x\left(\tau, i\left(\tau\right).1\left(h, j, s\right)\right)\right)
$$

**Lean declaration (line 117)**

```lean
@[local simp] lemma schur_diagonal_eq_prod : schur κ (diagonal <| x ·) = diagonal fun i ↦ ∏ τ, ∏ h,
  ∏ j, ∏ s, x τ ((i τ).1 h j s)
```

## `weyl_character`

> Weyl's character formula over ℂ: for diagonal matrices with entries x_τ, the trace of
> S_κ(diag x) times ∏_τ of the Vandermonde determinants of x_τ equals ∏_τ
> det(x_{τ,i}^{λ_τ(|n_τ|−1−j)+j}), with λ the partition `diagramWeight` of κ, indexed from 0.

**Lemma**

For any parameter of type $\Phi \to \mathbb{N}$ $a$, parameter of type $\forall\, \tau,\quad \mathord{\text{Fin}}\left(a\left(\tau\right)\right) \simeq n\left(\tau\right)$ $e$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow \mathbb{C}$ $x$, $\left(\mathord{\text{schur}}\left(\kappa, \left(\mathord{\text{diagonal}} \mathbin{<\!|} x\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{trace}} \cdot \left(\prod_{\tau} \mathord{\text{vandermonde}}\left(x\left(\tau\right) \circ e\left(\tau\right)\right).\mathord{\text{det}}\right)$ equals $\prod_{\tau} \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto x\left(\tau, e\left(\tau, i\right)\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, \mathord{\text{j.rev}}\right)\right) + j}\right)\right)$.

$$
\begin{gathered}
\forall\, a : \Phi \to \mathbb{N},\; e : \forall\, \tau,\quad \mathord{\text{Fin}}\left(a\left(\tau\right)\right) \simeq n\left(\tau\right),\; x : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow \mathbb{C}, \\
\left(\mathord{\text{schur}}\left(\kappa, \left(\mathord{\text{diagonal}} \mathbin{<\!|} x\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{trace}} \cdot \left(\prod_{\tau} \mathord{\text{vandermonde}}\left(x\left(\tau\right) \circ e\left(\tau\right)\right).\mathord{\text{det}}\right) = \prod_{\tau} \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto x\left(\tau, e\left(\tau, i\right)\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, \mathord{\text{j.rev}}\right)\right) + j}\right)\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma weyl_character {a : Φ → ℕ} (e : ∀ τ, Fin (a τ) ≃ n τ) (x : ∀ _, _ → ℂ) : (schur κ (diagonal <|
    x ·)).trace * ∏ τ, (vandermonde (x τ ∘ e τ)).det = ∏ τ, det (of fun i j ↦ x τ (e τ i) ^
    (diagramWeight (rankAt n) κ (τ, j.rev) +
  j))
```

## `schur_one`

**Lemma**

assuming For any parameter $\tau$, $g\left(\tau\right)$ equals $1$ (denoted by $h$), $\mathord{\text{schur}}\left(\kappa, g\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \forall\, \tau,\quad g\left(\tau\right) = 1, \\
\mathord{\text{schur}}\left(\kappa, g\right) = 1
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
@[simp] lemma schur_one (h : ∀ τ, g τ = 1) : schur κ g = 1
```

## `schur_diagonal`

> The Schur matrix of a tuple of diagonal matrices diag(x_τ) is diagonal, with i-th entry ∏_τ
> ∏_a x_τ(a)^{w}, where w is the number of entries equal to a in the filling i_τ.

**Lemma**

$\mathord{\text{schur}}\left(\kappa, \left(\mathord{\text{diagonal}} \mathbin{<\!|} x\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{diagonal}}\left(\left(\prod_{\tau} \prod_{a} x\left(\tau, a\right)^{\mathord{\text{tableauWeight}}\left(\mathord{\cdot}, \tau, a\right)}\right)\right)$.

$$
\mathord{\text{schur}}\left(\kappa, \left(\mathord{\text{diagonal}} \mathbin{<\!|} x\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{diagonal}}\left(\left(\prod_{\tau} \prod_{a} x\left(\tau, a\right)^{\mathord{\text{tableauWeight}}\left(\mathord{\cdot}, \tau, a\right)}\right)\right)
$$

**Lean declaration (line 135)**

```lean
lemma schur_diagonal : schur κ (diagonal <| x ·) = diagonal (∏ τ, ∏ a, x τ a ^ tableauWeight · τ
  a)
```

## `PolyRep.diagramWeight_eq_of_fitsRanks`

**Lemma**

$\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n'\right), \kappa\right)$ equals $\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right) + \sum_{\tau} \mathord{\text{schurDetExp}}\left(n, n', \kappa, \tau\right) \cdot \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right).\mathord{\text{sum}}\left(\left(\mathord{\text{.single}}\left(\left\langle \tau, \mathord{\cdot} \right\rangle, 1\right)\right)\right)$.

$$
\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n'\right), \kappa\right) = \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right) + \sum_{\tau} \mathord{\text{schurDetExp}}\left(n, n', \kappa, \tau\right) \cdot \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right).\mathord{\text{sum}}\left(\left(\mathord{\text{.single}}\left(\left\langle \tau, \mathord{\cdot} \right\rangle, 1\right)\right)\right)
$$

**Lean declaration (line 140)**

```lean
lemma PolyRep.diagramWeight_eq_of_fitsRanks : diagramWeight (rankAt n') κ =
  diagramWeight (rankAt n) κ + ∑ τ, schurDetExp n n' κ τ • (range (rankAt n τ)).sum
  (.single ⟨τ, ·⟩ 1)
```

## `sum_schur_smul_nablaBasis`

> Under the condition `FitsRanks` on n, n', κ, row i of the Schur matrix expands the
> substituted basis polynomial: b'_i(zy) = Σ_j S_κ(z)_{ij} b_j(y) ∏_τ det(y_τ)^{d_τ}, with d
> given by `schurDetExp`.

**Lemma**

$\sum_{j} \mathord{\text{schur}}\left(\kappa, z, i, j\right) \cdot \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right)$ equals $\mathord{\text{rowSubst}}\left(z, \mathord{\text{nablaBasis}}\left(R, \mathord{\text{\_}}, \kappa, i\right)\right)$.

$$
\sum_{j} \mathord{\text{schur}}\left(\kappa, z, i, j\right) \cdot \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right) = \mathord{\text{rowSubst}}\left(z, \mathord{\text{nablaBasis}}\left(R, \mathord{\text{\_}}, \kappa, i\right)\right)
$$

**Lean declaration (line 148)**

```lean
@[simp ← low] lemma sum_schur_smul_nablaBasis : ∑ j,
  schur κ z i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
  rowSubst z (nablaBasis R _ κ i)
```

## `schur_map`

> Base change: if the sizes fit κ (`FitsRanks`), then for a ring homomorphism φ the Schur
> matrix of φ(z), φ applied entrywise, is φ applied entrywise to the Schur matrix S_κ(z).

**Lemma**

$\mathord{\text{schur}}\left(\kappa, \left(z\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right)$ equals $\mathord{\text{schur}}\left(\kappa, z\right).\mathord{\text{map}}\left(\varphi\right)$.

$$
\mathord{\text{schur}}\left(\kappa, \left(z\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right) = \mathord{\text{schur}}\left(\kappa, z\right).\mathord{\text{map}}\left(\varphi\right)
$$

**Lean declaration (line 155)**

```lean
@[simp ←] lemma schur_map : schur κ (z · |>.map φ) = (schur κ z).map φ
```

## `map_schur`

**Lemma**

For any parameter $i$, $j$, $\varphi\left(\mathord{\text{schur}}\left(\kappa, z, i, j\right)\right)$ equals $\mathord{\text{schur}}\left(\kappa, \left(\tau \mapsto \mathord{\text{of}}\left(\left(\varphi \mathbin{<\!|} z\left(\tau, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)\right), i, j\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\varphi\left(\mathord{\text{schur}}\left(\kappa, z, i, j\right)\right) = \mathord{\text{schur}}\left(\kappa, \left(\tau \mapsto \mathord{\text{of}}\left(\left(\varphi \mathbin{<\!|} z\left(\tau, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)\right), i, j\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma map_schur i j : φ (schur κ z i j) = schur κ (fun τ ↦ of (φ <| z τ · ·)) i j
```

## `schur_mul_left`

> If the sizes fit κ (`FitsRanks`), then S_κ(gz) = S_κ(g) S_κ(z) for square matrices g_τ of
> size n'_τ and matrices z_τ of size n'_τ×n_τ over R.

**Lemma**

For any parameter of type $\forall\, \tau,\quad \mathord{\text{Matrix}}\left(n'\left(\tau\right), n'\left(\tau\right), R\right)$ $g$, $\mathord{\text{schur}}\left(\kappa, \tau \mapsto g\left(\tau\right) \cdot z\left(\tau\right)\right)$ equals $\mathord{\text{schur}}\left(\kappa, g\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)$.

$$
\begin{gathered}
\forall\, g : \forall\, \tau,\quad \mathord{\text{Matrix}}\left(n'\left(\tau\right), n'\left(\tau\right), R\right), \\
\mathord{\text{schur}}\left(\kappa, \tau \mapsto g\left(\tau\right) \cdot z\left(\tau\right)\right) = \mathord{\text{schur}}\left(\kappa, g\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
@[simp ←] lemma schur_mul_left (g : ∀ τ, Matrix (n' τ) (n' τ) R) : (schur κ fun τ ↦ g τ * z τ) =
    schur κ g * schur κ z
```

## `schur_mul_right`

> If the sizes fit κ (`FitsRanks`), then S_κ(zg) = ∏_τ det(g_τ)^{d_τ} · S_κ(z) S_κ(g) for z_τ
> of size n'_τ×n_τ and g_τ square of size n_τ, with exponents d_τ given by `schurDetExp`.

**Lemma**

$\mathord{\text{schur}}\left(\kappa, \tau \mapsto z\left(\tau\right) \cdot g\left(\tau\right)\right)$ equals $\left(\prod_{\tau} g\left(\tau\right).\mathord{\text{det}}^{\mathord{\text{schurDetExp}}\left(n, n', \kappa, \tau\right)}\right) \cdot \left(\mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{schur}}\left(\kappa, g\right)\right)$.

$$
\mathord{\text{schur}}\left(\kappa, \tau \mapsto z\left(\tau\right) \cdot g\left(\tau\right)\right) = \left(\prod_{\tau} g\left(\tau\right).\mathord{\text{det}}^{\mathord{\text{schurDetExp}}\left(n, n', \kappa, \tau\right)}\right) \cdot \left(\mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{schur}}\left(\kappa, g\right)\right)
$$

**Lean declaration (line 168)**

```lean
lemma schur_mul_right : schur κ (fun τ ↦ z τ * g τ) =
  (∏ τ, (g τ).det ^ schurDetExp n n' κ τ) • (schur κ z * schur κ g)
```

## `schur_apply_eq_prod`

> If the sizes fit κ (`FitsRanks`), the (i,j) entry of S_κ(z) is the product over places τ of
> the (i_τ, j_τ) entries of the one-place Schur matrices S_{κ_τ}(z_τ).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 174)**

```lean
lemma schur_apply_eq_prod j : schur κ z i j = ∏ τ, schur (fun () ↦ κ τ) (fun _ ↦ z τ) (fun _ ↦ i τ)
    fun _ ↦ j τ := congrFun₂ (schur_eq_of_expansion fun i ↦ by simpa [nablaBasis, rowSubst, -C_mul']
  using! (congr(∏ τ, rename (·.map (mk τ ·.2) id) $(((piUnique _).symm.sum_comp _).trans
                 (sum_schur_smul_nablaBasis (const Unit (h τ)) (fun _ ↦ z τ) fun _ ↦ i τ))))) ..
```

## `schur_smul`

**Lemma**

$\mathord{\text{schur}}\left(\kappa, \tau \mapsto t\left(\tau\right) \cdot z\left(\tau\right)\right)$ equals $\left(\prod_{\tau} t\left(\tau\right)^{\sum_{i \in \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n', \tau\right)\right)} i \cdot \kappa\left(\tau, i\right)}\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)$.

$$
\mathord{\text{schur}}\left(\kappa, \tau \mapsto t\left(\tau\right) \cdot z\left(\tau\right)\right) = \left(\prod_{\tau} t\left(\tau\right)^{\sum_{i \in \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n', \tau\right)\right)} i \cdot \kappa\left(\tau, i\right)}\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)
$$

**Lean declaration (line 179)**

```lean
lemma schur_smul : (schur κ fun τ ↦ t τ • z τ) = (∏ τ, t τ ^ ∑ i ∈ range (rankAt n' τ), i * κ τ i) •
    schur κ z
```

## Lean context

```lean
open MvPolynomial Finset Matrix PolyRep Submodule Equiv Classical Fintype Function Sigma

variable {Φ R S : Type} {F : Type _} [CommRing R] [CommRing S] [Fintype Φ] {n : Φ → Type}
  {n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ, Fintype (n' τ)] {κ : Φ → ℕ → ℕ}
  (h : FitsRanks n n' κ) (A : AddSubgroup R) (t : Φ → R) {ι : Type} {M} [Fintype ι]
  (z : ∀ τ, Matrix (n' τ) (n τ) R) (e : Φ → ℕ) (i : WeylIndexFam n' κ) {f} [FunLike F R S]
  [RingHomClass F R S] (φ : F) (g : ∀ τ, Matrix (n τ) (n τ) R) (x : ∀ τ, n τ → R)

attribute [local simp] AlgHom.map_det Matrix.map Matrix.mul_apply minor tableauPoly prod_smul
  prod_univ_sum RingHom.map_det detPow sum_smul sum_mul Fintype.prod_sigma minorProduct
  diagramWeight_apply smul_sum permArray bind₁_bind₁

attribute [local simp ←] rowSubst_rowSubst det_mul det_mul_column pow_mul
  diagramWeight_eq_columnWeight zsmul_eq_mul' C_mul'
  QuotientAddGroup.eq_zero_iff diagonal.eq_1 prod_pow_eq_pow_sum Fin.ext_iff mul_smul

omit [∀ τ, Fintype (n' τ)] in

omit [Fintype Φ] [∀ τ, Fintype (n' τ)] in

omit [Fintype Φ] in

omit [Fintype Φ] in

include h
```
