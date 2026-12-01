# Mathematical notes on `Hook.lean`

Source file `src/Lib/GLn/SchurModule/Hook.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
> (known result; see Lib.GLn.SchurModule.MinorBasis).
> 
> This file: Weights majorised by λ, extremal weights have multiplicity one, symmetric power case.
> Positivity and crude bound for Fischer norms of products of minors.

## `tableau_col_injective`

**Lemma**

For any parameter $\tau$, $h$, $j$, $i\left(\tau\right).1\left(h, j\right).\mathord{\text{Injective}}$ holds.

$$
\begin{gathered}
\forall\, \tau, h, j, \\
i\left(\tau\right).1\left(h, j\right).\mathord{\text{Injective}}
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma tableau_col_injective τ h j : ((i τ).1 h j).Injective
```

## `sum_tableauWeight`

> For a family i of chosen standard fillings and a place τ, the total number of entries of
> i_τ, summed over all rows a, equals Σ_{h<|n_τ|} h·κ_τ(h).

**Lemma**

For any parameter $\tau$, $\sum_{a} \mathord{\text{tableauWeight}}\left(i, \tau, a\right)$ equals $\sum_{h \in \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right)} h \cdot \kappa\left(\tau, h\right)$.

$$
\begin{gathered}
\forall\, \tau, \\
\sum_{a} \mathord{\text{tableauWeight}}\left(i, \tau, a\right) = \sum_{h \in \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right)} h \cdot \kappa\left(\tau, h\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma sum_tableauWeight τ : ∑ a, tableauWeight i τ a = ∑ h ∈ range (rankAt n τ), h * κ τ h
```

## `sum_tableauWeight_le`

> For a set A of rows at τ, the number of entries of i_τ lying in A is at most Σ_{j<|A|}
> λ(τ,j), where λ(τ,j) = Σ_{j<h<|n_τ|} κ_τ(h); if equality holds, all entries of columns of
> height at most |A| lie in A.

**Lemma**

For any parameter $\tau$, $A$, $\mathord{\text{A.sum}}\left(\left(\mathord{\text{tableauWeight}}\left(i, \tau, \mathord{\cdot}\right)\right)\right)$ is less than or equal to $\mathord{\text{range}}\left(\#A\right).\mathord{\text{sum}}\left(\left(\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left\langle \tau, \mathord{\cdot} \right\rangle\right)\right)\right)$ and $\left(\sum_{x \in \mathord{\text{range}}\left(\#A\right)} \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, x\right)\right) \le \mathord{\text{A.sum}}\left(\left(\mathord{\text{tableauWeight}}\left(i, \tau, \mathord{\cdot}\right)\right)\right) \to \left(\forall\, h, j, s,\quad \mathord{\text{h.1}} \le \#A \Longrightarrow i\left(\tau\right).1\left(h, j, s\right) \in A\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \tau, A, \\
\mathord{\text{A.sum}}\left(\left(\mathord{\text{tableauWeight}}\left(i, \tau, \mathord{\cdot}\right)\right)\right) \le \mathord{\text{range}}\left(\#A\right).\mathord{\text{sum}}\left(\left(\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left\langle \tau, \mathord{\cdot} \right\rangle\right)\right)\right) \land \left(\sum_{x \in \mathord{\text{range}}\left(\#A\right)} \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, x\right)\right) \le \mathord{\text{A.sum}}\left(\left(\mathord{\text{tableauWeight}}\left(i, \tau, \mathord{\cdot}\right)\right)\right) \to \left(\forall\, h, j, s,\quad \mathord{\text{h.1}} \le \#A \Longrightarrow i\left(\tau\right).1\left(h, j, s\right) \in A\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma sum_tableauWeight_le τ A : A.sum (tableauWeight i τ ·) ≤ (range #A).sum
  (diagramWeight (rankAt n) κ ⟨τ, ·⟩) ∧ (∑ x ∈ range #A, (diagramWeight (rankAt n) κ) (τ, x) ≤
  A.sum (tableauWeight i τ ·) → ∀ h j s, h.1 ≤ #A → (i τ).1 h j s ∈ A)
```

## `PolyRep.eval_rowSubst`

**Lemma**

For any parameter $z$, $y$, $f$, $\mathord{\text{eval}}\left(y, \mathord{@}\mathord{\text{rowSubst}}\left(\Phi, R, \mathord{\text{\_}}, n, n', \mathord{\text{\_}}, z, f\right)\right)$ equals $\mathord{\text{eval}}\left(x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot y\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right), f\right)$.

$$
\begin{gathered}
\forall\, z, y, f, \\
\mathord{\text{eval}}\left(y, \mathord{@}\mathord{\text{rowSubst}}\left(\Phi, R, \mathord{\text{\_}}, n, n', \mathord{\text{\_}}, z, f\right)\right) = \mathord{\text{eval}}\left(x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot y\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right), f\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma PolyRep.eval_rowSubst z y f : eval y (@rowSubst Φ R _ n n' _ z f) = eval (fun x ↦ ∑ a,
    z _ x.1.2 a * y (⟨_, a⟩, x.2)) f
```

## `schur_mulVec_weylEval`

> If the sizes fit κ (`FitsRanks`), then ∏_τ det(y_τ)^{d_τ} · S_κ(z) ev_y = ev_{zy}, where ev
> is the evaluation vector, y_τ the first |n_τ| columns of block τ, and d_τ is given by
> `schurDetExp`.

**Lemma**

For any parameter of type $\mathord{\text{FitsRanks}}\left(n, n', \kappa\right)$ $h$, parameter $z$, $y$, $\mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right).\mathord{\text{eval}}\left(y\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \kappa, y\right)$ equals $\mathord{\text{weylEval}}\left(n', \kappa, x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot y\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{FitsRanks}}\left(n, n', \kappa\right),\; z, y, \\
\mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right).\mathord{\text{eval}}\left(y\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \kappa, y\right) = \mathord{\text{weylEval}}\left(n', \kappa, x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot y\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma schur_mulVec_weylEval (h : FitsRanks n n' κ) z y :
  (detPow R n (schurDetExp n n' κ)).eval y • schur κ z *ᵥ weylEval n κ y = weylEval n' κ fun x ↦
  ∑ a, z _ x.1.2 a * y (⟨_, a⟩, x.2)
```

## `schur_mulVec_weylEval_of_detExp_zero`

**Lemma**

For any parameter of type $\mathord{\text{FitsRanks}}\left(n, n', \kappa\right)$ $h$, parameter $z$, parameter of type $\mathord{\text{\_}} \to R$ $y$, assuming $\mathord{\text{schurDetExp}}\left(n, n', \kappa\right)$ equals $0$ (denoted by $d$), $\mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \kappa, y\right)$ equals $\mathord{\text{weylEval}}\left(n', \kappa, x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot y\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{FitsRanks}}\left(n, n', \kappa\right),\; d : \mathord{\text{schurDetExp}}\left(n, n', \kappa\right) = 0,\; z,\; y : \mathord{\text{\_}} \to R, \\
\mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \kappa, y\right) = \mathord{\text{weylEval}}\left(n', \kappa, x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot y\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma schur_mulVec_weylEval_of_detExp_zero (h : FitsRanks n n' κ) (d :
  schurDetExp n n' κ = 0) z (y : _ → R) : schur κ z *ᵥ weylEval n κ y = weylEval n'
  κ fun x ↦ ∑ a, z _ x.1.2 a * y (⟨_, a⟩, x.2)
```

## `weylKernel_mem_nablaFam`

**Lemma**

For any parameter $y$, $\mathord{\text{weylKernel}}\left(n, \kappa, y\right)$ belongs to $\mathord{\text{nablaFam}}\left(R, n, \kappa\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{weylKernel}}\left(n, \kappa, y\right) \in \mathord{\text{nablaFam}}\left(R, n, \kappa\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma weylKernel_mem_nablaFam y : weylKernel n κ y ∈ nablaFam R n κ
```

## `PolyRep.eval_weylKernel_permArray`

**Lemma**

$\mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right).\mathord{\text{eval}}\left(\mathord{\text{permArray}}\left(e\right)\right)$ equals $\left(1 : R\right)$.

$$
\mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right).\mathord{\text{eval}}\left(\mathord{\text{permArray}}\left(e\right)\right) = \left(1 : R\right)
$$

**Lean declaration (line 59)**

```lean
lemma PolyRep.eval_weylKernel_permArray : (weylKernel n κ (permArray e)).eval (permArray e) =
  (1 : R)
```

## `map_nablaBasis_eq_mul_weylEval`

> Let w be the permutation matrix of the row numbering e, φ a linear form, b_i a basis
> product. If φ(b_i) ≠ 0 forces b_i to have degree ≥ λ_τ(e a) in every row (τ,a), then φ(b_i)
> = φ(f_λ(wᵀx))·b_i(w), f_λ = `highestPoly`.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} R$ $\varphi$, assuming if $\varphi\left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)\right)$ does not equal $0$, then For any parameter $\tau$, $a$, $\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, e\left(\tau, a\right)\right)\right)$ is less than or equal to $\mathord{\text{tableauWeight}}\left(i, \tau, a\right)$ (denoted by $h$), $\varphi\left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)\right)$ equals $\varphi\left(\mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)\right) \cdot \mathord{\text{weylEval}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right), i\right)$.

$$
\begin{gathered}
\forall\, \varphi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} R,\; h : \varphi\left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)\right) \ne 0 \to \left(\forall\, \tau, a,\quad \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, e\left(\tau, a\right)\right)\right) \le \mathord{\text{tableauWeight}}\left(i, \tau, a\right)\right), \\
\varphi\left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)\right) = \varphi\left(\mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)\right) \cdot \mathord{\text{weylEval}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right), i\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma map_nablaBasis_eq_mul_weylEval (φ : _ →ₗ[R] R) (h : φ (nablaBasis R n κ i) ≠ 0 → ∀ τ a,
  diagramWeight (rankAt n) κ (τ, e τ a) ≤ tableauWeight i τ a) : φ (nablaBasis R n κ i) =
  φ (weylKernel n κ (permArray e)) * weylEval n κ (permArray e) i
```

## `schur_one_row_eq_symPowMatrix`

> One place, |m| > 1, a columns of height 1, none of heights 2, …, |m|−1: up to a bijection φ
> of basis indices with degree a monomials, c^a·S(z) is the transpose of the symmetric power
> `symPowMatrix` a of c·zᵀ, for complex c, z.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 80)**

```lean
lemma schur_one_row_eq_symPowMatrix {a m σ} [Fintype m] [Fintype σ] {k} (q : σ ≃ m) (h : 1 < card m)
  (hκ : ∀ i > 0, i < card m → k i = ite (i = 1) a 0) : ∃ φ : _ ≃ _, ∀ (c : ℂ) z i j, c ^ a * schur
  (fun () ↦ k) (fun _ ↦ z) i j = symPowMatrix a (c • zᵀ.submatrix q q) (φ j) (φ i) := by
  have s : ∑ h ∈ range (card m), h * k h = a := by grind [sum_eq_ite 1]
  choose φ B using fun i ↦ (⟨⟨∑ h, ∑ j, ∑ s, .single (q.symm ((i ()).1 h j s)) 1, by
    simp [@sum_comm _ _ σ, ← s, sum_range, mul_comm]⟩, by
    simp [nablaBasis, monomial_sum_one, ← X.eq_1]; congr! with ⟨_ | _ | _⟩ <;> simp [univ_eq_empty]
    grind [Fin]⟩ : ∃ d : Monomials σ a, nablaBasis ℂ m (fun () ↦ k) i =
    bind₁ (X ⟨⟨(), q ·⟩, 0⟩) (monomial d 1))
  have e : φ.Bijective := ⟨fun i j c ↦ (@linearIndependent_nablaBasis _ ℂ).injective (by grind),
    fun ⟨d, _⟩ ↦ Function.mtr (by simp_all [coeff_sum, Subtype.ext_iff, rename_bind₁])
      congr((rename (q.symm ·.1.2) $(sum_coords_nablaBasis
    (show bind₁ (X ⟨⟨(), q ·⟩, 0⟩) (monomial d 1) ∈ nablaFam ℂ m fun () ↦ k by
      simp_all [mem_nabla, monomial_eq, borelMul, mul_pow, prod_pow_eq_pow_sum]
      rw [sum_eq_ite 1] <;> simp_all <;> grind))).coeff d)⟩
  use .ofBijective φ e, fun c z ↦ congrFun₂ (.trans (funext₂ (by simp [schur_smul, s]))
    (schur_eq_of_expansion (z := fun () ↦
    c • z) (by simpa [*, monomial_eq, reindex_equiv q, ↓← e.sum_comp, symPowMatrix, linSubst]
    using congr(bind₁ _ $(sum_monomials_eq_of_isHomogeneous <| φ · |>.isHomogeneous_linSubst _)))))
```

## `hookNumber_pos`

> The hook number ⟨f,f⟩ = f(∂)f(0) is positive, where f is the product over τ and h < N_τ of
> the leading principal h×h minors raised to κ_τ(h).

**Lemma**

$0$ is less than $\mathord{\text{hookNumber}}\left(\kappa, N\right)$.

$$
0 < \mathord{\text{hookNumber}}\left(\kappa, N\right)
$$

**Lean declaration (line 105)**

```lean
@[simp] lemma hookNumber_pos : 0 < hookNumber κ N
```

## `hookNumber_ne_zero`

**Lemma**

$\mathord{\text{hookNumber}}\left(\kappa, N\right)$ does not equal $0$.

$$
\mathord{\text{hookNumber}}\left(\kappa, N\right) \ne 0
$$

**Lean declaration (line 109)**

```lean
@[simp] lemma hookNumber_ne_zero : hookNumber κ N ≠ 0
```

## `hookNumber_le`

> If Σ_τ Σ_{h<N_τ} h·κ_τ(h) ≤ L, then the hook number attached to κ and N is at most L^{3L}.

**Lemma**

assuming $\sum_{\tau} \sum_{h \in \mathord{\text{range}}\left(N\left(\tau\right)\right)} h \cdot \kappa\left(\tau, h\right)$ is less than or equal to $L$ (denoted by $h$), $\mathord{\text{hookNumber}}\left(\kappa, N\right)$ is less than or equal to $\left(L^{L}\right)^{3}$.

$$
\begin{gathered}
\forall\, h : \sum_{\tau} \sum_{h \in \mathord{\text{range}}\left(N\left(\tau\right)\right)} h \cdot \kappa\left(\tau, h\right) \le L, \\
\mathord{\text{hookNumber}}\left(\kappa, N\right) \le \left(L^{L}\right)^{3}
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma hookNumber_le (h : ∑ τ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) : hookNumber κ N ≤ (L ^ L) ^ 3
```

## Lean context

```lean
variable {Φ R} [CommRing R] [Fintype Φ] {n n' : Φ → _} {κ} [∀ τ, Fintype (n τ)]
  [∀ τ, Fintype (n' τ)] (e : ∀ τ, n τ ≃ Fin (rankAt n τ)) (i : WeylIndexFam n κ)

open MvPolynomial Finset Matrix PolyRep Equiv Fintype

attribute [local simp] tableauWeight rowSubst permArray weylEval minor tableauPoly
  Finsupp.single_apply ite_and RingHom.map_det highestPoly
  AlgHom.map_det Matrix.map diagramWeight sum_card_fiberwise_eq_card_filter Fin.val_inj weylKernel

omit [Fintype Φ] in

omit [Fintype Φ] [∀ τ, Fintype (n' τ)] in

open Finsupp Nat RingHom

variable {Φ : _} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N L}
```
