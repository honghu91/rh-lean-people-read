# Mathematical notes on `Gram.lean`

Source file `src/Lib/GLn/SchurModule/Gram.lean`

Declarations identified: 26.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
> result; see Lib.Adelic.CuspForms.DeltaForms).
> 
> This file: Contravariant form on Weyl's lattice: symmetric, positive, invariant, inverse to the
> Fischer product up to the hook number.

## `squarePart`

> For an array y and enumerations e_τ of the rows, the square matrices with (a,b) entry
> y((τ,a), e_τ(b)): the first |n_τ| columns of block τ.

**Definition**

Given parameter $\tau$, define $\mathord{\text{squarePart}}\left(\tau\right)$ as $\mathord{\text{of}}\left(\left(y\left(\left\langle \left\langle \tau, \mathord{\cdot} \right\rangle, e\left(\tau, \mathord{\cdot}\right) \right\rangle\right)\right)\right)$.

$$
\mathord{\text{squarePart}}\left(\tau\right) = \mathord{\text{of}}\left(\left(y\left(\left\langle \left\langle \tau, \mathord{\cdot} \right\rangle, e\left(\tau, \mathord{\cdot}\right) \right\rangle\right)\right)\right)
$$

**Lean declaration (line 23)**

```lean
def squarePart τ := of (y ⟨⟨τ, ·⟩, e τ ·⟩)
```

## `schur_squarePart_mulVec`

**Lemma**

$\mathord{\text{schur}}\left(\kappa, \mathord{\text{squarePart}}\left(e, y\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)$ equals $\mathord{\text{weylEval}}\left(n, \kappa, y\right)$.

$$
\mathord{\text{schur}}\left(\kappa, \mathord{\text{squarePart}}\left(e, y\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{weylEval}}, n, \kappa, \mathord{\text{permArray}}\left(e\right)\right) = \mathord{\text{weylEval}}\left(n, \kappa, y\right)
$$

**Lean declaration (line 25)**

```lean
lemma schur_squarePart_mulVec : schur κ (squarePart e y) *ᵥ weylEval n κ (permArray e) =
  weylEval n κ y
```

## `ext_weylEval`

> Over an infinite domain R, two linear maps L, L' from coordinate vectors of weight κ to a
> free module are equal if D(y)L(ev_y) = D(y)L'(ev_y) for all arrays y, where D = ∏_τ
> det_τ^{e_τ}.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 32)**

```lean
lemma ext_weylEval [IsDomain R] {M} [AddCommGroup M] [Module R M] [Free R M] {L L' : _ →ₗ[R] M} {s}
  e (h : ∀ y ∈ Set.univ.pi fun _ ↦ s, eval y (detPow R n e) ≠ 0 → L (weylEval n κ y) =
  L' (weylEval n κ y)) (hs : s.Infinite := by exact Set.infinite_univ) : L = L' := by
  ext i; exact eval_apply_injective R (LinearMap.ext fun φ ↦
    (linearIndependent_nablaBasis_mul_detPow e).eq_coords_of_eq
    (funext_set _ (by tauto) fun y k ↦ by simpa [← mul_assoc, ← sum_mul, mul_comm _ (φ _),
    imp_iff_or_not] using (congrArg φ <| pi_eq_sum_univ' (weylEval n κ y) ▸ h y k · :)) i)
```

## `map_weylKernel`

**Lemma**

$\mathord{\text{map}}\left(\varphi, \mathord{\text{weylKernel}}\left(n, \kappa, y\right)\right)$ equals $\mathord{\text{weylKernel}}\left(n, \kappa, \varphi \circ y\right)$.

$$
\mathord{\text{map}}\left(\varphi, \mathord{\text{weylKernel}}\left(n, \kappa, y\right)\right) = \mathord{\text{weylKernel}}\left(n, \kappa, \varphi \circ y\right)
$$

**Lean declaration (line 40)**

```lean
lemma map_weylKernel : map φ (weylKernel n κ y) =
  weylKernel n κ (φ ∘ y)
```

## `rowSubst_highestPoly`

**Lemma**

$\mathord{\text{rowSubst}}\left(\tau \mapsto \mathord{\text{of}}\left(i, a \mapsto y\left(\left(\left\langle \tau, a \right\rangle, \mathord{\text{i.1}}\right)\right)\right), \mathord{\text{highestPoly}}\left(R, \kappa, N\right)\right)$ equals $\prod_{\tau} \prod_{h \in \mathord{\text{range}}\left(N\left(\tau\right)\right)} \mathord{\text{of}}\left(s, t : \mathord{\text{Fin}}\left(h\right) \mapsto \sum_{a} y\left(\left(\left\langle \tau, a \right\rangle, s\right)\right) \cdot X\left(\left(\left\langle \tau, a \right\rangle, \uparrow t\right)\right)\right).\mathord{\text{det}}^{\kappa\left(\tau, h\right)}$.

$$
\mathord{\text{rowSubst}}\left(\tau \mapsto \mathord{\text{of}}\left(i, a \mapsto y\left(\left(\left\langle \tau, a \right\rangle, \mathord{\text{i.1}}\right)\right)\right), \mathord{\text{highestPoly}}\left(R, \kappa, N\right)\right) = \prod_{\tau} \prod_{h \in \mathord{\text{range}}\left(N\left(\tau\right)\right)} \mathord{\text{of}}\left(s, t : \mathord{\text{Fin}}\left(h\right) \mapsto \sum_{a} y\left(\left(\left\langle \tau, a \right\rangle, s\right)\right) \cdot X\left(\left(\left\langle \tau, a \right\rangle, \uparrow t\right)\right)\right).\mathord{\text{det}}^{\kappa\left(\tau, h\right)}
$$

**Lean declaration (line 43)**

```lean
lemma rowSubst_highestPoly : rowSubst (fun τ ↦ of fun i a ↦ y (⟨τ, a⟩, i.1)) (highestPoly R κ N) =
  ∏ τ, ∏ h ∈ range (N τ), (of fun s t : Fin h ↦ ∑ a,
  y (⟨τ, a⟩, s) • X (⟨τ, a⟩, ↑t)).det ^ κ τ h
```

## `weylKernel_symm`

> The kernel K(x, y) = f(yᵀx) of `weylKernel` is symmetric: K(x, y) = K(y, x) for all arrays x,
> y over a commutative ring.

**Lemma**

$\mathord{\text{weylKernel}}\left(n, \kappa, y\right)$ equals $\mathord{\text{eval}}\left(C \circ y, \mathord{\text{weylKernel}}\left(n, \kappa, X\right)\right)$.

$$
\mathord{\text{weylKernel}}\left(n, \kappa, y\right) = \mathord{\text{eval}}\left(C \circ y, \mathord{\text{weylKernel}}\left(n, \kappa, X\right)\right)
$$

**Lean declaration (line 49)**

```lean
lemma weylKernel_symm : weylKernel n κ y = eval (C ∘ y) (weylKernel n κ X)
```

## `weylKernel_borelMul`

**Lemma**

For any parameter $b$, $\mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{borelMul}}\left(\mathord{\text{fst}}, b, y\right)\right)$ equals $\left(\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right).\mathord{\text{prod}}\left(p \mapsto \left(b\left(\left(\mathord{\text{p.1}}, \mathord{\text{p.2}}, \mathord{\text{p.2}}\right)\right)^{\mathord{\cdot}}\right)\right)\right) \cdot \mathord{\text{weylKernel}}\left(n, \kappa, y\right)$.

$$
\begin{gathered}
\forall\, b, \\
\mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{borelMul}}\left(\mathord{\text{fst}}, b, y\right)\right) = \left(\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right).\mathord{\text{prod}}\left(p \mapsto \left(b\left(\left(\mathord{\text{p.1}}, \mathord{\text{p.2}}, \mathord{\text{p.2}}\right)\right)^{\mathord{\cdot}}\right)\right)\right) \cdot \mathord{\text{weylKernel}}\left(n, \kappa, y\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma weylKernel_borelMul b : weylKernel n κ (borelMul fst b y) =
  ((diagramWeight (rankAt n) κ).prod fun p ↦ (b (p.1, p.2, p.2) ^ ·))
  • weylKernel n κ y
```

## `eval_toPoly`

> Over any commutative ring, the value at an array y of the polynomial Σ_i (Gξ)_i b_i attached
> to ξ equals ev_yᵀ G ξ, where G is the Gram matrix and ev_y the vector of values b_i(y).

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 59)**

```lean
@[simp ←] lemma eval_toPoly : eval y (toPoly n κ ξ) = weylEval n κ y ⬝ᵥ weylGramOver *ᵥ ξ := by
  simp [toPoly, mul_comm]
```

## `nablaCombination_weylGramOver_mulVec`

**Lemma**

$\mathord{\text{nablaCombination}}\left(\kappa, \mathord{\text{weylGramOver}} \cdot \mathord{\text{ᵥ}}\left(\xi\right)\right)$ equals $\mathord{\text{toPoly}}\left(n, \kappa, \xi\right)$.

$$
\mathord{\text{nablaCombination}}\left(\kappa, \mathord{\text{weylGramOver}} \cdot \mathord{\text{ᵥ}}\left(\xi\right)\right) = \mathord{\text{toPoly}}\left(n, \kappa, \xi\right)
$$

**Lean declaration (line 62)**

```lean
lemma nablaCombination_weylGramOver_mulVec : nablaCombination κ (weylGramOver *ᵥ ξ) =
  toPoly n κ ξ
```

## `blockScalar`

> For square matrices g_τ and scalars s_τ, the block diagonal matrix diag(g_τ,s_τ), reindexed
> by n'_τ through the bijection n_τ ⊔ {point} ≅ n'_τ.

**Definition**

Given parameter $\tau$, define $\mathord{\text{blockScalar}}\left(\tau\right)$ as $g\left(\tau\right).\mathord{\text{fromBlocks}}\left(0, 0, \mathord{\text{diagonal}}\left(\mathord{\text{\_}} \mapsto s\left(\tau\right)\right)\right).\mathord{\text{reindex}}\left(\iota\left(\tau\right), \iota\left(\tau\right)\right)$.

$$
\mathord{\text{blockScalar}}\left(\tau\right) = g\left(\tau\right).\mathord{\text{fromBlocks}}\left(0, 0, \mathord{\text{diagonal}}\left(\mathord{\text{\_}} \mapsto s\left(\tau\right)\right)\right).\mathord{\text{reindex}}\left(\iota\left(\tau\right), \iota\left(\tau\right)\right)
$$

**Lean declaration (line 67)**

```lean
noncomputable def blockScalar τ := ((g τ).fromBlocks 0 0 (diagonal fun _ ↦ s τ)).reindex (ι τ) (ι τ)
```

## `diagramWeight_eq_succ_add`

**Lemma**

For any parameter $\tau$, $i$, $\mathord{\text{diagramWeight}}\left(N, \kappa, \left(\tau, i\right)\right)$ equals $\mathord{\text{diagramWeight}}\left(N, \kappa, \left(\tau, i + 1\right)\right) + \mathord{\text{ite}}\left(i + 1 < N\left(\tau\right), \kappa\left(\tau, i + 1\right), 0\right)$.

$$
\begin{gathered}
\forall\, \tau, i, \\
\mathord{\text{diagramWeight}}\left(N, \kappa, \left(\tau, i\right)\right) = \mathord{\text{diagramWeight}}\left(N, \kappa, \left(\tau, i + 1\right)\right) + \mathord{\text{ite}}\left(i + 1 < N\left(\tau\right), \kappa\left(\tau, i + 1\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
@[grind] lemma diagramWeight_eq_succ_add τ i : diagramWeight N κ (τ, i) = diagramWeight N κ (τ,
  i + 1) + ite (i + 1 < N τ) (κ τ (i + 1)) 0
```

## `rowSubst_weylKernel_permArray`

**Lemma**

For any parameter of type $\forall\, \tau,\quad g\left(\tau, \mathord{\text{ᵀ.BlockTriangular}}, e\left(\tau\right)\right)$ $\mathord{\text{hg}}$, $\mathord{\text{rowSubst}}\left(g, \mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)\right)$ equals $\left(\prod_{\tau} \prod_{a} g\left(\tau, a, a\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, e\left(\tau, a\right)\right)\right)}\right) \cdot \mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \forall\, \tau,\quad g\left(\tau, \mathord{\text{ᵀ.BlockTriangular}}, e\left(\tau\right)\right), \\
\mathord{\text{rowSubst}}\left(g, \mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)\right) = \left(\prod_{\tau} \prod_{a} g\left(\tau, a, a\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(\tau, e\left(\tau, a\right)\right)\right)}\right) \cdot \mathord{\text{weylKernel}}\left(n, \kappa, \mathord{\text{permArray}}\left(e\right)\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma rowSubst_weylKernel_permArray (hg : ∀ τ, (g τ)ᵀ.BlockTriangular (e τ)) :
  rowSubst g (weylKernel n κ (permArray e)) =
  (∏ τ, ∏ a, g τ a a ^ diagramWeight (rankAt n) κ (τ, e τ a)) • weylKernel n κ (permArray e)
```

## `rankAt_eq_succ`

**Lemma**

For any parameter $\tau$, $\mathord{\text{rankAt}}\left(n', \tau\right)$ equals $\mathord{\text{rankAt}}\left(n, \tau\right) + 1$.

$$
\begin{gathered}
\forall\, \tau, \\
\mathord{\text{rankAt}}\left(n', \tau\right) = \mathord{\text{rankAt}}\left(n, \tau\right) + 1
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma rankAt_eq_succ τ : rankAt n' τ = rankAt n τ + 1
```

## `toPoly_weylEval`

> The polynomial attached by the Gram matrix to the evaluation vector ev_y is the kernel x ↦
> f(yᵀx), f the highest weight product of leading minors.

**Lemma**

$\mathord{\text{toPoly}}\left(n, \kappa, \mathord{\text{weylEval}}\left(n, \kappa, y\right)\right)$ equals $\mathord{\text{weylKernel}}\left(n, \kappa, y\right)$.

$$
\mathord{\text{toPoly}}\left(n, \kappa, \mathord{\text{weylEval}}\left(n, \kappa, y\right)\right) = \mathord{\text{weylKernel}}\left(n, \kappa, y\right)
$$

**Lean declaration (line 91)**

```lean
@[simp] lemma toPoly_weylEval : toPoly n κ (weylEval n κ y) = weylKernel n κ
  y
```

## `PolyRep.weylGram_eq_submatrix`

> The Gram matrix `weylGram` does not depend on the labelling of the places: for a bijection p
> from Φ to Ψ, that of (n, κ) is that of the data transported to Ψ, with rows and columns
> reindexed along p.

**Lemma**

For any parameter $\Psi$, parameter $\kappa$, parameter of type $\Phi \simeq \Psi$ $p$, assuming $\Psi$ is a finite type, $\mathord{\text{weylGram}}\left(n, \kappa\right)$ equals $\mathord{\text{weylGram}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{submatrix}}\left(\mathord{\text{p.piCongrLeft'}}\left(\mathord{\text{\_}}\right), \mathord{\text{p.piCongrLeft'}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\begin{gathered}
\forall\, \Psi,\; \left[\mathord{\text{Fintype}}\left(\Psi\right)\right],\; \kappa,\; p : \Phi \simeq \Psi, \\
\mathord{\text{weylGram}}\left(n, \kappa\right) = \mathord{\text{weylGram}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{submatrix}}\left(\mathord{\text{p.piCongrLeft'}}\left(\mathord{\text{\_}}\right), \mathord{\text{p.piCongrLeft'}}\left(\mathord{\text{\_}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma PolyRep.weylGram_eq_submatrix {Ψ} [Fintype Ψ] κ (p : Φ ≃ Ψ) : weylGram n κ = (weylGram _
  _).submatrix (p.piCongrLeft' _) (p.piCongrLeft' _)
```

## `map_toPoly`

**Lemma**

$\mathord{\text{map}}\left(\varphi, \mathord{\text{toPoly}}\left(n, \kappa, \xi\right)\right)$ equals $\mathord{\text{toPoly}}\left(n, \kappa, \varphi \circ \xi\right)$.

$$
\mathord{\text{map}}\left(\varphi, \mathord{\text{toPoly}}\left(n, \kappa, \xi\right)\right) = \mathord{\text{toPoly}}\left(n, \kappa, \varphi \circ \xi\right)
$$

**Lean declaration (line 107)**

```lean
@[simp] lemma map_toPoly : map φ (toPoly n κ ξ) = toPoly n κ (φ ∘ ξ)
```

## `PolyRep.vecMul_schur_eq_iff`

**Lemma**

For any parameter $c$, $x$, $c\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)$ equals $x$ if and only if $\mathord{\text{rowSubst}}\left(z, \mathord{\text{nablaCombination}}\left(\kappa, c\right)\right)$ equals $\mathord{\text{nablaCombination}}\left(\kappa, x\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)$.

$$
\begin{gathered}
\forall\, c, x, \\
c\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right) = x \iff \mathord{\text{rowSubst}}\left(z, \mathord{\text{nablaCombination}}\left(\kappa, c\right)\right) = \mathord{\text{nablaCombination}}\left(\kappa, x\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma PolyRep.vecMul_schur_eq_iff {c x} : c ᵥ* schur κ z = x ↔ rowSubst z (nablaCombination κ c) =
  nablaCombination κ x * detPow R n (schurDetExp n n' κ)
```

## `toPoly_schur`

> Over a domain of characteristic zero, if the ranks fit κ (`FitsRanks`), the polynomial
> `toPoly` of S_κ(z)ξ is x ↦ (fD)(zᵀx), where f is the polynomial of ξ and D = ∏_τ
> det_τ^{d_τ} with d given by `schurDetExp`.

**Lemma**

For any parameter $z$, $\xi$, $\mathord{\text{toPoly}}\left(n', \kappa, \mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\xi\right)\right)$ equals $\mathord{\text{rowSubst}}\left(\tau \mapsto z\left(\tau, \mathord{\text{ᵀ}}\right), \mathord{\text{toPoly}}\left(n, \kappa, \xi\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right)$.

$$
\begin{gathered}
\forall\, z, \xi, \\
\mathord{\text{toPoly}}\left(n', \kappa, \mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\xi\right)\right) = \mathord{\text{rowSubst}}\left(\tau \mapsto z\left(\tau, \mathord{\text{ᵀ}}\right), \mathord{\text{toPoly}}\left(n, \kappa, \xi\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
@[simp] lemma toPoly_schur z ξ : toPoly n' κ (schur κ z *ᵥ ξ) = rowSubst (fun τ ↦ (z τ)ᵀ) (toPoly n
  κ ξ * detPow R n (schurDetExp n n' κ))
```

## `fockPairing_toPoly_nablaBasis`

> Over a domain of characteristic zero, the Fock pairing of the polynomial Σ_i (Gξ)_i b_i, G
> the Gram matrix, with the basis element b_k equals the hook number times the coordinate ξ_k.

**Lemma**

For any parameter $k$, $\mathord{\text{fockPairing}}\left(R, \mathord{\text{toPoly}}\left(n, \kappa, \xi\right), \mathord{\text{nablaBasis}}\left(R, n, \kappa, k\right)\right)$ equals $\mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(n\right)\right) \cdot \xi\left(k\right)$.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{fockPairing}}\left(R, \mathord{\text{toPoly}}\left(n, \kappa, \xi\right), \mathord{\text{nablaBasis}}\left(R, n, \kappa, k\right)\right) = \mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(n\right)\right) \cdot \xi\left(k\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
@[simp] lemma fockPairing_toPoly_nablaBasis k : fockPairing R (toPoly n κ ξ) (nablaBasis R n κ k) =
  hookNumber κ (rankAt n) * ξ k
```

## `fockPairing_toPoly_toPoly`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 149)**

```lean
@[simp] lemma fockPairing_toPoly_toPoly : fockPairing R (toPoly n κ ξ) (toPoly n κ η) =
  hookNumber κ (rankAt n) * ξ ⬝ᵥ
  weylGramOver *ᵥ η := by simp [← nablaCombination_weylGramOver_mulVec η, mul_rotate']
```

## `weylGram_isSymm`

> The integer Gram matrix of the kernel f(yᵀx) in the basis of minor products is symmetric.

**Lemma**

$\mathord{\text{weylGram}}\left(n, \kappa\right).\mathord{\text{IsSymm}}$ holds.

$$
\mathord{\text{weylGram}}\left(n, \kappa\right).\mathord{\text{IsSymm}}
$$

**Lean declaration (line 154)**

```lean
lemma weylGram_isSymm : (weylGram n κ).IsSymm
```

## `weylGram_mul_fockPairing`

> The integer Gram matrix times the matrix of Fock pairings ⟨b_i,b_j⟩ of the basis minor
> products equals the hook number times the identity matrix.
> 
> Known result: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n).

**Lemma**

$\mathord{\text{weylGram}}\left(n, \kappa\right) \cdot \mathord{\text{of}}\left(i, j \mapsto \mathord{\text{fockPairing}}\left(\mathbb{Z}, \mathord{\text{nablaBasis}}\left(\mathbb{Z}, n, \kappa, i\right), \mathord{\text{nablaBasis}}\left(\mathbb{Z}, n, \kappa, j\right)\right)\right)$ equals $\mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(n\right)\right) \cdot 1$.

$$
\mathord{\text{weylGram}}\left(n, \kappa\right) \cdot \mathord{\text{of}}\left(i, j \mapsto \mathord{\text{fockPairing}}\left(\mathbb{Z}, \mathord{\text{nablaBasis}}\left(\mathbb{Z}, n, \kappa, i\right), \mathord{\text{nablaBasis}}\left(\mathbb{Z}, n, \kappa, j\right)\right)\right) = \mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(n\right)\right) \cdot 1
$$

**Lean declaration (line 162)**

```lean
lemma weylGram_mul_fockPairing : weylGram n κ * (of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ i)
  (nablaBasis ℤ n κ j)) = hookNumber κ (rankAt n) • 1
```

## `weylGram_mul_schur`

> Over a domain of characteristic zero, for square matrices g_τ, G·S_κ(g) = S_κ(gᵀ)ᵀ·G with G
> the Gram matrix: the Schur matrices of g and gᵀ are adjoint for the bilinear form given by
> G.

**Lemma**

$\mathord{\text{weylGramOver}} \cdot \mathord{\text{schur}}\left(\kappa, g\right)$ equals $\mathord{\text{schur}}\left(\kappa, \tau \mapsto g\left(\tau, \mathord{\text{ᵀ}}\right), \mathord{\text{ᵀ}}\right) \cdot \mathord{\text{weylGramOver}}$.

$$
\mathord{\text{weylGramOver}} \cdot \mathord{\text{schur}}\left(\kappa, g\right) = \mathord{\text{schur}}\left(\kappa, \tau \mapsto g\left(\tau, \mathord{\text{ᵀ}}\right), \mathord{\text{ᵀ}}\right) \cdot \mathord{\text{weylGramOver}}
$$

**Lean declaration (line 169)**

```lean
lemma weylGram_mul_schur : weylGramOver * schur κ g = (schur κ fun τ ↦ (g τ)ᵀ)ᵀ * weylGramOver
```

## `toPoly_injective`

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{\text{toPoly}}\left(\left(R := R\right), n, \kappa\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{\text{toPoly}}\left(\left(R := R\right), n, \kappa\right)\right)
$$

**Lean declaration (line 173)**

```lean
lemma toPoly_injective : Injective (toPoly (R := R) n κ)
```

## `weylGram_posDef`

> The integer Gram matrix, viewed as a complex matrix, is positive definite.

**Lemma**

$\left(\mathord{\text{weylGramOver}} : \mathord{\text{Matrix}}\left(\mathord{\text{WeylIndexFam}}\left(n, \kappa\right), \mathord{\text{\_}}, \mathbb{C}\right)\right).\mathord{\text{PosDef}}$ holds.

$$
\left(\mathord{\text{weylGramOver}} : \mathord{\text{Matrix}}\left(\mathord{\text{WeylIndexFam}}\left(n, \kappa\right), \mathord{\text{\_}}, \mathbb{C}\right)\right).\mathord{\text{PosDef}}
$$

**Lean declaration (line 177)**

```lean
lemma weylGram_posDef : (weylGramOver : Matrix (WeylIndexFam n κ) _ ℂ).PosDef
```

## `range_toPoly`

> Over ℂ, the map ξ ↦ Σ_i (Gξ)_i b_i, with G the Gram matrix and b_i the basis minor products,
> has image exactly the module `nablaFam` of Borel semi-invariant polynomials of the weight
> given by κ.

**Lemma**

$\mathord{\text{toPoly}}\left(n, \kappa\right).\mathord{\text{range}}$ equals $\mathord{\text{nablaFam}}\left(\mathbb{C}, n, \kappa\right)$.

$$
\mathord{\text{toPoly}}\left(n, \kappa\right).\mathord{\text{range}} = \mathord{\text{nablaFam}}\left(\mathbb{C}, n, \kappa\right)
$$

**Lean declaration (line 184)**

```lean
lemma range_toPoly : (toPoly n κ).range = nablaFam ℂ n κ
```

## Lean context

```lean
open MvPolynomial Module PolyRep ComplexOrder Sigma Function Fintype Equiv Finset Matrix

variable {Φ R S} [CommRing R] [CommRing S] [Fintype Φ] {n n'} [∀ τ : Φ, Fintype (n τ)]
  [∀ τ, Fintype (n' τ)] {κ} (e : ∀ τ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S) (N)
  (ι : ∀ τ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ, Matrix (n τ) (n τ) R) (ξ η s : _ → R)
  (y : (Σ τ, n τ) × ℕ → R) (h : FitsRanks n n' κ) (z : ∀ τ, Matrix (n' τ) (n τ) R)

attribute [local simp] comp_def weylEval Fin.val_inj ite_and permArray Matrix.mul_apply mul_sum
  minor linearCombination_apply dotProduct Matrix.map mulVec RingHom.map_det detPow tableauPoly
  AlgHom.map_det

namespace PolyRep

include ι

omit [Fintype Φ] in

end PolyRep

include h

variable [IsDomain R] [CharZero R]

omit h
```
