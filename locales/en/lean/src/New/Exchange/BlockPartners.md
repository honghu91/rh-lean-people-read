# Mathematical notes on `BlockPartners.lean`

Source file `src/New/Exchange/BlockPartners.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).
> 
> This file: Sections over cosets; matched pairs are GL-stable and determined by one side. Block
> determinant functions on the open cell are partners, by Jacobi's complementary minors.

## `exists_common_coset_reps`

> There are matrices r_q, q ∈ GL_b(F)/GL_b(O), and a linear functional ℓ equal to f ↦ ∑_q
> f(r_q) when that sum is finite, such that each left invertible y has y·r_q primitive for
> exactly one q, and y·r_q⁻¹ primitive for exactly one q.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 20)**

```lean
lemma exists_common_coset_reps : ∃ (ℓ : (_ → ℂ) →ₗ[ℂ] ℂ) (r : GL b F ⧸ intGL b O → GL b F), (∀ t f,
  (∀ q, f (r q) ≠ 0 → q ∈ t) → ℓ f = ∑ q ∈ t, f (r q)) ∧ ∀ y : Matrix n b F, HasLeftInv y → (∃! q,
  IsPrimitiveMatrix O (y * (r q).1)) ∧ ∃! q, IsPrimitiveMatrix O (y * (r q).1⁻¹) := match skolem.1
  (exists_invTransposeGL_inv_eq valPair ·.out),
  lcoeFun.dualMap_surjective_of_injective DFunLike.coe_injective (lsum ℂ 1)
  with | ⟨k, _⟩, ⟨ℓ, L⟩ => ⟨ℓ ∘ₗ .funLeft .., (·.out) * k, fun t f h ↦ congr($L (onFinset t _
  h)).trans (by simp), fun y h ↦ (valPair.exists_isPrimitiveMatrix_mul h).elim fun u p ↦ by
  have := (p.2.mul_iff.trans <| isPrimitiveMatrix_iff_mem_intGL <| u⁻¹ * ·)
  simp_all [← coe_units_inv, -Pi.mul_apply]
  simp_all [↓← invTransposeGL_mem_intGL (_ * _⁻¹), ← QuotientGroup.eq, mul_assoc]⟩
```

## `localSection`

> The functional Ψ ↦ ℓ(g ↦ χ(det g)Ψ(yg)), with ℓ chosen from `exists_common_coset_reps`: the sum
> of χ(det r_q)Ψ(y·r_q) over the representatives r_q whenever finitely many terms are non-zero.

**Definition**

define $\mathord{\text{localSection}}$ as $\mathord{@}\mathord{\text{exists\_common\_coset\_reps}}\left(F, \mathord{\text{\_}}, b, n\right).\mathord{\text{choose}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{.mulLeft}}, \mathbb{C}, \left(\chi\left(\mathord{\cdot}.1.\mathord{\text{det}}\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.funLeft}}, \mathbb{C}, \mathbb{C}, \left(y \cdot \mathord{\cdot}.1\right)\right)$.

$$
\mathord{\text{localSection}} = \mathord{@}\mathord{\text{exists\_common\_coset\_reps}}\left(F, \mathord{\text{\_}}, b, n\right).\mathord{\text{choose}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{.mulLeft}}, \mathbb{C}, \left(\chi\left(\mathord{\cdot}.1.\mathord{\text{det}}\right)\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.funLeft}}, \mathbb{C}, \mathbb{C}, \left(y \cdot \mathord{\cdot}.1\right)\right)
$$

**Lean declaration (line 33)**

```lean
def localSection :=
  (@exists_common_coset_reps F _ b n).choose ∘ₗ .mulLeft ℂ (χ ·.1.det) ∘ₗ .funLeft ℂ ℂ (y * ·.1)
```

## `matchingPairs`

> Pairs of Schwartz–Bruhat functions Φ on surjective, Ψ on injective matrices whose
> χ(det)-averages over GL_a(F), GL_b(F) satisfy Φˇ(x_k) = χ(det k)Ψˇ(y_k) for all k in
> GL_n(F), x_k the rows of k⁻¹ indexed by a, y_k the columns of k indexed by b.

**Definition**

define $\mathord{\text{matchingPairs}}$ as $\mathord{\text{.prod}}\left(\left(\mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)\right), \mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)\right) \sqcap \mathord{\text{LinearMap.pi}}\left(k \mapsto \left(\mathord{\text{localSection}}\left(\chi, \mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{ᵀ}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.funLeft}}, \mathbb{C}, \mathbb{C}, \mathord{\text{transpose}}\right)\right).\mathord{\text{coprod}}\left(-\left(\chi\left(\mathord{\text{k.1.det}}\right) \cdot \mathord{\text{localSection}}\left(\chi, \mathord{\text{firstCols}}\left(e, k\right)\right)\right)\right)\right).\mathord{\text{ker}}$.

$$
\mathord{\text{matchingPairs}} = \mathord{\text{.prod}}\left(\left(\mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)\right), \mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)\right) \sqcap \mathord{\text{LinearMap.pi}}\left(k \mapsto \left(\mathord{\text{localSection}}\left(\chi, \mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{ᵀ}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.funLeft}}, \mathbb{C}, \mathbb{C}, \mathord{\text{transpose}}\right)\right).\mathord{\text{coprod}}\left(-\left(\chi\left(\mathord{\text{k.1.det}}\right) \cdot \mathord{\text{localSection}}\left(\chi, \mathord{\text{firstCols}}\left(e, k\right)\right)\right)\right)\right).\mathord{\text{ker}}
$$

**Lean declaration (line 39)**

```lean
def matchingPairs := .prod (schwartzBruhat (HasLeftInv ·ᵀ)) (schwartzBruhat HasLeftInv) ⊓
  (LinearMap.pi fun k ↦ (localSection χ (invLastRows e k)ᵀ ∘ₗ .funLeft ℂ ℂ transpose).coprod
  (-(χ k.1.det • localSection χ (firstCols e k)))).ker
```

## `mul_firstCols`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, F\right)$ $g$, $k$, $\mathord{\text{g.1}} \cdot \mathord{\text{firstCols}}\left(e, k\right)$ equals $\mathord{\text{firstCols}}\left(e, g \cdot k\right)$.

$$
\begin{gathered}
\forall\, g, k : \mathord{\text{GL}}\left(n, F\right), \\
\mathord{\text{g.1}} \cdot \mathord{\text{firstCols}}\left(e, k\right) = \mathord{\text{firstCols}}\left(e, g \cdot k\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma mul_firstCols (g k : GL n F) : g.1 * firstCols e k = firstCols e (g * k)
```

## `matchingPairs.translate_mem`

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{GL}}\left(n, F\right)$ $g$, assuming $p$ belongs to $\mathord{\text{matchingPairs}}\left(\chi, e\right)$ (denoted by $h$), $\left(\chi\left(\mathord{\text{g.1.det}}\right) \cdot \left(\mathord{\text{p.1}} \mathbin{<\!|} \mathord{\cdot} \cdot \mathord{\text{g.1}}\right), \left(\mathord{\text{p.2}} \mathbin{<\!|} g^{-1}.1 \cdot \mathord{\cdot}\right)\right)$ belongs to $\mathord{\text{matchingPairs}}\left(\chi, e\right)$.

$$
\begin{gathered}
\forall\, p,\; h : p \in \mathord{\text{matchingPairs}}\left(\chi, e\right),\; g : \mathord{\text{GL}}\left(n, F\right), \\
\left(\chi\left(\mathord{\text{g.1.det}}\right) \cdot \left(\mathord{\text{p.1}} \mathbin{<\!|} \mathord{\cdot} \cdot \mathord{\text{g.1}}\right), \left(\mathord{\text{p.2}} \mathbin{<\!|} g^{-1}.1 \cdot \mathord{\cdot}\right)\right) \in \mathord{\text{matchingPairs}}\left(\chi, e\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma matchingPairs.translate_mem {p} (h : p ∈ matchingPairs χ e) (g : GL n F) :
  (χ g.1.det • (p.1 <| · * g.1), (p.2 <| g⁻¹.1 * ·)) ∈ matchingPairs χ e
```

## `localSection_of_primitive`

> For left invertible y there is g in GL_b(F) with yg primitive such that `localSection` χ y Ψ =
> χ(det g)Ψ(yg) for every Ψ supported on primitive matrices.

**Lemma**

For any parameter of type $\mathord{\text{HasLeftInv}}\left(y\right)$ $\mathord{\text{hy}}$, There exists parameter of type $\mathord{\text{GL}}\left(b, F\right)$ $g$ such that $\mathord{\text{IsPrimitiveMatrix}}\left(O, y \cdot \mathord{\text{g.1}}\right)$ holds and (For any parameter $\Psi$, if (For any parameter $x$, if $\Psi\left(x\right)$ does not equal $0$, then $\mathord{\text{IsPrimitiveMatrix}}\left(O, x\right)$ holds), then $\mathord{\text{localSection}}\left(\chi, y, \Psi\right)$ equals $\chi\left(\mathord{\text{g.1.det}}\right) \cdot \Psi\left(y \cdot \mathord{\text{g.1}}\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : \mathord{\text{HasLeftInv}}\left(y\right), \\
\exists\, g : \mathord{\text{GL}}\left(b, F\right),\quad \mathord{\text{IsPrimitiveMatrix}}\left(O, y \cdot \mathord{\text{g.1}}\right) \land \left(\forall\, \Psi,\quad \left(\forall\, x,\quad \Psi\left(x\right) \ne 0 \Longrightarrow \mathord{\text{IsPrimitiveMatrix}}\left(O, x\right)\right) \Longrightarrow \mathord{\text{localSection}}\left(\chi, y, \Psi\right) = \chi\left(\mathord{\text{g.1.det}}\right) \cdot \Psi\left(y \cdot \mathord{\text{g.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma localSection_of_primitive (hy : HasLeftInv y) : ∃ g : GL b F, IsPrimitiveMatrix O (y * g.1) ∧
  ∀ Ψ, (∀ x, Ψ x ≠ 0 → IsPrimitiveMatrix O x) → localSection χ y Ψ = χ g.1.det * Ψ (y * g.1)
```

## `TameLocalChar.isClopen_primitive`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 60)**

```lean
lemma TameLocalChar.isClopen_primitive (_ : TameLocalChar χ) (e : b ⊕ a ≃ n) :
  IsClopen {y : Matrix n a F | IsPrimitiveMatrix O y} := ⟨by simpa [Set.image, eq_comm,
  valPair.exists_firstCols_iff] using ((isCompact_intGL isCompact_O).image_auto (firstCols (.trans
  (.sumComm ..) e))).isClosed, isOpen_iff_forall_mem_open.2 fun _ ⟨_, _, h, _⟩ ↦
  ⟨_ ⁻¹' {0}ᶜ, isPrimitiveMatrix_of_stdColDatum_ne_zero h,
  (stdColDatum_mem_schwartzBruhat χ h).1 _, by simp [stdColDatum, invOnUnits, *]⟩⟩
```

## `matchingPairs.exists_linear_factor`

> Let χ be tame and Λ linear with χ(det g)Λ(Φ(g·)) = Λ(Φ) for all g in GL_a(F) and
> Schwartz–Bruhat Φ supported on surjective matrices. Then some linear T has T(Ψ) = Λ(Φ) for
> all pairs (Φ,Ψ) in `matchingPairs`.

**Lemma**

For any parameter $X$, parameter of type $\mathord{\text{TameLocalChar}}\left(\chi\right)$ $\mathord{\text{hχ}}$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} X \to \mathbb{C}$ $\Lambda$, assuming For any parameter of type $\mathord{\text{GL}}\left(a, F\right)$ $g$, For any parameter $\Phi$, if $\Phi$ belongs to $\mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)$, then $\chi\left(\mathord{\text{g.1.det}}\right) \cdot \Lambda\left(\left(\Phi \mathbin{<\!|} \mathord{\text{g.1}} \cdot \mathord{\cdot}\right)\right)$ equals $\Lambda\left(\Phi\right)$ (denoted by $\mathord{\text{hΛ}}$), There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $T$ such that For any parameter $p$, if $p$ belongs to $\mathord{\text{matchingPairs}}\left(\chi, e\right)$, then $T\left(\mathord{\text{p.2}}\right)$ equals $\Lambda\left(\mathord{\text{p.1}}\right)$.

$$
\begin{gathered}
\forall\, X,\; \mathord{\text{hχ}} : \mathord{\text{TameLocalChar}}\left(\chi\right),\; \Lambda : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} X \to \mathbb{C},\; \mathord{\text{hΛ}} : \forall\, g : \mathord{\text{GL}}\left(a, F\right),\quad \forall\, \Phi,\quad \Phi \in \mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right) \Longrightarrow \chi\left(\mathord{\text{g.1.det}}\right) \cdot \Lambda\left(\left(\Phi \mathbin{<\!|} \mathord{\text{g.1}} \cdot \mathord{\cdot}\right)\right) = \Lambda\left(\Phi\right), \\
\exists\, T : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \forall\, p,\quad p \in \mathord{\text{matchingPairs}}\left(\chi, e\right) \Longrightarrow T\left(\mathord{\text{p.2}}\right) = \Lambda\left(\mathord{\text{p.1}}\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma matchingPairs.exists_linear_factor {X} (hχ : TameLocalChar χ) (Λ : _ →ₗ[ℂ] X → ℂ) (hΛ :
  ∀ g : GL a F, ∀ Φ ∈ schwartzBruhat (HasLeftInv ·ᵀ), χ g.1.det • Λ (Φ <| g.1 * ·) = Λ Φ) : ∃ T :
  _ →ₗ[ℂ] _, ∀ p ∈ matchingPairs χ e, T p.2 = Λ p.1
```

## `partner_block`

> For any function f, the functions Φ(x₁ x₂) = χ⁻¹(det x₂)f(x₂⁻¹x₁) and Ψ(y₁; y₂) = χ⁻¹(det
> y₁)f(−y₂y₁⁻¹), with blocks cut by e and x₂, y₁ square, are partners for χ over R
> (`IsPartner`).

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 94)**

```lean
lemma partner_block {n a b R} [Fintype n] [Fintype a] [Fintype b] [CommRing R] (e : b ⊕ a ≃
    n) (χ : MulChar R ℂ) (f : _ → ℂ) : IsPartner ⊤ e χ (fun x ↦ let x := x.submatrix id e
  χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁)) fun y ↦ let y := y.submatrix e id
  χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) := by
  use fun x h ↦ let x := x.submatrix id e; ⟨reindexGL e (.mk'' (fromBlocks 1 0 x.toCols₁ x.toCols₂)
    ?_)⁻¹, ?_⟩, fun y h ↦ let y := y.submatrix e id; ⟨reindexGL e (.mk'' (y.toRows₁.fromBlocks 0
    y.toRows₂ 1) ?_), ?_⟩, (reindex_equiv (reindexGL e)).1.2 fun k ↦ ?_
  any_goals simp_all +zetaDelta [apply_eq_zero_iff, mem_intGL, ← ext_iff, reindex_equiv e,
    ← comp_assoc]
  rcases (det_fromRows_invLastRows (.refl _) k (fromCols 1 0)).symm,
    invLastRows_mul_firstCols (.refl _) k
  rw [← (invLastRows _ k).fromCols_toCols, ← (firstCols _ k).fromRows_toRows] at *
  simp_all [-fromCols_toCols, -fromRows_toRows, inv_apply_eq_inv', apply_eq_zero_iff, mul_assoc,
    or_iff_not_imp_right, invLastRows, firstCols, add_eq_zero_iff_eq_neg']
  exact (nonsing_inv_mul_cancel_left _ (toRows₂ _) · ▸ by simp [*])
```

## Lean context

```lean
noncomputable section

open Matrix schwartzBruhat SemilocalField Classical Finsupp MatMul MulChar Function

variable {F : Type} [SemilocalField F] {a b n : Type} [Fintype a] [Fintype b] [Fintype n] (χ :
  MulChar F ℂ) (e : b ⊕ a ≃ n) (y : Matrix n b F)

omit [Fintype a] [Fintype b] in
```
