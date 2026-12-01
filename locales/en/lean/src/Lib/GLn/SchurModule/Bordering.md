# Mathematical notes on `Bordering.lean`

Source file `src/Lib/GLn/SchurModule/Bordering.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
> (known result; see Lib.GLn.SchurModule.MinorBasis).
> 
> Part of: Weyl character and dimension formulas for U(n) and products of unitary groups (known
> result; see Lib.DiscreteSeries.Character.KTypeMultiplicity).
> 
> This file: Leading terms in one row, bordering of minors, recursion for alternants.

## `columnOrder`

> The lexicographic monomial order on variables indexed by ℕ that compares exponents at the
> highest index first, so that x₀ ≺ x₁ ≺ ….

**Definition**

define $\mathord{\text{columnOrder}}$ as $\mathord{@}\mathord{\text{lex}}\left(\mathord{\text{ℕᵒᵈ}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)$ with values of type $\mathord{\text{MonomialOrder}}\left(\mathbb{N}\right)$.

$$
\mathord{\text{columnOrder}} = \mathord{@}\mathord{\text{lex}}\left(\mathord{\text{ℕᵒᵈ}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 21)**

```lean
def columnOrder : MonomialOrder ℕ := @lex ℕᵒᵈ _ _
```

## `columnOrder_lt_of_eq_above`

This declaration is shown in the original Lean. Unsupported symbol ≺.

**Lean declaration (line 23)**

```lean
lemma columnOrder_lt_of_eq_above i δ : (∀ j > i, γ j = δ j) → γ i < δ i → γ ≺[columnOrder] δ :=
  (⟨_, ·, ·⟩)
```

## `HasLeadingTerm`

> No monomial of F exceeds x^γ in the order `PolyRep.columnOrder`, and the coefficient of x^γ in F
> is G (G = 0 is allowed).

This declaration is shown in the original Lean. Unsupported symbol ≼.

**Lean declaration (line 28)**

```lean
abbrev HasLeadingTerm F γ (G : R) := columnOrder.degree F ≼[columnOrder] γ ∧ F.coeff γ = G
```

## `HasLeadingTerm.mul`

**Lemma**

For any parameter $F$, $F'$, $\mathord{\text{γ'}}$, $a'$, if $\mathord{\text{HasLeadingTerm}}\left(F, \gamma, a\right)$ holds and $\mathord{\text{HasLeadingTerm}}\left(F', \mathord{\text{γ'}}, a'\right)$ holds, then $\mathord{\text{HasLeadingTerm}}\left(F \cdot F', \gamma + \mathord{\text{γ'}}, a \cdot a'\right)$ holds.

$$
\begin{gathered}
\forall\, F, F', \mathord{\text{γ'}}, a', \\
\mathord{\text{HasLeadingTerm}}\left(F, \gamma, a\right)\;\Longrightarrow \\
\mathord{\text{HasLeadingTerm}}\left(F', \mathord{\text{γ'}}, a'\right)\;\Longrightarrow \\
\mathord{\text{HasLeadingTerm}}\left(F \cdot F', \gamma + \mathord{\text{γ'}}, a \cdot a'\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma HasLeadingTerm.mul {F F' γ' a'} : HasLeadingTerm F γ a → HasLeadingTerm F' γ' a' →
  HasLeadingTerm (F * F') (γ + γ') (a * a')
```

## `HasLeadingTerm.of_monomial`

**Lemma**

$\mathord{\text{HasLeadingTerm}}\left(\mathord{\text{monomial}}\left(\gamma, a\right), \gamma, a\right)$ holds.

$$
\mathord{\text{HasLeadingTerm}}\left(\mathord{\text{monomial}}\left(\gamma, a\right), \gamma, a\right)
$$

**Lean declaration (line 34)**

```lean
lemma HasLeadingTerm.of_monomial : HasLeadingTerm (monomial γ a) γ a
```

## `HasLeadingTerm.prod`

**Lemma**

For any parameter of type $\forall\, i,\quad \mathord{\text{HasLeadingTerm}}\left(F\left(i\right), \delta\left(i\right), \left(G\left(i\right) : R\right)\right)$ $h$, $\mathord{\text{HasLeadingTerm}}\left(\mathord{\text{t.prod}}\left(F\right), \mathord{\text{t.sum}}\left(\delta\right), \mathord{\text{t.prod}}\left(G\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad \mathord{\text{HasLeadingTerm}}\left(F\left(i\right), \delta\left(i\right), \left(G\left(i\right) : R\right)\right), \\
\mathord{\text{HasLeadingTerm}}\left(\mathord{\text{t.prod}}\left(F\right), \mathord{\text{t.sum}}\left(\delta\right), \mathord{\text{t.prod}}\left(G\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma HasLeadingTerm.prod (h : ∀ i, HasLeadingTerm (F i) (δ i) (G i : R)) :
  HasLeadingTerm (t.prod F) (t.sum δ) (t.prod G)
```

## `HasLeadingTerm.sum`

This declaration is shown in the original Lean. Unsupported symbol ≺.

**Lean declaration (line 40)**

```lean
lemma HasLeadingTerm.sum (h : ∀ i, HasLeadingTerm (F i) (δ i) (G i : R)) j (H : ∀ i ∈ t, i ≠ j →
  δ i ≺[columnOrder] δ j) (hj : j ∉ t → G j = 0 := by simp) :
  HasLeadingTerm (t.sum F) (δ j) (G j) := by grw [HasLeadingTerm, degree_sum_le,
  coeff_sum, sum_eq_ite j, t.sup_le_iff] <;> grind [coeff_eq_zero_of_lt]
```

## `rowExpansion`

> For a row x, the R-algebra isomorphism writing a polynomial in the y_{a,i} as a polynomial
> in the y_{x,i}, i ∈ ℕ, over the polynomials in the other rows.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 49)**

```lean
def rowExpansion : MatrixPoly m R ≃ₐ[R] MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R) := (renameEquiv R
  (((Equiv.optionSubtypeNe x).symm.prodCongr 1).trans optionProdEquiv)).trans (sumAlgEquiv ..)
```

## `interlacing`

> For a finitely supported l : ℕ → ℕ, the finite set of finitely supported γ with γ(i) ≤ l(i)
> − l(i+1) for all i, the subtraction truncated at 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 54)**

```lean
def interlacing := Icc 0 (l - l.comapDomain .succ (by simp))
```

## `columnWeight`

> For finitely many columns j with colour τ_j and height h_j, the weight whose value at (τ,i)
> counts the columns of colour τ with height exceeding i.

**Definition**

define $\mathord{\text{columnWeight}}$ as $\sum_{j} \sum_{i \in \mathord{\text{range}}\left(h\left(j\right)\right)} \mathord{\text{single}}\left(\left(\left(\tau\left(j\right) : \Phi\right), i\right), 1\right)$.

$$
\mathord{\text{columnWeight}} = \sum_{j} \sum_{i \in \mathord{\text{range}}\left(h\left(j\right)\right)} \mathord{\text{single}}\left(\left(\left(\tau\left(j\right) : \Phi\right), i\right), 1\right)
$$

**Lean declaration (line 58)**

```lean
def columnWeight := ∑ j, ∑ i ∈ range (h j), single ((τ j : Φ), i) 1
```

## `ColouredTableau`

> The type of assignments giving each column j an h_j-tuple of rows, all of colour τ_j.

This declaration is shown in the original Lean. Unsupported term /.

**Lean declaration (line 61)**

```lean
abbrev ColouredTableau := ∀ j, Fin (h j) → {a // c a = τ j}
```

## `minorProduct`

> For a coloured column filling I, the polynomial over S that is the product over columns j of
> the minor with rows I_j on the first h_j columns.

**Definition**

define $\mathord{\text{minorProduct}}$ as $\prod_{j} \mathord{\text{minor}}\left(S, \left(I\left(j, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)$.

$$
\mathord{\text{minorProduct}} = \prod_{j} \mathord{\text{minor}}\left(S, \left(I\left(j, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)
$$

**Lean declaration (line 67)**

```lean
def minorProduct := ∏ j, minor S (I j · |>.1)
```

## `diagramWeight_eq_columnWeight`

> The weight `diagramWeight` of N and κ equals the weight `PolyRep.columnWeight` of the family
> having κ_τ(h) columns of colour τ and height h, for every τ and h < N_τ.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 74)**

```lean
lemma diagramWeight_eq_columnWeight [Fintype Φ] N κ : diagramWeight N κ =
  @columnWeight Φ (Σ τ, Σ h : Fin (N τ), Fin (κ τ h)) _ (·.1)
  (·.2.1) := by simp [↓Fintype.sum_sigma, diagramWeight, sum_range]
```

## `minorProduct_mem_nabla`

> For an assignment I of h_j rows of colour τ_j to each column j, the product of minors
> `PolyRep.minorProduct` of I is a Borel semi-invariant: it lies in `nabla` for the weight
> `PolyRep.columnWeight` of τ, h.

**Lemma**

$\mathord{\text{minorProduct}}\left(R, I\right)$ belongs to $\mathord{\text{nabla}}\left(R, c, \mathord{\text{columnWeight}}\left(\tau, h\right)\right)$.

$$
\mathord{\text{minorProduct}}\left(R, I\right) \in \mathord{\text{nabla}}\left(R, c, \mathord{\text{columnWeight}}\left(\tau, h\right)\right)
$$

**Lean declaration (line 81)**

```lean
lemma minorProduct_mem_nabla : minorProduct R I ∈ nabla R c (columnWeight τ h)
```

## `exists_bordering`

> Bordering: if γ interlaces the columns' weight at x's colour, some heights k have weight
> smaller by γ, and each filling I avoiding row x lifts to K, with |γ| more entries x, whose
> minor product has leading term y_x^γ times I's over every ring.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 87)**

```lean
lemma exists_bordering h (H : γ ∈ interlacing ((columnWeight τ h).curry (c x))) : ∃ k,
  columnWeight τ h = γ.mapDomain (c x, ·) + columnWeight τ k ∧ ∀ I : ColouredTableau (c ∘ (↑)) τ k,
  ∃ K : ColouredTableau c τ h, (∀ R [CommRing R], HasLeadingTerm (rowExpansion x (minorProduct R
  K)) γ (minorProduct R I)) ∧ ∀ y : m → ℂ, ∏ j, ∏ s, y (K j s) = y x ^ degree γ * ∏ j, ∏ s,
  y (I j s) := by
  simp [interlacing, Finsupp.single_apply, sum_ite, ite_and] at H
  choose S _ a using (exists_subset_card_eq <| H · |>.trans (le_card_sdiff ..))
  let e j := ite (∀ i, j ∉ S i) 0 1
  choose k K using fun j ↦ le_iff_exists_add'.1 (by grind : e j ≤ h j)
  cases funext K; cases show γ = ∑ j, single (k j) (e j) by
    ext; simp [← a, card_eq_sum_ones, ← sum_ite_mem_eq]; grind
  use k, by simp [mapDomain_finsetSum, ← sum_add_distrib, e]; congr!; split <;> simp; grind, fun I ↦
    ⟨(⟨if h : _ then I · ⟨·, h⟩ else x, by grind⟩), fun R _ ↦ ?_, by simp [prod_univ_add]; grind⟩
  erw [map_prod]; refine .prod fun j ↦ ?_; dsimp +instances; rcases h : e j with _ | ⟨⟨⟩⟩ <;>
    [convert HasLeadingTerm.of_monomial; convert HasLeadingTerm.sum (t := univ) (fun s ↦
    @.of_monomial (MatrixPoly _ R) _ (single s.1 1) ((-1) ^ (k j + s.1) * det
    (of (X ⟨I j · |>.1, s.succAbove ·⟩)))) (last _) (by grind [columnOrder_lt_of_eq_above (k
    j)]); lia] <;> simp [rowExpansion, (I ..).1.2, ↓det_succ_row' _ (last _), monomial_eq]; ac_rfl
```

## `alternant_succ`

**Lemma**

For any parameter $N$, parameter of type $\mathord{\text{Antitone}}\left(l\right)$ $A$, parameter $i$, $x$, $\mathord{@}\mathord{\text{alternant}}\left(N + 1, x, l\right)$ equals $\left(-1\right)^{\mathord{\text{i.1}}} \cdot \left(\prod_{a} \left(x\left(\mathord{\text{i.succAbove}}\left(a\right)\right) - x\left(i\right)\right)\right) \cdot \left(\sum_{\gamma \in \mathord{\text{interlacing}}\left(l\right)} x\left(i\right)^{\mathord{\text{degree}}\left(\gamma\right)} \cdot \mathord{\text{alternant}}\left(x \circ \mathord{\text{i.succAbove}}, l - \gamma\right)\right)$.

$$
\begin{gathered}
\forall\, N,\; A : \mathord{\text{Antitone}}\left(l\right),\; i, x, \\
\mathord{@}\mathord{\text{alternant}}\left(N + 1, x, l\right) = \left(-1\right)^{\mathord{\text{i.1}}} \cdot \left(\prod_{a} \left(x\left(\mathord{\text{i.succAbove}}\left(a\right)\right) - x\left(i\right)\right)\right) \cdot \left(\sum_{\gamma \in \mathord{\text{interlacing}}\left(l\right)} x\left(i\right)^{\mathord{\text{degree}}\left(\gamma\right)} \cdot \mathord{\text{alternant}}\left(x \circ \mathord{\text{i.succAbove}}, l - \gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma alternant_succ {N} (A : Antitone l) i x : @alternant (N + 1) x l = (-1) ^ i.1 * (∏ a, (x
  (i.succAbove a) - x i)) * ∑ γ ∈ interlacing l,
  x i ^ degree γ * alternant (x ∘ i.succAbove) (l - γ)
```

## Lean context

```lean
noncomputable section

open MvPolynomial Finset MonomialOrder Finsupp Matrix Fin

namespace PolyRep

variable {Φ J m R ι : Type} [CommRing R] {F δ G : ι → _} {t : Finset ι} {γ} {a : R}

variable [Fintype J] (c : m → Φ) (τ h : J → _) (x : m) (l : ℕ →₀ ℕ)

variable {c τ h x} (S) [CommRing S] (I : ColouredTableau c τ h)

attribute [local simp] columnWeight minor Finsupp.le_def sum_range_succ det_apply'
  prod_pow_eq_pow_sum
```
