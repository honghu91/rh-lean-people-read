# Mathematical notes on `Average.lean`

Source file `src/Lib/General/Combinatorics/Average.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of combinatorics (textbook or folklore).
> 
> This file: Localisation identity for Schur polynomials; extracting Schur weights by algebraic
> independence of embeddings. Means, inner product, characters, irreducible characters, group-algebra
> elements of a finite group. Elementary rules for means of complex functions over finite sets and
> groups.

## `sum_lagrange_smul_rootCoeffEval`

> For distinct r₁, …, r_a in a field, ∑ᵢ ∏_{k ≠ i} (X rᵢ − r_k)/(rᵢ − r_k) · s_l(r₁, …, X rᵢ, …,
> r_a) = s_l(r) · ∑ⱼ X^(l j), where s_l(r) = `rootCoeffEval` r (`genericSchur l`).

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 16)**

```lean
lemma sum_lagrange_smul_rootCoeffEval (l : Fin a → ℕ) (r : Fin a ↪ K) : ∑ i, aeval (X * C (r i))
  (Lagrange.basis univ r i) • rootCoeffEval (univ.1.map fun k ↦ ite (k = i) X 1 * C (r k))
  (genericSchur l) = C (rootCoeffEval (univ.1.map r) (genericSchur l)) * ∑ j, X ^ l j := by
  erw [← rootCoeffEval_map, Multiset.map_map, ← mul_left_inj' (det_vandermonde_ne_zero_iff'.2
    (C_injective.comp r.2)), mul_right_comm, rootCoeffEval_genericSchur_mul_det, sum_mul]
  simp_rw [smul_mul_assoc, ← mul_smul_comm]
  refine .trans (sum_congr _ _ fun i ↦ (congrArg _ ?_).trans (rootCoeffEval_genericSchur_mul_det
    ..)) (by simp [← Equiv.eq_symm_apply, det_apply', sum_comm, ← mul_sum, sum_mul,
    -ite_mul, mul_assoc, X_pow_mul, mul_pow, Equiv.sum_comp _ (X ^ l ·)])
  rw [← det_updateRow_sum _ i fun _ ↦ aeval _ _]
  congr with k j; have := congr(aeval (X * C (r i)) $(eq_interpolate r.2.injOn
    (by simp : degree (X ^ ↑j) < #univ))); by_cases k = i <;> simp_all [mul_comm (_ ^ _)]
```

## `algebraicIndependent_emb`

> For a number field E and a set ι, the complex functions α ↦ σ(2α_i) on (O_E)^ι, indexed by i in
> ι and the embeddings σ of E in ℂ, are algebraically independent over ℂ.

**Lemma**

For any parameter $E$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, $\mathord{\text{AlgebraicIndependent}}\left(\mathbb{C}, p : \iota \times \left(E \mathbin{\text{→+*}} \mathbb{C}\right),\;\alpha : \iota \to \mathord{\text{\_}} \mapsto \mathord{\text{p.2}}\left(\left(2 \cdot \alpha\left(\mathord{\text{p.1}}\right) : \mathord{\text{𝓞}}\left(E\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right], \\
\mathord{\text{AlgebraicIndependent}}\left(\mathbb{C}, p : \iota \times \left(E \mathbin{\text{→+*}} \mathbb{C}\right),\;\alpha : \iota \to \mathord{\text{\_}} \mapsto \mathord{\text{p.2}}\left(\left(2 \cdot \alpha\left(\mathord{\text{p.1}}\right) : \mathord{\text{𝓞}}\left(E\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma algebraicIndependent_emb {E} [Field E] [NumberField E] : AlgebraicIndependent ℂ
    fun (p : ι × (E →+* ℂ)) (α : ι → _) ↦ p.2 (2 * α p.1 : 𝓞 E)
```

## `map_prod_rootCoeffEval_eq_zero`

> Let the functions c(i, σ) be algebraically independent, |ι| ≥ total degree of q σ, and each
> multiset x j σ have a elements. A linear form killing the families j ↦ ∏_{i,σ} ∏_{t ∈ x j σ}
> (1 − c(i, σ)(α) t) for all α kills j ↦ ∏_σ rootCoeffEval(x j σ)(q σ).

**Lemma**

For any parameter $A$, parameter of type $S \to \mathord{\text{MvPolynomial}}\left(\mathord{\text{Fin}}\left(a\right), \mathbb{Z}\right)$ $q$, parameter of type $\iota \times S \to A \to K$ $c$, parameter of type $\mathord{\text{AlgebraicIndependent}}\left(K, c\right)$ $\mathord{\text{hc}}$, parameter $J$, parameter of type $J \to S \to \mathord{\text{\_}}$ $x$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{K}} K$ $L$, assuming For any parameter $\sigma$, $q\left(\sigma\right).\mathord{\text{totalDegree}}$ is less than or equal to $\mathord{\text{card}}\left(\iota\right)$ (denoted by $\mathord{\text{hι}}$) and For any parameter $j$, $\sigma$, $x\left(j, \sigma\right).\mathord{\text{card}}$ equals $a$ (denoted by $\mathord{\text{hx}}$) and For any parameter $\alpha$, $L\left(\left(j \mapsto \prod_{i} \prod_{\sigma} \left(x\left(j, \sigma\right).\mathord{\text{map}}\left(\left(1 - \mathord{\text{algebraMap}}\left(K, R, c\left(\left(i, \sigma\right), \alpha\right)\right) \cdot \mathord{\cdot}\right)\right)\right).\mathord{\text{prod}}\right)\right)$ equals $0$ (denoted by $h$), $L\left(j \mapsto \prod_{\sigma} \mathord{\text{rootCoeffEval}}\left(x\left(j, \sigma\right), q\left(\sigma\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, A,\; q : S \to \mathord{\text{MvPolynomial}}\left(\mathord{\text{Fin}}\left(a\right), \mathbb{Z}\right),\; \mathord{\text{hι}} : \forall\, \sigma,\quad q\left(\sigma\right).\mathord{\text{totalDegree}} \le \mathord{\text{card}}\left(\iota\right),\; c : \iota \times S \to A \to K,\; \mathord{\text{hc}} : \mathord{\text{AlgebraicIndependent}}\left(K, c\right),\; J,\; x : J \to S \to \mathord{\text{\_}},\; \mathord{\text{hx}} : \forall\, j, \sigma,\quad x\left(j, \sigma\right).\mathord{\text{card}} = a,\; L : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{K}} K,\; h : \forall\, \alpha,\quad L\left(\left(j \mapsto \prod_{i} \prod_{\sigma} \left(x\left(j, \sigma\right).\mathord{\text{map}}\left(\left(1 - \mathord{\text{algebraMap}}\left(K, R, c\left(\left(i, \sigma\right), \alpha\right)\right) \cdot \mathord{\cdot}\right)\right)\right).\mathord{\text{prod}}\right)\right) = 0, \\
L\left(j \mapsto \prod_{\sigma} \mathord{\text{rootCoeffEval}}\left(x\left(j, \sigma\right), q\left(\sigma\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma map_prod_rootCoeffEval_eq_zero {A} {q : S → MvPolynomial (Fin a) ℤ} (hι : ∀ σ,
  (q σ).totalDegree ≤
  card ι) {c : ι × S → A → K} (hc : AlgebraicIndependent K c) {J} {x : J → S → _} (hx : ∀ j σ,
  (x j σ).card = a) (L : _ →ₗ[K] K) (h : ∀ α, L (fun j ↦ ∏ i, ∏ σ, ((x j σ).map (1 - algebraMap
  K R (c (i, σ) α) * ·)).prod) = 0) : L (fun j ↦ ∏ σ, rootCoeffEval (x j σ) (q σ)) = 0
```

## `finMean`

> The average of a complex function f on a finite set G: the sum of its values divided by the
> cardinality of G.

**Definition**

define $\mathord{\text{finMean}}$ as $\frac{\mathord{\text{finsum}}\left(f\right)}{\mathord{\text{Nat.card}}\left(G\right)}$.

$$
\mathord{\text{finMean}} = \frac{\mathord{\text{finsum}}\left(f\right)}{\mathord{\text{Nat.card}}\left(G\right)}
$$

**Lean declaration (line 74)**

```lean
noncomputable def finMean := finsum f / Nat.card G
```

## `classInner`

> The inner product ⟨f, h⟩ of complex functions on a finite set: the average over g of conj
> f(g) · h(g).

**Definition**

define $\mathord{\text{classInner}}$ as $\mathord{\text{finMean}}\left(g \mapsto \mathord{\text{starRingEnd}}\left(\mathbb{C}, f\left(g\right)\right) \cdot h\left(g\right)\right)$.

$$
\mathord{\text{classInner}} = \mathord{\text{finMean}}\left(g \mapsto \mathord{\text{starRingEnd}}\left(\mathbb{C}, f\left(g\right)\right) \cdot h\left(g\right)\right)
$$

**Lean declaration (line 78)**

```lean
noncomputable def classInner := finMean fun g ↦ starRingEnd ℂ (f g) * h g
```

## `groupAlgElem`

> For a complex function f on a finite group G, the element Σ f(g)·g of the group algebra
> ℂ[G].

**Definition**

define $\mathord{\text{groupAlgElem}}$ as $\left\langle \mathord{\text{Finsupp.equivFunOnFinite.symm}}\left(f\right) \right\rangle$ with values of type $\mathord{\text{MonoidAlgebra}}\left(\mathbb{C}, G\right)$.

$$
\mathord{\text{groupAlgElem}} = \left\langle \mathord{\text{Finsupp.equivFunOnFinite.symm}}\left(f\right) \right\rangle
$$

**Lean declaration (line 82)**

```lean
@[simps] noncomputable def groupAlgElem : MonoidAlgebra ℂ G := ⟨Finsupp.equivFunOnFinite.symm f⟩
```

## `IsChar`

> The property of a function f : G → ℂ of being the character of some representation of G on
> ℂ^n for some n.

**Definition of the proposition**

There exists parameter of type $\mathord{\text{FDRep}}\left(\mathbb{C}, G\right)$ $V$ such that $\mathord{\text{V.character}}$ equals $f$.

$$
\exists\, V : \mathord{\text{FDRep}}\left(\mathbb{C}, G\right),\quad \mathord{\text{V.character}} = f
$$

**Lean declaration (line 86)**

```lean
def IsChar := ∃ V : FDRep ℂ G, V.character = f
```

## `IsClassFunction`

> The function f : G → ℂ is a class function: f(xgx⁻¹) = f(g) for all g, x in G.

**Definition of the proposition**

For any parameter $g$, $x$, $f\left(x \cdot g \cdot x^{-1}\right)$ equals $f\left(g\right)$.

$$
\begin{gathered}
\forall\, g, x, \\
f\left(x \cdot g \cdot x^{-1}\right) = f\left(g\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
@[simp] abbrev IsClassFunction := ∀ g x, f (x * g * x⁻¹) = f g
```

## `IsIrrChar`

> The property that f is a character with ⟨f,f⟩ = 1 and f(1)·avg_t(conj f(t)·h(ty)) =
> ⟨f,h⟩·f(y) for every class function h and every y.

**Definition of the proposition**

$\mathord{\text{IsChar}}\left(f\right)$ holds and ($\mathord{\text{classInner}}\left(f, f\right)$ equals $1$ and (For any parameter $h$, if $\mathord{\text{IsClassFunction}}\left(h\right)$ holds, then For any parameter $y$, $f\left(1\right) \cdot \mathord{\text{finMean}}\left(t \mapsto \mathord{\text{starRingEnd}}\left(\mathbb{C}, f\left(t\right)\right) \cdot h\left(t \cdot y\right)\right)$ equals $\mathord{\text{classInner}}\left(f, h\right) \cdot f\left(y\right)$)).

$$
\mathord{\text{IsChar}}\left(f\right) \land \mathord{\text{classInner}}\left(f, f\right) = 1 \land \left(\forall\, h,\quad \mathord{\text{IsClassFunction}}\left(h\right) \Longrightarrow \left(\forall\, y,\quad f\left(1\right) \cdot \mathord{\text{finMean}}\left(t \mapsto \mathord{\text{starRingEnd}}\left(\mathbb{C}, f\left(t\right)\right) \cdot h\left(t \cdot y\right)\right) = \mathord{\text{classInner}}\left(f, h\right) \cdot f\left(y\right)\right)\right)
$$

**Lean declaration (line 93)**

```lean
def IsIrrChar := IsChar f ∧ classInner f f = 1 ∧ ∀ h, IsClassFunction h → ∀ y, f 1 * finMean
    (fun t ↦ starRingEnd ℂ (f t) * h (t * y)) = classInner f h * f y
```

## `finMean_eq`

**Lemma**

assuming $\alpha$ is a finite type, $\mathord{\text{finMean}}\left(f\right)$ equals $\frac{\sum_{x} f\left(x\right)}{\mathord{\text{Fintype.card}}\left(\alpha\right)}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\alpha\right)\right], \\
\mathord{\text{finMean}}\left(f\right) = \frac{\sum_{x} f\left(x\right)}{\mathord{\text{Fintype.card}}\left(\alpha\right)}
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma finMean_eq [Fintype α] : finMean f = (∑ x, f x) / Fintype.card α
```

## `finMean_const_mul`

**Lemma**

For any parameter $c$, $\mathord{\text{finMean}}\left(\left(c \cdot f\left(\mathord{\cdot}\right)\right)\right)$ equals $c \cdot \mathord{\text{finMean}}\left(f\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{finMean}}\left(\left(c \cdot f\left(\mathord{\cdot}\right)\right)\right) = c \cdot \mathord{\text{finMean}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
@[simp] lemma finMean_const_mul c : finMean (c * f ·) = c * finMean f
```

## `finMean_sum`

**Lemma**

For any parameter $s$, parameter of type $\iota \to \alpha \to \mathbb{C}$ $f$, $\mathord{\text{finMean}}\left(\left(\sum_{i \in s} f\left(i, \mathord{\cdot}\right)\right)\right)$ equals $\sum_{i \in s} \mathord{\text{finMean}}\left(f\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, s,\; f : \iota \to \alpha \to \mathbb{C}, \\
\mathord{\text{finMean}}\left(\left(\sum_{i \in s} f\left(i, \mathord{\cdot}\right)\right)\right) = \sum_{i \in s} \mathord{\text{finMean}}\left(f\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma finMean_sum s (f : ι → α → ℂ) : finMean (∑ i ∈ s, f i ·) = ∑ i ∈ s,
  finMean (f i)
```

## `finMean_const`

**Lemma**

For any parameter $c$, assuming an instance of $\mathord{\text{Nonempty}}\left(\alpha\right)$ is available, $\mathord{@}\mathord{\text{finMean}}\left(\alpha, \mathord{\text{\_}} \mapsto c\right)$ equals $c$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(\alpha\right)\right],\; c, \\
\mathord{@}\mathord{\text{finMean}}\left(\alpha, \mathord{\text{\_}} \mapsto c\right) = c
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
@[simp] lemma finMean_const [Nonempty α] c : @finMean α (fun _ ↦ c) = c
```

## `finMean_conj`

**Lemma**

$\mathord{\text{finMean}}\left(\left(\mathord{\text{conj}} \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{finMean}}\left(f\right)\right)$.

$$
\mathord{\text{finMean}}\left(\left(\mathord{\text{conj}} \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{conj}}\left(\mathord{\text{finMean}}\left(f\right)\right)
$$

**Lean declaration (line 110)**

```lean
lemma finMean_conj : finMean (conj <| f ·) = conj (finMean f)
```

## `finMean_equiv`

**Lemma**

For any parameter of type $\beta \simeq \alpha$ $e$, assuming For any parameter $x$, $f\left(e\left(x\right)\right)$ equals $g\left(x\right)$ (denoted by $h$), $\mathord{\text{finMean}}\left(f\right)$ equals $\mathord{\text{finMean}}\left(g\right)$.

$$
\begin{gathered}
\forall\, e : \beta \simeq \alpha,\; h : \forall\, x,\quad f\left(e\left(x\right)\right) = g\left(x\right), \\
\mathord{\text{finMean}}\left(f\right) = \mathord{\text{finMean}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma finMean_equiv (e : β ≃ α) (h : ∀ x, f (e x) = g x) : finMean f =
  finMean g
```

## `finMean_prod`

**Lemma**

For any parameter $f$, $\mathord{@}\mathord{\text{finMean}}\left(\alpha \times \beta, f\right)$ equals $\mathord{\text{finMean}}\left(x \mapsto \mathord{\text{finMean}}\left(\left(f\left(\left\langle x, \mathord{\cdot} \right\rangle\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{@}\mathord{\text{finMean}}\left(\alpha \times \beta, f\right) = \mathord{\text{finMean}}\left(x \mapsto \mathord{\text{finMean}}\left(\left(f\left(\left\langle x, \mathord{\cdot} \right\rangle\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma finMean_prod f : @finMean (α × β) f = finMean fun x ↦ finMean (f ⟨x, ·⟩)
```

## `finMean_comp_surjective`

**Lemma**

For any parameter of type $\alpha \mathbin{\text{→+}} \beta$ $p$, parameter of type $\Uparrow p.\mathord{\text{Surjective}}$ $\mathord{\text{hp}}$, parameter $f$, assuming an instance of $\mathord{\text{AddGroup}}\left(\alpha\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(\beta\right)$ is available, $\mathord{\text{finMean}}\left(\left(f \mathbin{<\!|} p\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{finMean}}\left(f\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{AddGroup}}\left(\alpha\right)\right],\; \left[\mathord{\text{AddGroup}}\left(\beta\right)\right],\; p : \alpha \mathbin{\text{→+}} \beta,\; \mathord{\text{hp}} : \Uparrow p.\mathord{\text{Surjective}},\; f, \\
\mathord{\text{finMean}}\left(\left(f \mathbin{<\!|} p\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{finMean}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma finMean_comp_surjective [AddGroup α] [AddGroup β] (p : α →+ β) (hp : (⇑p).Surjective) f :
  finMean (f <| p ·) = finMean f
```

## Lean context

```lean
open NumberField Matrix Submodule Polynomial Finset Lagrange Multiset Set SetLike Fintype

variable {a ι S K R} [Fintype ι] [Fintype S] [Field K] [CommRing R] [Algebra K R]

open MvPolynomial RingOfIntegers Finsupp ComplexConjugate Fint

omit [Fintype ι] in

attribute [simp↓ low] finsum_eq_sum_of_fintype

variable {G} [Group G] [Finite G] (f h : G → ℂ)

variable {α β} {ι : _} [Finite α] [Finite β] {f : α → ℂ} {g}

attribute [local simp] finMean Finset.mul_sum sum_prod_type sum_div Equiv.sum_comp

omit [Finite α] in
```
