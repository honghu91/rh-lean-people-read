# Mathematical notes on `DepthBounds.lean`

Source file `src/Lib/General/Algebra/DepthBounds.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> A step of the proof of: Sharpness of Katz's divisibility for invariant derivatives on a CM formal
> group.
> 
> This file: Coefficients of substituted p-adic series; bounds by products over columns; lowest
> terms.

## `HasLargeSplit.mono`

**Lemma**

if $\mathord{\text{HasLargeSplit}}\left(N, k, D, r\right)$ holds and $r'$ is less than or equal to $r$, then $\mathord{\text{HasLargeSplit}}\left(N, k, D, r'\right)$ holds.

$$
\begin{gathered}
\mathord{\text{HasLargeSplit}}\left(N, k, D, r\right)\;\Longrightarrow \\
r' \le r\;\Longrightarrow \\
\mathord{\text{HasLargeSplit}}\left(N, k, D, r'\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma HasLargeSplit.mono : HasLargeSplit N k D r → r' ≤ r →
  HasLargeSplit N k D r'
```

## `HasLargeSplit.mul`

This declaration is shown in the original Lean. Expected ), found :=.

**Lean declaration (line 19)**

```lean
lemma HasLargeSplit.mul : HasLargeSplit N k D r → HasLargeSplit N k' D' r' →
  (_ : 0 ≤ r' := by bound) → HasLargeSplit N (k + k') (D + D') (r
  * r') := fun ⟨α, _⟩ ⟨β, _⟩ _ ↦ ⟨append α β, by
  rw [sum_univ_add, prod_univ_add]; simp_all; gcongr <;> simp_all⟩
```

## `IsCarriedBy`

> k copies carry H: every exponent α is a sum of k exponents on which the product of N is at
> least |coeff_α H|.

This declaration is shown in the original Lean. Unsupported symbol ‖.

**Lean declaration (line 26)**

```lean
def IsCarriedBy N k H := ∀ α, HasLargeSplit N k α ‖@coeff X ℂ_[p] _ α H‖
```

## `IsCarriedBy.mul`

**Lemma**

For any parameter of type $\mathord{\text{IsCarriedBy}}\left(N, k, H\right)$ $h$, parameter of type $\mathord{\text{IsCarriedBy}}\left(N, k', H'\right)$ $h'$, $\mathord{\text{IsCarriedBy}}\left(N, k + k', H \cdot H'\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCarriedBy}}\left(N, k, H\right),\; h' : \mathord{\text{IsCarriedBy}}\left(N, k', H'\right), \\
\mathord{\text{IsCarriedBy}}\left(N, k + k', H \cdot H'\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma IsCarriedBy.mul (h : IsCarriedBy N k H) (h' : IsCarriedBy N k' H') :
  IsCarriedBy N (k + k') (H * H')
```

## `exists_monomial_max_norm_coeff`

> Let f_i be finitely many series over ℂ_p in finitely many variables, without
> constant term, s a series, α an exponent.
> Some exponent e with |e| ≤ |α| satisfies |coeff_α(g(f)·s)| ≤ |coeff_α(∏f_i^{e_i}·s)| for
> every series g with integral coefficients.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 37)**

```lean
lemma exists_monomial_max_norm_coeff [Fintype X] [Fintype I] {f} {h : @HasSubst I X ℂ_[p] _ f} S
    (e : S = ((substAlgHom h).1.comp (@seriesToCp p ..)).range) s α : ∃ e :
    _ →₀ _, e.degree ≤ α.degree ∧ ∀ g ∈ S, ‖coeff α (g * s)‖ ≤ ‖coeff α (e.prod (f · ^ ·) * s)‖ :=
    (Set.exists_max_image _ _ (finite_of_degree_le _) ⟨0, by simp⟩).imp fun _ ↦ .imp_right (by
  have k := (coeff_truncTotal_mul_truncTotal_eq_coeff_mul · s α.degree.lt_add_one)
  simp [e]; intro H g
  rw [← k, truncTotal_subst_eq_truncTotal_truncTotal_subst (h.1 · |>.eq_zero), k]
  simpa [subst_coe, truncTotal, truncFinset, Finset.sum_mul, MvPolynomial.aeval_monomial,
    ← Algebra.smul_def] using! norm_sum_le_of_forall_le_of_nonneg (by simp) fun d _ ↦
    norm_mul_le_of_le (g d).2 (H d (by aesop)))
```

## `IsLowestTerm`

> The series f agrees with the monomial c·z^m at all exponents whose w-weight is at most that
> of m.

**Definition of the proposition**

For any parameter $f$, $m$, parameter of type $R$ $c$, For any parameter $d$, if $\mathord{\text{d.weight}}\left(w\right)$ is less than or equal to $\mathord{\text{m.weight}}\left(w\right)$, then $\mathord{\text{coeff}}\left(d, f\right)$ equals $\mathord{\text{monomial}}\left(m, c\right).\mathord{\text{coeff}}\left(d\right)$.

$$
\begin{gathered}
\forall\, f, m,\; c : R, \\
\forall\, d, \\
\mathord{\text{d.weight}}\left(w\right) \le \mathord{\text{m.weight}}\left(w\right)\;\Longrightarrow \\
\mathord{\text{coeff}}\left(d, f\right) = \mathord{\text{monomial}}\left(m, c\right).\mathord{\text{coeff}}\left(d\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
def IsLowestTerm f m (c : R) := ∀ d, d.weight w ≤ m.weight w → coeff d f = (monomial m c).coeff d
```

## `IsLowestTerm.mul`

**Lemma**

For any parameter $w$, $f$, $g$, $c$, $d$, if $\mathord{@}\mathord{\text{IsLowestTerm}}\left(X, R, \mathord{\text{\_}}, w, f, D, c\right)$ holds and $\mathord{\text{IsLowestTerm}}\left(w, g, D', d\right)$ holds, then $\mathord{\text{IsLowestTerm}}\left(w, f \cdot g, D + D', c \cdot d\right)$ holds.

$$
\begin{gathered}
\forall\, w, f, g, c, d, \\
\mathord{@}\mathord{\text{IsLowestTerm}}\left(X, R, \mathord{\text{\_}}, w, f, D, c\right)\;\Longrightarrow \\
\mathord{\text{IsLowestTerm}}\left(w, g, D', d\right)\;\Longrightarrow \\
\mathord{\text{IsLowestTerm}}\left(w, f \cdot g, D + D', c \cdot d\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma IsLowestTerm.mul {w f g c d} : @IsLowestTerm X R _ w f D c → IsLowestTerm w g D' d →
  IsLowestTerm w (f * g) (D + D') (c * d)
```

## `coeff_subst_linearSeries`

> For g ∈ ℂ_p[[t]] and a linear form ∑ c_x z_x in finitely many variables, the coefficient of
> z^D in g(∑ c_x z_x) is (∏ c_x^{D_x}) · |D|! · g_{|D|} / ∏ D_x!, with |D| the total degree
> and g_n the n-th coefficient of g.

This declaration is shown in the original Lean. Expected ), found !.

**Lean declaration (line 64)**

```lean
@[simp] lemma coeff_subst_linearSeries : (g.subst (linearSeries c)).coeff D = (∏ x, c x ^ D x) *
    (D.degree ! * g.coeff D.degree) / ∏ x, ↑(D x)! := by
  simpa [aeval_monomial, prod_fintype, smul_pow, prod_smul, -aeval_eq_bind₁, X_pow_eq_monomial,
    linSubst, ← monomial_sum_one, ← single_finsetSum, field, Finset.prod_eq_zero_iff,
    degree_eq_sum, mul_comm] using! jet_subst_linearSeries _ (monomial D 1) g
```

## `rescale_subst_linearSeries`

**Lemma**

$\mathord{\text{rescale}}\left(\mathord{\text{\_}} \mapsto a, \mathord{\text{g.subst}}\left(\mathord{\text{linearSeries}}\left(c\right)\right)\right)$ equals $\mathord{\text{g.rescale}}\left(a\right).\mathord{\text{subst}}\left(\mathord{\text{linearSeries}}\left(c\right)\right)$.

$$
\mathord{\text{rescale}}\left(\mathord{\text{\_}} \mapsto a, \mathord{\text{g.subst}}\left(\mathord{\text{linearSeries}}\left(c\right)\right)\right) = \mathord{\text{g.rescale}}\left(a\right).\mathord{\text{subst}}\left(\mathord{\text{linearSeries}}\left(c\right)\right)
$$

**Lean declaration (line 70)**

```lean
@[simp] lemma rescale_subst_linearSeries : rescale (fun _ ↦ a) (g.subst (linearSeries c)) =
  (g.rescale a).subst (linearSeries c)
```

## Lean context

```lean
open Finset _root_.Nat Fin Finsupp IsUltrametricDist MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {I X R : Type} [CommRing R] {H H' : MvPowerSeries X
  ℂ_[p]} {D D' : X →₀ ℕ} {N k k' r r'} {a : ℂ_[p]} (c : X → _) (g : PowerSeries ℂ_[p]) (w : X → ℕ)

variable [Fintype X]

open MvPolynomial
```
