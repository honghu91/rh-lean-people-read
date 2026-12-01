# Mathematical notes on `LaurentAlternants.lean`

Source file `src/Lib/DiscreteSeries/Character/LaurentAlternants.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree
> (known result; see Lib.DiscreteSeries.Character.FormalDegree).
> 
> Part of: Weyl character and dimension formulas for U(n) and products of unitary groups (known
> result; see Lib.DiscreteSeries.Character.KTypeMultiplicity).
> 
> This file: Laurent polynomials on the torus, Weyl denominators, alternants, leading monomials,
> density.

## `torusEval`

> For a tuple x of unit complex numbers, the algebra homomorphism from Laurent polynomials to
> ℂ sending the monomial of exponent ν to ∏ x_a^{ν_a}.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 21)**

```lean
def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ := lift ℂ ℂ _
  ⟨⟨(∏ a, x a ^ ·.toAdd a), by simp⟩, by simp [zpow_add₀]⟩
```

## `oppositePairs`

> The finite set of pairs of indices (a,b) with ε_a = +1 and ε_b = −1.

**Definition**

define $\mathord{\text{oppositePairs}}$ as $\mathord{\text{univ.filter}}\left(\left(\varepsilon\left(\mathord{\cdot}\right) = 1\right)\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{univ.filter}}, \left(\varepsilon\left(\mathord{\cdot}\right) \ne 1\right)\right)$.

$$
\mathord{\text{oppositePairs}} = \mathord{\text{univ.filter}}\left(\left(\varepsilon\left(\mathord{\cdot}\right) = 1\right)\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{univ.filter}}, \left(\varepsilon\left(\mathord{\cdot}\right) \ne 1\right)\right)
$$

**Lean declaration (line 25)**

```lean
def oppositePairs := univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)
```

## `alternant`

> The Laurent polynomial Σ sgn(w) x^(l∘w), summed over the permutations w that preserve the
> signs ε (the Weyl group of K).

**Definition**

define $\mathord{\text{alternant}}$ as $\sum_{w : \mathord{\text{Perm}}\left(n\right)} \mathord{\text{ite}}\left(\varepsilon \circ w = \varepsilon, \mathord{\text{.single}}\left(l \circ w, \mathord{\text{w.sign}}\right), 0\right)$ with values of type $\mathbb{C}\left[n \to \mathbb{Z}\right]$.

$$
\mathord{\text{alternant}} = \sum_{w : \mathord{\text{Perm}}\left(n\right)} \mathord{\text{ite}}\left(\varepsilon \circ w = \varepsilon, \mathord{\text{.single}}\left(l \circ w, \mathord{\text{w.sign}}\right), 0\right)
$$

**Lean declaration (line 29)**

```lean
def alternant : ℂ[n → ℤ] := ∑ w : Perm n, ite (ε ∘ w = ε) (.single (l ∘ w) w.sign) 0
```

## `IsWeylAntisymm`

> The function t on ℤⁿ is antisymmetric under the Weyl group of K: t(γ∘w) = sgn(w) t(γ) for
> permutations w preserving ε.

**Definition of the proposition**

For any parameter of type $\left(n \to \mathbb{Z}\right) \to \mathbb{C}$ $t$, For any parameter of type $\mathord{\text{Perm}}\left(n\right)$ $w$, if $\varepsilon \circ w$ equals $\varepsilon$, then For any parameter $\gamma$, $t\left(\gamma \circ w\right)$ equals $\mathord{\text{w.sign}} \cdot t\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, t : \left(n \to \mathbb{Z}\right) \to \mathbb{C}, \\
\forall\, w : \mathord{\text{Perm}}\left(n\right), \\
\varepsilon \circ w = \varepsilon\;\Longrightarrow \\
\forall\, \gamma, \\
t\left(\gamma \circ w\right) = \mathord{\text{w.sign}} \cdot t\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
def IsWeylAntisymm (t : (n → ℤ) → ℂ) := ∀ w : Perm n, ε ∘ w = ε → ∀ γ, t (γ ∘ w) = w.sign * t γ
```

## `leadingMonomials`

> The monoid of pairs (a, P), P a Laurent polynomial with coefficient 1 at x^a whose exponents
> γ are all ≥ 0 and satisfy ⟨l,γ⟩ < ⟨l,a⟩ unless γ = a.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 37)**

```lean
def leadingMonomials : Submonoid (Multiplicative (n → ℤ) × ℂ[n → ℤ]) := ⟨⟨{p | p.2.1 p.1.toAdd = 1 ∧
  ∀ γ, p.2.1 γ ≠ 0 → 0 ≤ γ ∧ (γ = p.1.toAdd ∨ l ⬝ᵥ γ < l ⬝ᵥ p.1.toAdd)}, @fun a b ↦ by simp; grind
  [by simpa [subset_iff, mem_add] using a.2.support_coeff_mul_subset b.2, UniqueAdd, add_nonneg,
  coeff_mul_add_of_uniqueAdd, dotProduct_add, dotProduct_add l a.1.toAdd b.1.toAdd]⟩,
  by simp [← Finsupp.mem_support_iff]⟩
```

## `_root_.HCParam.rootProd`

> The Laurent polynomial ∏ (x_a − x_b) over the pairs (a, b) with r(ε_a, ε_b) and l_b < l_a,
> for a relation r on signs.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 47)**

```lean
def _root_.HCParam.rootProd : ℂ[n → ℤ] := ∏ a, ∏ b with r (ε a) (ε b) ∧ l b < l a,
  (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)
```

## `_root_.HCParam.lowerCount`

> For a relation r on signs and an index a, the number of indices b with r(ε_a, ε_b) and l_b <
> l_a, as an integer.

**Definition**

Given parameter $a$, define $\mathord{\text{\_root\_.HCParam.lowerCount}}\left(a\right)$ as $\left(\#\left\{ b \;\middle|\; r\left(\varepsilon\left(a\right), \varepsilon\left(b\right)\right) \land l\left(b\right) < l\left(a\right) \right\} : \mathbb{Z}\right)$.

$$
\mathord{\text{\_root\_.HCParam.lowerCount}}\left(a\right) = \left(\#\left\{ b \;\middle|\; r\left(\varepsilon\left(a\right), \varepsilon\left(b\right)\right) \land l\left(b\right) < l\left(a\right) \right\} : \mathbb{Z}\right)
$$

**Lean declaration (line 52)**

```lean
def _root_.HCParam.lowerCount a := (#{b | r (ε a) (ε b) ∧ l b < l a} : ℤ)
```

## `rootProd_mem_leadingMonomials`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 58)**

```lean
lemma rootProd_mem_leadingMonomials o (h : ∀ a b, l b < l a → o b < o a := by simp_all) : (.ofAdd
  (l.lowerCount r), l.rootProd r) ∈ leadingMonomials o := pi_eq_sum_univ' (l.lowerCount r) ▸ by
  simp_rw [rootProd, lowerCount, cast_card, sum_smul, ofAdd_sum, prod_mk_prod, prod_sigma']
  exact prod_mem (by simp [leadingMonomials, -funext_iff]; grind [=_ dotProduct_single_one o,
    Pi.single_nonneg])
```

## `torusEval_rootProd_ne_zero`

**Lemma**

For any parameter $x$, if $\mathord{\text{Injective}}\left(x\right)$ holds, then $\mathord{\text{torusEval}}\left(x, \mathord{\text{l.rootProd}}\left(r\right)\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{Injective}}\left(x\right)\;\Longrightarrow \\
\mathord{\text{torusEval}}\left(x, \mathord{\text{l.rootProd}}\left(r\right)\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma torusEval_rootProd_ne_zero {x} : Injective x →
  torusEval x (l.rootProd r) ≠ 0
```

## `alternant_apply`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{alternant}}\left(\varepsilon, \nu\right).1\left(\gamma\right)$ equals $\sum_{w : \mathord{\text{Perm}}\left(n\right)} \mathord{\text{ite}}\left(\varepsilon \circ w = \varepsilon \land \nu \circ w = \gamma, \uparrow \mathord{\text{w.sign}}, 0\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{alternant}}\left(\varepsilon, \nu\right).1\left(\gamma\right) = \sum_{w : \mathord{\text{Perm}}\left(n\right)} \mathord{\text{ite}}\left(\varepsilon \circ w = \varepsilon \land \nu \circ w = \gamma, \uparrow \mathord{\text{w.sign}}, 0\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma alternant_apply γ : (alternant ε ν).1 γ = ∑ w : Perm n,
  ite (ε ∘ w = ε ∧ ν ∘ w = γ) ↑w.sign 0
```

## `torusEval_alternant`

> At a point x of the torus, the alternant Σ sgn(w) x^{ν∘w} over the permutations w preserving ε
> equals the determinant of the matrix with (a,b) entry x_a^{ν_b} if ε_a = ε_b and 0 otherwise.

**Lemma**

For any parameter $x$, $\mathord{\text{torusEval}}\left(x, \mathord{\text{alternant}}\left(\varepsilon, \nu\right)\right)$ equals $\mathord{\text{det}}\left(\mathord{\text{of}}\left(a, b \mapsto \mathord{\text{ite}}\left(\varepsilon\left(a\right) = \varepsilon\left(b\right), x\left(a\right).1^{\nu\left(b\right)}, 0\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{torusEval}}\left(x, \mathord{\text{alternant}}\left(\varepsilon, \nu\right)\right) = \mathord{\text{det}}\left(\mathord{\text{of}}\left(a, b \mapsto \mathord{\text{ite}}\left(\varepsilon\left(a\right) = \varepsilon\left(b\right), x\left(a\right).1^{\nu\left(b\right)}, 0\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma torusEval_alternant x : torusEval x (alternant ε ν) = det (of fun a b ↦ ite (ε a = ε b) ((x
  a).1 ^ ν b) 0)
```

## `continuous_torusEval`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{torusEval}}\left(\mathord{\cdot}, P\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{torusEval}}\left(\mathord{\cdot}, P\right)\right)\right)
$$

**Lean declaration (line 75)**

```lean
@[fun_prop] lemma continuous_torusEval : Continuous (torusEval · P)
```

## `eq_of_torusEval_eq`

**Lemma**

assuming For any parameter $x$, $\mathord{\text{torusEval}}\left(x, P\right)$ equals $\mathord{\text{torusEval}}\left(x, Q\right)$ (denoted by $h$), $P$ equals $Q$.

$$
\begin{gathered}
\forall\, h : \forall\, x,\quad \mathord{\text{torusEval}}\left(x, P\right) = \mathord{\text{torusEval}}\left(x, Q\right), \\
P = Q
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma eq_of_torusEval_eq (h : ∀ x, torusEval x P = torusEval x Q) : P = Q
```

## `denseRange_torusEval`

> Weierstrass approximation on a torus: Laurent polynomials are uniformly dense in the
> continuous complex functions on (S¹)ⁿ.

**Lemma**

$\mathord{\text{DenseRange}}\left(P \mapsto \mathord{\text{ContinuousMap.mk}}\left(\left(\mathord{@}\mathord{\text{torusEval}}\left(n, \mathord{\text{\_}}, \mathord{\cdot}, P\right)\right)\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(P \mapsto \mathord{\text{ContinuousMap.mk}}\left(\left(\mathord{@}\mathord{\text{torusEval}}\left(n, \mathord{\text{\_}}, \mathord{\cdot}, P\right)\right)\right)\right)
$$

**Lean declaration (line 82)**

```lean
lemma denseRange_torusEval : DenseRange fun P ↦ ContinuousMap.mk (@torusEval n _ · P)
```

## `torusEval_comp_perm`

**Lemma**

For any parameter $x$, $\mathord{\text{torusEval}}\left(x \circ w, P\right)$ equals $\mathord{\text{torusEval}}\left(x, \left\langle \mathord{\text{P.1.equivMapDomain}}\left(\mathord{\text{w.arrowCongr}}\left(1\right)\right) \right\rangle\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{torusEval}}\left(x \circ w, P\right) = \mathord{\text{torusEval}}\left(x, \left\langle \mathord{\text{P.1.equivMapDomain}}\left(\mathord{\text{w.arrowCongr}}\left(1\right)\right) \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma torusEval_comp_perm x : torusEval (x ∘ w) P =
  torusEval x ⟨P.1.equivMapDomain (w.arrowCongr 1)⟩
```

## `torusEval_comp_eq_mul_iff`

**Lemma**

For any parameter $c$, (For any parameter $x$, $\mathord{\text{torusEval}}\left(x \circ w, P\right)$ equals $c \cdot \mathord{\text{torusEval}}\left(x, P\right)$) if and only if (For any parameter $\nu$, $\mathord{\text{P.1}}\left(\nu \circ w\right)$ equals $c \cdot \mathord{\text{P.1}}\left(\nu\right)$).

$$
\begin{gathered}
\forall\, c, \\
\left(\forall\, x,\quad \mathord{\text{torusEval}}\left(x \circ w, P\right) = c \cdot \mathord{\text{torusEval}}\left(x, P\right)\right) \iff \left(\forall\, \nu,\quad \mathord{\text{P.1}}\left(\nu \circ w\right) = c \cdot \mathord{\text{P.1}}\left(\nu\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma torusEval_comp_eq_mul_iff {c} : (∀ x, torusEval (x ∘ w) P = c * torusEval x P) ↔ ∀ ν,
  P.1 (ν ∘ w) = c * P.1 ν
```

## `isWeylAntisymm_alternant`

**Lemma**

$\mathord{\text{IsWeylAntisymm}}\left(\varepsilon, \mathord{\text{alternant}}\left(\varepsilon, \nu\right).1\right)$ holds.

$$
\mathord{\text{IsWeylAntisymm}}\left(\varepsilon, \mathord{\text{alternant}}\left(\varepsilon, \nu\right).1\right)
$$

**Lean declaration (line 95)**

```lean
lemma isWeylAntisymm_alternant : IsWeylAntisymm ε (alternant ε ν).1
```

## `apply_comp_perm_of_conj_invariant`

> If f on the diagonal torus and d on K satisfy d(yxy⁻¹) = f(x) for all y in K and x in the
> torus, then f is invariant under every permutation w of the coordinates that preserves the
> signs ε.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $d$, $f$, assuming $\varepsilon \circ w$ equals $\varepsilon$ (denoted by $\mathord{\text{hw}}$) and For any parameter of type $\mathord{\text{maxCompactU}}\left(\varepsilon\right)$ $y$, parameter $x$, $d\left(y \cdot \mathord{\text{diagTorusK}}\left(x\right) \cdot y^{-1}\right)$ equals $f\left(x\right)$ (denoted by $h$), $f\left(x \circ w\right)$ equals $f\left(x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \varepsilon \circ w = \varepsilon,\; d, f : \mathord{\text{\_}} \to \mathbb{C},\; h : \forall\, y : \mathord{\text{maxCompactU}}\left(\varepsilon\right),\;x,\quad d\left(y \cdot \mathord{\text{diagTorusK}}\left(x\right) \cdot y^{-1}\right) = f\left(x\right), \\
f\left(x \circ w\right) = f\left(x\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma apply_comp_perm_of_conj_invariant (hw : ε ∘ w = ε) {d f : _ → ℂ} (h : ∀ (y : maxCompactU ε) x,
  d (y * diagTorusK x * y⁻¹) = f x) :
  f (x ∘ w) = f x
```

## `torusEval_rootProd_noncompact`

**Lemma**

$\mathord{\text{torusEval}}\left(x, \mathord{\text{l.rootProd}}\left(\mathord{\text{Ne}}\right)\right)$ equals $\left(\prod_{p \in \mathord{\text{oppositePairs}}\left(\varepsilon\right)} \mathord{\text{ite}}\left(l\left(\mathord{\text{p.2}}\right) < l\left(\mathord{\text{p.1}}\right), 1, -1\right)\right) \cdot \left(\prod_{p \in \mathord{\text{oppositePairs}}\left(\varepsilon\right)} \left(x\left(\mathord{\text{p.1}}\right) - x\left(\mathord{\text{p.2}}\right) : \mathbb{C}\right)\right)$.

$$
\mathord{\text{torusEval}}\left(x, \mathord{\text{l.rootProd}}\left(\mathord{\text{Ne}}\right)\right) = \left(\prod_{p \in \mathord{\text{oppositePairs}}\left(\varepsilon\right)} \mathord{\text{ite}}\left(l\left(\mathord{\text{p.2}}\right) < l\left(\mathord{\text{p.1}}\right), 1, -1\right)\right) \cdot \left(\prod_{p \in \mathord{\text{oppositePairs}}\left(\varepsilon\right)} \left(x\left(\mathord{\text{p.1}}\right) - x\left(\mathord{\text{p.2}}\right) : \mathbb{C}\right)\right)
$$

**Lean declaration (line 110)**

```lean
lemma torusEval_rootProd_noncompact : torusEval x (l.rootProd Ne) =
  (∏ p ∈ oppositePairs ε, ite (l p.2 < l p.1) 1 (-1)) * ∏ p ∈ oppositePairs ε, (x p.1 - x
  p.2 : ℂ)
```

## `torusEval_rootProd_noncompact_comp`

**Lemma**

For any parameter $x$, assuming $\varepsilon \circ w$ equals $\varepsilon$ (denoted by $\mathord{\text{hw}}$), $\mathord{\text{torusEval}}\left(x \circ w, \mathord{\text{l.rootProd}}\left(\mathord{\text{Ne}}\right)\right)$ equals $\mathord{\text{torusEval}}\left(x, \mathord{\text{l.rootProd}}\left(\mathord{\text{Ne}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \varepsilon \circ w = \varepsilon,\; x, \\
\mathord{\text{torusEval}}\left(x \circ w, \mathord{\text{l.rootProd}}\left(\mathord{\text{Ne}}\right)\right) = \mathord{\text{torusEval}}\left(x, \mathord{\text{l.rootProd}}\left(\mathord{\text{Ne}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma torusEval_rootProd_noncompact_comp (hw : ε ∘ w = ε) x : torusEval (x ∘ w) (l.rootProd Ne) =
  torusEval x (l.rootProd Ne)
```

## `alternant_coeff_of_isKDominant`

**Lemma**

For any parameter of type $\mathord{\text{IsKDominant}}\left(\varepsilon, -l, \nu\right)$ $h$, parameter of type $\mathord{\text{IsKDominant}}\left(\varepsilon, -l, \mathord{\text{ν'}}\right)$ $h'$, $\mathord{\text{alternant}}\left(\varepsilon, \nu + \mathord{\text{l.lowerCount}}\left(\mathord{\text{Eq}}\right)\right).1\left(\mathord{\text{ν'}} + \mathord{\text{l.lowerCount}}\left(\mathord{\text{Eq}}\right)\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{ν'}} = \nu, 1, 0\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsKDominant}}\left(\varepsilon, -l, \nu\right),\; h' : \mathord{\text{IsKDominant}}\left(\varepsilon, -l, \mathord{\text{ν'}}\right), \\
\mathord{\text{alternant}}\left(\varepsilon, \nu + \mathord{\text{l.lowerCount}}\left(\mathord{\text{Eq}}\right)\right).1\left(\mathord{\text{ν'}} + \mathord{\text{l.lowerCount}}\left(\mathord{\text{Eq}}\right)\right) = \mathord{\text{ite}}\left(\mathord{\text{ν'}} = \nu, 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma alternant_coeff_of_isKDominant (h : IsKDominant ε (-l) ν) (h' : IsKDominant ε (-l) ν') :
    (alternant ε (ν + l.lowerCount Eq)).1 (ν' + l.lowerCount Eq) = ite (ν' = ν) 1 0
```

## `exists_sign_isKDominant`

**Lemma**

For any parameter $\gamma$, There exists parameter $\mathord{\text{ᵉ}}$, integer $s$, parameter $\nu$ such that $\mathord{\text{IsKDominant}}\left(\varepsilon, -l, \nu\right)$ holds and (For any parameter $t$, if $\mathord{\text{IsWeylAntisymm}}\left(\varepsilon, t\right)$ holds, then $t\left(\gamma\right)$ equals $s \cdot t\left(\nu + \mathord{\text{l.lowerCount}}\left(\mathord{\text{Eq}}\right)\right)$).

$$
\begin{gathered}
\forall\, \gamma, \\
\exists\, \mathord{\text{ᵉ}},\;s\in \mathbb{Z},\;\nu,\quad \mathord{\text{IsKDominant}}\left(\varepsilon, -l, \nu\right) \land \left(\forall\, t,\quad \mathord{\text{IsWeylAntisymm}}\left(\varepsilon, t\right) \Longrightarrow t\left(\gamma\right) = s \cdot t\left(\nu + \mathord{\text{l.lowerCount}}\left(\mathord{\text{Eq}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma exists_sign_isKDominant γ : ∃ᵉ (s : ℤ) (ν), IsKDominant ε (-l) ν ∧
    ∀ t, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq)
```

## Lean context

```lean
noncomputable section

namespace Orbital

open Matrix Finset Int AddMonoidAlgebra UnitAddTorus AddCircle Equiv Function HCParam

variable {n} [Fintype.{0} n] (ε : n → ℤˣ) (l : n → ℤ)

variable {ε} (l : HCParam ε) (r) [DecidableRel r] {ν ν'} {P Q : ℂ[n → ℤ]} (w : Perm n)

attribute [local simp low] lift_apply' Finsupp.sum funext_iff torusEval IsKDominant IsWeylAntisymm
  mFourier rootProd toCircle_zsmul
  oppositePairs Finsupp.linearCombination sum_ite Matrix.mul_apply diagonal

variable {l w} (hl : l.Injective) (x)

include hl
```
