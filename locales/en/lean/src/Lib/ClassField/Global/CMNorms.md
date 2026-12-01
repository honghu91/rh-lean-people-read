# Mathematical notes on `CMNorms.lean`

Source file `src/Lib/ClassField/Global/CMNorms.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
> (known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).
> 
> This file: Class field theory of a CM extension: real ideles modulo norms, signs, splitting
> character.

## `finAdeleIncl_adeleNorm_eq_mul_star`

**Lemma**

For any parameter $y$, $\mathord{\text{finAdeleIncl}}\left(\mathord{\text{maximalRealSubfield}}\left(L\right), L, \mathord{\text{adeleNorm}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, y\right)\right)$ equals $y \cdot \mathord{\text{star}}\left(y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{finAdeleIncl}}\left(\mathord{\text{maximalRealSubfield}}\left(L\right), L, \mathord{\text{adeleNorm}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, y\right)\right) = y \cdot \mathord{\text{star}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
@[local simp] lemma finAdeleIncl_adeleNorm_eq_mul_star : ∀ y, finAdeleIncl (maximalRealSubfield L) L
  (adeleNorm _ _ y) = y * star y
```

## `bijective_cmType_restrict`

**Lemma**

$\left(\Phi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.comp}}\left(\mathord{\text{maximalRealSubfield}}\left(L\right).\mathord{\text{subtype}}\right)\right).\mathord{\text{Bijective}}$ holds.

$$
\left(\Phi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.comp}}\left(\mathord{\text{maximalRealSubfield}}\left(L\right).\mathord{\text{subtype}}\right)\right).\mathord{\text{Bijective}}
$$

**Lean declaration (line 28)**

```lean
lemma bijective_cmType_restrict : (Φ · |>.comp (maximalRealSubfield L).subtype).Bijective
```

## `exists_eq_principalIdele_mul_norm`

> L CM. A conjugation-invariant finite idele t is x z z̄, x ∈ L^×, with any signs of product 1
> if t = 1. For real a ∈ L^×, a z z̄ = 1 forces ∏Φ_w(a) > 0. A splitting character is −1 on
> the uniformiser at every w = w̄.

**Lemma**

(For any parameter $t$, if $\mathord{\text{star}}\left(\mathord{\text{t.1}}\right)$ equals $\uparrow t$, then For any parameter of type $\mathord{\text{InfinitePlace}}\left(L\right) \to \mathord{\text{ℤˣ}}$ $s$, if $\prod_{w} s\left(w\right)$ equals $1$, then There exists parameter $x$, $z$ such that (if $t$ equals $1$, then For any parameter $\varphi$, $0$ is less than $s\left(\mathord{\text{mk}}\left(\varphi\right)\right) \cdot \varphi\left(\mathord{\text{x.1}}\right)$) and $t$ equals $\mathord{\text{principalIdele}}\left(x\right) \cdot \left(z \cdot \mathord{\text{star}}\left(z\right)\right)$) and ((For any parameter $a$, $z$, if $\mathord{\text{star}}\left(\mathord{\text{a.1}}\right)$ equals $\uparrow a$ and $\mathord{\text{principalIdele}}\left(\left(a : \mathord{\text{Lˣ}}\right)\right) \cdot \left(z \cdot \mathord{\text{star}}\left(z\right)\right)$ equals $1$, then $0$ is less than $\prod_{w} \Phi\left(w, \mathord{\text{a.1}}\right)$) and (For any parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $w$, assuming an instance of $\mathord{\text{SplittingChar}}\left(L\right)$ is available, if $\mathord{\text{star}}\left(w\right)$ equals $w$, then $\mathord{\text{υ.atUnif}}\left(w\right)$ equals $-1$)).

$$
\left(\forall\, t,\quad \mathord{\text{star}}\left(\mathord{\text{t.1}}\right) = \uparrow t \Longrightarrow \left(\forall\, s : \mathord{\text{InfinitePlace}}\left(L\right) \to \mathord{\text{ℤˣ}},\quad \prod_{w} s\left(w\right) = 1 \Longrightarrow \left(\exists\, x, z,\quad \left(t = 1 \Longrightarrow \left(\forall\, \varphi,\quad 0 < s\left(\mathord{\text{mk}}\left(\varphi\right)\right) \cdot \varphi\left(\mathord{\text{x.1}}\right)\right)\right) \land t = \mathord{\text{principalIdele}}\left(x\right) \cdot \left(z \cdot \mathord{\text{star}}\left(z\right)\right)\right)\right)\right) \land \left(\forall\, a, z,\quad \mathord{\text{star}}\left(\mathord{\text{a.1}}\right) = \uparrow a \Longrightarrow \mathord{\text{principalIdele}}\left(\left(a : \mathord{\text{Lˣ}}\right)\right) \cdot \left(z \cdot \mathord{\text{star}}\left(z\right)\right) = 1 \Longrightarrow 0 < \prod_{w} \Phi\left(w, \mathord{\text{a.1}}\right)\right) \land \left(\forall\, \left[\mathord{\text{SplittingChar}}\left(L\right)\right],\;w : \mathord{\text{FinPlace}}\left(L\right),\quad \mathord{\text{star}}\left(w\right) = w \Longrightarrow \mathord{\text{υ.atUnif}}\left(w\right) = -1\right)
$$

**Lean declaration (line 35)**

```lean
lemma exists_eq_principalIdele_mul_norm : (∀ {t}, star t.1 = ↑t → ∀ s : InfinitePlace L → ℤˣ, ∏ w,
  s w = 1 → ∃ x z, (t = 1 → ∀ φ, 0 < s (mk φ) * φ x.1) ∧ t = principalIdele x * (z * star z)) ∧
  (∀ a z, star a.1 = ↑a → principalIdele (a : Lˣ) * (z * star z) = 1 → 0 < ∏ w, Φ w a.1) ∧
  ∀ [SplittingChar L] (w : FinPlace L), star w = w → υ.atUnif w = -1
```

## Lean context

```lean
open NumberField InfinitePlace Classical Complex ComplexOrder Finset QZChar IsCMField IsTotallyReal
  SplittingChar Units Algebra FinPlace Function

section

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

end

attribute [local simp] finAdeleIncl_adeleNorm_eq_mul_star

variable {L : Type} [Field L] [CMType L]
```
