# Mathematical notes on `SortedExponents.lean`

Source file `src/Lib/LocalGL/Iwahori/SortedExponents.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
> (known result; see Lib.LocalGL.Tadic.ChainLemma).
> 
> This file: Exchanging and sorting the θ_i(ϖ) of exponents (`torusChar` θ, l); eigenvectors
> give exponents in unitary
> representations.

## `IsExponent.exists_sorted`

> Let I₁ fix x, diagonal units act on x by τ, and each permutation preserving the coordinates
> τ_i of τ act on x by a scalar. An exponent (θ, l) with l(x) ≠ 0 gives a permutation σ and an
> exponent (θ∘σ, l') with l'(σ⁻¹x) ≠ 0 and |θ_{σ(i)}(ϖ)| non-increasing, ϖ a uniformiser.

**Lemma**

For any parameter of type $\mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta\right), l\right)$ $\mathord{\text{hl}}$, assuming $l\left(x\right)$ does not equal $0$ (denoted by $\mathord{\text{h0}}$), There exists parameter of type $\mathord{\text{Perm}}\left(\mathord{\text{\_}}\right)$ $\sigma$ such that (There exists parameter $l$ such that $\mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta \circ \sigma\right), l\right)$ holds and $l\left(\rho\left(\mathord{\text{permGL}}\left(\sigma^{-1}\right), x\right)\right)$ does not equal $0$) and $\mathord{\text{Antitone}}\left(\left(\left(\left\lVert \theta\left(\mathord{\cdot}, \mathord{\text{ϖ}}\right) \mathbin{|\!>} \mathord{\text{.1}} \right\rVert\right) \circ \sigma\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : \mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta\right), l\right),\; \mathord{\text{h0}} : l\left(x\right) \ne 0, \\
\exists\, \sigma : \mathord{\text{Perm}}\left(\mathord{\text{\_}}\right),\quad \left(\exists\, l,\quad \mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta \circ \sigma\right), l\right) \land l\left(\rho\left(\mathord{\text{permGL}}\left(\sigma^{-1}\right), x\right)\right) \ne 0\right) \land \mathord{\text{Antitone}}\left(\left(\left(\left\lVert \theta\left(\mathord{\cdot}, \mathord{\text{ϖ}}\right) \mathbin{|\!>} \mathord{\text{.1}} \right\rVert\right) \circ \sigma\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma IsExponent.exists_sorted (hl : IsExponent ρ (torusChar θ) l) (h0 : l x ≠ 0) : ∃ σ : Perm _,
  (∃ l, IsExponent ρ (torusChar (θ ∘ σ)) l ∧ l (ρ (permGL σ⁻¹) x) ≠ 0) ∧ Antitone ((‖θ · ϖ |>.1‖) ∘
  σ)
```

## `IsIwahoriEigen.exists_isExponent`

> Let ρ be smooth with invariant scalar product B, the span V_x of translates of x having
> finite-dimensional I₁-invariants. If V_x contains a ξ-eigenvector of the U_t, then (ξ,
> B(w,·)) is an exponent for some w ∈ V_x with B(w,w) ≠ 0.

**Lemma**

For any parameter of type $\mathord{\text{IsUnitary}}\left(\mathord{\text{ρ.ρ}}, B\right)$ $\mathord{\text{hB}}$, parameter $\xi$, $y$, parameter of type $\mathord{\text{IsIwahoriEigen}}\left(\rho, \xi, y\right)$ $H$, assuming $y$ belongs to $\mathord{\text{cyclicSpan}}\left(\mathord{\text{ρ.ρ}}, x\right)$ (denoted by $\mathord{\text{hy}}$), There exists parameter $w$ such that $w$ belongs to $\mathord{\text{cyclicSpan}}\left(\mathord{\text{ρ.ρ}}, x\right)$ and ($B\left(w, w\right)$ does not equal $0$ and $\mathord{\text{IsExponent}}\left(\rho, \xi, B\left(w\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{hB}} : \mathord{\text{IsUnitary}}\left(\mathord{\text{ρ.ρ}}, B\right),\; \xi, y,\; H : \mathord{\text{IsIwahoriEigen}}\left(\rho, \xi, y\right),\; \mathord{\text{hy}} : y \in \mathord{\text{cyclicSpan}}\left(\mathord{\text{ρ.ρ}}, x\right), \\
\exists\, w,\quad w \in \mathord{\text{cyclicSpan}}\left(\mathord{\text{ρ.ρ}}, x\right) \land B\left(w, w\right) \ne 0 \land \mathord{\text{IsExponent}}\left(\rho, \xi, B\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma IsIwahoriEigen.exists_isExponent (hB : IsUnitary ρ.ρ B) {ξ y} (H : IsIwahoriEigen ρ ξ y) (hy : y ∈ cyclicSpan ρ.ρ x) :
    ∃ w ∈ cyclicSpan ρ.ρ x, B w w ≠ 0 ∧ IsExponent ρ ξ (B w)
```

## `exists_sorted_of_type`

> Let ρ be unitary, x ≠ 0 and τ as in `IsExponent.exists_sorted`, V_x the span of the
> translates of x, with finite-dimensional I₁-fixed part. Some exponent (θ, l) has l(x) ≠ 0
> and θ_i = τ_i on units, and V_x holds an eigenvector for θ∘σ with |θ_{σ(i)}(ϖ)|
> non-increasing.

**Lemma**

assuming $x$ does not equal $0$ (denoted by $\mathord{\text{h0}}$), There exists parameter $\theta$ such that (There exists parameter $l$ such that $\mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta\right), l\right)$ holds and $l\left(x\right)$ does not equal $0$) and ((For any parameter $i$, $\varepsilon$, if $v\left(\mathord{\text{ε.1}}\right)$ equals $1$, then $\theta\left(i, \varepsilon\right)$ equals $\tau\left(\mathord{\text{mulSingle}}\left(i, \varepsilon\right)\right)$) and (There exists parameter of type $\mathord{\text{Perm}}\left(\mathord{\text{\_}}\right)$ $\sigma$ such that $\mathord{\text{Antitone}}\left(\left(\left(\left\lVert \theta\left(\mathord{\cdot}, \mathord{\text{ϖ}}\right) \mathbin{|\!>} \mathord{\text{.1}} \right\rVert\right) \circ \sigma\right)\right)$ holds and (There exists parameter $y$ such that $y$ belongs to $\mathord{\text{cyclicSpan}}\left(\mathord{\text{ρ.ρ}}, x\right)$ and $\mathord{\text{IsIwahoriEigen}}\left(\rho, \mathord{\text{torusChar}}\left(\theta \circ \sigma\right), y\right)$ holds))).

$$
\begin{gathered}
\forall\, \mathord{\text{h0}} : x \ne 0, \\
\exists\, \theta,\quad \left(\exists\, l,\quad \mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta\right), l\right) \land l\left(x\right) \ne 0\right) \land \left(\forall\, i, \varepsilon,\quad v\left(\mathord{\text{ε.1}}\right) = 1 \Longrightarrow \theta\left(i, \varepsilon\right) = \tau\left(\mathord{\text{mulSingle}}\left(i, \varepsilon\right)\right)\right) \land \left(\exists\, \sigma : \mathord{\text{Perm}}\left(\mathord{\text{\_}}\right),\quad \mathord{\text{Antitone}}\left(\left(\left(\left\lVert \theta\left(\mathord{\cdot}, \mathord{\text{ϖ}}\right) \mathbin{|\!>} \mathord{\text{.1}} \right\rVert\right) \circ \sigma\right)\right) \land \left(\exists\, y,\quad y \in \mathord{\text{cyclicSpan}}\left(\mathord{\text{ρ.ρ}}, x\right) \land \mathord{\text{IsIwahoriEigen}}\left(\rho, \mathord{\text{torusChar}}\left(\theta \circ \sigma\right), y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma exists_sorted_of_type (h0 : x ≠ 0) : ∃ θ, (∃ l, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
  (∀ i ε, v ε.1 = 1 → θ i ε = τ (mulSingle i ε)) ∧ ∃ σ : Perm _, Antitone ((‖θ · ϖ |>.1‖) ∘ σ) ∧
  ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y
```

## Lean context

```lean
open Module ComplexOrder Equiv Matrix Pi Submodule Units Valued WithZero Filter.Germ
  Submonoid.LocalizationMap

attribute [-simp] Fin.val_rev map_pow

attribute [local simp] LinearMap.domRestrict₁₂_apply Monotone mulSingle_apply mulSingle_comp_equiv
  diagGL_mem_intGL normAbsChar transvectionGL_mem_proIwahori

variable {F : Type*} [Field F] [Valued F _] [CompactSpace 𝒪[F]] {N} {ρ : Rep ℂ (GL (Fin N) F)}
  [IsSmoothRep ρ.ρ] {ϖ : Fˣ} {θ l x} {τ : _ → ℂ} (hϖ : v ϖ.1 = exp (-1)) (hx : x ∈ levelSpace ρ.ρ
  proIwahori) (hτ : ∀ t, diagGL t ∈ intGL _ 𝒪[F] → ρ (diagGL t) x = τ t • x) (hP : ∀ σ,
  (∀ i ε, v ε.1 = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) → ∃ c : ℂ, ρ (permGL σ) x = c • x)

attribute [-simp] WithZero.inv_exp

attribute [local simp] WithZero.exp_neg

include hϖ hx hτ hP in

variable {B} (hB :
  IsUnitary ρ.ρ B) [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))]

include hϖ hx hτ hP hB in
```
