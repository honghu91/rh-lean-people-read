# Mathematical notes on `GroupRingOperators.lean`

Source file `src/Lib/Shimura/HeckeTower/GroupRingOperators.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hecke algebra of a pair and its action by correspondences on the base of a tower (known
> result; see Lib.Shimura.HeckeTower.WildType).
> 
> This file: spans in the group ring k[G]; elements sending K-fixed vectors to eigenvectors.

## `spanOn`

> The submodule of the group ring k[G] spanned by the elements of the subset D.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 17)**

```lean
def spanOn D := span k (of k G '' D)
```

## `asAlgebraHom_eq_sum_support`

> For a representation π of G on a k-module W, an element a = ∑ a_g [g] of the group ring k[G]
> acts as ∑ a_g π(g), summed over the support of a.

**Lemma**

For any parameter of type $\mathord{\text{Representation}}\left(k, G, W\right)$ $\pi$, $\mathord{\text{π.asAlgebraHom}}\left(a\right)$ equals $\sum_{g \in \mathord{\text{a.coeff.support}}} \mathord{\text{a.coeff}}\left(g\right) \cdot \pi\left(g\right)$.

$$
\begin{gathered}
\forall\, \pi : \mathord{\text{Representation}}\left(k, G, W\right), \\
\mathord{\text{π.asAlgebraHom}}\left(a\right) = \sum_{g \in \mathord{\text{a.coeff.support}}} \mathord{\text{a.coeff}}\left(g\right) \cdot \pi\left(g\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma asAlgebraHom_eq_sum_support (π : Representation k G W) :
    π.asAlgebraHom a = ∑ g ∈ a.coeff.support, a.coeff g • π g
```

## `cosetFn`

> For a = ∑ a_g [g] in k[G], the finitely supported function on G ⧸ K whose value at a coset
> is the sum of the a_g over g in it.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 28)**

```lean
@[local simp] def cosetFn a := ((ofMulAction k G (G ⧸ K)).asAlgebraHom a (.single ⟦1⟧ 1)).coeff
```

## `fixedToEigen`

> The a in k[G] that, in every representation π, send K-fixed vectors to χ-eigenvectors of the
> subgroup J of H acting by π∘ι; by default J = ι⁻¹(K), χ = 1.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 32)**

```lean
def fixedToEigen {H} [Group H] (ι : H →* G) (J := K.comap ι) (χ : J →* k := 1) : Submodule k
  k[G] := by use! {a | ∀ ⦃W⦄ [AddCommGroup.{0} W] [Module k W] ⦃π⦄ ⦃v : W⦄, v ∈ levelSpace π K →
  π.asAlgebraHom a v ∈ levelSpace (π.comp ι) J χ} <;> simp_all [smul_smul, mul_comm]
```

## `Model.cosetSum`

> For ψ from G/K to a k-module W, the linear map sending a = ∑ a_g [g] in k[G] to ∑ a_g ψ(gK).

**Definition**

Given parameter of type $\mathord{\text{\_}} \to W$ $\psi$, parameter $a$, define $\mathord{\text{Model.cosetSum}}\left(\psi, a\right)$ as $\mathord{\text{cosetFn}}\left(K, a\right).\mathord{\text{linearCombination}}\left(k, \psi\right)$.

$$
\mathord{\text{Model.cosetSum}}\left(\psi, a\right) = \mathord{\text{cosetFn}}\left(K, a\right).\mathord{\text{linearCombination}}\left(k, \psi\right)
$$

**Lean declaration (line 39)**

```lean
def Model.cosetSum (ψ : _ → W) a := (cosetFn K a).linearCombination k ψ
```

## `single_one_mem_levelSpace`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 41)**

```lean
lemma single_one_mem_levelSpace : .single (mk 1) 1 ∈ levelSpace (ofMulAction k G (G ⧸ K)) K :=
  (by simp [← mk_mul_of_mem 1 ·.2])
```

## `spanOn.exists_mem_of_cosetFn_ne_zero`

**Lemma**

For any parameter $q$, if $\mathord{\text{\_root\_.cosetFn}}\left(K, a, q\right)$ does not equal $0$, then There exists parameter $d$ such that $d$ belongs to $D$ and $d$ equals $q$.

$$
\begin{gathered}
\forall\, q, \\
\mathord{\text{\_root\_.cosetFn}}\left(K, a, q\right) \ne 0\;\Longrightarrow \\
\exists\, d,\quad d \in D \land d = q
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma spanOn.exists_mem_of_cosetFn_ne_zero {q} : _root_.cosetFn K a q ≠ 0 → ∃ d ∈ D, d = q
```

## `spanOn.mul`

**Lemma**

assuming $b$ belongs to $\mathord{\text{spanOn}}\left(k, D'\right)$ (denoted by $h'$) and For any parameter $g$, if $g$ belongs to $D$, then For any parameter $g'$, if $g'$ belongs to $D'$, then $g \cdot g'$ belongs to $D''$ (denoted by $H$), $a \cdot b$ belongs to $\mathord{\text{spanOn}}\left(k, D''\right)$.

$$
\begin{gathered}
\forall\, h' : b \in \mathord{\text{spanOn}}\left(k, D'\right),\; H : \forall\, g,\quad g \in D \Longrightarrow \left(\forall\, g',\quad g' \in D' \Longrightarrow g \cdot g' \in D''\right), \\
a \cdot b \in \mathord{\text{spanOn}}\left(k, D''\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma spanOn.mul (h' : b ∈ spanOn k D') (H : ∀ g ∈ D, ∀ g' ∈ D', g * g' ∈ D'') : a * b ∈ spanOn k
  D''
```

## Lean context

```lean
noncomputable section

open MonoidAlgebra Submodule QuotientGroup Representation

variable {G} (k) [Group G] [CommRing k] (K : Subgroup G)

variable {k} {a b W} [AddCommGroup W] [Module k W]

variable {K} {D D' D'' : Set G} (h : a ∈ spanOn k D)

include h
```
