# Mathematical notes on `MaximalCompact.lean`

Source file `src/Lib/Adelic/Witt/MaximalCompact.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
> (known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).
> 
> This file: Block embedding of U(Y) into U(Y ⊕ Y'). Maximal compact subgroup of the adelic unitary
> group and its compactness.

## `U.inl`

> The block embedding a ↦ diag(a, 1) of U(diag ε) into the unitary group of the concatenated
> signs (ε, η).

**Definition**

Given parameter $n$, $m$, $n$ is a finite type, $m$ is a finite type, parameter of type $n \to \mathord{\text{\_}}$ $\varepsilon$, parameter of type $m \to \mathord{\text{\_}}$ $\eta$, define $\mathord{\text{U.inl}}\left(n, m, \varepsilon, \eta\right)$ as $\mathord{\text{sum}}\left(\mathord{\text{signMatrix\_sum}}\left(\varepsilon, \eta\right)\right).\mathord{\text{comp}}\left(\mathord{\text{.inl}}\,\ldots\right)$.

$$
\mathord{\text{U.inl}}\left(n, m, \varepsilon, \eta\right) = \mathord{\text{sum}}\left(\mathord{\text{signMatrix\_sum}}\left(\varepsilon, \eta\right)\right).\mathord{\text{comp}}\left(\mathord{\text{.inl}}\,\ldots\right)
$$

**Lean declaration (line 14)**

```lean
@[simps! apply_coe_val] noncomputable def U.inl {n m} [Fintype n]
  [Fintype m] (ε : n → _) (η : m → _) := (sum (signMatrix_sum ε η)).comp (.inl ..)
```

## `maxCompact`

> The subgroup K_∞K₀ of G: elements that are unitary matrices at each infinite place and lie
> in GL_n(Ô) at the finite places.

**Definition**

define $\mathord{\text{maxCompact}}$ as $\mathord{\text{.prod}}\left(\mathord{\text{.pi}}\left(\mathord{\text{.univ}}, \mathord{\text{\_}} \mapsto \mathord{\text{maxCompactU}}\left(s\right)\right), \mathord{\text{Kf}}\,\ldots\right)$ with values of type $\mathord{\text{Subgroup}}\left(G\left(E, s\right)\right)$.

$$
\mathord{\text{maxCompact}} = \mathord{\text{.prod}}\left(\mathord{\text{.pi}}\left(\mathord{\text{.univ}}, \mathord{\text{\_}} \mapsto \mathord{\text{maxCompactU}}\left(s\right)\right), \mathord{\text{Kf}}\,\ldots\right)
$$

**Lean declaration (line 21)**

```lean
noncomputable def maxCompact : Subgroup (G E s) := .prod (.pi .univ fun _ ↦ maxCompactU s) (Kf ..)
```

## `isCompact_maxCompact`

**Lemma**

$\mathord{\text{IsCompact}}\left(\left(\mathord{\text{maxCompact}}\left(E, s\right) : \mathord{\text{Set}}\left(G\left(E, s\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\left(\mathord{\text{maxCompact}}\left(E, s\right) : \mathord{\text{Set}}\left(G\left(E, s\right)\right)\right)\right)
$$

**Lean declaration (line 25)**

```lean
lemma isCompact_maxCompact : IsCompact (maxCompact E s : Set (G E s))
```

## Lean context

```lean
variable (E) {n} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n] (s : n → ℤˣ)

variable {E s}
```
