# Mathematical notes on `ElementOfMatrix.lean`

Source file `src/Lib/General/LinearAlgebra/ElementOfMatrix.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: The element of an adelic unitary group with a given isometric matrix.

## `G.ofMat`

> The element of the adelic unitary group of signs s given by an adelic matrix m with m*εm =
> ε, ε the standard form.

**Definition**

Given parameter $m$, $h$, define $\mathord{\text{G.ofMat}}\left(m, h\right)$ as $\left(\mathord{\text{toUnitary.symm}}\left(\mathord{\text{U.of}}\left(\mathord{\text{isUnit\_stdForm}}, m, h\right)\right) : G\left(E, s\right)\right)$.

$$
\mathord{\text{G.ofMat}}\left(m, h\right) = \left(\mathord{\text{toUnitary.symm}}\left(\mathord{\text{U.of}}\left(\mathord{\text{isUnit\_stdForm}}, m, h\right)\right) : G\left(E, s\right)\right)
$$

**Lean declaration (line 15)**

```lean
noncomputable def G.ofMat m h := (toUnitary.symm (U.of isUnit_stdForm m h) : G E s)
```

## `G.mat_ofMat`

**Lemma**

For any parameter $m$, $h$, $\left(\mathord{\text{ofMat}}\left(m, h\right) : G\left(E, s\right)\right).\mathord{\text{mat}}$ equals $m$.

$$
\begin{gathered}
\forall\, m, h, \\
\left(\mathord{\text{ofMat}}\left(m, h\right) : G\left(E, s\right)\right).\mathord{\text{mat}} = m
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
@[simp] lemma G.mat_ofMat m h : (ofMat m h : G E s).mat = m
```

## Lean context

```lean
variable {E} [Field E] [NumberField E] [NumberField.IsCMField E] {n} [Fintype n] {s : n → _}
```
