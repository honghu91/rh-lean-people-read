# Mathematical notes on `ModularDataDecay.lean`

Source file `src/Lib/Weil/DualPair/ModularDataDecay.lean`

Declarations identified: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: Operator norm of block diagonal matrices; block embeddings are proper maps. Rapid decay
> of theta kernels for data mod m supported on full-rank matrices.

## `norm_fromBlocks`

**Lemma**

For any parameter $x$, $b$, $\left\lVert \mathord{@}\mathord{\text{fromBlocks}}\left(n, m, n, m, \mathbb{C}, x, 0, 0, b\right) \right\rVert$ equals $\left\lVert x \right\rVert \sqcup \left\lVert b \right\rVert$.

$$
\begin{gathered}
\forall\, x, b, \\
\left\lVert \mathord{@}\mathord{\text{fromBlocks}}\left(n, m, n, m, \mathbb{C}, x, 0, 0, b\right) \right\rVert = \left\lVert x \right\rVert \sqcup \left\lVert b \right\rVert
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
@[simp] lemma norm_fromBlocks x b : ‖@fromBlocks n m n m ℂ x 0 0 b‖ = ‖x‖ ⊔ ‖b‖
```

## `isProperMap_inl`

**Lemma**

$\mathord{\text{IsProperMap}}\left(\mathord{\text{U.inl}}\left(\varepsilon, \mathord{\text{ε'}}\right)\right)$ holds.

$$
\mathord{\text{IsProperMap}}\left(\mathord{\text{U.inl}}\left(\varepsilon, \mathord{\text{ε'}}\right)\right)
$$

**Lean declaration (line 16)**

```lean
@[fun_prop] lemma isProperMap_inl : IsProperMap (U.inl ε ε')
```

## `modulusResidue`

> For a place w dividing 𝔪, the reduction map from O_E/𝔪 to the residue field at w.

**Definition**

Given parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter $w$, $w$ belongs to $\mathord{\text{𝔪.places}}$ (denoted by $h$), define $\mathord{\text{modulusResidue}}\left(\mathord{\text{𝔪}}, w, h\right)$ as $\mathord{\text{Ideal.Quotient.lift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\text{algebraMap\_ResField\_eq\_zero.2}} \circ \mathord{@}h\left(\mathord{\cdot}\right)\right)\right)$ with values of type $\mathord{\text{𝔪.ResRing}} \mathbin{\text{→+*}} \mathord{\text{ResField}}\left(w\right)$.

$$
\mathord{\text{modulusResidue}}\left(\mathord{\text{𝔪}}, w, h\right) = \mathord{\text{Ideal.Quotient.lift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\text{algebraMap\_ResField\_eq\_zero.2}} \circ \mathord{@}h\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 25)**

```lean
noncomputable def modulusResidue (𝔪 : Modulus E) {w} (h : w ∈ 𝔪.places) :
    𝔪.ResRing →+* ResField w := Ideal.Quotient.lift _ _ (algebraMap_ResField_eq_zero.2 ∘ @h ·)
```

## `modulusResidue_reduction`

**Lemma**

For any parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter $w$, parameter $h$, $x$, $\mathord{\text{modulusResidue}}\left(\mathord{\text{𝔪}}, h, \mathord{\text{𝔪.reduction}}\left(x\right)\right)$ equals $\mathord{\text{reduceAt}}\left(w, x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔪}} : \mathord{\text{Modulus}}\left(E\right),\; w,\; h, x, \\
\mathord{\text{modulusResidue}}\left(\mathord{\text{𝔪}}, h, \mathord{\text{𝔪.reduction}}\left(x\right)\right) = \mathord{\text{reduceAt}}\left(w, x\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma modulusResidue_reduction (𝔪 : Modulus E) {w} h x :
  modulusResidue 𝔪 h (𝔪.reduction x) = reduceAt w x
```

## `isPrimitiveMatrix_of_liftFn_ne_zero`

> Suppose Ψ(y) ≠ 0 forces the matrix of entries of y arranged by e to have a left inverse
> modulo 𝔪. Then wherever the adelic lift of Ψ is nonzero, the matrix so arranged is primitive
> over O_w at each w dividing 𝔪.

**Lemma**

For any parameter $\iota$, $\Psi$, parameter of type $\mathord{\text{Matrix}}\left(n', n, \iota\right)$ $e$, parameter of type $\forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{HasLeftInv}}\left(\mathord{\text{e.map}}\left(y\right)\right)$ $l$, parameter $w$, $x$, assuming $w$ belongs to $\mathord{\text{𝔪.places}}$ (denoted by $o$) and $\mathord{\text{𝔪.liftFn}}\left(\Psi, x\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{LocInt}}\left(w\right).1, \mathord{\text{e.map}}\left(x\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota, \Psi,\; e : \mathord{\text{Matrix}}\left(n', n, \iota\right),\; l : \forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{HasLeftInv}}\left(\mathord{\text{e.map}}\left(y\right)\right),\; w, x,\; o : w \in \mathord{\text{𝔪.places}},\; h : \mathord{\text{𝔪.liftFn}}\left(\Psi, x\right) \ne 0, \\
\mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{LocInt}}\left(w\right).1, \mathord{\text{e.map}}\left(x\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma isPrimitiveMatrix_of_liftFn_ne_zero {ι Ψ} (e : Matrix n' n ι) (l : ∀ y, Ψ y ≠ 0 →
  HasLeftInv (e.map y)) ⦃w x⦄ (o : w ∈ 𝔪.places) (h : 𝔪.liftFn Ψ x ≠ 0) :
  IsPrimitiveMatrix (LocInt w).1 ((e.map x).map (evalAt w))
```

## `Space.height_sum_le`

**Lemma**

For any parameter $g$, $h$, $\mathord{\text{S.sum}}\left(T\right).\mathord{\text{height}}\left(\mathord{\text{.sum}}\left(\left(g, h\right)\right)\right)$ is less than or equal to $\mathord{\text{S.height}}\left(g\right) \cdot \mathord{\text{T.height}}\left(h\right)$.

$$
\begin{gathered}
\forall\, g, h, \\
\mathord{\text{S.sum}}\left(T\right).\mathord{\text{height}}\left(\mathord{\text{.sum}}\left(\left(g, h\right)\right)\right) \le \mathord{\text{S.height}}\left(g\right) \cdot \mathord{\text{T.height}}\left(h\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma Space.height_sum_le g h : (S.sum T).height (.sum (g, h)) ≤ S.height g * T.height h
```

## `modDatum_eq_sum`

**Lemma**

For any parameter $\Psi$, $v$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right)$ equals $\sum_{x} \Psi\left(x\right) \cdot \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \mathord{\text{Pi.single}}\left(x, 1\right), v\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \Psi, v, \\
\mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right) = \sum_{x} \Psi\left(x\right) \cdot \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \mathord{\text{Pi.single}}\left(x, 1\right), v\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma modDatum_eq_sum [WeilData E] Ψ v : modDatum S T 𝔪 Ψ v = ∑ x,
  Ψ x • modDatum S T 𝔪 (Pi.single x 1) v
```

## `pairTheta_modDatum_decay`

> Let 𝔪 ≠ (1), Ψ be supported on left invertible matrices mod 𝔪, and θ the kernel of v ⊗ Ψ.
> For each M there are B, N, C with |θ(g,h)| ht(g)^M ≤ C mom_N(v) ht(h)^B for all g, h and all
> v with finite N-th moment.

**Lemma**

For any parameter $a$, $b$, parameter $\Psi$, parameter of type $\mathord{\text{Nonempty}}\left(\mathord{\text{𝔪.places}}\right)$ $o$, parameter $M$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $\mathord{\text{support}}\left(\Psi\right)$ is contained in $\left\{ y \;\middle|\; \mathord{\text{HasLeftInv}}\left(y\right) \right\}$ (denoted by $h$), There exists parameter $B$, $N$, $C$ such that For any parameter $v$, $h$, $g$, if $\mathord{\text{weightedNorm}}\left(N, v\right)$ does not equal $\top$, then $\left\lVert \mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right), \left(g, h\right)\right) \right\rVert \cdot \mathord{\text{S.height}}\left(g\right)^{M}$ is less than or equal to $C \cdot \mathord{\text{weightedNorm}}\left(N, v\right).\mathord{\text{toReal}} \cdot \mathord{\text{T.height}}\left(h\right)^{B}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; a, b,\; \Psi,\; o : \mathord{\text{Nonempty}}\left(\mathord{\text{𝔪.places}}\right),\; h : \mathord{\text{support}}\left(\Psi\right) \subseteq \left\{ y \;\middle|\; \mathord{\text{HasLeftInv}}\left(y\right) \right\},\; M, \\
\exists\, B, N, C,\quad \forall\, v, h, g,\quad \mathord{\text{weightedNorm}}\left(N, v\right) \ne \top \Longrightarrow \left\lVert \mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right), \left(g, h\right)\right) \right\rVert \cdot \mathord{\text{S.height}}\left(g\right)^{M} \le C \cdot \mathord{\text{weightedNorm}}\left(N, v\right).\mathord{\text{toReal}} \cdot \mathord{\text{T.height}}\left(h\right)^{B}
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma pairTheta_modDatum_decay [WeilData E] a b {Ψ} (o : Nonempty 𝔪.places) (h :
  support Ψ ⊆ {y | HasLeftInv y}) M : ∃ B N C, ∀ v h g, weightedNorm N v ≠ ⊤ → ‖pairTheta S T a b
  (modDatum S T 𝔪 Ψ v) (g, h)‖ * S.height g ^ M ≤ C * (weightedNorm N v).toReal * T.height h ^
  B
```

## Lean context

```lean
open Matrix Norms.L2Operator Function IsLocalRing Space

variable {n m : Type _} [Fintype n] [Fintype m] {ε : n → _} {ε' : m → _}

section

variable {E n n' : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {𝔪 : Modulus E}

end

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
```
