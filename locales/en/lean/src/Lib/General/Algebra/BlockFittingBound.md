# Mathematical notes on `BlockFittingBound.lean`

Source file `src/Lib/General/Algebra/BlockFittingBound.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Fitting ideal bounded by a length over a DVR, through a matrix algebra quotient.

## `exists_rows_addVal_det_le`

> Let ψ: A → M_d(O) be onto, N ⊆ A^ι an A-submodule, p ≠ 0, b < v(p). If the w in ((O/p)^d)^ι
> killed by N through ψ lie in a submodule of length ≤ b, some square matrix B with rows in N
> has v(det ψ(B)) ≤ b.

**Lemma**

For any type $O$, $\iota$, $A$, $d$, parameter of type $A \mathbin{\text{→ₐ}_{O}} \mathord{\text{Matrix}}\left(d, d, O\right)$ $\psi$, parameter of type $\Uparrow \psi.\mathord{\text{Surjective}}$ $\mathord{\text{hψ}}$, parameter of type $\mathord{\text{Submodule}}\left(A, \mathord{\text{\_}}\right)$ $N$, parameter $p$, parameter $b$, parameter of type $\mathord{\text{Submodule}}\left(O, \iota \to d \to \mathord{\text{QuotSpan}}\left(p\right)\right)$ $Z$, assuming $O$ is a commutative ring and an instance of $\mathord{\text{DVR}}\left(O\right)$ is available and $\iota$ is a finite type and $A$ is a ring and an instance of $\mathord{\text{Algebra}}\left(O, A\right)$ is available and $d$ is a finite type and $p$ does not equal $0$ (denoted by $\mathord{\text{hp}}$) and $b$ is less than $\mathord{\text{addVal}}\left(O, p\right)$ (denoted by $\mathord{\text{hb}}$) and $\mathord{\text{length}}\left(O, Z\right)$ is less than or equal to $b$ (denoted by $\mathord{\text{hZ}}$) and For any parameter $w$, if (For any parameter $t$, if $t$ belongs to $N$, then $\sum_{j} \psi\left(t\left(j\right)\right) \cdot w\left(j\right)$ equals $0$), then $w$ belongs to $Z$ (denoted by $h$), There exists parameter of type $\mathord{\text{Matrix}}\,\ldots$ $B$ such that (For any parameter $i$, $B\left(i\right)$ belongs to $N$) and $\mathord{\text{addVal}}\left(O, \mathord{\text{comp}}\,\ldots\left(\mathord{\text{B.map}}\left(\psi\right)\right).\mathord{\text{det}}\right)$ is less than or equal to $b$.

$$
\begin{gathered}
\forall\, O, \iota, A, d : \mathord{\text{Type}},\; \left[\mathord{\text{CommRing}}\left(O\right)\right],\; \left[\mathord{\text{DVR}}\left(O\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \left[\mathord{\text{Ring}}\left(A\right)\right],\; \left[\mathord{\text{Algebra}}\left(O, A\right)\right],\; \left[\mathord{\text{Fintype}}\left(d\right)\right],\; \psi : A \mathbin{\text{→ₐ}_{O}} \mathord{\text{Matrix}}\left(d, d, O\right),\; \mathord{\text{hψ}} : \Uparrow \psi.\mathord{\text{Surjective}},\; N : \mathord{\text{Submodule}}\left(A, \mathord{\text{\_}}\right),\; p,\; \mathord{\text{hp}} : p \ne 0,\; b,\; \mathord{\text{hb}} : b < \mathord{\text{addVal}}\left(O, p\right),\; Z : \mathord{\text{Submodule}}\left(O, \iota \to d \to \mathord{\text{QuotSpan}}\left(p\right)\right),\; \mathord{\text{hZ}} : \mathord{\text{length}}\left(O, Z\right) \le b,\; h : \forall\, w,\quad \left(\forall\, t,\quad t \in N \Longrightarrow \sum_{j} \psi\left(t\left(j\right)\right) \cdot w\left(j\right) = 0\right) \Longrightarrow w \in Z, \\
\exists\, B : \mathord{\text{Matrix}}\,\ldots,\quad \left(\forall\, i,\quad B\left(i\right) \in N\right) \land \mathord{\text{addVal}}\left(O, \mathord{\text{comp}}\,\ldots\left(\mathord{\text{B.map}}\left(\psi\right)\right).\mathord{\text{det}}\right) \le b
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [DVR O] [Fintype ι] [Ring A]
  [Algebra O A] [Fintype d] (ψ : A →ₐ[O] Matrix d d O) (hψ : (⇑ψ).Surjective)
  (N : Submodule A _) {p} (hp : p ≠ 0) {b} (hb : b < addVal O p) {Z : Submodule O (ι → d →
  QuotSpan p)} (hZ : length O Z ≤ b) (h : ∀ w, (∀ t ∈ N, ∑ j, ψ (t j) • w j = 0) → w ∈ Z) : ∃ B :
  Matrix .., (∀ i, B i ∈ N) ∧ addVal O ((comp ..) (B.map ψ)).det ≤ b
```

## Lean context

```lean
open IsDiscreteValuationRing Matrix Module Submodule Fintype Ideal LinearMap
```
