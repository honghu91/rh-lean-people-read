# Mathematical notes on `MinorBasis.lean`

Source file `src/Lib/GLn/SchurModule/MinorBasis.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Standard basis theorem for Schur (dual Weyl) modules over any ring, with
> character. The module here consists of the polynomials on matrices semi-invariant under a triangular
> group, for several places at once. The basis is a set of products of minors built one row at a time,
> not the semistandard tableaux, and its character is Weyl's quotient of alternants. Source: De
> Concini, Eisenbud, Procesi, Young diagrams and determinantal varieties, Invent. Math. 56 (1980);
> Akin, Buchsbaum, Weyman, Schur functors and Schur complexes, Adv. Math. 44 (1982), II.2.16, II.4.11.
> 
> This file: Products of minors form a basis over every ring, with character identity.

## `PolyRep.exists_minorProduct_basis`

> For finitely many coloured rows and finitely many columns of colours τ and heights h, there
> is one family of minor products that, over every commutative ring R, is linearly independent
> and whose span contains the semi-invariant module of the corresponding weight.
> 
> Known result: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character.

**Lemma**

For any parameter $\Phi$, $J$, $m$, parameter $c$, $\tau$, $h$, assuming $m$ is a finite type and $J$ is a finite type, There exists type $\iota$, parameter of type $\mathord{\text{Fintype}}\left(\iota\right)$ $\mathord{\text{\_}}$, parameter of type $\iota \to \mathord{@}\mathord{\text{ColouredTableau}}\left(\Phi, J, m, c, \tau, h\right)$ $I$ such that (For any parameter $R$, assuming $R$ is a commutative ring, $\mathord{\text{LinearIndependent}}\left(R, i \mapsto \mathord{\text{minorProduct}}\left(R, I\left(i\right)\right)\right)$ holds and $\mathord{\text{nabla}}\left(R, c, \mathord{\text{columnWeight}}\left(\tau, h\right)\right)$ is less than or equal to $\mathord{\text{span}}\left(R, \mathord{\text{.range}}\left(i \mapsto \mathord{\text{minorProduct}}\left(R, I\left(i\right)\right)\right)\right)$) and (For any parameter $t$, $N$, parameter of type $\mathord{\text{Fin}}\left(N\right) \simeq m$ $e$, parameter of type $m \to \mathbb{C}$ $x$, assuming an instance of $\mathord{\text{Subsingleton}}\left(\Phi\right)$ is available, $\left(\sum_{i} \prod_{j} \prod_{s} x\left(I\left(i, j, s\right)\right)\right) \cdot \mathord{\text{alternant}}\left(x \circ e, 0\right)$ equals $\mathord{\text{alternant}}\left(x \circ e, \left(\mathord{\text{columnWeight}}\left(\tau, h, \left\langle t, \mathord{\cdot} \right\rangle\right)\right)\right)$).

$$
\begin{gathered}
\forall\, \Phi, J, m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; \left[\mathord{\text{Fintype}}\left(J\right)\right],\; c, \tau, h, \\
\exists\, \iota : \mathord{\text{Type}},\;\mathord{\text{\_}} : \mathord{\text{Fintype}}\left(\iota\right),\;I : \iota \to \mathord{@}\mathord{\text{ColouredTableau}}\left(\Phi, J, m, c, \tau, h\right),\quad \left(\forall\, R,\;\left[\mathord{\text{CommRing}}\left(R\right)\right],\quad \mathord{\text{LinearIndependent}}\left(R, i \mapsto \mathord{\text{minorProduct}}\left(R, I\left(i\right)\right)\right) \land \mathord{\text{nabla}}\left(R, c, \mathord{\text{columnWeight}}\left(\tau, h\right)\right) \le \mathord{\text{span}}\left(R, \mathord{\text{.range}}\left(i \mapsto \mathord{\text{minorProduct}}\left(R, I\left(i\right)\right)\right)\right)\right) \land \left(\forall\, \left[\mathord{\text{Subsingleton}}\left(\Phi\right)\right],\;t, N,\;e : \mathord{\text{Fin}}\left(N\right) \simeq m,\;x : m \to \mathbb{C},\quad \left(\sum_{i} \prod_{j} \prod_{s} x\left(I\left(i, j, s\right)\right)\right) \cdot \mathord{\text{alternant}}\left(x \circ e, 0\right) = \mathord{\text{alternant}}\left(x \circ e, \left(\mathord{\text{columnWeight}}\left(\tau, h, \left\langle t, \mathord{\cdot} \right\rangle\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma PolyRep.exists_minorProduct_basis {Φ J m} [Fintype m] [Fintype J] c τ h :
  ∃ (ι : Type) (_ : Fintype ι) (I : ι → @ColouredTableau Φ J m c τ h), (∀ R [CommRing R],
  LinearIndependent R (fun i ↦ minorProduct R (I i)) ∧ nabla R c (columnWeight τ h) ≤ span R
  (.range fun i ↦ minorProduct R (I i))) ∧ ∀ [Subsingleton Φ] t N (e : Fin N ≃ m) (x : m → ℂ), (∑ i,
  ∏ j, ∏ s, x (I i j s)) * alternant (x ∘ e) 0 = alternant (x ∘ e) (columnWeight τ h ⟨t, ·⟩)
```

## Lean context

```lean
open MvPolynomial Finset MonomialOrder Submodule Finsupp Nat

attribute [local simp] zero_lt_iff single_apply sub_mem sum_smul_mem
```
