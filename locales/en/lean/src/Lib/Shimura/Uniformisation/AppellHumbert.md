# Mathematical notes on `AppellHumbert.lean`

Source file `src/Lib/Shimura/Uniformisation/AppellHumbert.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: complex uniformisation of PEL abelian varieties, Appell–Humbert and finite class
> number. Here the signature is (1,n-1) at one place and definite elsewhere. The torus comes from the
> exponential of a compact commutative complex Lie group, and Appell–Humbert is proved only for a very
> ample class obeying the parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties
> (2005/2017), Theorem 8.17 and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite
> fields, J. AMS 5 (1992) §8; G. Shimura, On analytic families of polarized abelian varieties and
> automorphic functions, Ann. Math. 78 (1963); A. Borel, Some finiteness properties of adele groups
> over number fields, Publ. IHES 16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions
> thêta et théorème du cube, LNM 980 (1983).

## `Uniformisation.appell_humbert`

> Appell–Humbert theorem: if V/L ≅ A(ℂ) is a uniformisation and N a projective embedding of A
> whose class is symmetric and satisfies the parallelogram law `Pic.ParallelogramLaw`, the coordinates
> of N are theta functions for L of some type (B, χ) with positive Riemann form.
> 
> Known result: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class
> number.

**Lemma**

For any parameter $A$, parameter $\iota$, $V$, parameter of type $\mathord{\text{Uniformisation}}\left(\left(O := \mathbb{C}\right), A, V\right)$ $u$, parameter $N$, parameter of type $\mathord{@}\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \iota, N, \mathord{\text{A.hom}}\right)$ $\mathord{\text{hN}}$, parameter of type $\mathord{\text{N.picClass.ParallelogramLaw}}$ $c$, assuming an instance of $\mathord{\text{AddObj}}\left(A\right)$ is available and an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available and an instance of $\mathord{\text{FinComplexSpace}}\left(V\right)$ is available, There exists parameter $B$, $\chi$, $\theta$ such that $\mathord{\text{HasThetaCoords}}\left(\mathord{\text{u.L}}, \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}\right), N, B, \chi, \theta\right)$ holds and $\mathord{\text{IsPosRiemann}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{AddObj}}\left(A\right)\right],\; \iota, V,\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; \left[\mathord{\text{FinComplexSpace}}\left(V\right)\right],\; u : \mathord{\text{Uniformisation}}\left(\left(O := \mathbb{C}\right), A, V\right),\; N,\; \mathord{\text{hN}} : \mathord{@}\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \iota, N, \mathord{\text{A.hom}}\right),\; c : \mathord{\text{N.picClass.ParallelogramLaw}}, \\
\exists\, B, \chi, \theta,\quad \mathord{\text{HasThetaCoords}}\left(\mathord{\text{u.L}}, \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}\right), N, B, \chi, \theta\right) \land \mathord{\text{IsPosRiemann}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma Uniformisation.appell_humbert {A} [AddObj A] {ι V} [Finite ι] [FinComplexSpace V] (u :
  Uniformisation (O := ℂ) A V) {N} (hN :
  @IsProjEmbedding _ _ ι N A.hom) (c : N.picClass.ParallelogramLaw) : ∃ B χ θ,
  HasThetaCoords u.L (atGeneric u.expMap) N B χ θ ∧ IsPosRiemann B
```

## Lean context

```lean
open CategoryTheory CartesianMonoidalCategory Complex Over LineBundle PointFn NormedAddGroup

attribute [-simp] lift_left fst_left snd_left

attribute [local simp] fieldEq DFunLike.ext_iff funext_iff exp_add norm_smul pow

attribute [local simp ←] comp_left exp_nat_mul Pic.pull_picClass
```
