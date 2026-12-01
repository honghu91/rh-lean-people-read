# Mathematical notes on `SerreSaturation.lean`

Source file `src/Lib/General/Geometry/SerreSaturation.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Serre: sections of high powers of a very ample bundle are forms.

## `eventually_mem_formSpan_of_mul_pow`

> Saturation: let x be a finite family in a commutative k-algebra F, k noetherian, with x_r = 1.
> For all large D, if for each i some f·x_i^N is a form of degree D + N in x, then f is a form
> of degree D.

**Lemma**

For any parameter of type $\iota \to F$ $x$, parameter $r$, assuming $F$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, F\right)$ is available and $x\left(r\right)$ equals $1$ (denoted by $\mathord{\text{hr}}$), For any parameter $\mathord{\text{ᶠ}}$, $D$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, For any parameter $f$, if (For any parameter $i$, There exists parameter $N$ such that $f \cdot x\left(i\right)^{N}$ belongs to $\mathord{\text{formSpan}}\left(k, x, D + N\right)$), then $f$ belongs to $\mathord{\text{formSpan}}\left(k, x, D\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CommRing}}\left(F\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, F\right)\right],\; x : \iota \to F,\; r,\; \mathord{\text{hr}} : x\left(r\right) = 1, \\
\forall\, \mathord{\text{ᶠ}}, D, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\forall\, f, \\
\left(\forall\, i,\quad \exists\, N,\quad f \cdot x\left(i\right)^{N} \in \mathord{\text{formSpan}}\left(k, x, D + N\right)\right)\;\Longrightarrow \\
f \in \mathord{\text{formSpan}}\left(k, x, D\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma eventually_mem_formSpan_of_mul_pow [CommRing F] [Algebra k F] (x : ι → F) {r} (hr : x r = 1) :
  ∀ᶠ D in atTop, ∀ f, (∀ i, ∃ N, f * x i ^ N ∈ formSpan k x (D + N)) →
  f ∈ formSpan k x D
```

## `eventually_span_coordSection`

> Serre's theorem: let N be a projective embedding of an integral scheme A over a field, p :
> A' → A a base change to a noetherian ring k. For large m, the degree m monomials in the
> coordinates span H⁰((p^*N)^m) over k.

**Lemma**

For any parameter of type $\mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle F \right\rangle\right)\right)$ $A$, parameter of type $\mathord{\text{LineBundle}}\left(\mathord{\text{\_}}, \iota\right)$ $N$, parameter of type $\mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle k \right\rangle\right)\right)$ $A'$, parameter of type $\mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ $\mathord{\text{hN}}$, parameter $p$, $b$, parameter of type $\mathord{\text{IsPullback}}\left(p, \mathord{\text{A'.hom}}, \mathord{\text{A.hom}}, b\right)$ $Q$, assuming $F$ is a field and an instance of $\mathord{\text{IsIntegral}}\left(\mathord{\text{A.1}}\right)$ is available, For any parameter $\mathord{\text{ᶠ}}$, $m$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, For any parameter of type $\mathord{\text{N.pull}}\left(p\right).\mathord{\text{pow}}\left(m\right).\mathord{\text{IsLinearSystem}}$ $h$, $\mathord{\text{span}}\left(k, \mathord{\text{range}}\left(\mathord{\text{coordSection}}\left(h\right)\right)\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(F\right)\right],\; A : \mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle F \right\rangle\right)\right),\; \left[\mathord{\text{IsIntegral}}\left(\mathord{\text{A.1}}\right)\right],\; N : \mathord{\text{LineBundle}}\left(\mathord{\text{\_}}, \iota\right),\; A' : \mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle k \right\rangle\right)\right),\; \mathord{\text{hN}} : \mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right),\; p, b,\; Q : \mathord{\text{IsPullback}}\left(p, \mathord{\text{A'.hom}}, \mathord{\text{A.hom}}, b\right), \\
\forall\, \mathord{\text{ᶠ}}, m, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\forall\, h : \mathord{\text{N.pull}}\left(p\right).\mathord{\text{pow}}\left(m\right).\mathord{\text{IsLinearSystem}}, \\
\mathord{\text{span}}\left(k, \mathord{\text{range}}\left(\mathord{\text{coordSection}}\left(h\right)\right)\right) = \top
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma eventually_span_coordSection [Field F] {A : Over (Spec ⟨F⟩)} [IsIntegral A.1] {N :
  LineBundle _ ι}
  (A' : Over (Spec ⟨k⟩)) (hN : N.IsProjEmbedding A.hom) {p b} (Q : IsPullback p A'.hom A.hom b) :
  ∀ᶠ m in atTop, ∀ h : ((N.pull p).pow m).IsLinearSystem, span k (range (coordSection h)) = ⊤
```

## Lean context

```lean
open MvPolynomial AlgebraicGeometry Scheme CategoryTheory MorphismProperty Filter Set Submodule
  LineBundle Spec Limits.pullback

attribute [-simp] pull_opens pull_transition

variable {k F ι} [CommRing k] [IsNoetherianRing k] [Finite ι]
```
