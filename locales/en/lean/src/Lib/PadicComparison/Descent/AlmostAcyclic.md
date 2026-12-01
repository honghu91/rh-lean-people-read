# Mathematical notes on `AlmostAcyclic.lean`

Source file `src/Lib/PadicComparison/Descent/AlmostAcyclic.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Almost acyclicity of the structure sheaf for the v-topology. It is stated here for
> any perfect algebra over the tilt of O_C, as cohomology on products of complete absolutely
> integrally closed valuation rings, modulo p♭. The maximal ideal is put into the coefficients so that
> the result is exact, and the proof passes to a valuation ring. Source: P. Scholze, Étale cohomology
> of diamonds, arXiv 1709.07343 (2017), Theorem 8.7, Proposition 8.8; for perfect rings B. Bhatt, P.
> Scholze, Projectivity of the Witt vector affine Grassmannian, Invent. Math. 209 (2017), Theorem 4.1;
> for the points argument O. Gabber, S. Kelly, Points in algebraic geometry, J. Pure Appl. Algebra 219
> (2015), Theorem 2.3.
> 
> This file: Almost acyclicity of the tilted structure sheaf for perfect algebras on p-adic tests.

## `Comparison.IsBijective.transfer`

> Let c, c' be comparisons from F, F' to G, with u: Y → h_B, v: Y → h_B' over them, and γ:
> F(B) → F'(B') a bijection such that x and γx give the same section of G at each point of Y.
> If c is bijective along u, then c' is along v.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 24)**

```lean
lemma Comparison.IsBijective.transfer {Y B B'} {c : Comparison F G} {c' : Comparison F' G} {u :
  Y ⟶ _ ⋙ reprBy B} {v : Y ⟶ _ ⋙ reprBy B'} (k : c.IsBijective (freeAbMap u)) {γ} (hγ :
  Bijective γ) (h : ∀ A f x, c.coeffHom A (F.map (u A f).1 x) = c'.coeffHom A (F'.map (v A f).1
  (γ x)) := by aesop) : c'.IsBijective (freeAbMap v) := by rwa [isBijective_reprBy_iff,
  ← bijective_iff_of_comm_sq (fun _ ↦ hom_ext ?_) hγ bijective_id] at *; simp [homOfValue_app, h]
```

## `IsAcyclicOnPerfect`

> For every perfect O^♭-algebra b, restriction along tilting identifies the cohomology of
> Hom(b, S^♭) on p-adic tests S, coefficients F(S^♭), with that of h_b: F(b) in degree 0.

**Abbreviation**

Given parameter $F$, define $\mathord{\text{IsAcyclicOnPerfect}}\left(F\right)$ as $\forall\, b : \mathord{\text{CommAlg}}\left(\mathord{\text{\_}}\right),\;\left[\mathord{\text{PerfectRing}}\left(b, p\right)\right],\quad \mathord{\text{IsAcyclicAt}}\left(\mathord{\text{tilt}}, F, b\right)$.

$$
\mathord{\text{IsAcyclicOnPerfect}}\left(F\right) = \forall\, b : \mathord{\text{CommAlg}}\left(\mathord{\text{\_}}\right),\;\left[\mathord{\text{PerfectRing}}\left(b, p\right)\right],\quad \mathord{\text{IsAcyclicAt}}\left(\mathord{\text{tilt}}, F, b\right)
$$

**Lean declaration (line 32)**

```lean
abbrev IsAcyclicOnPerfect F := ∀ (b : CommAlg _) [PerfectRing b p], IsAcyclicAt tilt F b
```

## `isAcyclicAt_perfectTilt`

> Almost descent. Let N be an O^♭-module killed by π (`pFlat`) and b a perfect
> O^♭-algebra. On p-adic tests S, Hom(b, S^♭) with coefficients S^♭ ⊗ N ⊗ 𝔪 has cohomology b ⊗
> N ⊗ 𝔪, in degree 0; 𝔪 is the maximal ideal.

**Lemma**

For any parameter $b$, $\mathord{\text{IsAcyclicAt}}\left(\mathord{\text{perfectTilt}}, \iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{moduleCoeff}}\left(\mathord{\text{almostCoeff}}\left(N\right)\right), b\right)$ holds.

$$
\begin{gathered}
\forall\, b, \\
\mathord{\text{IsAcyclicAt}}\left(\mathord{\text{perfectTilt}}, \iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{moduleCoeff}}\left(\mathord{\text{almostCoeff}}\left(N\right)\right), b\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma isAcyclicAt_perfectTilt b : IsAcyclicAt perfectTilt (ι _ ⋙ moduleCoeff (almostCoeff N)) b
```

## `isAcyclicAt_almostCoeff`

> Almost descent: if π = ξ mod p kills the O^♭-module N and b is a perfect O^♭-algebra, then
> on p-adic tests S the functor Hom(b, S^♭) with coefficients S^♭ ⊗ N ⊗ 𝔪 has cohomology b ⊗ N
> ⊗ 𝔪, in degree 0.
> 
> Known result: Almost acyclicity of the structure sheaf for the v-topology.

**Lemma**

$\mathord{\text{IsAcyclicOnPerfect}}\left(\mathord{\text{moduleCoeff}}\left(\mathord{\text{almostCoeff}}\left(N\right)\right)\right)$ holds.

$$
\mathord{\text{IsAcyclicOnPerfect}}\left(\mathord{\text{moduleCoeff}}\left(\mathord{\text{almostCoeff}}\left(N\right)\right)\right)
$$

**Lean declaration (line 62)**

```lean
lemma isAcyclicAt_almostCoeff : IsAcyclicOnPerfect (moduleCoeff (almostCoeff N))
```

## Lean context

```lean
open CategoryTheory ObjectProperty TensorProduct Function Comparison freeAb Category PadicTest
  IsCohomEquiv Eqv

variable {C C' D} [Category C] [Category C'] [Category D] {F : AbFunctor C} {F' : AbFunctor C'} {G :
  AbFunctor D} {p} [ThePrime p] {N} [AddCommGroup N] [Module OFlat N] (hN : ∀ x : N, pFlat • x = 0)

include hN
```
