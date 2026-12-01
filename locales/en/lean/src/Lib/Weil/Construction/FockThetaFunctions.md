# Mathematical notes on `FockThetaFunctions.lean`

Source file `src/Lib/Weil/Construction/FockThetaFunctions.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Entire canonical theta functions come from finite Weil vectors, with Schur
> orthogonality.

## `realImage`

> The archimedean image of γ in E^n in Fock's coordinates: the complex vector with entry √(2π
> Im τ(ȷ))·τ(γ_i) at (τ, i).

**Definition**

Given parameter $p$, define $\mathord{\text{realImage}}\left(p\right)$ as $\mathord{\text{realCoord}}\left(\mathord{\text{toAdele}} \circ \gamma, p\right)$.

$$
\mathord{\text{realImage}}\left(p\right) = \mathord{\text{realCoord}}\left(\mathord{\text{toAdele}} \circ \gamma, p\right)
$$

**Lean declaration (line 19)**

```lean
noncomputable def realImage p := realCoord (toAdele ∘ γ) p
```

## `denseRange_finiteImage`

**Lemma**

$\mathord{@}\mathord{\text{DenseRange}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, n \to E, \mathord{\text{finiteImage}}\right)$ holds.

$$
\mathord{@}\mathord{\text{DenseRange}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, n \to E, \mathord{\text{finiteImage}}\right)
$$

**Lean declaration (line 25)**

```lean
lemma denseRange_finiteImage : @DenseRange _ _ (n → E) finiteImage
```

## `exists_finiteImage_approx`

**Lemma**

For any parameter of type $\mathord{\text{Space}}\left(E, n, \varepsilon\right)$ $V$, parameter $F$, parameter $x$, assuming $F$ belongs to $\mathord{\text{V.finitePart}}$ (denoted by $\mathord{\text{hF}}$), There exists parameter $\gamma$ such that $\mathord{\text{finiteImage}}\left(\gamma\right) - x$ belongs to $\mathord{\text{stdLattice}}\,\ldots$ and $\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{finiteImage}}\left(\gamma\right)\right), F\right)$ equals $\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), F\right)$.

$$
\begin{gathered}
\forall\, V : \mathord{\text{Space}}\left(E, n, \varepsilon\right),\; F,\; \mathord{\text{hF}} : F \in \mathord{\text{V.finitePart}},\; x, \\
\exists\, \gamma,\quad \mathord{\text{finiteImage}}\left(\gamma\right) - x \in \mathord{\text{stdLattice}}\,\ldots \land \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{finiteImage}}\left(\gamma\right)\right), F\right) = \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), F\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma exists_finiteImage_approx {V : Space E n ε} {F} (hF : F ∈ V.finitePart) x :
    ∃ γ, finiteImage γ - x ∈ stdLattice .. ∧ V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F
```

## `vecAtPoint_eq_adelicSum`

**Lemma**

$\mathord{\text{V.vecAtPoint}}\left(\gamma\right)$ equals $\mathord{\text{adelicSum}}\left(E, \varepsilon\right).\mathord{\text{equiv}}\left(\left(\mathord{\text{realImage}}\left(\gamma\right), \mathord{\text{finiteImage}}\left(\gamma\right)\right)\right)$.

$$
\mathord{\text{V.vecAtPoint}}\left(\gamma\right) = \mathord{\text{adelicSum}}\left(E, \varepsilon\right).\mathord{\text{equiv}}\left(\left(\mathord{\text{realImage}}\left(\gamma\right), \mathord{\text{finiteImage}}\left(\gamma\right)\right)\right)
$$

**Lean declaration (line 37)**

```lean
lemma vecAtPoint_eq_adelicSum : V.vecAtPoint γ =
  (adelicSum E ε).equiv (realImage γ, finiteImage γ)
```

## `entireTheta_translate_finiteImage`

> For standard V, γ in E^n and f in 𝒮(V), translation ϱ by the finite part of γ turns the
> theta function Θ_f into y ↦ exp(⟨r,y⟩ − ⟨r,r⟩/2)·Θ_f(y − r), where r = `realImage` γ and ⟨z,w⟩
> = ∑ z̄_i w_i.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 43)**

```lean
lemma entireTheta_translate_finiteImage (hB : ∀ l z, B l z = star l ⬝ᵥ z) f :
  entireTheta (V.ϱ (finVec (finiteImage γ)) f) = thetaShift B (-realImage γ) (entireTheta f) := by
  ext; erw [thetaShift_apply, entireTheta, entireTheta, ← V.apply_vecAtPoint_add f γ,
    ← heisRep_right_rho, ϱ_apply]
  simp_rw [vecAtPoint_eq_adelicSum, ← adelicSum_real_eq_realVec ε, OrthogonalSum.beta_equiv,
    ← map_add]; simp [i.1, hB, mul_assoc, realHeis, ← exp_add, mul_add, add_mul, -realImage]; grind
```

## `semichar_finiteImage`

> Product formula: if b multiplies the coordinates at τ by the conjugate of τ(c₀), then for γ
> in E^n the finite factor `stdLattice.semichar` at α⁻¹γ is the inverse of the canonical multiplier of
> b at −r, r = `realImage` γ.

**Lemma**

$\mathord{\text{semichar}}\left(\mathord{\text{finiteImage}}\left(\gamma\right)\right)$ equals $\mathord{\text{canonicalMultiplier}}\left(B, b, -\mathord{\text{realImage}}\left(\gamma\right)\right)^{-1}$.

$$
\mathord{\text{semichar}}\left(\mathord{\text{finiteImage}}\left(\gamma\right)\right) = \mathord{\text{canonicalMultiplier}}\left(B, b, -\mathord{\text{realImage}}\left(\gamma\right)\right)^{-1}
$$

**Lean declaration (line 55)**

```lean
lemma semichar_finiteImage : semichar (finiteImage γ) =
  (canonicalMultiplier B b (-realImage γ))⁻¹
```

## `Space.exists_entireTheta_eq`

> Let V be standard, d in E integral, d d̄ = N ≠ 0. An entire S fixed by the normalised
> translations by −`realImage`(d̄γ), for all γ with α⁻¹γ integral, is Θ_F for some F in 𝒲_f that
> has orthogonality data `Space.VacuumExpansion` for d, N.

**Lemma**

For any parameter of type $E$ $d$, natural number $N$, parameter $S$, parameter of type $\mathord{\text{Differentiable}}\left(\mathbb{C}, S\right)$ $\mathord{\text{hS}}$, assuming $\uparrow d$ belongs to $\mathord{\text{Ô}}\left(E\right)$ (denoted by $\mathord{\text{hd}}$) and $N$ does not equal $0$ (denoted by $\mathord{\text{h0}}$) and $d \cdot \mathord{\text{star}}\left(d\right)$ equals $N$ (denoted by $\mathord{\text{hN}}$) and For any parameter $\gamma$, if $\mathord{\text{finiteImage}}\left(\gamma\right)$ belongs to $\mathord{\text{stdLattice}}\,\ldots$, then $\mathord{\text{normalizedShift}}\left(B, b, -\mathord{\text{realImage}}\left(\mathord{\text{star}}\left(d\right) \cdot \gamma\right), S\right)$ equals $S$ (denoted by $h$), There exists parameter $F$ such that $F$ belongs to $\mathord{\text{V.finitePart}}$ and ($\mathord{\text{entireTheta}}\left(F\right)$ equals $S$ and $\mathord{\text{Nonempty}}\left(\mathord{\text{V.VacuumExpansion}}\left(d, N, F\right)\right)$ holds).

$$
\begin{gathered}
\forall\, d : E,\; \mathord{\text{hd}} : \uparrow d \in \mathord{\text{Ô}}\left(E\right),\; N\in \mathbb{N},\; \mathord{\text{h0}} : N \ne 0,\; \mathord{\text{hN}} : d \cdot \mathord{\text{star}}\left(d\right) = N,\; S,\; \mathord{\text{hS}} : \mathord{\text{Differentiable}}\left(\mathbb{C}, S\right),\; h : \forall\, \gamma,\quad \mathord{\text{finiteImage}}\left(\gamma\right) \in \mathord{\text{stdLattice}}\,\ldots \Longrightarrow \mathord{\text{normalizedShift}}\left(B, b, -\mathord{\text{realImage}}\left(\mathord{\text{star}}\left(d\right) \cdot \gamma\right), S\right) = S, \\
\exists\, F,\quad F \in \mathord{\text{V.finitePart}} \land \mathord{\text{entireTheta}}\left(F\right) = S \land \mathord{\text{Nonempty}}\left(\mathord{\text{V.VacuumExpansion}}\left(d, N, F\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma Space.exists_entireTheta_eq {d : E} (hd : ↑d ∈ Ô E) {N : ℕ} (h0 : N ≠ 0) (hN : d * star d =
  N) {S} (hS : Differentiable ℂ S) (h : ∀ γ, finiteImage γ ∈ stdLattice .. →
  normalizedShift B b (-realImage (star d • γ)) S = S) :
  ∃ F ∈ V.finitePart, entireTheta F = S ∧ Nonempty (V.VacuumExpansion d N F)
```

## Lean context

```lean
open AddSubgroup Complex ComplexConjugate Heisenberg IsAppellHumbert stdLattice NumberField Space
  WeilData

variable {E n : Type} [Field E] [CMType E] [WeilData E] (γ : n → E)

attribute [local simp] Finset.mul_sum Real.pi_nonneg Real.sqrt_ne_zero' IsStd.point_eq_one
  vecAtPoint entireTheta finHeisOp im_pos val_scaleIdele_fst val_scaleIdele_snd dotProduct
  finiteImage fieldEq funext_iff realCoord realImage realVac signMatrix

variable [Fintype n] {ε} {b : (_ → ℂ) →L[ℂ] _ × n → ℂ}
  (hb : ∀ u x, b u x = conj (Φ x.1 (traceOne : E)) * u x) (V : Space E n ε)
  {B : RealComplexForm (InfinitePlace E × n → ℂ)} (hB : ∀ l z, B l z = star l ⬝ᵥ z) [i : V.IsStd]

include hb hB
```
