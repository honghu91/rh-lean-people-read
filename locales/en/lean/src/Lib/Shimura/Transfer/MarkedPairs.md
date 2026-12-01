# Mathematical notes on `MarkedPairs.lean`

Source file `src/Lib/Shimura/Transfer/MarkedPairs.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Transfer of eigensystems between inner forms of a unitary group differing at a real
> place (known result; see Lib.Shimura.Transfer.PELDataExistence).
> 
> This file: Conjugation invariance of the count; reflections commuting with a regular matrix.

## `ratConj_eigenReflection`

> For y, z in GL_n(E), Φ_{v₀}(z)·J_μ(y)·Φ_{v₀}(z)⁻¹ = J_μ(zyz⁻¹), where J_μ(y) is the matrix
> `eigenReflection` ε y μ, a polynomial in Φ_{v₀}(y), with the same ε and root index μ on both
> sides.

**Lemma**

For any parameter $\varepsilon$, $\mu$, parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $y$, parameter $z$, $\mathord{\text{ratConj}}\left(z, \mathord{\text{eigenReflection}}\left(\varepsilon, y, \mu\right)\right)$ equals $\mathord{\text{eigenReflection}}\left(\varepsilon, z \cdot y \cdot z^{-1}, \mu\right)$.

$$
\begin{gathered}
\forall\, \varepsilon, \mu,\; y : \mathord{\text{GL}}\left(n, E\right),\; z, \\
\mathord{\text{ratConj}}\left(z, \mathord{\text{eigenReflection}}\left(\varepsilon, y, \mu\right)\right) = \mathord{\text{eigenReflection}}\left(\varepsilon, z \cdot y \cdot z^{-1}, \mu\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma ratConj_eigenReflection {ε μ} {y : GL n E} z : ratConj z (eigenReflection ε y μ) =
  eigenReflection ε (z * y * z⁻¹) μ
```

## `isSignedFrame_mul_iff`

**Lemma**

For any parameter $z$, assuming $g$ belongs to $\mathord{\text{GU}}\left(E, n\right)$ (denoted by $h$), $\mathord{\text{IsSignedFrame}}\left(x \cdot g, \mathord{\text{ℓ}}\right)$ holds if and only if $\mathord{\text{IsSignedFrame}}\left(\mathord{\text{toFinGL}}\left(z\right) \cdot x, \mathord{\text{ratConj}}\left(z, \mathord{\text{ℓ}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, z,\; h : g \in \mathord{\text{GU}}\left(E, n\right), \\
\mathord{\text{IsSignedFrame}}\left(x \cdot g, \mathord{\text{ℓ}}\right) \iff \mathord{\text{IsSignedFrame}}\left(\mathord{\text{toFinGL}}\left(z\right) \cdot x, \mathord{\text{ratConj}}\left(z, \mathord{\text{ℓ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma isSignedFrame_mul_iff z (h : g ∈ GU E n) : IsSignedFrame (x * g) ℓ ↔
  IsSignedFrame (toFinGL z * x) (ratConj z ℓ)
```

## `finsum_countTerm_eq_sum`

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 25)**

```lean
lemma finsum_countTerm_eq_sum w (h : (countTerm ε f 1).support.Finite) : ∑ᶠ c, countTerm ε f w c =
  ∑ c ∈ h.toFinset, countTerm ε f 1 c * w c.out.2.1.1.charpoly c.out.2.2 := by
  convert finsum_eq_sum_of_support_subset .. <;> simp [countTerm] <;> grind
```

## `isReflection_eigenReflection`

> Let P = det(X − y) be separable, J_ν = `eigenReflection` True y ν. For roots μ of Φ_{v₀}P, J_μ
> is a reflection; each reflection J commuting with Φ_{v₀}(y) has a root μ: Φ_{v₀}(y)(J+1) = μ(J+1),
> and J = J_ν iff ν = μ.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $y$, parameter of type $\mathord{\text{y.1.charpoly.Separable}}$ $\mathord{\text{hz}}$, (For any parameter $i$, $\mathord{\text{IsReflection}}\left(\mathord{\text{eigenReflection}}\left(\top, y, i\right)\right)$ holds) and (For any parameter $J$, if $\mathord{\text{IsReflection}}\left(J\right)$ holds and $\mathord{\text{ratConj}}\left(y, J\right)$ equals $J$, then There exists parameter $i$ such that $\mathord{\text{y.1.map}}\left(\Phi\left(\mathord{\text{v₀}}\right)\right) \cdot \left(J + 1\right)$ equals $\mathord{\text{numberedRoots}}\left(\Phi\left(\mathord{\text{v₀}}\right), \mathord{\text{y.1.charpoly}}, i\right) \cdot \left(J + 1\right)$ and (For any parameter $j$, $J$ equals $\mathord{\text{eigenReflection}}\left(\top, y, j\right)$ if and only if $i$ equals $j$)).

$$
\begin{gathered}
\forall\, y : \mathord{\text{GL}}\left(n, E\right),\; \mathord{\text{hz}} : \mathord{\text{y.1.charpoly.Separable}}, \\
\left(\forall\, i,\quad \mathord{\text{IsReflection}}\left(\mathord{\text{eigenReflection}}\left(\top, y, i\right)\right)\right) \land \left(\forall\, J,\quad \mathord{\text{IsReflection}}\left(J\right) \Longrightarrow \mathord{\text{ratConj}}\left(y, J\right) = J \Longrightarrow \left(\exists\, i,\quad \mathord{\text{y.1.map}}\left(\Phi\left(\mathord{\text{v₀}}\right)\right) \cdot \left(J + 1\right) = \mathord{\text{numberedRoots}}\left(\Phi\left(\mathord{\text{v₀}}\right), \mathord{\text{y.1.charpoly}}, i\right) \cdot \left(J + 1\right) \land \left(\forall\, j,\quad J = \mathord{\text{eigenReflection}}\left(\top, y, j\right) \iff i = j\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma isReflection_eigenReflection {y : GL n E} (hz : y.1.charpoly.Separable) :
  (∀ i, IsReflection (eigenReflection True y i)) ∧ ∀ J, IsReflection J → ratConj y J = J → ∃ i,
  y.1.map (Φ v₀) * (J + 1) = numberedRoots (Φ v₀) y.1.charpoly i • (J + 1) ∧ ∀ j, J =
  eigenReflection True y j ↔ i = j
```

## `heckeAlgebra.heckeCosetFn_conj`

**Lemma**

assuming $x$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ (denoted by $h$), $\mathord{\text{heckeCosetFn}}\left(f, x^{-1} \cdot g \cdot x\right)$ equals $\mathord{\text{heckeCosetFn}}\left(f, g\right)$.

$$
\begin{gathered}
\forall\, h : x \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \\
\mathord{\text{heckeCosetFn}}\left(f, x^{-1} \cdot g \cdot x\right) = \mathord{\text{heckeCosetFn}}\left(f, g\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma heckeAlgebra.heckeCosetFn_conj (h : x ∈ levelGU n 𝔑) : heckeCosetFn f (x⁻¹ * g * x) =
  heckeCosetFn f g
```

## `heckeAlgebra.mem_GUPlus_of_ne_zero`

**Lemma**

if $\mathord{\text{heckeCosetFn}}\left(f, g\right)$ does not equal $0$, then $g$ belongs to $\mathord{\text{GUPlus}}\left(E, n\right)$.

$$
\begin{gathered}
\mathord{\text{heckeCosetFn}}\left(f, g\right) \ne 0\;\Longrightarrow \\
g \in \mathord{\text{GUPlus}}\left(E, n\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma heckeAlgebra.mem_GUPlus_of_ne_zero : heckeCosetFn f g ≠ 0 → g ∈ GUPlus E n
```

## `countTerm_mk`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 54)**

```lean
lemma countTerm_mk {μ w y} : countTerm ε f w ⟦(x, y, μ)⟧ =
  ite (IsSignedFrame x (eigenReflection ε y μ)) (heckeCosetFn f (γ y x) * w
  y.1.charpoly μ) 0 := (@mk_out _ (orbitRel _ (MarkedTriple _ n)) (⟦x⟧, y, μ)).rec fun z
  (e : (⟦_⟧, z * y * _, μ) = _) ↦ (QuotientGroup.mk_out_eq_mul _ (toFinGL z * x)).rec fun k h ↦ by
  rw [← heckeAlgebra.heckeCosetFn_conj k.2, countTerm, ← e]
  simp [h, γ, ← ratConj_eigenReflection, mul_assoc _ _ k.1,
    ← isSignedFrame_mul_iff z k⁻¹.2.1]; group
```

## Lean context

```lean
open Quotient ConjAct Finset Matrix MulAction NumberField Polynomial

variable {E n} [Field E] [CMBase E] [Fintype n] {x g : GL n (𝔸f E)} {ℓ ε} {𝔑 : 𝓞 E} {f :
  heckeAlgebra n ℂ 𝔑}
```
