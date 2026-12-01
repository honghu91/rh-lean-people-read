# Mathematical notes on `ConjugateGenerator.lean`

Source file `src/New/Curve/ConjugateGenerator.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Known results stated on this proof's data: Galois action on CM theta functions and on the finite
> Weil representation (known result; see Lib.CM.Reciprocity.SemilinearWeilLaw).
> 
> This file: Galois action on translates of a theta product; integral bounded scaled vacuum values.

## `bigOmega_pos`

> The real number Ω = `Parameters.bigOmega` attached to the parameters P and the exponent s is
> positive.

**Lemma**

For any parameter $P$, $s$, $0$ is less than $\mathord{\text{bigOmega}}\left(P, s\right)$.

$$
\begin{gathered}
\forall\, P, s, \\
0 < \mathord{\text{bigOmega}}\left(P, s\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma bigOmega_pos {P s} : 0 < bigOmega P s
```

## `jetScale_ne_zero`

> The scale per of the derivatives is non-zero, for all parameters and every s.

**Lemma**

For any parameter $P$, $s$, $\mathord{\text{jetScale}}\left(P, s\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, P, s, \\
\mathord{\text{jetScale}}\left(P, s\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
@[simp] lemma jetScale_ne_zero {P s} :
  jetScale P s ≠ 0
```

## `exists_isJetConjugate_generator`

> Some C and, for each s, adeles b_σ serve all standard V of rank n: some c ≠ 0 makes the
> values of c·vac integral, with K-conjugates ≤ e^{CN₁²n}; translates of some F ∈ 𝒲_f, θF = 1,
> span 𝒲_f; and σT_per ϱ(x)F = T_t ϱ(b_σx)F′ (places permuted), some F′ ∈ 𝒲_f, |t|² = 1/Ω.
> Here T_a = `Space.jetSeries` a, per = `Parameters.jetScale`, 𝒲_f = `Space.finitePart`.

**Lemma**

For any parameter $P$, There exists natural number $C$ such that For any parameter $s$, There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{𝔸f}}\left(\mathord{\text{P.E}}\left(s\right)\right)$ $B$ such that For any parameter $n$, parameter $\varepsilon$, parameter of type $\mathord{\text{Space}}\left(\mathord{\text{\_}}, n, \varepsilon\right)$ $V$, assuming $n$ is a finite type and an instance of $\mathord{\text{V.IsStd}}$ is available, (There exists parameter $c$ such that $c$ does not equal $0$ and ((For any parameter $p$, parameter $x$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, $\left\lVert \mathord{\text{ιₚ}}\left(c \cdot \mathord{\text{V.vacElem}}\left(\mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert$ is less than or equal to $1$) and (For any parameter of type $\mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right)$ $\sigma$, parameter $x$, $\left\lVert \sigma\left(c \cdot \mathord{\text{V.vacElem}}\left(\mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{rexp}}\left(C \cdot \mathord{\text{P.N₁}}\left(s\right)^{2}\right)^{\mathord{\text{card}}\left(n\right)}$))) and (There exists parameter $F$ such that $F$ belongs to $\mathord{\text{V.finitePart}}$ and ($\mathord{\text{V.θ}}\left(F\right)$ equals $1$ and ($\mathord{\text{V.finitePart}}$ is less than or equal to $\mathord{\text{span}}\left(\mathbb{C}, \mathord{\text{.range}}\left(x \mapsto \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), F\right)\right)\right)$ and (For any parameter of type $\mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right)$ $\sigma$, There exists parameter $t$ such that There exists parameter $F'$ such that $F'$ belongs to $\mathord{\text{V.finitePart}}$ and ($\left\lVert t \right\rVert^{2}$ equals $\mathord{\text{P.bigOmega}}\left(s\right)^{-1}$ and (For any parameter $x$, $\mathord{\text{IsJetConjugate}}\left(\sigma, \mathord{\text{placePerm}}\left(s, \sigma\right), \mathord{\text{P.jetScale}}\left(s\right), t, \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), F\right), \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(B\left(\sigma\right) \cdot x\right), F'\right)\right)$ holds)))))).

$$
\begin{gathered}
\forall\, P, \\
\exists\, C\in \mathbb{N},\quad \forall\, s,\quad \exists\, B : \mathord{\text{\_}} \to \mathord{\text{𝔸f}}\left(\mathord{\text{P.E}}\left(s\right)\right),\quad \forall\, n,\;\left[\mathord{\text{Fintype}}\left(n\right)\right],\;\varepsilon,\;V : \mathord{\text{Space}}\left(\mathord{\text{\_}}, n, \varepsilon\right),\;\left[\mathord{\text{V.IsStd}}\right],\quad \left(\exists\, c,\quad c \ne 0 \land \left(\forall\, p,\;\left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\;\left[\mathord{\text{PadicPlace}}\left(p\right)\right],\;x,\quad \left\lVert \mathord{\text{ιₚ}}\left(c \cdot \mathord{\text{V.vacElem}}\left(\mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert \le 1\right) \land \left(\forall\, \sigma : \mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right),\;x,\quad \left\lVert \sigma\left(c \cdot \mathord{\text{V.vacElem}}\left(\mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert \le \mathord{\text{rexp}}\left(C \cdot \mathord{\text{P.N₁}}\left(s\right)^{2}\right)^{\mathord{\text{card}}\left(n\right)}\right)\right) \land \left(\exists\, F,\quad F \in \mathord{\text{V.finitePart}} \land \mathord{\text{V.θ}}\left(F\right) = 1 \land \mathord{\text{V.finitePart}} \le \mathord{\text{span}}\left(\mathbb{C}, \mathord{\text{.range}}\left(x \mapsto \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), F\right)\right)\right) \land \left(\forall\, \sigma : \mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right),\quad \exists\, t,\quad \exists\, F',\quad F' \in \mathord{\text{V.finitePart}} \land \left\lVert t \right\rVert^{2} = \mathord{\text{P.bigOmega}}\left(s\right)^{-1} \land \left(\forall\, x,\quad \mathord{\text{IsJetConjugate}}\left(\sigma, \mathord{\text{placePerm}}\left(s, \sigma\right), \mathord{\text{P.jetScale}}\left(s\right), t, \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), F\right), \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(B\left(\sigma\right) \cdot x\right), F'\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma exists_isJetConjugate_generator P : ∃ C : ℕ, ∀ s, ∃ B : _ → 𝔸f (P.E s), ∀ {n} [Fintype n] {ε}
  (V : Space _ n ε) [V.IsStd], (∃ c ≠ 0, (∀ p [Fact p.Prime] [PadicPlace p] x, ‖ιₚ (c * V.vacElem
  (finVec x))‖ ≤ 1) ∧ ∀ (σ : Gal(ℂ/K P)) x, ‖σ (c * V.vacElem (finVec x))‖ ≤ rexp (C * P.N₁ s ^ 2) ^
  card n) ∧ ∃ F ∈ V.finitePart, V.θ F = 1 ∧ V.finitePart ≤ span ℂ (.range fun x ↦ V.ϱ (finVec x)
  F) ∧ ∀ σ : Gal(ℂ/K P), ∃ t, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧ ∀ x, IsJetConjugate
  σ (placePerm s σ) (P.jetScale s) t (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F')
```

## Lean context

```lean
namespace Parameters

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation
```
