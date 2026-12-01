# Mathematical notes on `HoweArgument.lean`

Source file `src/Lib/DiscreteSeries/Theta/HoweArgument.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
> (known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).
> 
> This file: Howe's argument: joint harmonic generates Fock space modulo other K-types.

## `IsJointHarmonic.howe_argument`

> Howe's count: let G be a space of polynomials stable under the column action, containing a
> joint harmonic, the images of the row operators E_aa − Λ_a and compact lowerings, and 𝔤P for
> each row K-highest P of weight outside Λ + `HCParam.rootCone`. Then G is everything.

**Lemma**

For any parameter $R$, $C$, $\iota$, parameter $\varepsilon$, $\mathord{\text{ε'}}$, $l$, $l'$, $y$, parameter of type $\mathord{@}\mathord{\text{FockDualPair}}\left(R, C, \varepsilon, \mathord{\text{ε'}}, \iota\right)$ $T$, parameter of type $\mathord{\text{IsJointHarmonic}}\left(T, l, l', y\right)$ $\mathord{\text{hΦ}}$, parameter $G$, assuming $R$ is a finite type and $C$ is a finite type and $\iota$ is a finite type and For any parameter $X$, $G$ belongs to $\mathord{\text{T.swap.oscRows}}\left(X\right).\mathord{\text{invtSubmodule}}$ (denoted by $\mathord{\text{hG}}$) and $y$ belongs to $G$ (denoted by $\mathord{\text{h0}}$) and For any parameter $\nu$, parameter $P$, $X$, if $\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, P\right)$ holds and $\nu - \mathord{\text{l.lowestKType}}$ does not belong to $\mathord{\text{l.rootCone}}$, then $\mathord{\text{T.oscRows}}\left(X, P\right)$ belongs to $G$ (denoted by $\mathord{\text{hc}}$) and For any parameter $a$, $b$, parameter $P$, if $\varepsilon\left(a\right)$ equals $\varepsilon\left(b\right)$ and $l\left(b\right)$ is less than $l\left(a\right)$, then $\mathord{\text{T.oscRows.E}}\left(b, a, P\right)$ belongs to $G$ (denoted by $K$) and For any parameter $a$, parameter $P$, $\mathord{\text{T.oscRows.E}}\left(a, a, P\right) - \left(\mathord{\text{l.lowestKType}}\left(a\right) : \mathbb{C}\right) \cdot P$ belongs to $G$ (denoted by $L$), $G$ equals $\top$.

$$
\begin{gathered}
\forall\, R, C, \iota,\; \left[\mathord{\text{Fintype}}\left(R\right)\right],\; \left[\mathord{\text{Fintype}}\left(C\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \varepsilon, \mathord{\text{ε'}}, l, l', y,\; T : \mathord{@}\mathord{\text{FockDualPair}}\left(R, C, \varepsilon, \mathord{\text{ε'}}, \iota\right),\; \mathord{\text{hΦ}} : \mathord{\text{IsJointHarmonic}}\left(T, l, l', y\right),\; G,\; \mathord{\text{hG}} : \forall\, X,\quad G \in \mathord{\text{T.swap.oscRows}}\left(X\right).\mathord{\text{invtSubmodule}},\; \mathord{\text{h0}} : y \in G,\; \mathord{\text{hc}} : \forall\, \nu,\;P, X,\quad \mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, P\right) \Longrightarrow \nu - \mathord{\text{l.lowestKType}} \notin \mathord{\text{l.rootCone}} \Longrightarrow \mathord{\text{T.oscRows}}\left(X, P\right) \in G,\; K : \forall\, a, b,\;P,\quad \varepsilon\left(a\right) = \varepsilon\left(b\right) \Longrightarrow l\left(b\right) < l\left(a\right) \Longrightarrow \mathord{\text{T.oscRows.E}}\left(b, a, P\right) \in G,\; L : \forall\, a,\;P,\quad \mathord{\text{T.oscRows.E}}\left(a, a, P\right) - \left(\mathord{\text{l.lowestKType}}\left(a\right) : \mathbb{C}\right) \cdot P \in G, \\
G = \top
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma IsJointHarmonic.howe_argument {R C ι} [Fintype R] [Fintype C] [Fintype ι] {ε ε' l l' y}
    {T : @FockDualPair R C ε ε' ι} (hΦ : IsJointHarmonic T l l' y) G (hG : ∀ X,
  G ∈ (T.swap.oscRows X).invtSubmodule) (h0 : y ∈ G) (hc : ∀ {ν} P X, l.IsKHighest T.oscRows ν P →
  ν - l.lowestKType ∉ l.rootCone → T.oscRows X P ∈ G) (K : ∀ a b {P}, ε a = ε b → l b < l a →
  T.oscRows.E b a P ∈ G) (L : ∀ a {P}, T.oscRows.E a a P - (l.lowestKType a : ℂ)
  • P ∈ G) : G = ⊤
```

## Lean context

```lean
open MvPolynomial Submodule Int Fischer
```
