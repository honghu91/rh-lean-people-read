# Mathematical notes on `ProjectiveCount.lean`

Source file `src/Lib/ClassField/GreenbergWiles/ProjectiveCount.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
> Lib.ClassField.GreenbergWiles.GreenbergWilesBound).
> 
> This file: Count of trivialised cocycles for a projective module (Euler characteristic type
> formula).

## `SplitPlaces.card_trivialised_of_isHigmanProjective`

> Let V be finite, l-torsion, U-fixed, with Higman's property, z − n injective on V, and let U
> fix zr/rⁿ whenever r^l is an N-unit and all φ_i fix r. Trivialised cocycles number at most
> (#V)^{#ι+1}, exactly so if K is totally complex and z = n on μ_l.

**Lemma**

For any parameter $G$, $K$, $R$, $\iota$, natural number $l$, $N$, parameter of type $\mathord{\text{DiscreteModule}}\left(R, G\right)$ $V$, parameter $I$, $U$, parameter of type $\mathord{\text{SplitPlaces}}\left(l, N, I, U, \iota\right)$ $s$, parameter $z$, $n$, parameter of type $\mathord{\text{V.FiniteKilledFixedInj}}\left(l, U, z, n\right)$ $x$, parameter of type $\mathord{\text{V.IsHigmanProjective}}\left(\mathord{\text{U.1.1}}\right)$ $h$, assuming $G$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and $K$ is a field and an instance of $\mathord{\text{EmbeddedNumberField}}\left(K\right)$ is available and an instance of $\mathord{\text{MulSemiringAction}}\left(G, \Omega\right)$ is available and an instance of $\mathord{\text{IsProGalois}}\left(G, K, \Omega\right)$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and $N$ is nonzero and $\iota$ is a finite type and For any parameter $r$, if $l \cdot r$ belongs to $\mathord{\text{fixedSUnits}}\left(N, U\right)$ and (For any parameter $i$, $\mathord{\text{unitsRep}}\left(\mathord{\text{s.φ}}\left(i\right), r\right)$ equals $r$), then $\mathord{\text{unitsRep}}\left(z, r\right) - n \cdot r$ belongs to $\mathord{\text{unitsModule}}\left(\mathord{\text{U.1.1}}\right).\mathord{\text{H0}}$ (denoted by $m$), $\mathord{\text{V.HasFewCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I, \mathord{\text{card}}\left(\iota\right) + 1\right)$ holds and (if $\mathord{\text{cycCharMod}}\left(\Omega, l, z\right).1$ equals $n$ and $\mathord{\text{IsTotallyComplex}}\left(K\right)$ holds, then $\mathord{\text{Nat.card}}\left(\mathord{\text{V.trivialisedCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I\right)\right)$ equals $\mathord{\text{.card}}\left(V\right)^{\mathord{\text{card}}\left(\iota\right) + 1}$).

$$
\begin{gathered}
\forall\, G, K, R, \iota,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(K\right)\right],\; \left[\mathord{\text{MulSemiringAction}}\left(G, \Omega\right)\right],\; \left[\mathord{\text{IsProGalois}}\left(G, K, \Omega\right)\right],\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; l, N\in \mathbb{N},\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \left[N\ne 0\right],\; V : \mathord{\text{DiscreteModule}}\left(R, G\right),\; I, U,\; s : \mathord{\text{SplitPlaces}}\left(l, N, I, U, \iota\right),\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; z, n,\; x : \mathord{\text{V.FiniteKilledFixedInj}}\left(l, U, z, n\right),\; h : \mathord{\text{V.IsHigmanProjective}}\left(\mathord{\text{U.1.1}}\right),\; m : \forall\, r,\quad l \cdot r \in \mathord{\text{fixedSUnits}}\left(N, U\right) \Longrightarrow \left(\forall\, i,\quad \mathord{\text{unitsRep}}\left(\mathord{\text{s.φ}}\left(i\right), r\right) = r\right) \Longrightarrow \mathord{\text{unitsRep}}\left(z, r\right) - n \cdot r \in \mathord{\text{unitsModule}}\left(\mathord{\text{U.1.1}}\right).\mathord{\text{H0}}, \\
\mathord{\text{V.HasFewCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I, \mathord{\text{card}}\left(\iota\right) + 1\right) \land \left(\mathord{\text{cycCharMod}}\left(\Omega, l, z\right).1 = n \Longrightarrow \mathord{\text{IsTotallyComplex}}\left(K\right) \Longrightarrow \mathord{\text{Nat.card}}\left(\mathord{\text{V.trivialisedCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I\right)\right) = \mathord{\text{.card}}\left(V\right)^{\mathord{\text{card}}\left(\iota\right) + 1}\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma SplitPlaces.card_trivialised_of_isHigmanProjective {G K R ι} [Group G] [TopologicalSpace G]
  [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {l N :
  ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G} {I U} (s : SplitPlaces l N I U ι) [Fintype
  ι] {z n} (x : V.FiniteKilledFixedInj l U z n) (h : V.IsHigmanProjective U.1.1) (m : ∀ r, l • r ∈
  fixedSUnits N U → (∀ i, unitsRep (s.φ i) r = r) → unitsRep z r - n • r ∈ (unitsModule U.1.1).H0) :
  V.HasFewCocycles (PlaceAboveS N) I (card ι + 1) ∧ ((cycCharMod Ω l z).1 = n → IsTotallyComplex K →
  Nat.card (V.trivialisedCocycles (PlaceAboveS N) I) = .card V ^ (card ι + 1))
```

## Lean context

```lean
open NumberField Classical Nat NeZero Fintype AddSubgroup Finset Submodule AddMonoidHom Fint

attribute [local simp] funext_iff
```
