# Mathematical notes on `CrystallinePeriodMatrix.lean`

Source file `src/Lib/PadicHodge/WachKisin/CrystallinePeriodMatrix.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> This file: Period matrix of a crystalline lattice with Frobenius matrix and Hodge basis.

## `Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed`

**Lemma**

For any parameter of type $\mathord{\text{Bcris}}$ $b$, assuming For any parameter $g$, $\mathord{\text{𝒥.toGp}}\left(g\right) \cdot b$ equals $b$ (denoted by $\mathord{\text{hb}}$), There exists parameter $s$ such that $s$ belongs to $\mathord{\text{c.bicommutant}}$ and $s$ equals $b$.

$$
\begin{gathered}
\forall\, b : \mathord{\text{Bcris}},\; \mathord{\text{hb}} : \forall\, g,\quad \mathord{\text{𝒥.toGp}}\left(g\right) \cdot b = b, \\
\exists\, s,\quad s \in \mathord{\text{c.bicommutant}} \land s = b
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed {b : Bcris} (hb : ∀ g, 𝒥.toGp g • b =
  b) : ∃ s ∈ c.bicommutant, s = b
```

## `Lift.Chart.IsChartOf.exists_isPeriodMatrix`

> Let j(Γ) contain the fixer of Λ and θ(z), T be crystalline with basis e and jumps in [−a,
> b]. There are an invertible M over B with invariant columns and a unit v of A_inf, Eτv = μ,
> with U = (Eτ)^aM a period matrix over B^+ for (a + b, v^a).

**Lemma**

For any parameter of type $\mathord{\text{IsCrystalline}}\left(\rho\right)$ $h$, parameter $e$, assuming For any parameter $k$, if $\mathord{\text{jump}}\left(\rho, \mathord{\text{ofId}}\,\ldots, k\right)$ does not equal $0$, then $-a$ is less than or equal to $k$ and $k$ is less than or equal to $b$ (denoted by $\mathord{\text{hab}}$), There exists parameter of type $\mathord{\text{GL}}\left(\iota, \mathord{\text{Bcris}}\right)$ $M$ such that There exists parameter $U$, $v$ such that $\left(\forall\, g,\quad \mathord{\text{repMatrix}}\left(\rho, e, g\right).\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)\right) \cdot \mathord{\text{M.1.map}}\left(\left(\mathord{\text{toGp}}\left(g\right) \cdot \mathord{\cdot}\right)\right) = \mathord{\text{M.1}}\right)$ holds and ($\mathord{\text{c.E}} \cdot \mathord{\text{tau}} \cdot \mathord{\text{v.1}}$ equals $\mathord{\text{mu}}$ and ($\mathord{\text{c.IsPeriodMatrix}}\left(U, a + b, v^{a}\right)$ holds and $\mathord{\text{U.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)$ equals $\left(\mathord{\text{c.E}} \cdot \mathord{\text{tau}}\right)^{a} \cdot \mathord{\text{M.1}}$)).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCrystalline}}\left(\rho\right),\; e,\; \mathord{\text{hab}} : \forall\, k,\quad \mathord{\text{jump}}\left(\rho, \mathord{\text{ofId}}\,\ldots, k\right) \ne 0 \Longrightarrow -a \le k \land k \le b, \\
\exists\, M : \mathord{\text{GL}}\left(\iota, \mathord{\text{Bcris}}\right),\quad \exists\, U, v,\quad \left(\forall\, g,\quad \mathord{\text{repMatrix}}\left(\rho, e, g\right).\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)\right) \cdot \mathord{\text{M.1.map}}\left(\left(\mathord{\text{toGp}}\left(g\right) \cdot \mathord{\cdot}\right)\right) = \mathord{\text{M.1}}\right) \land \mathord{\text{c.E}} \cdot \mathord{\text{tau}} \cdot \mathord{\text{v.1}} = \mathord{\text{mu}} \land \mathord{\text{c.IsPeriodMatrix}}\left(U, a + b, v^{a}\right) \land \mathord{\text{U.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right) = \left(\mathord{\text{c.E}} \cdot \mathord{\text{tau}}\right)^{a} \cdot \mathord{\text{M.1}}
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma Lift.Chart.IsChartOf.exists_isPeriodMatrix (h : IsCrystalline ρ) e (hab : ∀ k,
  jump ρ (ofId ..) k ≠ 0 → -a ≤ k ∧ k ≤ b) : ∃ M : GL ι Bcris, ∃ U v,
  (∀ g, (repMatrix ρ e g).map (algebraMap _ _) * M.1.map (toGp g • ·) = M.1) ∧ c.E * tau * v.1 =
  mu ∧ c.IsPeriodMatrix U (a + b) (v ^ a) ∧ U.map (algebraMap ..) = (c.E * tau) ^
  a • M.1
```

## Lean context

```lean
open RingHom Algebra BdRPlus Function Matrix algebraMap Module.Basis

seal Module.Basis.baseChange

attribute [local simp ←] IsScalarTower.algebraMap_apply

attribute [local simp] AlgHom.map_smul_of_tower comp_def dotProduct hodgeMatrix mul_assoc smul_smul

variable {p} [ThePrime p] {T Γ ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Fintype ι]
  [𝒥 : OverGp Γ p] {ρ : Representation ℤ_[p] Γ T} (a b : ℕ) {c} (hc : Lift.Chart.IsChartOf c 𝒥.toGp)

include hc
```
