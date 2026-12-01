# Mathematical notes on `CrudeEnergy.lean`

Source file `src/New/Filling/CrudeEnergy.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> Incoherent and degenerate pairs are negligible. The second moment of the Poincaré series expands
> over pairs of rational elements congruent mod g, and discriminant gains, lattice counts and a
> weighted Schur test isolate the main term by showing that degenerate terms and pairs with different
> Levi parts are negligible and that the rest shrink where frames meet mod g. Discarding small cells
> and off-diagonal terms of Petersson-type and relative trace formulas by congruences and counts is
> known. Related work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023;
> Kowalski–Saha–Tsimerman, Local spectral equidistribution for Siegel modular forms, 2012; Blomer,
> Density theorems for GL(n), 2023.
> 
> Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).
> 
> This file: Agreeing characters with vanishing discriminant force a level; disagreeing terms
> contribute zero. Energy of a stable set: incoherent and degenerate pairs of terms are negligible.

## `Filling.amplitudeSum_eq_zero_of_not_charsAgree`

> Under the standing hypotheses, if T is stable under the rational points of 𝖴 on both sides
> and no γ in T satisfies `Filling.CharsAgree` (agreement of the finite characters on 𝖴 ∩ γ𝖴γ⁻¹),
> then the sum of amplitudes of T over every (c, s, c') vanishes.

**Lemma**

For any parameter $T$, parameter of type $\mathord{\text{S.IsStable}}\left(T\right)$ $\mathord{\text{hT}}$, parameter $c$, $s$, $c'$, assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and an instance of $\mathord{\text{S.IsAdmissible}}$ is available and an instance of $\mathord{\text{Side}}$ is available and For any parameter $\gamma$, if $\gamma$ belongs to $T$, then it is not the case that $\mathord{\text{S.CharsAgree}}\left(\gamma\right)$ holds (denoted by $h$), $\mathord{\text{S.amplitudeSum}}\left(T, c, s, c'\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \left[\mathord{\text{S.IsAdmissible}}\right],\; \left[\mathord{\text{Side}}\right],\; T,\; \mathord{\text{hT}} : \mathord{\text{S.IsStable}}\left(T\right),\; h : \forall\, \gamma,\quad \gamma \in T \Longrightarrow \neg \mathord{\text{S.CharsAgree}}\left(\gamma\right),\; c, s, c', \\
\mathord{\text{S.amplitudeSum}}\left(T, c, s, c'\right) = 0
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma Filling.amplitudeSum_eq_zero_of_not_charsAgree [StablyUnram E]
    [S.IsAdmissible] [Side] {T} (hT :
  S.IsStable T) (h : ∀ γ ∈ T, ¬S.CharsAgree γ) c s c' : S.amplitudeSum T c s c' = 0
```

## `Filling.hasCommonFlagVector_of_le`

> If γ satisfies `Filling.CharsAgree` and the frames f, γf share a vector with leading
> coefficients
> c, c' at index a, then cc̄ = c'c̄' and they share such a vector at every index b ≥ a.

**Lemma**

For any parameter $\gamma$, parameter of type $\mathord{\text{S.CharsAgree}}\left(\gamma\right)$ $\mathord{\text{hr}}$, parameter $a$, $c$, $c'$, parameter of type $\mathord{\text{HasCommonFlagVector}}\left(\gamma, c, c', a\right)$ $h$, $c \cdot \mathord{\text{star}}\left(c\right)$ equals $c' \cdot \mathord{\text{star}}\left(c'\right)$ and (For any parameter $b$, if $b$ is greater than or equal to $a$, then $\mathord{\text{HasCommonFlagVector}}\left(\gamma, c, c', b\right)$ holds).

$$
\begin{gathered}
\forall\, \gamma,\; \mathord{\text{hr}} : \mathord{\text{S.CharsAgree}}\left(\gamma\right),\; a, c, c',\; h : \mathord{\text{HasCommonFlagVector}}\left(\gamma, c, c', a\right), \\
c \cdot \mathord{\text{star}}\left(c\right) = c' \cdot \mathord{\text{star}}\left(c'\right) \land \left(\forall\, b,\quad b \ge a \Longrightarrow \mathord{\text{HasCommonFlagVector}}\left(\gamma, c, c', b\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma Filling.hasCommonFlagVector_of_le {γ} (hr : S.CharsAgree γ) a c c' (h : HasCommonFlagVector γ
  c c' a) : c * star c = c' * star c' ∧ ∀ b ≥ a, HasCommonFlagVector γ c c' b
```

## `Filling.CharsAgree.exists_hasLevel`

> If γ satisfies `Filling.CharsAgree` (the finite characters agree on 𝖴 ∩ γ𝖴γ⁻¹) and 𝗀(γ) = 0,
> then γ has level j, in the sense of `Filling.HasLevel`, for some j ≤ ϱ.
> 
> Agreeing characters force shared vectors up the flag.

**Lemma**

For any parameter $\gamma$, parameter of type $\mathord{\text{S.CharsAgree}}\left(\gamma\right)$ $\mathord{\text{hr}}$, assuming $\mathord{\text{S.termDisc}}\left(\gamma\right)$ equals $0$ (denoted by $h$), There exists parameter $j$ such that $\mathord{\text{S.HasLevel}}\left(j, \gamma\right)$ holds.

$$
\begin{gathered}
\forall\, \gamma,\; \mathord{\text{hr}} : \mathord{\text{S.CharsAgree}}\left(\gamma\right),\; h : \mathord{\text{S.termDisc}}\left(\gamma\right) = 0, \\
\exists\, j,\quad \mathord{\text{S.HasLevel}}\left(j, \gamma\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma Filling.CharsAgree.exists_hasLevel {γ} (hr : S.CharsAgree γ) (h : S.termDisc γ = 0) : ∃ j,
  S.HasLevel j γ
```

## `Filling.energy_le_of_level_pairs`

> Put 𝖽₁ = `Filling.besselEnergy`, 𝖽 = `Filling.mainEnergy`, τ = `Filling.tailScale`, ν =
> `Filling.unipCovolume`; "s fixes X" is `Filling.FixesNormAtLeast` s X.
> T stable of level j, all s ∈ Ω fixing X ≥ 1; C ≥ 𝖽₁, ≥ τ²⁰𝖽₁ if a term has `IsNormalForm`
> 0, ≥ τ¹²𝖽/X^|κ| if j > ϱ and R omits a link. If cut `Filling.linkEnergy` ≤ wν², the cut energy
> is ≤ w + C/(b³⁰4^(ϱ+1−j)).
> 
> Incoherent and degenerate pairs are negligible.

**Lemma**

For any parameter $j$, $R$, parameter of type $\forall\, \gamma,\quad \gamma \in T \Longrightarrow \mathord{\text{S.HasLevel}}\left(j, \gamma\right)$ $\mathord{\text{hc}}$, assuming if $\mathord{\text{𝔰.ϱ}}$ is less than $j$ and (There exists parameter $\Lambda$ such that $\Lambda$ does not belong to $R$), then $\frac{\mathord{\text{S.tailScale}}^{12}}{X^{\mathord{\text{𝔰.k}}}} \cdot \mathord{\text{S.mainEnergy}}$ is less than or equal to $C$ (denoted by $\mathord{\text{h₂}}$) and $\mathord{\text{linkEnergy}}\left(T, \Omega, R\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(w \cdot \mathord{\text{S.unipCovolume}}^{2}\right)$ (denoted by $h$), $\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(T\right), \Omega\right)$ is less than or equal to $w + \frac{\frac{C}{\mathord{\text{S.b}}^{30}}}{4^{\mathord{\text{j.rev.1}}}}$.

$$
\begin{gathered}
\forall\, j, R,\; \mathord{\text{hc}} : \forall\, \gamma,\quad \gamma \in T \Longrightarrow \mathord{\text{S.HasLevel}}\left(j, \gamma\right),\; \mathord{\text{h₂}} : \mathord{\text{𝔰.ϱ}} < j \to \left(\exists\, \Lambda,\quad \Lambda \notin R\right) \to \frac{\mathord{\text{S.tailScale}}^{12}}{X^{\mathord{\text{𝔰.k}}}} \cdot \mathord{\text{S.mainEnergy}} \le C,\; h : \mathord{\text{linkEnergy}}\left(T, \Omega, R\right) \le \mathord{\text{.ofReal}}\left(w \cdot \mathord{\text{S.unipCovolume}}^{2}\right), \\
\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(T\right), \Omega\right) \le w + \frac{\frac{C}{\mathord{\text{S.b}}^{30}}}{4^{\mathord{\text{j.rev.1}}}}
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma Filling.energy_le_of_level_pairs j R (hc : ∀ γ ∈ T, S.HasLevel j γ) (h₂ : 𝔰.ϱ < j →
  (∃ Λ, Λ ∉ R) → S.tailScale ^ 12 / X ^
  𝔰.k * S.mainEnergy ≤ C) (h : linkEnergy T Ω R ≤ .ofReal (w * S.unipCovolume ^ 2)) : energy
  (S.amplitudeSum T) Ω ≤ w + C / S.b ^ 30 / 4 ^ j.rev.1
```

## `Filling.energy_le_of_level_lt`

> Letters as in `Filling.energy_le_of_level_pairs`.
> T stable, all s ∈ Ω fixing X ≥ 1; C ≥ 𝖽₁, and ≥ τ²⁰𝖽₁ if a term has `IsNormalForm` 0. If each γ
> ∈ T with `Filling.CharsAgree` has a level below n ≤ ϱ+1, the cut energy is ≤ C/(b³⁰4^(ϱ+1−n)).

**Lemma**

For any parameter $n$, assuming For any parameter $\gamma$, if $\gamma$ belongs to $T$ and $\mathord{\text{S.CharsAgree}}\left(\gamma\right)$ holds, then There exists parameter $j$ such that $j$ is less than $n$ and $\mathord{\text{S.HasLevel}}\left(j, \gamma\right)$ holds (denoted by $h$), $\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(T\right), \Omega\right)$ is less than or equal to $\frac{\frac{C}{\mathord{\text{S.b}}^{30}}}{4^{\mathord{\text{n.rev.1}}}}$.

$$
\begin{gathered}
\forall\, n,\; h : \forall\, \gamma,\quad \gamma \in T \Longrightarrow \mathord{\text{S.CharsAgree}}\left(\gamma\right) \Longrightarrow \left(\exists\, j,\quad j < n \land \mathord{\text{S.HasLevel}}\left(j, \gamma\right)\right), \\
\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(T\right), \Omega\right) \le \frac{\frac{C}{\mathord{\text{S.b}}^{30}}}{4^{\mathord{\text{n.rev.1}}}}
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma Filling.energy_le_of_level_lt n (h : ∀ γ ∈ T, S.CharsAgree γ → ∃ j < n, S.HasLevel j γ) :
    energy (S.amplitudeSum T) Ω ≤ C / S.b ^ 30 / 4 ^ n.rev.1
```

## `Filling.energy_le_of_linkEnergy_le`

> Crude estimate (letters as in `Filling.energy_le_of_level_pairs`):
> T stable, all s ∈ Ω fixing X ≥ 1; C ≥ 𝖽₁, ≥ τ²⁰𝖽₁ if a term has `IsNormalForm`
> 0, ≥ τ¹²𝖽/X^|κ| if R omits a link. If cut `Filling.linkEnergy` (𝗀 ≠ 0) ≤ wν², the full energy
> is ≤ (1+b⁻⁴)²w + b⁻¹²C.
> 
> Incoherent and degenerate pairs are negligible.

**Lemma**

For any parameter $R$, assuming if (There exists parameter $\Lambda$ such that $\Lambda$ does not belong to $R$), then $\frac{\mathord{\text{S.tailScale}}^{12}}{X^{\mathord{\text{𝔰.k}}}} \cdot \mathord{\text{S.mainEnergy}}$ is less than or equal to $C$ (denoted by $\mathord{\text{h₂}}$) and $\mathord{\text{linkEnergy}}\left(T \cap \left\{ \gamma \;\middle|\; \mathord{\text{S.termDisc}}\left(\gamma\right) \ne 0 \right\}, \Omega, R\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(w \cdot \mathord{\text{S.unipCovolume}}^{2}\right)$ (denoted by $h$), $\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(\left(\sigma := \mathord{\text{.full}}\right), T\right), \Omega\right)$ is less than or equal to $\left(1 + \left(\mathord{\text{S.b}}^{4}\right)^{-1}\right)^{2} \cdot w + \left(\mathord{\text{S.b}}^{12}\right)^{-1} \cdot C$.

$$
\begin{gathered}
\forall\, R,\; \mathord{\text{h₂}} : \left(\exists\, \Lambda,\quad \Lambda \notin R\right) \to \frac{\mathord{\text{S.tailScale}}^{12}}{X^{\mathord{\text{𝔰.k}}}} \cdot \mathord{\text{S.mainEnergy}} \le C,\; h : \mathord{\text{linkEnergy}}\left(T \cap \left\{ \gamma \;\middle|\; \mathord{\text{S.termDisc}}\left(\gamma\right) \ne 0 \right\}, \Omega, R\right) \le \mathord{\text{.ofReal}}\left(w \cdot \mathord{\text{S.unipCovolume}}^{2}\right), \\
\mathord{\text{energy}}\left(\mathord{\text{S.amplitudeSum}}\left(\left(\sigma := \mathord{\text{.full}}\right), T\right), \Omega\right) \le \left(1 + \left(\mathord{\text{S.b}}^{4}\right)^{-1}\right)^{2} \cdot w + \left(\mathord{\text{S.b}}^{12}\right)^{-1} \cdot C
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma Filling.energy_le_of_linkEnergy_le R (h₂ : (∃ Λ, Λ ∉ R) →
  S.tailScale ^ 12 / X ^ 𝔰.k * S.mainEnergy ≤ C)
  (h : linkEnergy (T ∩ {γ | S.termDisc γ ≠ 0}) Ω R ≤ .ofReal (w * S.unipCovolume ^ 2)) :
  energy (S.amplitudeSum (σ := .full) T) Ω ≤ (1 + (S.b ^ 4)⁻¹) ^ 2 * w + (S.b ^ 12)⁻¹ * C
```

## Lean context

```lean
open Fin Classical ENNReal Matrix MeasureTheory MulAction Set

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}

attribute [-instance] IdemSemiring.toCanonicallyOrderedAdd IdemSemiring.toMulLeftMono
  IdemSemiring.toMulRightMono

attribute [local instance high] Side.cut

attribute [local irreducible] Filling.classGauge Filling.mainEnergy Filling.saturationIndex
  Filling.termPosition Filling.frameValueIndex link

variable [StablyUnram E]

variable [ok : S.IsAdmissible] {C w : ℝ} (hC : 0 ≤ C) {Ω : Set _} {T X} (hT : S.IsStable T)
  (h₁ : (∃ γ ∈ T, ∃ c c', ∃ s ∈ Ω, γ ∈ S.termsOver c s c' ∧ IsNormalForm 0 γ) →
  S.tailScale ^ 20 * S.besselEnergy ≤ C)
  (hx : X ≠ 0) (hq : ∀ s ∈ Ω, S.FixesNormAtLeast s X) (hw : 0 ≤ w) (hz : S.besselEnergy ≤ C)

include hC hT h₁ hx hq hw hz

omit hw in
```
