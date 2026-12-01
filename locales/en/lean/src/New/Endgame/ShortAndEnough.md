# Mathematical notes on `ShortAndEnough.lean`

Source file `src/New/Endgame/ShortAndEnough.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Choice of the level prime. The level is a prime N, found in a short window, whose logarithm is
> within a small error of the total excess of the lifts' size over their expected divisibility, per
> unit of order. This standard choice of data by an explicit formula makes the level pay these
> excesses, so the size bound for the chain is the main amount minus the prime sum, up to a small
> error.
> 
> Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).
> 
> This file: Theorem A (`Data.short_forms`: projected Poincaré series of integral forms have small
> lifts and small index), Theorem B (`Data.enough_forms`: few translates nearly span), the remainder
> as prime sums. N itself is `Data.N` (New.Seesaw.IndexTypes).

## `exists_rat_log_eq_and_padic_norm_eq`

> For a finite set T of primes and integers g_l vanishing outside T, there is a rational q > 0
> with log q = ∑_{l∈T} g_l log l and l-adic absolute value |l|^{g_l} at every prime l.

**Lemma**

For any parameter $T$, parameter of type $\mathbb{N} \to \mathbb{Z}$ $g$, parameter of type $\forall\, l,\quad l \in T \Longrightarrow \mathord{\text{l.Prime}}$ $\mathord{\text{hT}}$, assuming For any parameter $l$, if $l$ does not belong to $T$, then $g\left(l\right)$ equals $0$ (denoted by $h$), There exists rational number $q$ such that $0$ is less than $q$ and ($\mathord{\text{log}}\left(q\right)$ equals $\sum_{l \in T} g\left(l\right) \cdot \mathord{\text{log}}\left(l\right)$ and (For any parameter $l$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available, $\left\lVert \left(q : \mathord{\text{ℂ\_}}\left[l\right]\right) \right\rVert$ equals $\left\lVert \left(l : \mathord{\text{ℂ\_}}\left[l\right]\right) \right\rVert^{g\left(l\right)}$)).

$$
\begin{gathered}
\forall\, T,\; g : \mathbb{N} \to \mathbb{Z},\; \mathord{\text{hT}} : \forall\, l,\quad l \in T \Longrightarrow \mathord{\text{l.Prime}},\; h : \forall\, l,\quad l \notin T \Longrightarrow g\left(l\right) = 0, \\
\exists\, q\in \mathbb{Q},\quad 0 < q \land \mathord{\text{log}}\left(q\right) = \sum_{l \in T} g\left(l\right) \cdot \mathord{\text{log}}\left(l\right) \land \left(\forall\, l,\;\left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\quad \left\lVert \left(q : \mathord{\text{ℂ\_}}\left[l\right]\right) \right\rVert = \left\lVert \left(l : \mathord{\text{ℂ\_}}\left[l\right]\right) \right\rVert^{g\left(l\right)}\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma exists_rat_log_eq_and_padic_norm_eq T (g : ℕ → ℤ) (hT : ∀ l ∈ T, l.Prime) (h : ∀ l ∉ T,
  g l = 0) : ∃ q : ℚ, 0 < q ∧ log q = ∑ l ∈ T, g l * log l ∧
  ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ g l
```

## `Data.mainHeight`

> The main term h_main = m·k·𝖴 of the height, with 𝖴 = `Data.dirCost` the cost of one
> direction.

**Definition**

define $\mathord{\text{Data.mainHeight}}$ as $\mathord{\text{D.m}} \cdot \mathord{\text{D.k}} \cdot \mathord{\text{D.dirCost}}$.

$$
\mathord{\text{Data.mainHeight}} = \mathord{\text{D.m}} \cdot \mathord{\text{D.k}} \cdot \mathord{\text{D.dirCost}}
$$

**Lean declaration (line 32)**

```lean
noncomputable def Data.mainHeight := D.m * D.k * D.dirCost
```

## `Data.mainAsk`

> The number a(log a − 1 − ℓ − w̄), ℓ = `chowlaSelbergConst` d, w̄ the mean of log w(τ) over the
> infinite places τ and w = `Data.nominalWeight`.

**Definition**

define $\mathord{\text{Data.mainAsk}}$ as $\mathord{\text{D.a}} \cdot \left(\mathord{\text{log}}\left(\mathord{\text{D.a}}\right) - 1 - \mathord{\text{chowlaSelbergConst}}\left(\mathord{\text{P.d}}\right) - \frac{\sum_{\tau} \mathord{\text{D.nominalWeight}}\left(\tau\right).\mathord{\text{log}}}{\mathord{\text{D.f}}}\right)$.

$$
\mathord{\text{Data.mainAsk}} = \mathord{\text{D.a}} \cdot \left(\mathord{\text{log}}\left(\mathord{\text{D.a}}\right) - 1 - \mathord{\text{chowlaSelbergConst}}\left(\mathord{\text{P.d}}\right) - \frac{\sum_{\tau} \mathord{\text{D.nominalWeight}}\left(\tau\right).\mathord{\text{log}}}{\mathord{\text{D.f}}}\right)
$$

**Lean declaration (line 36)**

```lean
noncomputable def Data.mainAsk :=
  D.a * (log D.a - 1 - chowlaSelbergConst P.d - (∑ τ, (D.nominalWeight τ).log) / D.f)
```

## `Data.remainder`

> The remainder rem: the sum over the tops τ of the differences Ask(a, τ) − `Data.mainAsk`, with
> Ask =
> `Data.primeSum`.

**Definition**

define $\mathord{\text{Data.remainder}}$ as $\sum_{\tau \in \mathord{\text{D.tops}}} \left(\mathord{\text{D.primeSum}}\left(\mathord{\text{D.a}}, \tau\right) - \mathord{\text{D.mainAsk}}\right)$.

$$
\mathord{\text{Data.remainder}} = \sum_{\tau \in \mathord{\text{D.tops}}} \left(\mathord{\text{D.primeSum}}\left(\mathord{\text{D.a}}, \tau\right) - \mathord{\text{D.mainAsk}}\right)
$$

**Lean declaration (line 42)**

```lean
noncomputable def Data.remainder := ∑ τ ∈ D.tops, (D.primeSum D.a τ - D.mainAsk)
```

## `Data.heightPerRow_le`

> The height per row h₀ = `Data.heightPerRow` is at most h_main − m·rem + fa log³ b, with
> h_main = `Data.mainHeight` and rem = `Data.remainder`.
> 
> Choice of the level prime.

**Lemma**

$\mathord{\text{D.heightPerRow}}$ is less than or equal to $\mathord{\text{D.mainHeight}} - \mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} + \mathord{\text{D.budget}}$.

$$
\mathord{\text{D.heightPerRow}} \le \mathord{\text{D.mainHeight}} - \mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} + \mathord{\text{D.budget}}
$$

**Lean declaration (line 48)**

```lean
lemma Data.heightPerRow_le : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + D.budget
```

## `Data.abs_mainHeight_add_remainder_le`

> Crude bound: |h_main| + m·|rem| ≤ b² x⁹⁹, with h_main = `Data.mainHeight` and rem =
> `Data.remainder`.

**Lemma**

$\left\lvert \mathord{\text{D.mainHeight}} \right\rvert + \mathord{\text{D.m}} \cdot \left\lvert \mathord{\text{D.remainder}} \right\rvert$ is less than or equal to $\mathord{\text{D.b}}^{2} \cdot \mathord{\text{D.x}}^{99}$.

$$
\left\lvert \mathord{\text{D.mainHeight}} \right\rvert + \mathord{\text{D.m}} \cdot \left\lvert \mathord{\text{D.remainder}} \right\rvert \le \mathord{\text{D.b}}^{2} \cdot \mathord{\text{D.x}}^{99}
$$

**Lean declaration (line 74)**

```lean
lemma Data.abs_mainHeight_add_remainder_le : |D.mainHeight| + D.m * |D.remainder| ≤
  D.b ^ 2 * D.x ^ 99
```

## `Data.remainder_eq`

> The remainder in terms of prime sums: rem = a·(#thick·(R_{N₀}(x) − R_{N₀}(x₁)) +
> #tops·R₁(x₁)), where R_M = `primeError` and #thick, #tops count the thick places and the tops.

**Lemma**

$\mathord{\text{D.remainder}}$ equals $\mathord{\text{D.a}} \cdot \left(\#\mathord{\text{D.thick}} \cdot \left(\mathord{\text{primeError}}\left(\mathord{\text{P.d}}, \mathord{\text{P.N₀}}, \mathord{\text{D.x}}\right) - \mathord{\text{primeError}}\left(\mathord{\text{P.d}}, \mathord{\text{P.N₀}}, \mathord{\text{D.x₁}}\right)\right) + \#\mathord{\text{D.tops}} \cdot \mathord{\text{primeError}}\left(\mathord{\text{P.d}}, 1, \mathord{\text{D.x₁}}\right)\right)$.

$$
\mathord{\text{D.remainder}} = \mathord{\text{D.a}} \cdot \left(\#\mathord{\text{D.thick}} \cdot \left(\mathord{\text{primeError}}\left(\mathord{\text{P.d}}, \mathord{\text{P.N₀}}, \mathord{\text{D.x}}\right) - \mathord{\text{primeError}}\left(\mathord{\text{P.d}}, \mathord{\text{P.N₀}}, \mathord{\text{D.x₁}}\right)\right) + \#\mathord{\text{D.tops}} \cdot \mathord{\text{primeError}}\left(\mathord{\text{P.d}}, 1, \mathord{\text{D.x₁}}\right)\right)
$$

**Lean declaration (line 86)**

```lean
lemma Data.remainder_eq : D.remainder = D.a * (#D.thick *
  (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁)
```

## `Data.scaledInclusion`

> The map i_N from the ramified columns to the columns: the inclusion times the non-zero
> constant chosen from the seesaw identity `Data.seesaw`.

**Definition**

define $\mathord{\text{Data.scaledInclusion}}$ as $\mathord{\text{D.seesaw.choose.1}} \cdot \mathord{\text{D.ramifiedColumns.subtype}}$.

$$
\mathord{\text{Data.scaledInclusion}} = \mathord{\text{D.seesaw.choose.1}} \cdot \mathord{\text{D.ramifiedColumns.subtype}}
$$

**Lean declaration (line 116)**

```lean
noncomputable def Data.scaledInclusion := D.seesaw.choose.1 • D.ramifiedColumns.subtype
```

## `Data.projectedPoincare`

> For s in the finite group 𝖦, the linear map |𝖦|·e₀ s P i_N from the ramified columns to the
> rows, P the Poincaré series `Data.poincare`.

**Abbreviation**

Given parameter of type $\mathord{\text{D.G}}$ $s$, define $\mathord{\text{Data.projectedPoincare}}\left(s\right)$ as $\mathord{\text{D.goodProjTranslate}}\left(s\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.poincare}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.scaledInclusion}}\right)$ with values of type $\mathord{\text{D.ramifiedColumns}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.rows}}$.

$$
\mathord{\text{Data.projectedPoincare}}\left(s\right) = \mathord{\text{D.goodProjTranslate}}\left(s\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.poincare}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.scaledInclusion}}\right)
$$

**Lean declaration (line 120)**

```lean
noncomputable abbrev Data.projectedPoincare (s : D.G) : D.ramifiedColumns →ₗ[ℂ] D.rows :=
  D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.scaledInclusion
```

## `Data.integralRamified`

> The set of ramified columns that are integral (`integralFormsAt` with d = 1) at every place ι
> above l, for every prime l.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 125)**

```lean
abbrev Data.integralRamified :=
  {φ : D.ramifiedColumns | ∀ l [Fact l.Prime] [PadicPlace l], φ.1.1 ∈ integralFormsAt D.Column 1}
```

## `Data.IndexLe`

> Index at most δ: some e has ∑_{l∈U} e_l ≤ δ for all finite U; for ι above l, ϑ prime to l, an
> O_ι-matrix u with |det u| ≥ exp(−e_l) turns y into rows with ι-integral lifts `Data.Θ`.

**Definition of the proposition**

For any parameter $n$, parameter of type $\mathord{\text{Fin}}\left(n\right) \to \mathord{\text{D.rows}}$ $y$, parameter $\delta$, There exists parameter of type $\mathbb{N} \to \mathbb{R}$ $e$ such that (For any parameter $U$, $\sum_{l \in U} e\left(l\right)$ is less than or equal to $\delta$) and (For any parameter $l$, parameter of type $\mathord{\text{PadicPlace}}\left(l\right)$ $\iota$, parameter $\mathord{\text{ϑ}}$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available, if $\mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ holds, then There exists parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{embValRing}}\right)$ $u$ such that $\left(-e\left(l\right)\right).\mathord{\text{exp}}$ is less than or equal to $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{u.det}}\right) \right\rVert$ and (For any parameter $i$, $\mathord{\text{D.Θ}}\left(\mathord{\text{ϑ}}, \sum_{k} u\left(i, k\right) \cdot y\left(k\right)\right)$ belongs to $\mathord{\text{integralForms}}\left(\iota\right)$)).

$$
\begin{gathered}
\forall\, n,\; y : \mathord{\text{Fin}}\left(n\right) \to \mathord{\text{D.rows}},\; \delta, \\
\exists\, e : \mathbb{N} \to \mathbb{R},\quad \left(\forall\, U,\quad \sum_{l \in U} e\left(l\right) \le \delta\right) \land \left(\forall\, l,\;\left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\;\iota : \mathord{\text{PadicPlace}}\left(l\right),\;\mathord{\text{ϑ}},\quad \mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right) \Longrightarrow \left(\exists\, u : \mathord{\text{Matrix}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{embValRing}}\right),\quad \left(-e\left(l\right)\right).\mathord{\text{exp}} \le \left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{u.det}}\right) \right\rVert \land \left(\forall\, i,\quad \mathord{\text{D.Θ}}\left(\mathord{\text{ϑ}}, \sum_{k} u\left(i, k\right) \cdot y\left(k\right)\right) \in \mathord{\text{integralForms}}\left(\iota\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
def Data.IndexLe {n} (y : Fin n → D.rows) δ := ∃ e : ℕ → ℝ, (∀ U, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ, l.Coprime ϑ.levelNorm → ∃ u :
  Matrix _ _ embValRing, (-e l).exp ≤ ‖ιₚ u.det‖ ∧ ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι
```

## `Data.short_forms`

> Short forms: for some rational q > 0 and B_s = q·`Data.projectedPoincare` s, (a) the φ in
> `Data.integralRamified` with ‖Θ₁B_sφ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b) for all s, σ span the
> ramified columns; (b) for t ⊆ 𝖦, every finite family in ⋃_{s∈t} B_s(`Data.integralRamified`) has
> index (`Data.IndexLe`) at most |t|·dim(columns)·𝓑, where 𝓑 = `Data.budget`.

**Lemma**

There exists parameter $q$ such that $q$ is greater than $\left(0 : \mathbb{Q}\right)$ and (There exists parameter $B$ such that $B$ equals $\left(q : \mathbb{C}\right) \cdot \mathord{\text{D.projectedPoincare}}$ and ((There exists parameter $S$ such that $S$ is contained in $\mathord{\text{D.integralRamified}}$ and ($\mathord{\text{span}}\left(\mathbb{C}, S\right)$ equals $\top$ and (For any parameter $\varphi$, if $\varphi$ belongs to $S$, then For any parameter $s$, $\sigma$, $\mathord{\text{D.Θ}}\left(1, B\left(s, \varphi\right)\right).\mathord{\text{normSqAt}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{D.mainHeight}} - \mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} + \mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right)$))) and (For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{D.G}}\right)$ $t$, parameter $n$, parameter of type $\mathord{\text{Fin}}\left(n\right) \to \mathord{\text{\_}}$ $y$, if $\left(\forall\, i,\quad y\left(i\right) \in \mathord{\text{Set.image2}}\left(\left(B\left(\mathord{\cdot}\right)\right), t, \mathord{\text{D.integralRamified}}\right)\right)$ holds, then $\mathord{\text{D.IndexLe}}\left(y, \#t \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right) \cdot \mathord{\text{D.budget}}\right)$ holds))).

$$
\exists\, q,\quad q > \left(0 : \mathbb{Q}\right) \land \left(\exists\, B,\quad B = \left(q : \mathbb{C}\right) \cdot \mathord{\text{D.projectedPoincare}} \land \left(\exists\, S,\quad S \subseteq \mathord{\text{D.integralRamified}} \land \mathord{\text{span}}\left(\mathbb{C}, S\right) = \top \land \left(\forall\, \varphi,\quad \varphi \in S \Longrightarrow \left(\forall\, s, \sigma,\quad \mathord{\text{D.Θ}}\left(1, B\left(s, \varphi\right)\right).\mathord{\text{normSqAt}}\left(\sigma\right) \le \mathord{\text{exp}}\left(\mathord{\text{D.mainHeight}} - \mathord{\text{D.m}} \cdot \mathord{\text{D.remainder}} + \mathord{\text{D.logB}} \cdot \mathord{\text{D.budget}}\right)\right)\right)\right) \land \left(\forall\, t : \mathord{\text{Finset}}\left(\mathord{\text{D.G}}\right),\;n,\;y : \mathord{\text{Fin}}\left(n\right) \to \mathord{\text{\_}},\quad \left(\forall\, i,\quad y\left(i\right) \in \mathord{\text{Set.image2}}\left(\left(B\left(\mathord{\cdot}\right)\right), t, \mathord{\text{D.integralRamified}}\right)\right) \Longrightarrow \mathord{\text{D.IndexLe}}\left(y, \#t \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right) \cdot \mathord{\text{D.budget}}\right)\right)\right)
$$

**Lean declaration (line 138)**

```lean
lemma Data.short_forms : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget)
```

## `Data.enough_forms`

> Enough forms: columns and rows are non-zero, and for some set t ⊂ 𝖦 with #t·dim(columns) ≤
> 5D log(1 + b²), D = dim(rows), the images of the maps `Data.projectedPoincare` s, s ∈ t, span
> dimension at least (1 − 4/b²)D.

This declaration is shown in the original Lean. Unsupported symbol ↥.

**Lean declaration (line 173)**

```lean
lemma Data.enough_forms : 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
  ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤
  finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := have := D.columnCoords.nontrivial
  ⟨finrank_pos, D.finrank_rows_ne_zero.pos, (exists_few_translates (W :=
    D.rows) (HasLogBound.pos D) (D.ramifiedColumns_fill_rows _)).imp fun _ ↦ .imp (by simp)
    (·.trans (mod_cast finrank_mono (iSup₂_mono fun _ _ _ ⟨φ, e⟩ ↦ ⟨⟨_, φ, rfl⟩, e⟩)))⟩
```

## Lean context

```lean
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm

variable {P} (D : Data P)
```
