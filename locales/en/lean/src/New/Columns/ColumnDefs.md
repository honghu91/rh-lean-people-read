# Mathematical notes on `ColumnDefs.lean`

Source file `src/New/Columns/ColumnDefs.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: the primes of E dividing π; the levels on the spaces X_j; columns, that is, algebraic
> forms on X_0 (not the columns of a Young diagram, nor `IsColumn`); branching and restriction from
> X_m to Y_m.

## `π_ne_zero`

**Lemma**

$\mathord{\text{D.π}}$ does not equal $0$.

$$
\mathord{\text{D.π}} \ne 0
$$

**Lean declaration (line 22)**

```lean
@[simp] lemma π_ne_zero : D.π ≠ 0
```

## `piPlaces`

> The finite set of primes w of E dividing π = `Data.π`, where ππ̄ = N (`Data.π_mul_star`).

**Definition**

define $\mathord{\text{piPlaces}}$ as $\mathord{\text{finite\_factors}}\left(\mathord{\text{span\_singleton\_eq\_bot.ne.2}}\left(\mathord{\text{D.π\_ne\_zero}}\right)\right).\mathord{\text{toFinset}}$ with values of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right)\right)$.

$$
\mathord{\text{piPlaces}} = \mathord{\text{finite\_factors}}\left(\mathord{\text{span\_singleton\_eq\_bot.ne.2}}\left(\mathord{\text{D.π\_ne\_zero}}\right)\right).\mathord{\text{toFinset}}
$$

**Lean declaration (line 25)**

```lean
def piPlaces : Finset (FinPlace D.E) :=
  (finite_factors (span_singleton_eq_bot.ne.2 D.π_ne_zero)).toFinset
```

## `mem_piPlaces`

**Lemma**

$w$ belongs to $\mathord{\text{D.piPlaces}}$ if and only if $\mathord{\text{D.π}}$ belongs to $\mathord{\text{w.1}}$.

$$
w \in \mathord{\text{D.piPlaces}} \iff \mathord{\text{D.π}} \in \mathord{\text{w.1}}
$$

**Lean declaration (line 28)**

```lean
lemma mem_piPlaces : w ∈ D.piPlaces ↔ D.π ∈ w.1
```

## `isSplitLevel_piPlaces`

**Lemma**

$\mathord{\text{IsSplitLevel}}\left(\mathord{\text{D.piPlaces}}, \mathord{\text{D.N}}\right)$ holds.

$$
\mathord{\text{IsSplitLevel}}\left(\mathord{\text{D.piPlaces}}, \mathord{\text{D.N}}\right)
$$

**Lean declaration (line 30)**

```lean
protected lemma isSplitLevel_piPlaces : IsSplitLevel D.piPlaces D.N
```

## `card_piPlaces`

> The number of primes w of E dividing π equals f, the number of infinite places of E.

**Lemma**

$\#\mathord{\text{D.piPlaces}}$ equals $\mathord{\text{D.f}}$.

$$
\#\mathord{\text{D.piPlaces}} = \mathord{\text{D.f}}
$$

**Lean declaration (line 35)**

```lean
lemma card_piPlaces : #D.piPlaces = D.f
```

## `columnLevel`

> The level of stage j: elements of the principal level π̄₀π̄₁ on X_j whose last row is
> congruent to (0, …, 0, 1) modulo π.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 42)**

```lean
def columnLevel :=
  D.chosenLevel (n := D.X j) ⊓ (congruenceGL (Ô _ ∙ algebraMap _ _ D.π) Sum.inr).subgroupOf _
```

## `principalLevel_le_columnLevel`

**Lemma**

$\mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{D.piGBar}} \cdot \mathord{\text{D.π}}\right)$ is less than or equal to $\mathord{\text{D.columnLevel}}\left(j\right)$.

$$
\mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{D.piGBar}} \cdot \mathord{\text{D.π}}\right) \le \mathord{\text{D.columnLevel}}\left(j\right)
$$

**Lean declaration (line 45)**

```lean
lemma principalLevel_le_columnLevel : principalLevel _ (D.piGBar * D.π) ≤ D.columnLevel j
```

## `isLevel_columnLevel`

**Typeclass instance**

Given parameter $j$, provide an instance of $\mathord{\text{IsLevel}}\left(\mathord{\text{D.columnLevel}}\left(j\right)\right)$.

$$
\mathord{\text{IsLevel}}\left(\mathord{\text{D.columnLevel}}\left(j\right)\right)
$$

**Lean declaration (line 49)**

```lean
instance isLevel_columnLevel {j} : IsLevel (D.columnLevel j)
```

## `lastIndexEquiv`

> A chosen bijection between Y_m and the indices of X_m other than the last, which have the same
> cardinality.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 54)**

```lean
def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m := equivOfCardEq (by simp; grind [ϱ])
```

## `branching`

> An integer matrix from weight κ on X_m to weight `Data.columnsY` on Y_m, chosen with the
> branching properties (GL_{n+1} to GL_n) of `exists_branching_matrix`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 58)**

```lean
def branching := Classical.indefiniteDescription _ (exists_branching_matrix (fun _ ↦
  D.lastIndexEquiv.sumCongr (.refl _)) D.columnsY D.k (D.lastEntry D.m) (D.lastEntry D.m)
  (tsub_add_cancel_of_le (by grind [Pi.le_def] : (fun _ ↦ D.keptColumns) ≤ D.κ))
  (by bound) (by grind) (by simp (disch := grind [dvd_mul_left]) [ite_eq_right, card_congr
  D.lastIndexEquiv, keptColumns, reducedHalfGap, n, Nat.sub_right_comm _ 1, Nat.dvd_sub_iff_right]))
```

## `card_X`

**Lemma**

$\mathord{\text{card}}\left(\mathord{\text{D.X}}\left(j\right)\right)$ equals $\mathord{\text{D.n}}\left(j\right)$.

$$
\mathord{\text{card}}\left(\mathord{\text{D.X}}\left(j\right)\right) = \mathord{\text{D.n}}\left(j\right)
$$

**Lean declaration (line 64)**

```lean
lemma card_X : card (D.X j) = D.n j
```

## `classAut_columnLevel_eq_bot`

**Lemma**

For any parameter $g$, $\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{D.columnLevel}}\left(0\right), g\right)$ equals $\bot$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{D.columnLevel}}\left(0\right), g\right) = \bot
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma classAut_columnLevel_eq_bot : ∀ g, classAut stdRatPoints (D.columnLevel 0) g = ⊥
```

## `Column`

> The space of columns: algebraic forms on X_0 of weight (κ, 0) fixed by the level
> `Data.columnLevel` of stage 0.

**Abbreviation**

define $\mathord{\text{Column}}$ as $\mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\left(\mathord{\text{D.κ}}, \mathord{\text{D.lastEntry}}\left(0\right)\right), \mathord{\text{D.columnLevel}}\left(0\right)\right)$.

$$
\mathord{\text{Column}} = \mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\left(\mathord{\text{D.κ}}, \mathord{\text{D.lastEntry}}\left(0\right)\right), \mathord{\text{D.columnLevel}}\left(0\right)\right)
$$

**Lean declaration (line 71)**

```lean
abbrev Column := levelSpace (algFormRep D.κ (D.lastEntry 0)) (D.columnLevel 0)
```

## `Stage`

> The space of smooth algebraic forms on X_j of weight (κ, e_j), with e_j = `Data.lastEntry` j.

**Abbreviation**

define $\mathord{\text{Stage}}$ as $\mathord{\text{AlgForm}}\left(\mathord{\text{D.X}}\left(j\right), \mathord{\text{D.κ}}, \mathord{\text{D.lastEntry}}\left(j\right)\right)$.

$$
\mathord{\text{Stage}} = \mathord{\text{AlgForm}}\left(\mathord{\text{D.X}}\left(j\right), \mathord{\text{D.κ}}, \mathord{\text{D.lastEntry}}\left(j\right)\right)
$$

**Lean declaration (line 74)**

```lean
abbrev Stage := AlgForm (D.X j) D.κ (D.lastEntry j)
```

## `branchExp`

> The branching exponent n_τ: the sum over heights 1 ≤ h < 𝗇_m of κ_τ(h) − `Data.keptColumns` h,
> plus the determinant exponent `Data.lastEntry` at stage m.

**Definition**

Given parameter $\tau$, define $\mathord{\text{branchExp}}\left(\tau\right)$ as $\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(\mathord{\text{D.X}}\left(\mathord{\text{D.m}}\right)\right), \mathord{\text{D.κ}} - \left(\mathord{\text{\_}} \mapsto \mathord{\text{D.keptColumns}}\right), \left(\tau, 0\right)\right) + \mathord{\text{D.lastEntry}}\left(\mathord{\text{D.m}}, \tau\right)$.

$$
\mathord{\text{branchExp}}\left(\tau\right) = \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(\mathord{\text{D.X}}\left(\mathord{\text{D.m}}\right)\right), \mathord{\text{D.κ}} - \left(\mathord{\text{\_}} \mapsto \mathord{\text{D.keptColumns}}\right), \left(\tau, 0\right)\right) + \mathord{\text{D.lastEntry}}\left(\mathord{\text{D.m}}, \tau\right)
$$

**Lean declaration (line 78)**

```lean
def branchExp τ :=
  diagramWeight (rankAt (D.X D.m)) (D.κ - fun _ ↦ D.keptColumns) (τ, 0) + D.lastEntry D.m τ
```

## `le_branchExp`

> At every infinite place τ, the exponent n_τ (`Data.branchExp`) is at least κ_τ(1) − 2b, where
> κ_τ(1) is the number of columns of height one at τ.

**Lemma**

For any parameter $\tau$, $\mathord{\text{D.κ}}\left(\tau, 1\right) - 2 \cdot \mathord{\text{D.b}}$ is less than or equal to $\mathord{\text{D.branchExp}}\left(\tau\right)$.

$$
\begin{gathered}
\forall\, \tau, \\
\mathord{\text{D.κ}}\left(\tau, 1\right) - 2 \cdot \mathord{\text{D.b}} \le \mathord{\text{D.branchExp}}\left(\tau\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma le_branchExp τ : D.κ τ 1 - 2 * D.b ≤ D.branchExp τ
```

## `borderU`

> The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group of Y_m to that of X_m,
> along the bijection `Data.lastIndexEquiv`.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 88)**

```lean
def borderU := (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (.refl Unit))).comp (.inl ..)

seal Finset.univ Finset.sum Finset.prod in
```

## `restrictToY`

> The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the
> branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 93)**

```lean
def restrictToY := (∏ τ, Φ τ (star ↑D.π) ^ (-D.branchExp τ)) •
  ((D.branching.1.map (↑)).mulVecLin.compLeft _ ∘ₗ .funLeft ℂ _ D.borderU).restrict (p :=
  AlgForm ..) (q := AlgForm ..) (id fun ψ ↦ .imp (((rightStab ψ).comap
  D.borderU).isOpen_mono (fun _ ↦ (by simp [· _])) <| ·.preimage ((U.isClosedEmbedding_mat
  isUnit_one).continuous_iff.2 (.matrix_reindex (by simp [U.sum]; fun_prop) ..))) fun k _ _ ↦ by
  simp [stdSpace_weightRep_apply]
  erw [block_embFin, k, stdSpace_weightRep_apply, mulVec_mulVec, D.branching.2.1 _ _ 1,
    Finset.prod_eq_one, one_smul] <;>
    simp [← ext_iff, PolyRep.blockScalar])
```

## Lean context

```lean
noncomputable section

open Matrix Finset Subgroup Ideal Fintype

namespace Data

variable {P} (D : Data P) (j) {w}

attribute [local grind] κ keptColumns lastEntry n reducedHalfGap
```
