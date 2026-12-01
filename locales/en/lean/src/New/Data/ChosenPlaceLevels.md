# Mathematical notes on `ChosenPlaceLevels.lean`

Source file `src/New/Data/ChosenPlaceLevels.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Chosen places above g, the integer `Data.chosenGroupOrder`, principal level, trivial
> stabilisers, sizes.

## `chosenEquiv`

> A chosen bijection from the infinite places of E to the chosen places above g_i.

**Definition**

define $\mathord{\text{chosenEquiv}}$ as $\mathord{\text{Parameters.nonempty\_infinitePlace\_equiv\_finPlace}}\left(\mathord{\text{g\_modEq\_one}}\,\ldots, \mathord{\text{D.exists\_cofactor}}\right).\mathord{\text{some}}$ with values of type $\mathord{\text{D.Φ}} \simeq \mathord{\text{D.ChosenPlace}}\left(i\right)$.

$$
\mathord{\text{chosenEquiv}} = \mathord{\text{Parameters.nonempty\_infinitePlace\_equiv\_finPlace}}\left(\mathord{\text{g\_modEq\_one}}\,\ldots, \mathord{\text{D.exists\_cofactor}}\right).\mathord{\text{some}}
$$

**Lean declaration (line 18)**

```lean
def chosenEquiv : D.Φ ≃ D.ChosenPlace i :=
  (Parameters.nonempty_infinitePlace_equiv_finPlace (g_modEq_one ..) D.exists_cofactor).some
```

## `card_chosenPlace`

> For each i ∈ {0, 1}, the number of chosen places of E above g_i equals f, the number of
> infinite places of E.

**Lemma**

$\mathord{\text{Fintype.card}}\left(\mathord{\text{D.ChosenPlace}}\left(i\right)\right)$ equals $\mathord{\text{D.f}}$.

$$
\mathord{\text{Fintype.card}}\left(\mathord{\text{D.ChosenPlace}}\left(i\right)\right) = \mathord{\text{D.f}}
$$

**Lean declaration (line 23)**

```lean
lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f
```

## `v_N_eq_exp_neg_one`

**Lemma**

assuming $\uparrow \mathord{\text{D.N}}$ belongs to $\mathord{\text{w.1}}$ (denoted by $h$), $\mathord{\text{Valued.v}}\left(\left(\mathord{\text{D.N}} : \mathord{\text{LocField}}\left(w\right)\right)\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, h : \uparrow \mathord{\text{D.N}} \in \mathord{\text{w.1}}, \\
\mathord{\text{Valued.v}}\left(\left(\mathord{\text{D.N}} : \mathord{\text{LocField}}\left(w\right)\right)\right) = \mathord{\text{.exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma v_N_eq_exp_neg_one (h : ↑D.N ∈ w.1) : Valued.v (D.N : LocField w) = .exp (-1)
```

## `intValuation_pi`

**Lemma**

assuming $\mathord{\text{D.π}}$ belongs to $\mathord{\text{w.1}}$ (denoted by $h$), $\mathord{\text{w.intValuation}}\left(\mathord{\text{D.π}}\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.π}} \in \mathord{\text{w.1}}, \\
\mathord{\text{w.intValuation}}\left(\mathord{\text{D.π}}\right) = \mathord{\text{.exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma intValuation_pi (h : D.π ∈ w.1) : w.intValuation D.π = .exp (-1)
```

## `chosenGroupOrder`

> The product, over the chosen places w of E (those above g₀ and those above g₁), of the
> orders of the groups GL_{rt}(𝔽_w), 𝔽_w the residue field.

**Definition**

define $\mathord{\text{chosenGroupOrder}}$ as $\mathord{\text{Nat.card}}\left(\forall\, x,\quad \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(\mathord{\text{D.r}} \cdot \mathord{\text{D.t}}\right), \mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(x\right)\right)\right), \mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)$.

$$
\mathord{\text{chosenGroupOrder}} = \mathord{\text{Nat.card}}\left(\forall\, x,\quad \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(\mathord{\text{D.r}} \cdot \mathord{\text{D.t}}\right), \mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(x\right)\right)\right), \mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)
$$

**Lean declaration (line 36)**

```lean
def chosenGroupOrder := Nat.card (∀ x, GL (Fin (D.r * D.t)) (ResField (D.chosen x))) deriving NeZero
```

## `prod_q_chosenPlace`

**Lemma**

$\prod_{x} \mathord{\text{D.chosen}}\left(x\right).q$ equals $\mathord{\text{D.gProd}}^{\mathord{\text{D.f}}}$.

$$
\prod_{x} \mathord{\text{D.chosen}}\left(x\right).q = \mathord{\text{D.gProd}}^{\mathord{\text{D.f}}}
$$

**Lean declaration (line 38)**

```lean
lemma prod_q_chosenPlace : ∏ x, (D.chosen x).q = D.gProd ^ D.f
```

## `chosenLevel`

> The principal congruence subgroup of level `Data.piGBar` (1 at the chosen places) in the
> finite adelic unitary group of rank
> n.

**Abbreviation**

define $\mathord{\text{chosenLevel}}$ as $\mathord{\text{levelOf}}\left(\left(n := n\right), \mathord{\text{D.chosen}}, \bot\right)$.

$$
\mathord{\text{chosenLevel}} = \mathord{\text{levelOf}}\left(\left(n := n\right), \mathord{\text{D.chosen}}, \bot\right)
$$

**Lean declaration (line 44)**

```lean
abbrev chosenLevel := levelOf (n := n) D.chosen ⊥
```

## `isChosen_star_iff`

**Lemma**

For any parameter $i$, if $\uparrow \mathord{\text{D.g}}\left(i\right)$ belongs to $\mathord{\text{w.1}}$, then $\mathord{\text{D.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)$ holds if and only if it is not the case that $\mathord{\text{D.IsChosen}}\left(w\right)$ holds.

$$
\begin{gathered}
\forall\, i, \\
\uparrow \mathord{\text{D.g}}\left(i\right) \in \mathord{\text{w.1}}\;\Longrightarrow \\
\mathord{\text{D.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right) \iff \neg \mathord{\text{D.IsChosen}}\left(w\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma isChosen_star_iff {i} : ↑(D.g i) ∈ w.1 → (D.IsChosen (star w) ↔ ¬D.IsChosen w)
```

## `card_GL_dvd_chosenGroupOrder`

> For a finite index set n with at most rt elements, the order of ∏_w GL_n(𝔽_w), over the
> chosen places w above g₀ and g₁, divides `Data.chosenGroupOrder`.

**Lemma**

assuming $\mathord{\text{Fintype.card}}\left(n\right)$ is less than or equal to $\mathord{\text{D.r}} \cdot \mathord{\text{D.t}}$ (denoted by $h$), $\mathord{\text{.card}}\left(\forall\, x,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(x\right)\right)\right)\right)$ divides $\mathord{\text{D.chosenGroupOrder}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Fintype.card}}\left(n\right) \le \mathord{\text{D.r}} \cdot \mathord{\text{D.t}}, \\
\mathord{\text{.card}}\left(\forall\, x,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(x\right)\right)\right)\right) \mid \mathord{\text{D.chosenGroupOrder}}
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma card_GL_dvd_chosenGroupOrder (h : Fintype.card n ≤ D.r * D.t) :
  .card (∀ x, GL n (ResField (D.chosen x))) ∣ D.chosenGroupOrder
```

## `isConjApart_chosen`

**Typeclass instance**

provide an instance of $\mathord{\text{IsConjApart}}\left(\mathord{\text{D.chosen}}\right)$.

$$
\mathord{\text{IsConjApart}}\left(\mathord{\text{D.chosen}}\right)
$$

**Lean declaration (line 56)**

```lean
instance isConjApart_chosen : IsConjApart D.chosen
```

## `range_chosen`

**Lemma**

$\mathord{\text{.range}}\left(\mathord{\text{D.chosen}}\right)$ equals $\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\}$.

$$
\mathord{\text{.range}}\left(\mathord{\text{D.chosen}}\right) = \left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\}
$$

**Lean declaration (line 59)**

```lean
lemma range_chosen : .range D.chosen =
  {w | D.IsChosen w}
```

## `principalLevel_le_chosenLevel`

**Lemma**

For any parameter $a$, assuming $\mathord{\text{D.piGBar}}$ divides $a$ (denoted by $h$), $\mathord{\text{principalLevel}}\left(n, a\right)$ is less than or equal to $\mathord{\text{D.chosenLevel}}$.

$$
\begin{gathered}
\forall\, a,\; h : \mathord{\text{D.piGBar}} \mid a, \\
\mathord{\text{principalLevel}}\left(n, a\right) \le \mathord{\text{D.chosenLevel}}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma principalLevel_le_chosenLevel {a} (h : D.piGBar ∣ a) : principalLevel n a ≤ D.chosenLevel
```

## `classAut_eq_bot_of_le_chosenLevel`

> If n has at most 2𝗇_m elements, every subgroup K of the level `Data.chosenLevel` is a free level
> for I_n: the stabiliser of each point gK in the rational unitary group is trivial.

**Lemma**

assuming $K$ is less than or equal to $\mathord{\text{chosenLevel}}$ (denoted by $\mathord{\text{hK}}$) and $\mathord{\text{Fintype.card}}\left(n\right)$ is less than or equal to $2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$ (denoted by $h$), For any parameter $g$, $\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, K, g\right)$ equals $\bot$.

$$
\begin{gathered}
\forall\, \mathord{\text{hK}} : K \le \mathord{\text{chosenLevel}},\; h : \mathord{\text{Fintype.card}}\left(n\right) \le 2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right), \\
\forall\, g, \\
\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, K, g\right) = \bot
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ chosenLevel) (h : Fintype.card n ≤ 2 * D.n D.m) :
  ∀ g, classAut stdRatPoints K g = ⊥
```

## `card_classAut_dvd_chosenGroupOrder`

> Minkowski's lemma: for the standard definite hermitian space of rank at most 2n_m, a
> subgroup K of the stabiliser of the standard lattice and any finite adelic g, the stabiliser
> of gK in the rational unitary group has order dividing `Data.chosenGroupOrder`.

**Lemma**

For any parameter $g$, assuming $\mathord{\text{Fintype.card}}\left(n\right)$ is less than or equal to $2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$ (denoted by $\mathord{\text{hn}}$) and $K$ is less than or equal to $\mathord{\text{Kf}}\left(\mathord{\text{\_}}, n\right)$ (denoted by $\mathord{\text{hK}}$), $\mathord{\text{.card}}\left(\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, K, g\right)\right)$ divides $\mathord{\text{D.chosenGroupOrder}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hn}} : \mathord{\text{Fintype.card}}\left(n\right) \le 2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right),\; \mathord{\text{hK}} : K \le \mathord{\text{Kf}}\left(\mathord{\text{\_}}, n\right),\; g, \\
\mathord{\text{.card}}\left(\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, K, g\right)\right) \mid \mathord{\text{D.chosenGroupOrder}}
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m) (hK : K ≤ Kf _ n) g :
    .card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder
```

## `IsChosen.not_star`

**Lemma**

if $\mathord{\text{D.IsChosen}}\left(w\right)$ holds, then it is not the case that $\mathord{\text{D.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)$ holds.

$$
\begin{gathered}
\mathord{\text{D.IsChosen}}\left(w\right)\;\Longrightarrow \\
\neg \mathord{\text{D.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma IsChosen.not_star : D.IsChosen w →
  ¬D.IsChosen (star w)
```

## `omega_zpow_ne_one`

> For an integer n with 0 < |n| ≤ 8m and a finite place w of E, the residue character ω_w^n is
> non-trivial if and only if w is a chosen place (`Data.IsChosen`).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 86)**

```lean
lemma omega_zpow_ne_one (n : ℤ) (h : n ≠ 0 ∧ n.natAbs ≤ 8 * D.m := by omega) w : (D.ω ^ n) w ≠ 1 ↔
  D.IsChosen w := by
  by_cases D.IsChosen w <;> simp [*, ← orderOf_dvd_iff_zpow_eq_one, orderOf_ω, Int.natCast_dvd]
  use Nat.not_dvd_of_pos_of_lt (by lia) (h.2.trans_lt D.nat_lt_of_hasLogBound) ∘
    Parameters.N₁_mul_d_dvd_M_omega.trans
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right), \frac{\mathord{\text{D.logB}}}{9}\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right), \frac{\mathord{\text{D.logB}}}{9}\right)
$$

**Lean declaration (line 92)**

```lean
instance : D.HasLogUpper (P.Mω D.s) (D.logB / 9)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{.log}}\left(\mathord{\text{D.chosenGroupOrder}}\right), 32 \cdot \mathord{\text{D.logX}}\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{.log}}\left(\mathord{\text{D.chosenGroupOrder}}\right), 32 \cdot \mathord{\text{D.logX}}\right)
$$

**Lean declaration (line 95)**

```lean
instance : D.HasLogUpper (.log D.chosenGroupOrder) (32 * D.logX)
```

## Lean context

```lean
noncomputable section

variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}

namespace Data
```
