# Mathematical notes on `GridModuli.lean`

Source file `src/New/Exchange/GridModuli.lean`

Declarations identified: 24.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Lifts are killed by the Hecke polynomial at smallest root; real data exist. Orders,
> weights, gaps and numerical bounds for the proof's spaces. Support of the proof's moduli and
> tameness of its characters.

## `LValueData.fitsParams_auxPair`

**Lemma**

For any parameter of type $\mathord{\text{LValueData}}\left(E, n\right)$ $X$, $\mathord{\text{X.auxPair.FitsParams}}\left(0\right)$ holds.

$$
\begin{gathered}
\forall\, X : \mathord{\text{LValueData}}\left(E, n\right), \\
\mathord{\text{X.auxPair.FitsParams}}\left(0\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma LValueData.fitsParams_auxPair (X : LValueData E n) : X.auxPair.FitsParams 0
```

## `AuxPair.heckePolyOnForms_testValue_eq_zero`

> Let w be split, w and w̄ off M and Q, r = rk W. If a form y on V satisfies `AuxPair.Lifts`, so
> is spherical at every such place
> with Hecke eigenvalue ∏_{0≤l<n−r}(1 − q_w^l νX)·p(X), ν = `AutChar.frobValue` a r w, the Hecke
> polynomial at X = `AuxPair.testValue` w kills y.

**Lemma**

For any parameter $y$, $z$, parameter of type $\mathord{\text{O.Lifts}}\left(y, z\right)$ $h$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{O.testValue}}\left(w\right), y\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; y, z,\; h : \mathord{\text{O.Lifts}}\left(y, z\right), \\
\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{O.testValue}}\left(w\right), y\right) = 0
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma AuxPair.heckePolyOnForms_testValue_eq_zero [WeilData E] {y z} (h : O.Lifts y z) :
  O.heckePolyOnForms hw hS (O.testValue w) y = 0
```

## `nStar`

> The natural number N_* = 2ft³, where f is the number of infinite places of E and t = 5r.

**Abbreviation**

define $\mathord{\text{nStar}}$ as $\mathord{\text{D.f}} \cdot \left(2 \cdot \mathord{\text{D.t}}^{3}\right)$.

$$
\mathord{\text{nStar}} = \mathord{\text{D.f}} \cdot \left(2 \cdot \mathord{\text{D.t}}^{3}\right)
$$

**Lean declaration (line 33)**

```lean
noncomputable abbrev nStar := D.f * (2 * D.t ^ 3)
```

## `nStar_bounds`

**Lemma**

$2 \cdot \mathord{\text{D.r}}$ is less than or equal to $\mathord{\text{D.b}}$ and ($300 \cdot \mathord{\text{nStar}}\left(D\right) + \mathord{\text{D.t}}$ is less than or equal to $\mathord{\text{D.h₂}}$ and $0$ is less than $\mathord{\text{nStar}}\left(D\right)$).

$$
2 \cdot \mathord{\text{D.r}} \le \mathord{\text{D.b}} \land 300 \cdot \mathord{\text{nStar}}\left(D\right) + \mathord{\text{D.t}} \le \mathord{\text{D.h₂}} \land 0 < \mathord{\text{nStar}}\left(D\right)
$$

**Lean declaration (line 35)**

```lean
lemma nStar_bounds : 2 * D.r ≤ D.b ∧ 300 * nStar D + D.t ≤ D.h₂ ∧ 0 < nStar D
```

## `orderW`

> The integer-valued order on the basis of W_j, −1 − ord(c) on positive and ord(c) on negative
> vectors: positive vectors first, in reversed order.

**Definition**

Given parameter $c$, define $\mathord{\text{orderW}}\left(c\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{D.signsW}}\left(j, c\right) = 1, \left(-1 - \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}\left(c\right) : \mathbb{Z}\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}\left(c\right)\right)$.

$$
\mathord{\text{orderW}}\left(c\right) = \mathord{\text{ite}}\left(\mathord{\text{D.signsW}}\left(j, c\right) = 1, \left(-1 - \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}\left(c\right) : \mathbb{Z}\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}\left(c\right)\right)
$$

**Lean declaration (line 42)**

```lean
noncomputable def orderW c :=
  ite (D.signsW j c = 1) (-1 - (untwistedAuxPair j).ord c : ℤ) ((untwistedAuxPair j).ord c)
```

## `conjHolWeight`

> The weight Λ = λ + ρ − 2ρ_c (`HCParam.lowestKType`) for the signs of W_j, with λ = −ς at τ,
> minus the row parameter.

**Abbreviation**

Given parameter $\tau$, define $\mathord{\text{conjHolWeight}}\left(\tau\right)$ as $\mathord{\text{toHCParam}}\left(\mathord{\text{D.signsW}}\left(j\right), -\mathord{\text{D.paramW}}\left(\tau\right)\right).\mathord{\text{lowestKType}}$.

$$
\mathord{\text{conjHolWeight}}\left(\tau\right) = \mathord{\text{toHCParam}}\left(\mathord{\text{D.signsW}}\left(j\right), -\mathord{\text{D.paramW}}\left(\tau\right)\right).\mathord{\text{lowestKType}}
$$

**Lean declaration (line 47)**

```lean
noncomputable abbrev conjHolWeight τ := (toHCParam (D.signsW j) (-D.paramW τ)).lowestKType
```

## `kernelWeight`

> The weight `staircaseWeight` at τ for the pair (W_j, V°), with the diagram k⁻ of
> `Data.untwistedAuxPair` in the negative letters, none in the positive ones, and shift j − m/2.

**Definition**

Given parameter $\tau$, define $\mathord{\text{kernelWeight}}\left(\tau\right)$ as $\mathord{\text{staircaseWeight}}\left(\mathord{\text{D.SmallIndex}}, \mathord{\text{D.signsW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}, \mathord{\text{Pi.single}}\left(-1, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}\left(\tau\right)\right), -\left(\frac{\mathord{\text{D.m}}}{2} - j\right)\right)$.

$$
\mathord{\text{kernelWeight}}\left(\tau\right) = \mathord{\text{staircaseWeight}}\left(\mathord{\text{D.SmallIndex}}, \mathord{\text{D.signsW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}, \mathord{\text{Pi.single}}\left(-1, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}\left(\tau\right)\right), -\left(\frac{\mathord{\text{D.m}}}{2} - j\right)\right)
$$

**Lean declaration (line 51)**

```lean
noncomputable def kernelWeight τ := staircaseWeight D.SmallIndex (D.signsW j)
  (untwistedAuxPair j).ord (Pi.single (-1) ((untwistedAuxPair j).colsMinus τ)) (-(D.m / 2 - j))
```

## `rank_bounds_card_bigIndex`

**Lemma**

$6 \cdot \mathord{\text{D.r}}$ is less than or equal to $\mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$ and ($100 \cdot \mathord{\text{D.m}} + 9$ is less than $\mathord{\text{D.k}}$ and ($\mathord{\text{D.r}} + 1$ equals $\mathord{\text{D.k}} + \mathord{\text{D.m}}$ and ($\mathord{\text{D.t}}$ equals $5 \cdot \mathord{\text{D.r}}$ and ($\mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right)$ equals $\mathord{\text{D.r}}$ and $\mathord{\text{Fintype.card}}\left(\mathord{\text{BigIndex}}\left(j\right)\right)$ equals $\mathord{\text{D.r}} + 9 \cdot \mathord{\text{D.m}} + 1$)))).

$$
6 \cdot \mathord{\text{D.r}} \le \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right) \land 100 \cdot \mathord{\text{D.m}} + 9 < \mathord{\text{D.k}} \land \mathord{\text{D.r}} + 1 = \mathord{\text{D.k}} + \mathord{\text{D.m}} \land \mathord{\text{D.t}} = 5 \cdot \mathord{\text{D.r}} \land \mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right) = \mathord{\text{D.r}} \land \mathord{\text{Fintype.card}}\left(\mathord{\text{BigIndex}}\left(j\right)\right) = \mathord{\text{D.r}} + 9 \cdot \mathord{\text{D.m}} + 1
$$

**Lean declaration (line 59)**

```lean
lemma rank_bounds_card_bigIndex : 6 * D.r ≤ D.n D.m ∧ 100 * D.m + 9 < D.k ∧ D.r + 1 = D.k + D.m ∧
  D.t = 5 * D.r ∧ Fintype.card D.RowIndex = D.r ∧ Fintype.card (BigIndex j) = D.r + 9 * D.m + 1
```

## `two_mul_card_detIndex_add_le`

**Lemma**

For any parameter $\tau$, $\left(2 \cdot \left(\mathord{\text{Fintype.card}}\left(\mathord{\text{DetIndex}}\left(j, \tau\right)\right) + \mathord{\text{Fintype.card}}\left(\mathord{\text{BigIndex}}\left(j\right)\right) + \mathord{\text{D.m}}\right) : \mathbb{N}\right)$ is less than or equal to $5 \cdot \mathord{\text{D.b}}$.

$$
\begin{gathered}
\forall\, \tau, \\
\left(2 \cdot \left(\mathord{\text{Fintype.card}}\left(\mathord{\text{DetIndex}}\left(j, \tau\right)\right) + \mathord{\text{Fintype.card}}\left(\mathord{\text{BigIndex}}\left(j\right)\right) + \mathord{\text{D.m}}\right) : \mathbb{N}\right) \le 5 \cdot \mathord{\text{D.b}}
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma two_mul_card_detIndex_add_le τ :
  (2 * (Fintype.card (DetIndex j τ) + Fintype.card (BigIndex j) + D.m) : ℕ) ≤ 5 * D.b
```

## `conjHolWeight_eq_add_kernelWeight`

> For 1 ≤ j ≤ m, the lowest K-type Λ at τ for the signs of W_j and the parameter −ς is the
> weight of `Data.fNatural` (a staircase weight for V″) plus the weight `Data.kernelWeight` of the
> kernel on V°.

**Lemma**

For any parameter $\tau$, $\mathord{\text{conjHolWeight}}\left(j, \tau\right)$ equals $\mathord{\text{staircaseWeight}}\left(\mathord{\text{BigIndex}}\left(j\right), \mathord{\text{D.signsW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}, \mathord{\text{Pi.single}}\left(1, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsPlus}}\left(\tau\right)\right), -\left(\mathord{\text{bigCharExp}}\left(j\right) + -\mathord{\text{D.w}}\left(j, \tau\right)\right)\right) + \mathord{\text{kernelWeight}}\left(j, \tau\right)$.

$$
\begin{gathered}
\forall\, \tau, \\
\mathord{\text{conjHolWeight}}\left(j, \tau\right) = \mathord{\text{staircaseWeight}}\left(\mathord{\text{BigIndex}}\left(j\right), \mathord{\text{D.signsW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}, \mathord{\text{Pi.single}}\left(1, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsPlus}}\left(\tau\right)\right), -\left(\mathord{\text{bigCharExp}}\left(j\right) + -\mathord{\text{D.w}}\left(j, \tau\right)\right)\right) + \mathord{\text{kernelWeight}}\left(j, \tau\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
@[local simp↓] lemma conjHolWeight_eq_add_kernelWeight τ : conjHolWeight j τ = staircaseWeight
  (BigIndex j) (D.signsW j) (untwistedAuxPair j).ord (Pi.single 1 ((untwistedAuxPair j).colsPlus τ))
  (-(bigCharExp j + -D.w j τ)) + kernelWeight j τ
```

## `conjHolWeight_kernelWeight_bounds`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 78)**

```lean
lemma conjHolWeight_kernelWeight_bounds τ : let s := D.signsW j; let k := conjHolWeight j τ; (∀ i,
      |↑(k i)| ≤ 5 * D.b) ∧ IsKDominant s (orderW j) k ∧ IsKDominant s (orderW j) (kernelWeight j
      τ) ∧ HasHolGap s k (300 * nStar D) ∧ HasHolGap s (kernelWeight j τ) (300 * nStar D) := by
  and_intros <;> repeat intro
  grw [← Int.cast_abs, abs_lowestKType_le (D.hasGap_paramW _ τ).neg (L := 2 * D.w (D.m + 1) τ)
    (by grind [Pi.neg_apply, paramW]), card_rowIndex]; simp; grind [nStar_bounds, w_le_two_mul_b]
  iterate 2 cases Int.units_eq_one_or (D.signsW j ‹_›) <;> simp_all
    [orderW, -tsub_le_iff_right] <;> gcongr
  all_goals simp [*, -Nat.cast_sum]; grw [← Finset.single_le_sum (f := (untwistedAuxPair
    j).colsMinus τ) (a := D.m - j)] <;> grind [-Sum, Int.ofNat_le.2 D.nStar_bounds.2.1]
```

## `isPosFirstOrder_orderW`

**Lemma**

$\mathord{\text{IsPosFirstOrder}}\left(\mathord{\text{D.signsW}}\left(j\right), \mathord{\text{orderW}}\left(j\right)\right)$ holds.

$$
\mathord{\text{IsPosFirstOrder}}\left(\mathord{\text{D.signsW}}\left(j\right), \mathord{\text{orderW}}\left(j\right)\right)
$$

**Lean declaration (line 91)**

```lean
lemma isPosFirstOrder_orderW : IsPosFirstOrder (D.signsW j) (orderW j)
```

## `paramW_lt_of_orderW_lt`

**Lemma**

For any parameter $\tau$, $a$, $b$, if $\mathord{\text{D.signsW}}\left(j, a\right)$ equals $\mathord{\text{D.signsW}}\left(j, b\right)$ and $\mathord{\text{orderW}}\left(j, a\right)$ is less than $\mathord{\text{orderW}}\left(j, b\right)$, then $\mathord{\text{D.paramW}}\left(\tau, a\right)$ is less than $\mathord{\text{D.paramW}}\left(\tau, b\right)$.

$$
\begin{gathered}
\forall\, \tau, a, b, \\
\mathord{\text{D.signsW}}\left(j, a\right) = \mathord{\text{D.signsW}}\left(j, b\right)\;\Longrightarrow \\
\mathord{\text{orderW}}\left(j, a\right) < \mathord{\text{orderW}}\left(j, b\right)\;\Longrightarrow \\
\mathord{\text{D.paramW}}\left(\tau, a\right) < \mathord{\text{D.paramW}}\left(\tau, b\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma paramW_lt_of_orderW_lt τ a b : D.signsW j a = D.signsW j b → orderW j a < orderW j b →
  D.paramW τ a < D.paramW τ b
```

## `instFactNeRingOfIntegersEHPowGbOfNat`

**Typeclass instance**

Given parameter $c$, provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{D.piGBar}}^{c} \ne 0\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{D.piGBar}}^{c} \ne 0\right)
$$

**Lean declaration (line 97)**

```lean
instance instFactNeRingOfIntegersEHPowGbOfNat (c) : Fact (D.piGBar ^ c ≠ 0)
```

## `places_modulus_eq_union`

> For c ≠ 0 and a tame character ϑ, the finite places of E dividing the modulus M^c·Q attached
> to ϑ are exactly the chosen places (`Data.IsChosen`) together with the places in the set Q of
> ϑ.

**Lemma**

For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, c\right).\mathord{\text{places}}$ equals $\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\} \cup \mathord{\text{ϑ.Q}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{ϑ}}, \\
\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, c\right).\mathord{\text{places}} = \left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\} \cup \mathord{\text{ϑ.Q}}
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma places_modulus_eq_union ϑ : (D.𝔪 ϑ c).places =
  {w | D.IsChosen w} ∪ ϑ.Q
```

## `isTameFor_of_hasWeight`

**Lemma**

For any parameter $\nu$, $\gamma$, $\psi$, parameter of type $\mathord{\text{D.Twist}}$ $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{ν.HasWeight}}\left(\gamma, \psi \cdot \mathord{\text{ϑ.ψ}}\right)$ $H$, assuming For any parameter $w$, $\psi\left(w\right)$ does not equal $1$ if and only if $\mathord{\text{D.IsChosen}}\left(w\right)$ holds (denoted by $b$), $\mathord{\text{IsTameFor}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, c\right), \nu, \gamma, \mathord{\text{Modulus.charOfTamePart}}\left(\mathord{\text{\_}}, \psi \cdot \mathord{\text{ϑ.ψ}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \nu, \gamma, \psi,\; \mathord{\text{ϑ}} : \mathord{\text{D.Twist}},\; H : \mathord{\text{ν.HasWeight}}\left(\gamma, \psi \cdot \mathord{\text{ϑ.ψ}}\right),\; b : \forall\, w,\quad \psi\left(w\right) \ne 1 \iff \mathord{\text{D.IsChosen}}\left(w\right), \\
\mathord{\text{IsTameFor}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, c\right), \nu, \gamma, \mathord{\text{Modulus.charOfTamePart}}\left(\mathord{\text{\_}}, \psi \cdot \mathord{\text{ϑ.ψ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma isTameFor_of_hasWeight {ν γ ψ} (ϑ : D.Twist) (H : ν.HasWeight γ (ψ * ϑ.ψ)) (b : ∀ w, ψ w ≠ 1 ↔
  D.IsChosen w) : IsTameFor (D.𝔪 ϑ c) ν γ (Modulus.charOfTamePart _ (ψ * ϑ.ψ))
```

## `isTameFor_twistedChi`

> For 1 ≤ j ≤ m, c ≥ 1 and a twist ϑ, the character χ^j·ϑ has weight 0 and is tame
> (`IsTameFor`) for the modulus (π̄₀π̄₁)^c·Q, with the character ∏_w ω_w^j ϑ_w of the
> residue ring.

**Lemma**

For any parameter $j$, parameter of type $\mathord{\text{D.Twist}}$ $\mathord{\text{ϑ}}$, $\mathord{\text{IsTameFor}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, c\right), \mathord{\text{twistedChi}}\left(\mathord{\text{ϑ}}, j\right), 0, \mathord{\text{Modulus.charOfTamePart}}\left(\mathord{\text{\_}}, \mathord{\text{D.liftTamePart}}\left(\mathord{\text{ϑ}}, j\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, j,\; \mathord{\text{ϑ}} : \mathord{\text{D.Twist}}, \\
\mathord{\text{IsTameFor}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, c\right), \mathord{\text{twistedChi}}\left(\mathord{\text{ϑ}}, j\right), 0, \mathord{\text{Modulus.charOfTamePart}}\left(\mathord{\text{\_}}, \mathord{\text{D.liftTamePart}}\left(\mathord{\text{ϑ}}, j\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma isTameFor_twistedChi j (ϑ : D.Twist) :
    IsTameFor (D.𝔪 ϑ c) (twistedChi ϑ j) 0 (Modulus.charOfTamePart _ (D.liftTamePart ϑ j))
```

## `instNeZeroNatB₁`

**Typeclass instance**

provide an instance of $\mathord{\text{D.b₁}}\ne 0$.

$$
\mathord{\text{D.b₁}}\ne 0
$$

**Lean declaration (line 117)**

```lean
instance instNeZeroNatB₁ : NeZero D.b₁
```

## `gridLevelGen`

> The integer π̄^{b₁} of E, with π̄ = `Data.piGBar`.

**Abbreviation**

define $\mathord{\text{gridLevelGen}}$ as $\mathord{\text{D.piGBar}}^{\mathord{\text{D.b₁}}}$.

$$
\mathord{\text{gridLevelGen}} = \mathord{\text{D.piGBar}}^{\mathord{\text{D.b₁}}}
$$

**Lean declaration (line 120)**

```lean
noncomputable abbrev gridLevelGen := D.piGBar ^ D.b₁
```

## `gridModulus`

> The modulus 𝔪 = 𝔟Q of the twist ϑ: the product of the chosen places above g to the power b₁,
> times Q(ϑ).

**Abbreviation**

define $\mathord{\text{gridModulus}}$ as $\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, \mathord{\text{D.b₁}}\right)$.

$$
\mathord{\text{gridModulus}} = \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, \mathord{\text{D.b₁}}\right)
$$

**Lean declaration (line 124)**

```lean
noncomputable abbrev gridModulus := D.𝔪 ϑ D.b₁
```

## `gridModulus_one_ideal`

> For the trivial twist, the ideal of the modulus `Data.gridModulus` is the principal ideal of O_E
> generated by π̄^{b₁}, π the integer of K of norm g₀g₁.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 128)**

```lean
lemma gridModulus_one_ideal : (gridModulus 1).ideal = .span {D.gridLevelGen} :=
  D.ideal_untwistedModulus_eq_span ▸ by rfl'
```

## `triangleModulus`

> The modulus of the triangle z: MQ for the twist ϑ if z is false, M^{b₁}Q for the trivial
> twist if true; M, Q are the products of the chosen places over g and of the twist.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 133)**

```lean
noncomputable abbrev triangleModulus z (ϑ : D.MFoldTwist) := D.𝔪 (cond z 1 ϑ :) (cond z D.b₁ 1)
```

## `reduceToTriangle`

> Reduction from the residue ring of `Data.gridModulus` = 𝔟Q to that of `Data.triangleModulus`,
> which is MQ for z false and 𝔟 = M^{b₁} for z true, M the product of the chosen places.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 137)**

```lean
noncomputable abbrev reduceToTriangle z := Ideal.Quotient.factor
    (z.rec (Ideal.mul_mono_left (Ideal.pow_le_pow_right NeZero.one_le)) (Ideal.mul_mono_right
    (by with_unfolding_all use Ideal.le_of_dvd (one_dvd _))) : (gridModulus ϑ).ideal ≤
  (triangleModulus z ϑ).ideal)
```

## `piGBar_dvd_gridLevelGen`

**Lemma**

$\mathord{\text{D.piGBar}}$ divides $\mathord{\text{gridLevelGen}}$.

$$
\mathord{\text{D.piGBar}} \mid \mathord{\text{gridLevelGen}}
$$

**Lean declaration (line 142)**

```lean
lemma piGBar_dvd_gridLevelGen : D.piGBar ∣ gridLevelGen
```

## Lean context

```lean
variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n} {w}
  (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure) {P} (D : Data P) (j :
  D.LiftIndex) {c : ℕ} [NeZero c] (ϑ : D.MFoldTwist)

namespace Data

variable {D}

attribute [local grind .] card_rowIndex auxPair orderW signsW rowParameter Fintype.card_fin
  Fintype.card_sum units_ne_neg_self

attribute [local simp] kernelWeight paramW_lt_iff vacuumWeight staircaseWeight

variable {j}
```
