# Mathematical notes on `AlgebraicPartDefs.lean`

Source file `src/New/Exchange/AlgebraicPartDefs.lean`

Declarations identified: 36.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Weights, Harish-Chandra parameters and ranks of the spaces fit the lift hypotheses. Theta
> lift of the trivial character of U(1); the splitting carries the Hecke character. Names for the lift
> of a pair's character, its denominator and normalised norm.

## `Data.card_Y_le`

**Lemma**

For any parameter $j$, assuming $j$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{Fintype.card}}\left(\mathord{\text{D.Y}}\left(j\right)\right)$ is less than or equal to $\mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$.

$$
\begin{gathered}
\forall\, j,\; \mathord{\text{hj}} : j \le \mathord{\text{D.m}}, \\
\mathord{\text{Fintype.card}}\left(\mathord{\text{D.Y}}\left(j\right)\right) \le \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma Data.card_Y_le {j} (hj : j ≤ D.m) :
    Fintype.card (D.Y j) ≤ D.n D.m
```

## `Data.isHCParam_Y`

> At each infinite place the doubled parameter on Y_m has distinct entries, each an entry of
> twice the Harish-Chandra parameter of the weight (`Data.columnsY`, `Data.lastEntry` m).

**Lemma**

$\mathord{\text{IsHCParam}}\left(\mathord{\text{D.columnsY}}, \mathord{\text{D.lastEntry}}\left(\mathord{\text{D.m}}\right), \mathord{\text{D.paramY}}\left(\mathord{\text{D.m}}\right)\right)$ holds.

$$
\mathord{\text{IsHCParam}}\left(\mathord{\text{D.columnsY}}, \mathord{\text{D.lastEntry}}\left(\mathord{\text{D.m}}\right), \mathord{\text{D.paramY}}\left(\mathord{\text{D.m}}\right)\right)
$$

**Lean declaration (line 25)**

```lean
lemma Data.isHCParam_Y : IsHCParam D.columnsY (D.lastEntry D.m)
  (D.paramY D.m)
```

## `Data.card_V`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 40)**

```lean
lemma Data.card_V : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by simp [↓card_rowIndex]
```

## `Data.card_filter_basisNumber`

**Lemma**

For any parameter $q$, parameter $a$, $b$, assuming an instance of $\mathord{\text{DecidablePred}}\left(q\right)$ is available and For any parameter $x$, $q\left(x\right)$ holds if and only if $\uparrow \mathord{\text{D.basisNumber}}\left(x\right)$ belongs to $\mathord{\text{Ico}}\left(a, b\right)$ (denoted by $\mathord{\text{hq}}$) and $b$ is less than or equal to $\mathord{\text{D.r}}$ (denoted by $h$), $\#\left\{ x \;\middle|\; q\left(x\right) \right\}$ equals $b - a$.

$$
\begin{gathered}
\forall\, q,\; \left[\mathord{\text{DecidablePred}}\left(q\right)\right],\; a, b,\; \mathord{\text{hq}} : \forall\, x,\quad q\left(x\right) \iff \uparrow \mathord{\text{D.basisNumber}}\left(x\right) \in \mathord{\text{Ico}}\left(a, b\right),\; h : b \le \mathord{\text{D.r}}, \\
\#\left\{ x \;\middle|\; q\left(x\right) \right\} = b - a
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma Data.card_filter_basisNumber {q} [DecidablePred q] a b (hq : ∀ x, q x ↔
  ↑(D.basisNumber x) ∈ Ico a b) (h : b ≤ D.r) :
  #{x | q x} = b - a
```

## `Data.varsigma_strictAnti`

**Lemma**

For any parameter $\tau$, $\mathord{\text{StrictAnti}}\left(\mathord{\text{D.rowParameter}}\left(\tau\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \tau, \\
\mathord{\text{StrictAnti}}\left(\mathord{\text{D.rowParameter}}\left(\tau\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma Data.varsigma_strictAnti τ :
  StrictAnti (D.rowParameter τ)
```

## `Data.paramW_lt_iff`

**Lemma**

For any parameter $\tau$, parameter $a$, $b$, $\mathord{\text{D.paramW}}\left(\tau, a\right)$ is less than $\mathord{\text{D.paramW}}\left(\tau, b\right)$ if and only if $\mathord{\text{D.basisNumber}}\left(b\right)$ is less than $\mathord{\text{D.basisNumber}}\left(a\right)$.

$$
\begin{gathered}
\forall\, \tau,\; a, b, \\
\mathord{\text{D.paramW}}\left(\tau, a\right) < \mathord{\text{D.paramW}}\left(\tau, b\right) \iff \mathord{\text{D.basisNumber}}\left(b\right) < \mathord{\text{D.basisNumber}}\left(a\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma Data.paramW_lt_iff τ {a b} : D.paramW τ a < D.paramW τ b ↔
  D.basisNumber b < D.basisNumber a
```

## `Data.card_neg_signsW`

> For 1 ≤ j ≤ m, exactly m − j basis indices of W_j have sign −1.

**Lemma**

$\mathord{\text{negCount}}\left(\mathord{\text{D.signsW}}\left(j\right)\right)$ equals $\mathord{\text{D.m}} - j$.

$$
\mathord{\text{negCount}}\left(\mathord{\text{D.signsW}}\left(j\right)\right) = \mathord{\text{D.m}} - j
$$

**Lean declaration (line 53)**

```lean
lemma Data.card_neg_signsW : negCount (D.signsW j) =
  D.m - j
```

## `Data.fitsParams_auxPair`

> For 1 ≤ j ≤ m the real types match: the auxiliary pair (W_j, V_j) satisfies `AuxPair.FitsParams`
> for the doubled parameter `Data.paramW` on W_j.

**Lemma**

For any parameter $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, $\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{FitsParams}}\left(\mathord{\text{D.paramW}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ϑ}},\; j : \mathord{\text{D.LiftIndex}}, \\
\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{FitsParams}}\left(\mathord{\text{D.paramW}}\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma Data.fitsParams_auxPair ϑ (j : D.LiftIndex) : (D.auxPair ϑ j).FitsParams D.paramW
```

## `LevelPlaces.LevelForm.inner_eq_petersson`

> On a standard space V, with l the parameter of the weight (κ,e), the class sum inner product
> of two algebraic forms is the index of the level in K₀, times the cardinality of `WeylIndex` n
> κ, times the Petersson product of the associated functions.

**Lemma**

For any parameter $s$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, parameter $\kappa$, $e$, $l$, parameter of type $\mathord{\text{IsHCParam}}\left(\kappa, e, l\right)$ $h$, parameter of type $\mathord{\text{LevelPlaces}}\left(E\right)$ $S$, parameter $H$, $\chi$, parameter of type $\mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)$ $\varphi$, $\mathord{\text{φ'}}$, assuming an instance of $\mathord{\text{V.IsStd}}$ is available, $\mathord{\text{inner}}\left(\mathbb{C}, \varphi, \mathord{\text{φ'}}\right)$ equals $\mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right).\mathord{\text{relIndex}}\left(\mathord{\text{Kf}}\left(E, n\right)\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right)\right) \cdot \mathord{\text{V.petersson}}\left(\mathord{\text{ofAlgForm}}\left(l, s, \mathord{\text{φ.1}}\right), \mathord{\text{ofAlgForm}}\left(l, s, \mathord{\text{φ'.1}}\right)\right)$.

$$
\begin{gathered}
\forall\, s,\; V : \mathord{\text{Space}}\left(E, n, s\right),\; \kappa, e, l,\; \left[i : \mathord{\text{V.IsStd}}\right],\; h : \mathord{\text{IsHCParam}}\left(\kappa, e, l\right),\; S : \mathord{\text{LevelPlaces}}\left(E\right),\; H, \chi,\; \varphi, \mathord{\text{φ'}} : \mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right), \\
\mathord{\text{inner}}\left(\mathbb{C}, \varphi, \mathord{\text{φ'}}\right) = \mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right).\mathord{\text{relIndex}}\left(\mathord{\text{Kf}}\left(E, n\right)\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right)\right) \cdot \mathord{\text{V.petersson}}\left(\mathord{\text{ofAlgForm}}\left(l, s, \mathord{\text{φ.1}}\right), \mathord{\text{ofAlgForm}}\left(l, s, \mathord{\text{φ'.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma LevelPlaces.LevelForm.inner_eq_petersson {s} (V : Space E n s) {κ e l} [i : V.IsStd] (h :
  IsHCParam κ e l) {S : LevelPlaces E} {H χ}
  (φ φ' : S.LevelForm H χ κ e) : inner ℂ φ φ' = (levelOf _ H).relIndex (Kf E n) * Fintype.card
  (WeylIndex n κ) * V.petersson (ofAlgForm l s φ.1) (ofAlgForm l s φ'.1)
```

## `chosenIndexEmb`

> For a non-empty index set n, an embedding of the one-point set into n, chosen once: a choice
> of one basis index.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 86)**

```lean
noncomputable def chosenIndexEmb [h : Nonempty n] : Unit ↪ n := (h.map .punit).some
```

## `LValueData`

> Data for a lift from U(1) to the definite U(n), |n| > 1: chosen places, jet degrees dg =
> `jetDeg`, and
> a character of weight −(dg + ⌊|n|/2⌋) unramified off these places.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 91)**

```lean
structure LValueData (E n : Type) [Field E] [CMType E] [Fintype n] extends LevelPlaces E where
  jetDeg : _ → ℕ
  μ : AutChar E
  (ψ) hasWeight : μ.HasWeight (fun τ ↦ -(jetDeg τ + Fintype.card n / 2 : ℕ)) ψ
  one_lt_card : 1 < Fintype.card n
  unramified : ∀ w ∉ toLevelPlaces.places, ψ w = 1

unseal Finset.univ in
```

## `LValueData.auxPair`

> The data `AuxPair` attached to X: W is the definite line I_1, and the weight has one row of
> length dg τ at each τ.

**Abbreviation**

Given parameter of type $\mathord{\text{LValueData}}\left(E, n\right)$ $X$, define $\mathord{\text{LValueData.auxPair}}\left(X\right)$ as $\mathord{\text{AuxPair.mk}}\left(\mathord{\text{\_}}, 1, \mathord{\text{stdSpace}}\,\ldots, \mathord{@}\mathord{\text{chosenIndexEmb}}\left(n, \mathord{\text{Fintype.card\_pos\_iff.1}}\left(\mathord{\text{X.one\_lt\_card.le}}\right)\right), 0, \left(\mathord{\text{Pi.single}}\left(1\right) \mathbin{<\!|} \mathord{\text{X.jetDeg}}\left(\mathord{\cdot}\right)\right), 0, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{X.hasWeight}}, \mathord{\text{X.unramified}}, \mathord{\text{X.one\_lt\_card}}\right)$.

$$
\mathord{\text{LValueData.auxPair}}\left(X\right) = \mathord{\text{AuxPair.mk}}\left(\mathord{\text{\_}}, 1, \mathord{\text{stdSpace}}\,\ldots, \mathord{@}\mathord{\text{chosenIndexEmb}}\left(n, \mathord{\text{Fintype.card\_pos\_iff.1}}\left(\mathord{\text{X.one\_lt\_card.le}}\right)\right), 0, \left(\mathord{\text{Pi.single}}\left(1\right) \mathbin{<\!|} \mathord{\text{X.jetDeg}}\left(\mathord{\cdot}\right)\right), 0, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{X.hasWeight}}, \mathord{\text{X.unramified}}, \mathord{\text{X.one\_lt\_card}}\right)
$$

**Lean declaration (line 101)**

```lean
noncomputable abbrev LValueData.auxPair (X : LValueData E n) := AuxPair.mk _ 1 (stdSpace ..)
    (@chosenIndexEmb n (Fintype.card_pos_iff.1 X.one_lt_card.le)) 0 (Pi.single 1 <|
  X.jetDeg ·) 0 _ _ _ X.hasWeight X.unramified X.one_lt_card
```

## `LValueData.kernelValue`

> The jets of the one-row weight of X, derivatives scaled by c, of the datum f moved by the
> finite points (g, h) of U(1) × U(n).

**Definition**

Given parameter $c$, $f$, $g$, $h$, define $\mathord{\text{LValueData.kernelValue}}\left(c, f, g, h\right)$ as $\mathord{\text{schurJet}}\left(\mathord{\text{X.auxPair.κ}}, \mathord{\text{jetSeries}}\left(\mathord{\text{\_}}, c, \mathord{\text{X.auxPair.pairThetaKernel.ω}}\left(\left(\left(1, g\right), 1, h\right), f\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(1\right)$.

$$
\mathord{\text{LValueData.kernelValue}}\left(c, f, g, h\right) = \mathord{\text{schurJet}}\left(\mathord{\text{X.auxPair.κ}}, \mathord{\text{jetSeries}}\left(\mathord{\text{\_}}, c, \mathord{\text{X.auxPair.pairThetaKernel.ω}}\left(\left(\left(1, g\right), 1, h\right), f\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(1\right)
$$

**Lean declaration (line 110)**

```lean
noncomputable def LValueData.kernelValue c f g h :=
  schurJet X.auxPair.κ (jetSeries _ c (X.auxPair.pairThetaKernel.ω ((1, g), 1, h) f)) *ᵥ 1
```

## `LValueData.isLiftWeight`

**Lemma**

$\mathord{\text{IsLiftWeight}}\left(\mathord{\text{Unit}}, n, \mathord{\text{X.auxPair.κ}}, \left(-\mathord{\text{X.jetDeg}}\left(\mathord{\cdot}\right)\right), 0\right)$ holds.

$$
\mathord{\text{IsLiftWeight}}\left(\mathord{\text{Unit}}, n, \mathord{\text{X.auxPair.κ}}, \left(-\mathord{\text{X.jetDeg}}\left(\mathord{\cdot}\right)\right), 0\right)
$$

**Lean declaration (line 117)**

```lean
lemma LValueData.isLiftWeight : IsLiftWeight Unit n X.auxPair.κ
  (-X.jetDeg ·) 0
```

## `LValueData.a_hasWeight`

**Typeclass instance**

provide an instance of $\mathord{\text{X.auxPair.a.HasWeight}}\left(\mathord{\text{X.auxPair.detExp}}, 1\right)$.

$$
\mathord{\text{X.auxPair.a.HasWeight}}\left(\mathord{\text{X.auxPair.detExp}}, 1\right)
$$

**Lean declaration (line 120)**

```lean
instance LValueData.a_hasWeight : X.auxPair.a.HasWeight X.auxPair.detExp 1
```

## `LValueData.b_hasWeight`

**Typeclass instance**

provide an instance of $\mathord{\text{X.auxPair.b.HasWeight}}\left(\left(-\mathord{\text{X.jetDeg}}\left(\mathord{\cdot}\right)\right), \mathord{\text{X.ψ}}\right)$.

$$
\mathord{\text{X.auxPair.b.HasWeight}}\left(\left(-\mathord{\text{X.jetDeg}}\left(\mathord{\cdot}\right)\right), \mathord{\text{X.ψ}}\right)
$$

**Lean declaration (line 123)**

```lean
instance LValueData.b_hasWeight : X.auxPair.b.HasWeight (-X.jetDeg ·) X.ψ
```

## `LValueData.liftKernel`

> The theta kernel `thetaKernel` from I_1 to I_n for the weight and characters of the
> auxiliary pair of X, with scale 1 and level all of U(1)(𝔸_f).

**Abbreviation**

define $\mathord{\text{LValueData.liftKernel}}$ as $\mathord{\text{thetaKernel}}\left(\mathord{\text{X.isLiftWeight}}, 1, \mathord{\text{X.a\_hasWeight}}, \mathord{\text{X.b\_hasWeight}}, \top\right)$.

$$
\mathord{\text{LValueData.liftKernel}} = \mathord{\text{thetaKernel}}\left(\mathord{\text{X.isLiftWeight}}, 1, \mathord{\text{X.a\_hasWeight}}, \mathord{\text{X.b\_hasWeight}}, \top\right)
$$

**Lean declaration (line 128)**

```lean
noncomputable abbrev LValueData.liftKernel :=
  thetaKernel X.isLiftWeight 1 X.a_hasWeight X.b_hasWeight ⊤
```

## `LValueData.conjWeylRep_eq_one`

**Lemma**

$\mathord{\text{conjWeylRep}}\left(\mathord{\text{X.auxPair.κ}}, 0, x\right)$ equals $1$.

$$
\mathord{\text{conjWeylRep}}\left(\mathord{\text{X.auxPair.κ}}, 0, x\right) = 1
$$

**Lean declaration (line 132)**

```lean
@[simp] lemma LValueData.conjWeylRep_eq_one :
  conjWeylRep X.auxPair.κ 0 x = 1
```

## `LValueData.kernelForm`

> For fixed g in U(1), the function h ↦ `LValueData.kernelValue` of the datum Υ at (g, h), as an
> algebraic form on V = I_n; Υ = `AuxPair.auxDatum`.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 137)**

```lean
noncomputable def LValueData.kernelForm (g : Gf E Unit) : X.auxPair.FormV :=
  have t k := by ext1; simpa using! congr(X.kernelValue 1 $(X.auxPair.pairWeil_upsilon 1 ⟨k, _⟩ _
                   (by aesop)) g _);
  ⟨⟨X.kernelValue 1 X.auxPair.auxDatum g, mem_smoothFunctions_of_eigen _ isOpen_levelOf t,
    fun γ h ↦ by simpa using! X.liftKernel.3 1 γ (X.liftKernel.ω (g, h) X.auxPair.auxDatum) 1⟩,
    (Subtype.ext <| t ·)⟩
```

## `LValueData.chosenLevel`

> The principal level on the finite adelic U(1) at the chosen places indexed by M: integral
> elements with reduction 1 at each of these places.

**Abbreviation**

define $\mathord{\text{LValueData.chosenLevel}}$ as $\mathord{\text{levelOf}}\left(\left(n := \mathord{\text{Unit}}\right), \mathord{\text{X.chosenPlace}}, \bot\right)$.

$$
\mathord{\text{LValueData.chosenLevel}} = \mathord{\text{levelOf}}\left(\left(n := \mathord{\text{Unit}}\right), \mathord{\text{X.chosenPlace}}, \bot\right)
$$

**Lean declaration (line 146)**

```lean
noncomputable abbrev LValueData.chosenLevel := levelOf (n := Unit) X.chosenPlace ⊥
```

## `LValueData.trivialLift`

> The lift Ξ of the trivial character: the class sum of `LValueData.kernelForm` over U(1) at the
> principal level at the chosen places indexed by M.

**Definition**

define $\mathord{\text{LValueData.trivialLift}}$ as $\mathord{\text{stdClassSum}}\left(\mathord{\text{X.chosenLevel}}, \mathord{\text{X.kernelForm}}\right)$.

$$
\mathord{\text{LValueData.trivialLift}} = \mathord{\text{stdClassSum}}\left(\mathord{\text{X.chosenLevel}}, \mathord{\text{X.kernelForm}}\right)
$$

**Lean declaration (line 150)**

```lean
noncomputable def LValueData.trivialLift := stdClassSum X.chosenLevel X.kernelForm
```

## `LValueData.kernelForm_invariant`

> The kernel `LValueData.kernelForm` of X, as a function of the finite point g of U(I₁), is
> invariant under rational points on the left and, on the right, under elements of K₀ that reduce to 1
> at the places of M.

**Lemma**

$\mathord{\text{stdRatPoints.FixesLeft}}\left(\mathord{\text{X.kernelForm}}\right)$ holds and $\mathord{\text{X.chosenLevel}}$ is less than or equal to $\mathord{\text{rightStab}}\left(\mathord{\text{X.kernelForm}}\right)$.

$$
\mathord{\text{stdRatPoints.FixesLeft}}\left(\mathord{\text{X.kernelForm}}\right) \land \mathord{\text{X.chosenLevel}} \le \mathord{\text{rightStab}}\left(\mathord{\text{X.kernelForm}}\right)
$$

**Lean declaration (line 155)**

```lean
lemma LValueData.kernelForm_invariant : stdRatPoints.FixesLeft X.kernelForm ∧ X.chosenLevel ≤
  rightStab X.kernelForm
```

## `LValueData.trivialLift_eq_stdClassSum_translate`

**Lemma**

For any parameter $g$, $\mathord{\text{X.trivialLift}}$ equals $\mathord{\text{stdClassSum}}\left(\mathord{\text{X.chosenLevel}}, \left(\mathord{\text{X.kernelForm}} \mathbin{<\!|} \mathord{\cdot} \cdot g\right)\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{X.trivialLift}} = \mathord{\text{stdClassSum}}\left(\mathord{\text{X.chosenLevel}}, \left(\mathord{\text{X.kernelForm}} \mathbin{<\!|} \mathord{\cdot} \cdot g\right)\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma LValueData.trivialLift_eq_stdClassSum_translate g : X.trivialLift = stdClassSum X.chosenLevel
  (X.kernelForm <| · * g)
```

## `LValueData.toPoly_eq_rename_harmonicPoly`

> The polynomial `toPoly` of a coordinate vector η is obtained from the polynomial that
> the auxiliary pair data of X attach to η by renaming each variable c to the variable with row index
> (c.1, c.2.1) and column 0.

**Lemma**

For any parameter $\eta$, $\mathord{\text{toPoly}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \eta\right)$ equals $\mathord{\text{rename}}\left(c \mapsto \left(\left\langle \mathord{\text{c.1}}, \mathord{\text{c.2.1}} \right\rangle, 0\right), \mathord{\text{X.auxPair.harmonicPoly}}\left(\eta\right)\right)$.

$$
\begin{gathered}
\forall\, \eta, \\
\mathord{\text{toPoly}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \eta\right) = \mathord{\text{rename}}\left(c \mapsto \left(\left\langle \mathord{\text{c.1}}, \mathord{\text{c.2.1}} \right\rangle, 0\right), \mathord{\text{X.auxPair.harmonicPoly}}\left(\eta\right)\right)
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma LValueData.toPoly_eq_rename_harmonicPoly η : toPoly _ _ η =
  rename (fun c ↦ (⟨c.1, c.2.1⟩, 0)) (X.auxPair.harmonicPoly η)
```

## `LValueData.harmonicPoly_eq_schurCoeffPoly`

**Lemma**

For any parameter $\eta$, $\mathord{\text{X.auxPair.harmonicPoly}}\left(\eta\right)$ equals $\mathord{\text{schurCoeffPoly}}\left(\eta\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{weylGramOver}}, 1\right)$.

$$
\begin{gathered}
\forall\, \eta, \\
\mathord{\text{X.auxPair.harmonicPoly}}\left(\eta\right) = \mathord{\text{schurCoeffPoly}}\left(\eta\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{weylGramOver}}, 1\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma LValueData.harmonicPoly_eq_schurCoeffPoly η : X.auxPair.harmonicPoly η =
  schurCoeffPoly (η ᵥ* weylGramOver) 1
```

## `LValueData.theta_pairWeil_fockDatum`

**Lemma**

For any parameter $\eta$, $y$, $g$, $h$, $\theta\left(\mathord{\text{\_}}, \mathord{\text{X.auxPair.pairThetaKernel.ω}}\left(\left(\left(x, g\right), y, h\right), \mathord{\text{X.auxPair.fockDatum}}\left(\eta\right)\right)\right)$ equals $\mathord{\text{gramForm}}\left(\mathord{\text{star}}\left(\eta\right), \mathord{\text{conjWeylRep}}\left(\mathord{\text{\_}}, \mathord{\text{X.auxPair.detExp}}, y^{-1}, \mathord{\text{X.kernelForm}}\left(g, h\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \eta, y, g, h, \\
\theta\left(\mathord{\text{\_}}, \mathord{\text{X.auxPair.pairThetaKernel.ω}}\left(\left(\left(x, g\right), y, h\right), \mathord{\text{X.auxPair.fockDatum}}\left(\eta\right)\right)\right) = \mathord{\text{gramForm}}\left(\mathord{\text{star}}\left(\eta\right), \mathord{\text{conjWeylRep}}\left(\mathord{\text{\_}}, \mathord{\text{X.auxPair.detExp}}, y^{-1}, \mathord{\text{X.kernelForm}}\left(g, h\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
lemma LValueData.theta_pairWeil_fockDatum η y g h :
  θ _ (X.auxPair.pairThetaKernel.ω ((x, g), y, h) (X.auxPair.fockDatum η)) = gramForm (star η)
  (conjWeylRep _ X.auxPair.detExp y⁻¹ (X.kernelForm g h))
```

## `LValueData.kernelForm_of_jetDeg_eq_zero`

> If all jet degrees vanish, every coordinate of `LValueData.kernelForm` at finite points g, h is
> the theta kernel `modKernel` with characters 1 and b, polynomial 1 and the datum
> `AuxPair.resDetDatum` modulo M²Q.

**Lemma**

For any parameter $g$, $h$, parameter $i$, assuming $\mathord{\text{X.jetDeg}}$ equals $0$ (denoted by $k$), $\mathord{\text{X.kernelForm}}\left(g, h, i\right)$ equals $\mathord{\text{modKernel}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, 1, \mathord{\text{X.auxPair.b}}, \mathord{\text{X.levelModulus}}\left(2\right), \left(\mathord{\text{X.auxPair.resDetDatum}}\left(i \mapsto \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{levelResidueAt}}\left(i\right)\right)\right)\right), 1, \left(1, g\right), \left(1, h\right)\right)$.

$$
\begin{gathered}
\forall\, g, h,\; k : \mathord{\text{X.jetDeg}} = 0,\; i, \\
\mathord{\text{X.kernelForm}}\left(g, h, i\right) = \mathord{\text{modKernel}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, 1, \mathord{\text{X.auxPair.b}}, \mathord{\text{X.levelModulus}}\left(2\right), \left(\mathord{\text{X.auxPair.resDetDatum}}\left(i \mapsto \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{levelResidueAt}}\left(i\right)\right)\right)\right), 1, \left(1, g\right), \left(1, h\right)\right)
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
lemma LValueData.kernelForm_of_jetDeg_eq_zero g h (k : X.jetDeg = 0) i : X.kernelForm g h i =
  modKernel (stdSpace ..) (stdSpace ..) 1 X.auxPair.b
  (X.levelModulus 2) (X.auxPair.resDetDatum fun i ↦ ·.map (levelResidueAt i)) 1 (1, g) (1, h)
```

## `LValueData.theta_eq_inner_kernelForm`

**Lemma**

For any parameter $y$, $g'$, $\mathord{\text{X.auxPair.θ}}\left(y, \left(x, g'\right)\right)$ equals $\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{X.kernelForm}}\left(g'\right), y\right)$.

$$
\begin{gathered}
\forall\, y, g', \\
\mathord{\text{X.auxPair.θ}}\left(y, \left(x, g'\right)\right) = \mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{X.kernelForm}}\left(g'\right), y\right)
\end{gathered}
$$

**Lean declaration (line 204)**

```lean
lemma LValueData.theta_eq_inner_kernelForm y g' : X.auxPair.θ y (x, g') =
  inner ℂ (X.kernelForm g') y
```

## `LValueData.inner_trivialLift`

> Adjointness: for a form Ξ' and a finite point z of U(I₁), the inner product of
> `LValueData.trivialLift` with Ξ' is the class sum over U(I₁), at principal level at the places of M,
> of u ↦ (θΞ')(1, uz), θ the descent `AuxPair.θ`.

**Lemma**

For any parameter $g$, $y$, $\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{X.trivialLift}}, y\right)$ equals $\mathord{\text{stdClassSum}}\left(\mathord{\text{X.chosenLevel}}, \left(\mathord{\text{X.auxPair.θ}}\left(y, \left\langle 1, \mathord{\cdot} \cdot g \right\rangle\right)\right)\right)$.

$$
\begin{gathered}
\forall\, g, y, \\
\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{X.trivialLift}}, y\right) = \mathord{\text{stdClassSum}}\left(\mathord{\text{X.chosenLevel}}, \left(\mathord{\text{X.auxPair.θ}}\left(y, \left\langle 1, \mathord{\cdot} \cdot g \right\rangle\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma LValueData.inner_trivialLift g y : inner ℂ X.trivialLift y = stdClassSum X.chosenLevel
  (X.auxPair.θ y ⟨1, · * g⟩)
```

## `LValueData.hookNumber_eq_prod_factorial`

> The hook constant of the weight κ of the auxiliary pair data of X, in rank |n| at every place,
> equals the product over infinite places τ of (dg τ)!.

**Lemma**

$\mathord{\text{hookNumber}}\left(\mathord{\text{X.auxPair.κ}}, \mathord{\text{rankAt}}\left(n\right)\right)$ equals $\prod_{\tau} \mathord{\text{X.jetDeg}}\left(\tau\right).\mathord{\text{factorial}}$.

$$
\mathord{\text{hookNumber}}\left(\mathord{\text{X.auxPair.κ}}, \mathord{\text{rankAt}}\left(n\right)\right) = \prod_{\tau} \mathord{\text{X.jetDeg}}\left(\tau\right).\mathord{\text{factorial}}
$$

**Lean declaration (line 218)**

```lean
lemma LValueData.hookNumber_eq_prod_factorial : hookNumber X.auxPair.κ (rankAt n) = ∏ τ,
  (X.jetDeg τ).factorial
```

## `HasLiftRank`

> The index set n has 2z elements and z ≥ 2, for the pair p = (ν, z).

**Definition of the proposition**

For any parameter $D$, parameter of type $\mathord{@}\mathord{\text{Pair}}\left(P, D\right)$ $p$, parameter $n$, assuming an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)$ is available, $\mathord{\text{Fintype.card}}\left(n\right)$ equals $2 \cdot \mathord{\text{p.z}}$ and $2$ is less than or equal to $\mathord{\text{p.z}}$.

$$
\begin{gathered}
\forall\, D,\; p : \mathord{@}\mathord{\text{Pair}}\left(P, D\right),\; n,\; \left[\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)\right], \\
\mathord{\text{Fintype.card}}\left(n\right) = 2 \cdot \mathord{\text{p.z}} \land 2 \le \mathord{\text{p.z}}
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
abbrev HasLiftRank {D} (p : @Pair P D) n [Fintype.{0} n] := Fintype.card n = 2 * p.z ∧ 2 ≤ p.z
```

## `IsFlat`

> For the pair p = (ν, z) of weight −c: c(τ) = z at every infinite place τ, the index set n
> has 2z elements, and z ≥ 2.

**Definition of the proposition**

For any parameter $n$, assuming $n$ is a finite type, (For any parameter $\tau$, $\mathord{\text{p.c}}\left(\tau\right)$ equals $\mathord{\text{p.z}}$) and $\mathord{\text{p.HasLiftRank}}\left(n\right)$ holds.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right], \\
\left(\forall\, \tau,\quad \mathord{\text{p.c}}\left(\tau\right) = \mathord{\text{p.z}}\right) \land \mathord{\text{p.HasLiftRank}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 231)**

```lean
abbrev IsFlat n [Fintype n] := (∀ τ, p.c τ = p.z) ∧ p.HasLiftRank n
```

## `denomBound`

> The natural number g^(4fz) · (gd)^deg, with deg = Σ_τ (c_τ − z); it clears the denominators
> of the lift Ξ.

**Definition**

define $\mathord{\text{denomBound}}$ as $\mathord{\text{D.gProd}}^{2 \cdot \mathord{\text{D.f}} \cdot \left(2 \cdot \mathord{\text{p.z}}\right)} \cdot \left(\mathord{\text{D.gProd}} \cdot \mathord{\text{P.d}}\right)^{\sum_{\tau} \left(\mathord{\text{p.c}}\left(\tau\right) - \mathord{\text{p.z}}\right)}$.

$$
\mathord{\text{denomBound}} = \mathord{\text{D.gProd}}^{2 \cdot \mathord{\text{D.f}} \cdot \left(2 \cdot \mathord{\text{p.z}}\right)} \cdot \left(\mathord{\text{D.gProd}} \cdot \mathord{\text{P.d}}\right)^{\sum_{\tau} \left(\mathord{\text{p.c}}\left(\tau\right) - \mathord{\text{p.z}}\right)}
$$

**Lean declaration (line 235)**

```lean
noncomputable def denomBound := D.gProd ^ (2 * D.f * (2 * p.z)) * (D.gProd * P.d) ^ ∑ τ,
  (p.c τ - p.z)
```

## `lValueData`

> The data `LValueData` for the pair p = (ν, z) twisted by ϑ: the chosen places of ϑ, jet
> degrees c_τ − z and character νϑ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 242)**

```lean
noncomputable abbrev lValueData := (⟨D.levelPlaces ϑ, (p.c · - p.z), _,
  _, by simpa [H, le_c] using p.hasWeight.mul ϑ.hasWeight, by lia, by
    simp_all [levelPlaces, ϑ.5, ψ_eq_one, range_chosen]⟩ : LValueData _ n)
```

## `trivialLift`

> The lift Ξ_ϑ of the trivial character from the definite U(1) to the definite U(2z) for νϑ, at
> scale (π̄·per)^{Σ_τ (c_τ − z)} (π = `Data.piG`, per = `Parameters.jetScale`), times κ₀^|n|,
> κ₀ = `Parameters.vacuumScale`.

**Definition**

define $\mathord{\text{trivialLift}}$ as $\left(\mathord{\text{P.vacuumScale}}\left(\mathord{\text{D.s}}\right)^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \left(\mathord{\text{star}}\left(\uparrow \mathord{\text{D.piG}}\right) \cdot \mathord{\text{P.jetScale}}\left(\mathord{\text{D.s}}\right)\right)^{\sum_{\tau} \left(\mathord{\text{p.c}}\left(\tau\right) - \mathord{\text{p.z}}\right)}\right) \cdot \mathord{\text{lValueData}}\left(H, \mathord{\text{ϑ}}\right).\mathord{\text{trivialLift}}$.

$$
\mathord{\text{trivialLift}} = \left(\mathord{\text{P.vacuumScale}}\left(\mathord{\text{D.s}}\right)^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \left(\mathord{\text{star}}\left(\uparrow \mathord{\text{D.piG}}\right) \cdot \mathord{\text{P.jetScale}}\left(\mathord{\text{D.s}}\right)\right)^{\sum_{\tau} \left(\mathord{\text{p.c}}\left(\tau\right) - \mathord{\text{p.z}}\right)}\right) \cdot \mathord{\text{lValueData}}\left(H, \mathord{\text{ϑ}}\right).\mathord{\text{trivialLift}}
$$

**Lean declaration (line 249)**

```lean
noncomputable def trivialLift := (P.vacuumScale D.s ^ Fintype.card n *
  (star ↑D.piG * P.jetScale D.s) ^ ∑ τ, (p.c τ - p.z)) • (lValueData H ϑ).trivialLift
```

## `intAlgPart`

> The normalised value Mk · den² · ‖Ξ_ϑ‖² / Nm(Q)^(|n|−1), with Q the set of places of ϑ and
> Mk = `Data.chosenGroupOrder`, den = `Data.Pair.denomBound`.

**Definition**

define $\mathord{\text{intAlgPart}}$ as $\frac{\uparrow \left(\mathord{\text{D.chosenGroupOrder}} \cdot \mathord{\text{p.denomBound}}^{2}\right) \cdot \left\lVert \mathord{\text{trivialLift}}\left(H, \mathord{\text{ϑ}}\right) \right\rVert^{2}}{\mathord{\text{ϑ.levelNorm}}^{\mathord{\text{Fintype.card}}\left(n\right) - 1}}$ with values of type $\mathbb{C}$.

$$
\mathord{\text{intAlgPart}} = \frac{\uparrow \left(\mathord{\text{D.chosenGroupOrder}} \cdot \mathord{\text{p.denomBound}}^{2}\right) \cdot \left\lVert \mathord{\text{trivialLift}}\left(H, \mathord{\text{ϑ}}\right) \right\rVert^{2}}{\mathord{\text{ϑ.levelNorm}}^{\mathord{\text{Fintype.card}}\left(n\right) - 1}}
$$

**Lean declaration (line 254)**

```lean
noncomputable def intAlgPart : ℂ := ↑(D.chosenGroupOrder * p.denomBound ^ 2) * ‖trivialLift H
  ϑ‖ ^ 2 / ϑ.levelNorm ^ (Fintype.card n - 1)
```

## Lean context

```lean
open Finset PolyRep Matrix MvPolynomial Space

attribute [-grind] Data.m_even

attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self

variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

variable [WeilData E] (X : LValueData E n) (x : GInf E X.auxPair.signs) {D : Data P} (p :
  @Data.Pair P D)

attribute [local simp] Kernel.ω_ω LValueData.kernelValue AuxPair.κ detPow mixedWeight weylRep
  rep_apply_apply

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

namespace Data.Pair

variable {p} {n : Type} [Fintype n] (H : p.HasLiftRank n) (ϑ)
```
