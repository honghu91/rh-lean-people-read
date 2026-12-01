# Mathematical notes on `Separation.lean`

Source file `src/New/Rows/Separation.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Products of theta forms detect all good forms. For a finite family of choices with small
> integral data, a good form on U(W_j) orthogonal to all products of the twist-free theta forms with
> theta kernels of the complementary block is zero, and this non-degeneracy of the comparison forms is
> needed to cancel the volumes of lifts. It is known that stable-range theta kernels reach all forms,
> that maxima of forms avoid the cusps and that products span for GL(2). Related work: J.-S. Li,
> Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992; Poor–Yuen, Linear
> dependence among Siegel modular forms, 2000; Khuri-Makdisi, Moduli interpretation of Eisenstein
> series, 2012.
> 
> Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).
> 
> This file: The main result `Data.eq_zero_of_integral_fNatural_tableTheta`. Hodge–Tate jumps of the
> data lie in low or high windows. The three character
> pairs and the product of Hecke value ratios. Untwisted Hecke value is large against parallel weight,
> giving negative height. One twist-free form is a multiple, possibly zero here, of each twisted theta
> form, with L-value
> ratio. Level and holomorphic weight of the twist-free theta form.

## `cmSign_star`

**Lemma**

For any parameter $\sigma$, $\mathord{@}\mathord{\text{cmSign}}\left(\mathord{\text{D.E}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{star}}\left(\sigma\right)\right)$ equals $-\mathord{\text{cmSign}}\left(\sigma\right)$.

$$
\begin{gathered}
\forall\, \sigma, \\
\mathord{@}\mathord{\text{cmSign}}\left(\mathord{\text{D.E}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{star}}\left(\sigma\right)\right) = -\mathord{\text{cmSign}}\left(\sigma\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
@[simp] lemma cmSign_star σ : @cmSign D.E _ _ (star σ) = -cmSign σ
```

## `isRowType_auxPair`

> For 1 ≤ j ≤ m, the multisets of the r integers ⌊t/2⌋ − sgn(σ)(ς_q + w_j), 0 ≤ q < r, at the
> embeddings σ satisfy the jump conditions `IsRowType` for (r, t); sgn is 1 on the CM
> type, else −1.

**Lemma**

For any parameter $j$, assuming $j$ belongs to $\mathord{\text{D.LiftIndex}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{IsRowType}}\left(D, \mathord{\text{D.r}}, \mathord{\text{D.t}}, \sigma \mapsto \mathord{\text{Multiset.range}}\left(\mathord{\text{D.r}}\right).\mathord{\text{map}}\left(q \mapsto \frac{\mathord{\text{D.t}}}{2} - \mathord{\text{cmSign}}\left(\sigma\right) \cdot \left(\mathord{\text{D.rowParameter}}\left(\mathord{\text{.mk}}\left(\sigma\right), q\right) + \mathord{\text{D.w}}\left(j, \mathord{\text{.mk}}\left(\sigma\right)\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, j,\; \mathord{\text{hj}} : j \in \mathord{\text{D.LiftIndex}}, \\
\mathord{\text{IsRowType}}\left(D, \mathord{\text{D.r}}, \mathord{\text{D.t}}, \sigma \mapsto \mathord{\text{Multiset.range}}\left(\mathord{\text{D.r}}\right).\mathord{\text{map}}\left(q \mapsto \frac{\mathord{\text{D.t}}}{2} - \mathord{\text{cmSign}}\left(\sigma\right) \cdot \left(\mathord{\text{D.rowParameter}}\left(\mathord{\text{.mk}}\left(\sigma\right), q\right) + \mathord{\text{D.w}}\left(j, \mathord{\text{.mk}}\left(\sigma\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma isRowType_auxPair {j} (hj : j ∈ D.LiftIndex) : IsRowType D D.r D.t fun σ ↦ (Multiset.range
  D.r).map fun q ↦ D.t / 2 - cmSign σ * (D.rowParameter (.mk σ) q + D.w j (.mk σ))
```

## `Data.eSign`

> For a sign s, the number e_s: e₊ = m and e₋ = ⌊m/2⌋.

**Definition**

Given parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{ℤˣ}}$ $s$, define $\mathord{\text{Data.eSign}}\left(P, D, s\right)$ as $\mathord{\text{ite}}\left(s = 1, \mathord{\text{D.m}}, \frac{\mathord{\text{D.m}}}{2}\right)$.

$$
\mathord{\text{Data.eSign}}\left(P, D, s\right) = \mathord{\text{ite}}\left(s = 1, \mathord{\text{D.m}}, \frac{\mathord{\text{D.m}}}{2}\right)
$$

**Lean declaration (line 44)**

```lean
def Data.eSign {P} (D : Data P) (s : ℤˣ) := ite (s = 1) D.m (D.m / 2)
```

## `Data.heckeCount`

> The natural number 𝖾 = ⌊(k + 7m)/2⌋, the point z of the pair `Data.linePair` j none.

**Definition**

Given parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, define $\mathord{\text{Data.heckeCount}}\left(P, D\right)$ as $7 \cdot \frac{\mathord{\text{D.m}}}{2} + \frac{\mathord{\text{D.k}}}{2}$.

$$
\mathord{\text{Data.heckeCount}}\left(P, D\right) = 7 \cdot \frac{\mathord{\text{D.m}}}{2} + \frac{\mathord{\text{D.k}}}{2}
$$

**Lean declaration (line 47)**

```lean
def Data.heckeCount {P} (D : Data P) := 7 * (D.m / 2) + D.k / 2
```

## `Data.linePair`

> Three pairs (ν, z) for 1 ≤ j ≤ m: (μ_j⁰υ^{j+⌊(t−11m−1)/2⌋}, ⌊(k+7m)/2⌋) at none, and
> (υ^{−e_s}χ^{sj}, e_s) at a sign s, with e₊ = m, e₋ = ⌊m/2⌋.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 51)**

```lean
noncomputable def Data.linePair {P : Parameters} {D : Data P} (j : D.LiftIndex) : Option ℤˣ →
  D.Pair := by
  let n := j + (D.t - 11 * D.m - 1) / 2
  refine' Option.rec (.mk _ (D.w j · - n) _ D.heckeCount (((D.mu₀_hasWeight j).mul_upsilonU1_pow
    n).of_weight_eq _) ..) fun s ↦ ⟨_ * _ ^ (s.1 * j), fun _ ↦ D.eSign s, _, D.eSign s, by
    simpa using! (WeilData.hasWeight_upsilonU1_pow _).inv.mul (D.chi_hasWeight.zpow _), _, _, _, _⟩
  any_goals refine' fun v ↦ .trans (b := (D.w j v : ℝ)) (Nat.mono_cast _) _
  all_goals grind [heckeCount, eSign, omega_eq_one_of_not_isChosen, _root_.one_zpow, Pi.pow_apply,
    w_le_two_mul_b]
```

## `Data.heckeValueProd`

> The product, over the three pairs (ν, z) of `Data.linePair`, of `lValueProd`((νϑ^{±1})⁻¹, z)
> off the chosen places and Q; the exponent is −1 only for the sign −1.

**Definition**

Given parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, parameter of type $\mathord{\text{D.Twist}}$ $\mathord{\text{ϑ}}$, define $\mathord{\text{Data.heckeValueProd}}\left(P, D, j, \mathord{\text{ϑ}}\right)$ as $\prod_{i} \left(\mathord{\text{lValueProd}}\left(\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\} \cup \mathord{\text{ϑ.Q}}, \left(\mathord{\text{linePair}}\left(j, i\right).\nu \cdot \mathord{\text{ϑ.toAutChar}}^{\mathord{\text{i.getD}}\left(1\right).1}\right)^{-1}, \mathord{\text{linePair}}\left(j, i\right).z\right) : \mathbb{C}\right)$.

$$
\mathord{\text{Data.heckeValueProd}}\left(P, D, j, \mathord{\text{ϑ}}\right) = \prod_{i} \left(\mathord{\text{lValueProd}}\left(\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\} \cup \mathord{\text{ϑ.Q}}, \left(\mathord{\text{linePair}}\left(j, i\right).\nu \cdot \mathord{\text{ϑ.toAutChar}}^{\mathord{\text{i.getD}}\left(1\right).1}\right)^{-1}, \mathord{\text{linePair}}\left(j, i\right).z\right) : \mathbb{C}\right)
$$

**Lean declaration (line 63)**

```lean
noncomputable def Data.heckeValueProd {P} {D : Data P} (j : D.LiftIndex) (ϑ : D.Twist) := ∏ i,
    (lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) ((linePair j i).ν * ϑ.toAutChar ^ (i.getD 1).1)⁻¹
  (linePair j i).z : ℂ)
```

## `exists_isFlat`

> Let n have even size 2z, 4 ≤ 2z ≤ t. A weight-0 character χ of U(1)(𝔸), tame at the chosen
> places, equals ν·υ^z for a pair (ν, z) of parallel weight −z with the same tame part.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 73)**

```lean
lemma exists_isFlat n [Fintype n] (hn : 4 ≤ Fintype.card n ∧ Fintype.card n ≤
  D.t ∧ 2 ∣ Fintype.card n := by simp; grind) (χ : AutChar.tameChars D.finite_isChosen.toFinset) :
  ∃ p : D.Pair, (rankTwist p.ν n = χ.1.1 ∧ p.ψ = χ.1.2) ∧ p.IsFlat n := ⟨⟨_, _, _, Fintype.card
  n / 2, by simpa using! χ.2.1.mul (hasWeight_upsilonU1_pow _).inv, by simp_all [χ.2.2], by
    grind, fun _ ↦ le_rfl, fun _ ↦
  .trans (mod_cast by lia) (D.le_of_hasLogBound : ↑D.t ≤ _)⟩, by simp [rankTwist]; lia⟩
```

## `heightLe_norm_trivialLift_sq`

> For a pair p of rank one for j (`Data.Pair.IsRankOne`), the squared norm of the untwisted form
> `Data.Pair.trivialLift`, as a constant family, has height (`HeightLe`) at most B₀ − ∑_τ st(w₀(τ)),
> st = `Data.jetSize`.

**Lemma**

For any parameter $j$, $p$, parameter of type $\mathord{@}\mathord{\text{IsRankOne}}\left(P, D, p, j\right)$ $H$, $\mathord{\text{HeightLe}}\left(\mathord{\text{D.B₀}} - \sum_{\tau} \mathord{\text{D.jetSize}}\left(\mathord{\text{D.w}}\left(0, \tau\right)\right), \mathord{\text{\_}} \mapsto \left\lVert \mathord{\text{trivialLift}}\left(\mathord{\text{H.1}}, \mathord{\text{.one}}\right) \right\rVert^{2}\right)$ holds.

$$
\begin{gathered}
\forall\, j, p,\; H : \mathord{@}\mathord{\text{IsRankOne}}\left(P, D, p, j\right), \\
\mathord{\text{HeightLe}}\left(\mathord{\text{D.B₀}} - \sum_{\tau} \mathord{\text{D.jetSize}}\left(\mathord{\text{D.w}}\left(0, \tau\right)\right), \mathord{\text{\_}} \mapsto \left\lVert \mathord{\text{trivialLift}}\left(\mathord{\text{H.1}}, \mathord{\text{.one}}\right) \right\rVert^{2}\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma heightLe_norm_trivialLift_sq {j p} (H : @IsRankOne P D p j) :
    HeightLe (D.B₀ - ∑ τ, D.jetSize (D.w 0 τ)) fun _ ↦ ‖trivialLift H.1 .one‖ ^ 2
```

## `Data.cosetKernelSum_eq_fNatural`

> For 1 ≤ j ≤ m there are C (not shown non-zero here) and numbers c_ϑ with |c_ϑ|² = C /
> `Data.heckeValueProd`(ϑ) such that
> c_ϑ times `cosetKernelSum`, for w and the vectors `Data.lineMultiplier` of the choice i, equals F♮_i
> (`Data.fNatural`) whenever the matrix of i is uw for some u.
> 
> Twisted theta forms lie on one line.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $a$, parameter $j$, assuming $a$ is a finite type, There exists parameter $C$ such that There exists parameter of type $\mathord{\text{D.Twist}} \to \mathbb{C}$ $c$ such that For any parameter $\mathord{\text{ϑ}}$, $\left\lVert c\left(\mathord{\text{ϑ}}\right) \right\rVert^{2}$ equals $\frac{C}{\mathord{\text{heckeValueProd}}\left(j, \mathord{\text{ϑ}}\right)}$ and (For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{\_}}, a, \mathord{\text{D.untwistedModulus}}\left(2\right).\mathord{\text{ResRing}}\right)$ $u$, parameter $i$, $g$, parameter of type $\mathord{\text{Matrix}}\left(a, \mathord{\text{\_}}, \mathord{\text{D.untwistedModulus}}\left(2\right).\mathord{\text{ResRing}}\right)$ $w$, if $u \cdot w$ equals $\mathord{\text{i.1}}$, then $\mathord{\text{fNatural}}\left(j, i, g\right)$ equals $c\left(\mathord{\text{ϑ}}\right) \cdot \mathord{\text{cosetKernelSum}}\left(\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right), \mathord{\text{bigChar}}\left(\mathord{\text{ϑ}}, j\right), w, \mathord{\text{.trans}}\left(\mathord{\text{.inl}}, \mathord{\text{.inl}}\right), \mathord{\text{lineMultiplier}}\left(\mathord{\text{ϑ}}, j, i\right), g\right)$).

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; a,\; \left[\mathord{\text{Fintype}}\left(a\right)\right],\; j, \\
\exists\, C,\quad \exists\, c : \mathord{\text{D.Twist}} \to \mathbb{C},\quad \forall\, \mathord{\text{ϑ}},\quad \left\lVert c\left(\mathord{\text{ϑ}}\right) \right\rVert^{2} = \frac{C}{\mathord{\text{heckeValueProd}}\left(j, \mathord{\text{ϑ}}\right)} \land \left(\forall\, u : \mathord{\text{Matrix}}\left(\mathord{\text{\_}}, a, \mathord{\text{D.untwistedModulus}}\left(2\right).\mathord{\text{ResRing}}\right),\;i, g,\;w : \mathord{\text{Matrix}}\left(a, \mathord{\text{\_}}, \mathord{\text{D.untwistedModulus}}\left(2\right).\mathord{\text{ResRing}}\right),\quad u \cdot w = \mathord{\text{i.1}} \Longrightarrow \mathord{\text{fNatural}}\left(j, i, g\right) = c\left(\mathord{\text{ϑ}}\right) \cdot \mathord{\text{cosetKernelSum}}\left(\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right), \mathord{\text{bigChar}}\left(\mathord{\text{ϑ}}, j\right), w, \mathord{\text{.trans}}\left(\mathord{\text{.inl}}, \mathord{\text{.inl}}\right), \mathord{\text{lineMultiplier}}\left(\mathord{\text{ϑ}}, j, i\right), g\right)\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma Data.cosetKernelSum_eq_fNatural {P} {D : Data P} {a} [Fintype a] j : ∃ C, ∃ c : D.Twist → ℂ,
  ∀ ϑ, ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧ ∀ (u : Matrix _ a (D.untwistedModulus 2).ResRing) i g
  (w : Matrix a _ (D.untwistedModulus 2).ResRing), u * w = i.1 → fNatural j i g = c ϑ *
  cosetKernelSum (D.auxPair ϑ j) (bigChar ϑ j) w (.trans .inl .inl) (lineMultiplier ϑ j i) g
```

## `goodForms_mem_rapidOfLevel`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 163)**

```lean
lemma goodForms_mem_rapidOfLevel {a} (d : D.piGBar ∣ a := by simp) :
  F.1.1.1 ∈ rapidOfLevel (D.spaceW j) a := ⟨F.1.1.2.mem_rapidFunctions D.isCuspKernel_paramW,
  (funext <| Space.mem_levelSpace_formRep_iff.1 F.1.2 _ <| D.principalLevel_le_chosenLevel d ·.2)⟩
```

## `mul_fNatural_mem_rapidOfLevel_and_hol`

> For a good form F on U(W_j), F·F♮_i is rapidly decreasing of level π̄² (π̄ = `Data.piGBar`), and
> F♮_i = `Data.fNatural` is holomorphic of weight `conjHolWeight` − `kernelWeight`.

**Lemma**

For any parameter $i$, $F \cdot \mathord{\text{fNatural}}\left(j, i\right)$ belongs to $\mathord{\text{rapidOfLevel}}\left(\mathord{\text{D.spaceW}}\left(j\right), \mathord{\text{D.piGBar}}^{2}\right)$ and $\mathord{\text{IsAdelicHol}}\left(\mathord{\text{orderW}}\left(j\right), \mathord{\text{conjHolWeight}}\left(j\right) - \mathord{\text{kernelWeight}}\left(j\right), \mathord{\text{fNatural}}\left(j, i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, i, \\
F \cdot \mathord{\text{fNatural}}\left(j, i\right) \in \mathord{\text{rapidOfLevel}}\left(\mathord{\text{D.spaceW}}\left(j\right), \mathord{\text{D.piGBar}}^{2}\right) \land \mathord{\text{IsAdelicHol}}\left(\mathord{\text{orderW}}\left(j\right), \mathord{\text{conjHolWeight}}\left(j\right) - \mathord{\text{kernelWeight}}\left(j\right), \mathord{\text{fNatural}}\left(j, i\right)\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma mul_fNatural_mem_rapidOfLevel_and_hol i : F * fNatural j i ∈ rapidOfLevel (D.spaceW j)
  (D.piGBar ^ 2) ∧ IsAdelicHol (orderW j) (conjHolWeight j - kernelWeight j) (fNatural j i)
```

## `Data.tableTheta`

> On U(W_j), the sum over classes c of level ϖ² of the conjugate (W_j, V°) kernel at (g, c):
> datum 1_inc mod ϖ², polynomial of conj ζ(c) in negative letters.

**Definition**

Given parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, parameter of type $\mathord{\text{D.SmallClasses}} \to \mathord{\text{\_}}$ $\zeta$, parameter $g$, define $\mathord{\text{Data.tableTheta}}\left(P, D, j, \zeta, g\right)$ as $\sum_{c} \mathord{\text{conj}}\left(\mathord{\text{modKernelI}}\left(\mathord{\text{D.spaceW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).a, \mathord{\text{upsilonU1}}^{\left(\frac{\mathord{\text{D.m}}}{2} - j : \mathbb{Z}\right)}, \mathord{\text{D.untwistedModulus}}\left(2\right), \mathord{\text{Pi.single}}\left(\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{.inl}}\right), 1\right), \mathord{\text{letterPoly}}\left(\mathord{\text{D.signsW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}, -1, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}, \mathord{\text{star}}\left(\zeta\left(c\right)\right)\right), g, \mathord{\text{c.out}}\right)\right)$.

$$
\mathord{\text{Data.tableTheta}}\left(P, D, j, \zeta, g\right) = \sum_{c} \mathord{\text{conj}}\left(\mathord{\text{modKernelI}}\left(\mathord{\text{D.spaceW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).a, \mathord{\text{upsilonU1}}^{\left(\frac{\mathord{\text{D.m}}}{2} - j : \mathbb{Z}\right)}, \mathord{\text{D.untwistedModulus}}\left(2\right), \mathord{\text{Pi.single}}\left(\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{.inl}}\right), 1\right), \mathord{\text{letterPoly}}\left(\mathord{\text{D.signsW}}\left(j\right), \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{ord}}, -1, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}, \mathord{\text{star}}\left(\zeta\left(c\right)\right)\right), g, \mathord{\text{c.out}}\right)\right)
$$

**Lean declaration (line 190)**

```lean
noncomputable def Data.tableTheta {P} {D : Data P} (j : D.LiftIndex) (ζ : D.SmallClasses → _) g :=
  ∑ c, conj (modKernelI (D.spaceW j) (untwistedAuxPair j).a (upsilonU1 ^ (D.m / 2 - j : ℤ))
  (D.untwistedModulus 2) (Pi.single (inclMatrix _ .inl) 1) (letterPoly (D.signsW j)
  (untwistedAuxPair j).ord (-1) (untwistedAuxPair j).colsMinus (star (ζ c))) g c.out)
```

## `Data.eq_zero_of_integral_fNatural_tableTheta`

> For 1 ≤ j ≤ m, a good form F on U(W_j) vanishes if ∫ conj(F·F♮_i)·θo(ζ) = 0 over [U(W_j)] for
> all choices i and all ζ, where F♮ = `Data.fNatural` and θo = `Data.tableTheta`.
> 
> Products of theta forms detect all good forms.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 199)**

```lean
lemma Data.eq_zero_of_integral_fNatural_tableTheta {P} {D : Data P} {j : D.LiftIndex} (F :
  D.goodForms (D.spaceW j)) (h : ∀ i ζ, ∫ g, conj (F.1.1 g * fNatural j i g) * tableTheta j ζ
  g ∂(D.spaceW j).quotMeasure = 0) : F = 0 := by
  obtain ⟨o, N, G, _, _, _, ε, C, M⟩ := @isPosFirstOrder_orderW _ D j, rank_bounds_card_bigIndex j,
    D.fitsParams_auxPair _ j, exists_fNatural_approx j
  have H : IsAdelicHol (orderW j) (conjHolWeight j) (star <| F.1.1 ·) := by
    obtain ⟨⟨_, e'⟩, _, J, k, _⟩ := (_ ∘ₗ _).surjective_of_injective
      ((LinearMap.self_comp_adjoint_injective_iff _).2 (D.auxLift_injective .one)) F.1,
      G.exists_isJointHarmonic
    erw [← e', (exists_theta_to_principalForms ..).choose_spec j.2]
    simpa [θ, AuxPair.conjKernel, classSum, Rat.smul_def] using! (.sum _ fun _ ↦
      isAdelicHol_pairTheta (mem_holomorphicData_of_highestVector (_ ∘ₗ _) (J · |>.gap.1)
      (realPairWeil_harmonicPoly _) (congr(polyVector _
      $k).substr (prod_mem_holomorphicData o paramW_lt_of_orderW_lt (J · |>.2) rfl).2)) ·)
  choose w6 w3 w2 w5 w4 using conjHolWeight_kernelWeight_bounds j
  choose lG hG using mul_fNatural_mem_rapidOfLevel_and_hol F
  repeat apply Subtype.ext
  refine star_eq_zero.1 (by_contra (exists_near_max _ _ o (by grind only [HasHolGap, nStar_bounds])
    w6 D.le_of_hasLogBound D.le_of_hasLogBound (by simp [star_sqrtNegDInE]) (by simpa [NeZero.pos]
    using D.le_of_hasLogBound) (star_mem_rapidOfLevel (goodForms_mem_rapidOfLevel F (.mul_right ⟨_,
    D.piGBar_mul_star.symm⟩ (sqrtNegDInE ..)))) H · |> fun ⟨g, g0, g2, hl⟩ ↦
    ε.not_ge (isolation (by bound) D.le_of_hasLogBound D.le_of_hasLogBound o w2
    w3 w4 w5 w6 F.1.1.2.continuous.star H g0 g2 C fun I z a ↦ ⟨_, .sum _ (hG · _), (M _ (hl _
    a)).choose_spec, ((reproducing_formula_modKernel o D.ideal_untwistedModulus_eq_span
    nonempty_modulus_places _ (hasWeight_upsilonU1_pow _) (hasWeight_upsilonU1_zpow _) w2 I
    (by simp [N]; omega) .inl (letterPoly_highestVector_holomorphic o (paramW_lt_of_orderW_lt 1)
    (G.paramsCorrespond 1).2.1 (G.ord_eq 1) _ G.colsMinus_eq_zero) (fun _ ↦ fockLetters (D.signsW j)
    (untwistedAuxPair j).ord (-1) ∘ nablaBasis ℂ _ (untwistedAuxPair j).colsMinus)
    (by intros; erw [realPairWeil_fockLetters]; clear * -; aesop (add safe sum_mem,
    simp [toPoly, linearCombination_apply])) z).choose_spec _ (star_star F.1.1.1 ▸
    mul_sum_mem_rapidOfLevel lG :)).trans (Fintype.sum_eq_zero _ fun c ↦ ?_)⟩)))
  simp [mul_assoc, Finset.sum_mul]
  refine .inr ((integral_mul_sum_const_mul fun i ↦ (mul_assoc ..).subst
    (mul_modKernel_mem_rapidOfLevel D.ideal_untwistedModulus_eq_span (lG i) ..)).trans
    (Fintype.sum_eq_zero _ fun i ↦ mul_eq_zero_of_right _ ?_))
  let ⟨v, e'⟩ := range_toPoly.ge (prod_tableauPoly_mem_nabla : nablaBasis ℂ _ _ c.2 ∈ _)
  simpa [tableTheta, ← integral_conj, ← modKernelBilin_apply, apply_ite, letterPoly, e', mul_assoc,
    nablaBasis] using! congr(conj $(h i (Pi.single c.1 (star v))))
```

## Lean context

```lean
open NumberField Multiset Data Int Fintype Real WeilData Data.Pair Additive Function Matrix Sum

variable {P} {D : Data P}

namespace Data

variable {P : _} {D : Data P}

end Data

attribute [local simp] Data.regroupEquiv Data.negIndex Data.detRows

namespace Data

variable {P : _} {D : Data P} {j : D.LiftIndex} (F : D.goodForms (D.spaceW j))

end Data

open ComplexConjugate AuxPair Parameters
```
