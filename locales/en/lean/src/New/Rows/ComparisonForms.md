# Mathematical notes on `ComparisonForms.lean`

Source file `src/New/Rows/ComparisonForms.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Integral comparison forms seeing the twist through one number. There are forms on a definite unitary group, integral off the twist's conductor, short when untwisted and orthogonal as the congruence bound requires, whose descents to U(W_j) detect all good forms and see the twist only through one number made of Hecke L-values, and they cancel a lift's unknown volume. Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in low rank. Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of Petersson norms, 2006.

## `smallHookNumber`

> The hook number (`hookNumber`) of the weight k⁻ of the auxiliary pair `Data.untwistedAuxPair`,
> taken in the rank of V° at every infinite place.

**Abbreviation**

define $\mathord{\text{smallHookNumber}}$ as $\mathord{\text{hookNumber}}\left(\mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}, \mathord{\text{rankAt}}\left(\mathord{\text{D.SmallIndex}}\right)\right)$.

$$
\mathord{\text{smallHookNumber}} = \mathord{\text{hookNumber}}\left(\mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}, \mathord{\text{rankAt}}\left(\mathord{\text{D.SmallIndex}}\right)\right)
$$

**Lean declaration (line 17)**

```lean
abbrev smallHookNumber := hookNumber (untwistedAuxPair j).colsMinus (rankAt D.SmallIndex)
```

## `SmallFormValues`

> The value space of forms on V°: complex functions on the chosen standard fillings of shape
> k⁻ of the j-th auxiliary pair, later normed by their Gram matrix.

**Definition**

define $\mathord{\text{SmallFormValues}}$ as $\mathord{\text{WeylIndex}}\left(\mathord{\text{D.SmallIndex}}, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}\right) \to \mathbb{C}$.

$$
\mathord{\text{SmallFormValues}} = \mathord{\text{WeylIndex}}\left(\mathord{\text{D.SmallIndex}}, \mathord{\text{untwistedAuxPair}}\left(j\right).\mathord{\text{colsMinus}}\right) \to \mathbb{C}
$$

**Lean declaration (line 21)**

```lean
@[implicit_reducible] def SmallFormValues :=
  WeylIndex D.SmallIndex (untwistedAuxPair j).colsMinus → ℂ
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{SmallFormValues}}\left(j\right)\right)$.

$$
\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{SmallFormValues}}\left(j\right)\right)
$$

**Lean declaration (line 24)**

```lean
instance : NormedAddCommGroup (SmallFormValues j)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{SmallFormValues}}\left(j\right)\right)$.

$$
\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{SmallFormValues}}\left(j\right)\right)
$$

**Lean declaration (line 26)**

```lean
instance : InnerProductSpace ℂ (SmallFormValues j)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{SmallFormValues}}\left(j\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{SmallFormValues}}\left(j\right)\right)
$$

**Lean declaration (line 28)**

```lean
instance : Module.Finite ℂ (SmallFormValues j)
```

## `Data.Tables`

> The space of tables: families of coordinate vectors of weight k⁻ on V°, indexed by a choice
> in `Data.MemberIndex` and a class of the principal level ϖ².

**Abbreviation**

define $\mathord{\text{Data.Tables}}$ as $\mathord{\text{PiLp}}\left(2, \mathord{\text{\_}} : \mathord{\text{MemberIndex}}\left(j\right) \times \mathord{\text{D.SmallClasses}} \mapsto \mathord{\text{SmallFormValues}}\left(j\right)\right)$.

$$
\mathord{\text{Data.Tables}} = \mathord{\text{PiLp}}\left(2, \mathord{\text{\_}} : \mathord{\text{MemberIndex}}\left(j\right) \times \mathord{\text{D.SmallClasses}} \mapsto \mathord{\text{SmallFormValues}}\left(j\right)\right)
$$

**Lean declaration (line 32)**

```lean
abbrev Data.Tables := PiLp 2 fun _ : MemberIndex j × D.SmallClasses ↦ SmallFormValues j
```

## `splittingV`

> The splitting V_j = V″ ⊕ V° as a datum `DividedSplitting` for the pair (W_j, V_j) twisted by ϑ,
> with 3m chosen coordinates of V″.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 38)**

```lean
def splittingV : DividedSplitting (BigIndex j) D.SmallIndex D.CarrierIndex (D.auxPair ϑ j)
  inl := have := rank_bounds_card_bigIndex j; ⟨.trans (.sumComm ..) (.trans
    (.sumAssoc ..) (.sumCongr 1 (equivFinOfCardEq (by simp [*]; lia)))), by tauto, inl.trans inl,
    (nonempty_of_card_le (by simp; lia)).some, by
    simp [HasColumnsBelow, schurDetExp, FitsRanks, funext_iff, *]; grind [auxPair]⟩
```

## `classAut_rowFixingLevel_eq_bot`

> The level J_s (`rowFixingLevel`, rows s and ϖ·1) on V″ is free: the stabiliser in the rational
> unitary group of every coset gJ_s is trivial.

**Lemma**

For any parameter $s$, For any parameter $g$, $\mathord{\text{classAut}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{embFin.range}}, \mathord{\text{rowFixingLevel}}\left(\mathord{\text{\_}}, \mathord{\text{splittingV}}\left(j, \mathord{\text{ϑ}}\right).\mathord{\text{stackOverGenScalar}}\left(s\right), \mathord{\text{splittingV}}\left(j, \mathord{\text{ϑ}}\right).\mathord{\text{fixedEmb}}\right), g\right)$ equals $\bot$.

$$
\begin{gathered}
\forall\, s, \\
\forall\, g, \\
\mathord{\text{classAut}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{embFin.range}}, \mathord{\text{rowFixingLevel}}\left(\mathord{\text{\_}}, \mathord{\text{splittingV}}\left(j, \mathord{\text{ϑ}}\right).\mathord{\text{stackOverGenScalar}}\left(s\right), \mathord{\text{splittingV}}\left(j, \mathord{\text{ϑ}}\right).\mathord{\text{fixedEmb}}\right), g\right) = \bot
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma classAut_rowFixingLevel_eq_bot s : ∀ g, classAut (stdSpace ..).embFin.range
  (rowFixingLevel _ ((splittingV j ϑ).stackOverGenScalar s) (splittingV j ϑ).fixedEmb) g = ⊥
```

## `glueLattice`

> For a choice i, a chosen lattice satisfying `DividedSplitting.IsGlued` for the untwisted
> splitting and the matrix of i, read as a lattice for ϑ; its point γ is independent of ϑ.

This declaration is shown in the original Lean. Unsupported term /.

**Lean declaration (line 53)**

```lean
def glueLattice (i : MemberIndex j) : {L // (splittingV j ϑ).IsGlued i.1 L} :=
  have H := (splittingV j 1).exists_isGlued _; ⟨{H.choose with}, {H.choose_spec with}⟩
```

## `lineScale`

> A chosen nonzero c such that the complex conjugates of the vectors c·`Data.lineMultiplier` have
> gauge ≤ 1 at primes coprime to the twist, and squared norm ≤ exp(rB₀) under each automorphism of ℂ
> when Q is empty.

**Definition**

define $\mathord{\text{lineScale}}$ as $\mathord{\text{Classical.indefiniteDescription}}\left(\mathord{\text{\_}}, \mathord{\text{lineMultiplier\_integral\_and\_small}}\left(j\right)\right)$.

$$
\mathord{\text{lineScale}} = \mathord{\text{Classical.indefiniteDescription}}\left(\mathord{\text{\_}}, \mathord{\text{lineMultiplier\_integral\_and\_small}}\left(j\right)\right)
$$

**Lean declaration (line 59)**

```lean
def lineScale := Classical.indefiniteDescription _ (lineMultiplier_integral_and_small j)
```

## `comparisonForm`

> The linear map sending a table ζ to g^loss ∑_{(i,c)} of the class sum over h, level
> `rowFixingLevel`, of the point forms `DividedSplitting.productForm` of conj(β₁·yQ_i(h))·ζ(i, c)
> (β₁ = `lineScale`, yQ_i = `Data.lineMultiplier` ϑ j i, g = `Data.gProd`, loss =
> `DividedSplitting.loss`) at
> (h, c).

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 70)**

```lean
@[simps -isSimp] def comparisonForm : Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV where
  toFun ζ := (D.gProd ^ (splittingV j ϑ).loss : ℂ) • ∑ b, stdClassSum (rowFixingLevel _ ((splittingV
    j ϑ).stackOverGenScalar b.1.1) (splittingV j ϑ).fixedEmb) fun h ↦ (splittingV j ϑ).productForm
    (glueLattice j ϑ b.1) (h, b.2.out) (star ((lineScale j).1 • lineMultiplier ϑ j b.1 h)) (ζ b)
  map_add' := by simp [↓classAut_rowFixingLevel_eq_bot]
  map_smul' a := by simp [↓classAut_rowFixingLevel_eq_bot, smul_comm a, ← smul_sum]
```

## `inner_adjoint_comparisonForm`

> Let β₁ = `lineScale`, β_L = `DividedLattice.weilScalar`, yQ_i = `Data.lineMultiplier` ϑ j i.
> If F♮_i = κ·`cosetKernelSum` of the vectors yQ_i for all choices i, then for good F: κ̄⟨F,
> (θ_j^*)^† gl ζ⟩ = #Γ·g^loss·conj(β₁)·∑_i conj(β_{L_i}) ∫ conj(F F♮_i)·θo(ζ(i, ·)), with
> L_i = `glueLattice`, gl = `comparisonForm`, Γ the r×r matrices mod ϖ² congruent to 1 mod ϖ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 81)**

```lean
lemma inner_adjoint_comparisonForm {κ} (e : ∀ i g, D.fNatural j i g =
  κ * cosetKernelSum _ (bigChar ϑ j) ((splittingV j ϑ).stackOverGenScalar i.1)
  (.trans inl inl) (lineMultiplier ϑ j i) g) F ζ : conj κ * inner ℂ F ((D.goodLift ϑ j).adjoint
  (comparisonForm j ϑ ζ)) = Nat.card (splittingV j 1).congruenceGroup * D.gProd ^
  (splittingV j 1).loss * conj (lineScale j).1 * ∑ i, conj (glueLattice j 1 i).1.weilScalar *
  ∫ g, conj (F.1.1 g * D.fNatural j i g) * tableTheta j (ζ ⟨i, ·⟩) g ∂(D.spaceW j).quotMeasure := by
  obtain _ := rank_bounds_card_bigIndex j, D.card_V, D.m_eq_two_mul_varrho_add_two
  let V := splittingV j 1
  have k b h Q := star_mul' (_ * D.fNatural j b) _ ▸ star_mem_rapidOfLevel
    (mul_modKernel_mem_rapidOfLevel (T := stdSpace _ D.SmallIndex) (a := (untwistedAuxPair j).a)
    D.ideal_untwistedModulus_eq_span (hb := hasWeight_upsilonU1_zpow (D.m / 2 - j))
    (mul_fNatural_mem_rapidOfLevel_and_hol F b).1 (Pi.single (inclMatrix _ inl) 1) Q (1, h))
  have i Y := Space.mem_levelSpace_formRep_iff.1 F.1.2 _ (mem_levelOf.2 ⟨(liftMod _).2,
    funext (V.reduceAt_liftMod_congruenceGroup Y)⟩)
  have R (x : (_ × _) × V.congruenceGroup) := (k x.1.1 x.1.2.out
    (letterPoly (D.signsW j) (untwistedAuxPair j).ord (-1) _ (star (ζ x.1)))).1.elim fun A r ↦
    (Space.integral_comp_mul_right (liftMod x.2.1) A.2 A.1).imp_right (·.2 (r.integrable A.1))
  erw [adjoint_inner_right, inner_auxLift, ← integral_const_mul]
  refine (congrArg _ (funext fun g ↦ ?_)).trans ((integral_finsetSum univ fun x _ ↦
    (R x).2.const_mul
    (D.gProd ^ V.loss * conj ((glueLattice j 1 x.1.1).1.weilScalar * lineScale j))).trans ?_)
  erw [comparisonForm_apply, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    funext fun _ ↦ DividedSplitting.theta_stdClassSum_productForm _ (glueLattice j ϑ _).2 ..]
  simp [*, mul_assoc, mul_sum, ← sum_prod_type', mul_left_comm (conj (F.1.1 _)),
    mul_left_comm _ (conj κ)]
  rfl
  simp [bigChar, bigCharExp, rankTwist, mul_assoc, ← zpow_natCast, ← zpow_add, *]; congr; omega
  simp [↓R, ↓integral_const_mul, @sum_prod_type _ _ V.congruenceGroup,
    @sum_prod_type _ _ D.SmallClasses, ← mul_sum, mul_assoc, mul_left_comm _ (conj (lineScale j).1)]
  left; congr!
  simpa [tableTheta, mul_assoc] using! (integral_mul_sum_const_mul (c := 1) fun _ ↦ k ..).symm
```

## `comparisonForm_mem_integralForms`

> Let p be prime to the norm N(Q) of the twist ϑ and φ a p-adic place. If each conj ζ(a) is
> integral (`weylGauge` ≤ 1) at its class representative for φ∘conj, then the form `comparisonForm` ζ
> is integral at φ.

**Lemma**

For any parameter $\zeta$, $p$, parameter of type $\mathord{\text{PadicPlace}}\left(p\right)$ $\varphi$, parameter of type $\mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ $q$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and For any parameter $a$, $\mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{φ.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{a.2.out}}, \mathord{\text{star}}\left(\zeta\left(a\right)\right)\right)$ is less than or equal to $1$ (denoted by $\mathord{\text{hζ}}$), $\mathord{\text{comparisonForm}}\left(j, \mathord{\text{ϑ}}, \zeta\right)$ belongs to $\mathord{\text{LevelForm.integralForms}}\left(\varphi\right)$.

$$
\begin{gathered}
\forall\, \zeta, p,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \varphi : \mathord{\text{PadicPlace}}\left(p\right),\; q : \mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right),\; \mathord{\text{hζ}} : \forall\, a,\quad \mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{φ.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{a.2.out}}, \mathord{\text{star}}\left(\zeta\left(a\right)\right)\right) \le 1, \\
\mathord{\text{comparisonForm}}\left(j, \mathord{\text{ϑ}}, \zeta\right) \in \mathord{\text{LevelForm.integralForms}}\left(\varphi\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma comparisonForm_mem_integralForms ζ p [Fact p.Prime] (φ : PadicPlace p) (q : p.Coprime
  ϑ.levelNorm) (hζ : ∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) :
  comparisonForm j ϑ ζ ∈ LevelForm.integralForms φ
```

## `normSqAt_comparisonForm_le`

> At the trivial twist, for every table ζ and automorphism σ of ℂ: 𝖧·‖gl ζ‖²_σ ≤ exp(2rB₀)·∑_a
> ‖σζ_a‖², with 𝖧 the hook number (`hookNumber`) of the weight of the table vectors on V° and
> gl = `comparisonForm`.

**Lemma**

For any parameter $\zeta$, $\sigma$, $\mathord{\text{smallHookNumber}}\left(j\right) \cdot \mathord{\text{comparisonForm}}\left(j, 1, \zeta\right).\mathord{\text{normSqAt}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(2 \cdot \left(\mathord{\text{D.r}} \cdot \mathord{\text{D.B₀}}\right)\right) \cdot \left(\sum_{a} \mathord{\text{weylNormSq}}\left(\sigma \circ \zeta\left(a\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \zeta, \sigma, \\
\mathord{\text{smallHookNumber}}\left(j\right) \cdot \mathord{\text{comparisonForm}}\left(j, 1, \zeta\right).\mathord{\text{normSqAt}}\left(\sigma\right) \le \mathord{\text{exp}}\left(2 \cdot \left(\mathord{\text{D.r}} \cdot \mathord{\text{D.B₀}}\right)\right) \cdot \left(\sum_{a} \mathord{\text{weylNormSq}}\left(\sigma \circ \zeta\left(a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma normSqAt_comparisonForm_le ζ σ : smallHookNumber j * (comparisonForm j 1 ζ).normSqAt σ ≤
  exp (2 * (D.r * D.B₀)) * ∑ a, weylNormSq (σ ∘ ζ a)
```

## `tableTheta_adjoint_eq_zero`

> If Ξ is a good form on V_j, killed by the Hecke polynomial at a split place w off the level,
> evaluated at `AuxPair.testValue` w, and
> orthogonal to the lifts of good forms, then the functions θ°ζ_i (`Data.tableTheta`) of the table
> ζ = gl* Ξ, gl = `comparisonForm`, all vanish.

**Lemma**

For any parameter $w$, parameter $\mathord{\text{hS}}$, $\Xi$, parameter $i$, $g$, assuming $\mathord{\text{\_}}$ does not equal $w$ (denoted by $\mathord{\text{hw}}$) and $\Xi$ belongs to $\mathord{\text{groupAlgAction}}\left(\mathord{\text{\_}}, \mathord{\text{D.e₀}}\right).\mathord{\text{range}} \sqcap \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{testValue}}\left(w\right)\right).\mathord{\text{ker}} \sqcap \mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{rangeᗮ}}$ (denoted by $h$), $\mathord{\text{tableTheta}}\left(j, \left(\mathord{\text{comparisonForm}}\left(j, \mathord{\text{ϑ}}\right).\mathord{\text{adjoint}}\left(\Xi, \left\langle i, \mathord{\cdot} \right\rangle\right)\right), g\right)$ equals $0$.

$$
\begin{gathered}
\forall\, w,\; \mathord{\text{hw}} : \mathord{\text{\_}} \ne w,\; \mathord{\text{hS}}, \Xi,\; h : \Xi \in \mathord{\text{groupAlgAction}}\left(\mathord{\text{\_}}, \mathord{\text{D.e₀}}\right).\mathord{\text{range}} \sqcap \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{testValue}}\left(w\right)\right).\mathord{\text{ker}} \sqcap \mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{rangeᗮ}},\; i, g, \\
\mathord{\text{tableTheta}}\left(j, \left(\mathord{\text{comparisonForm}}\left(j, \mathord{\text{ϑ}}\right).\mathord{\text{adjoint}}\left(\Xi, \left\langle i, \mathord{\cdot} \right\rangle\right)\right), g\right) = 0
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma tableTheta_adjoint_eq_zero {w} {hw : _ ≠ w} {hS Ξ} (h : Ξ ∈ (groupAlgAction _ D.e₀).range ⊓
  ((D.auxPair ϑ j).heckePolyOnForms hw hS ((D.auxPair ϑ j).testValue w)).ker ⊓
  (D.goodLift ϑ j).rangeᗮ) i g : tableTheta j ((comparisonForm j ϑ).adjoint Ξ ⟨i, ·⟩) g = 0
```

## `exists_comparison_forms`

> Comparison forms: there are γ_ϑ ≠ 0 with |γ_ϑ/γ_1|² = Γ(ϑ)/Γ(1) (`Data.heckeValueProd`), a
> linear surjection A from tables onto good forms on U(W_j), and linear Ξ_ϑ with u_ϑ*Ξ_ϑ = γ_ϑA
> (`Data.goodLift`), Ξ_ϑA*y tested, Ξ_ϑζ φ-integral for l prime to `ϑ.levelNorm` and ζ̄ integral at
> φ∘conj, and 𝗁‖Ξ_1ζ‖²_σ ≤ exp(2rB₀)∑_a‖σζ_a‖² (𝗁 = `smallHookNumber`).
> 
> Integral comparison forms seeing the twist through one number.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $\gamma$, parameter of type $\mathord{\text{Tables}}\left(j\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.goodForms}}\left(\mathord{\text{\_}}\right)$ $A$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $\mathord{\text{gl}}$ such that (For any parameter $\mathord{\text{ϑ}}$, $\gamma\left(\mathord{\text{ϑ}}\right)$ does not equal $0$ and $\left\lVert \frac{\gamma\left(\mathord{\text{ϑ}}\right)}{\gamma\left(1\right)} \right\rVert^{2}$ equals $\frac{\mathord{\text{Data.heckeValueProd}}\left(j, \mathord{\text{ϑ}}\right)}{\mathord{\text{Data.heckeValueProd}}\left(j, 1\right)}$) and ((For any parameter of type $\mathord{\text{D.Twist}}$ $\mathord{\text{ϑ}}$, $\mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{adjoint}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl}}, \mathord{\text{ϑ}}\right)$ equals $\gamma\left(\mathord{\text{ϑ}}\right) \cdot A$) and ($\mathord{\text{Function.Surjective}}\left(A\right)$ holds and ((For any parameter of type $\mathord{\text{D.Twist}}$ $\mathord{\text{ϑ}}$, parameter $y$, $\mathord{\text{AuxPair.IsTested}}\left(\mathord{\text{\_}}, \mathord{\text{D.e₀}}, \mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{rangeᗮ}}, \mathord{\text{gl}}\left(\mathord{\text{ϑ}}, \mathord{\text{A.adjoint}}\left(y\right)\right)\right)$ holds) and ((For any parameter $\mathord{\text{ϑ}}$, $\zeta$, $l$, parameter of type $\mathord{\text{PadicPlace}}\left(l\right)$ $\varphi$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available, if $\mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ holds and (For any parameter $a$, $\mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{φ.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{a.2.out}}, \mathord{\text{star}}\left(\zeta\left(a\right)\right)\right)$ is less than or equal to $1$), then $\mathord{\text{gl}}\left(\mathord{\text{ϑ}}, \zeta\right)$ belongs to $\mathord{\text{LevelForm.integralForms}}\left(\varphi\right)$) and (For any parameter $\zeta$, $\sigma$, $\mathord{\text{smallHookNumber}}\left(j\right) \cdot \mathord{\text{gl}}\left(1, \zeta\right).\mathord{\text{normSqAt}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(2 \cdot \left(\mathord{\text{D.r}} \cdot \mathord{\text{D.B₀}}\right)\right) \cdot \left(\sum_{a} \mathord{\text{weylNormSq}}\left(\sigma \circ \zeta\left(a\right)\right)\right)$))))).

$$
\exists\, \gamma : \mathord{\text{\_}} \to \mathbb{C},\;A : \mathord{\text{Tables}}\left(j\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.goodForms}}\left(\mathord{\text{\_}}\right),\;\mathord{\text{gl}} : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \left(\forall\, \mathord{\text{ϑ}},\quad \gamma\left(\mathord{\text{ϑ}}\right) \ne 0 \land \left\lVert \frac{\gamma\left(\mathord{\text{ϑ}}\right)}{\gamma\left(1\right)} \right\rVert^{2} = \frac{\mathord{\text{Data.heckeValueProd}}\left(j, \mathord{\text{ϑ}}\right)}{\mathord{\text{Data.heckeValueProd}}\left(j, 1\right)}\right) \land \left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.Twist}},\quad \mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{adjoint}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl}}, \mathord{\text{ϑ}}\right) = \gamma\left(\mathord{\text{ϑ}}\right) \cdot A\right) \land \mathord{\text{Function.Surjective}}\left(A\right) \land \left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.Twist}},\;y,\quad \mathord{\text{AuxPair.IsTested}}\left(\mathord{\text{\_}}, \mathord{\text{D.e₀}}, \mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{rangeᗮ}}, \mathord{\text{gl}}\left(\mathord{\text{ϑ}}, \mathord{\text{A.adjoint}}\left(y\right)\right)\right)\right) \land \left(\forall\, \mathord{\text{ϑ}}, \zeta, l,\;\left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\;\varphi : \mathord{\text{PadicPlace}}\left(l\right),\quad \mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right) \Longrightarrow \left(\forall\, a,\quad \mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{φ.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{a.2.out}}, \mathord{\text{star}}\left(\zeta\left(a\right)\right)\right) \le 1\right) \Longrightarrow \mathord{\text{gl}}\left(\mathord{\text{ϑ}}, \zeta\right) \in \mathord{\text{LevelForm.integralForms}}\left(\varphi\right)\right) \land \left(\forall\, \zeta, \sigma,\quad \mathord{\text{smallHookNumber}}\left(j\right) \cdot \mathord{\text{gl}}\left(1, \zeta\right).\mathord{\text{normSqAt}}\left(\sigma\right) \le \mathord{\text{exp}}\left(2 \cdot \left(\mathord{\text{D.r}} \cdot \mathord{\text{D.B₀}}\right)\right) \cdot \left(\sum_{a} \mathord{\text{weylNormSq}}\left(\sigma \circ \zeta\left(a\right)\right)\right)\right)
$$

**Lean declaration (line 200)**

```lean
lemma exists_comparison_forms : ∃ (γ : _ → ℂ) (A : Tables j →ₗ[ℂ] D.goodForms _) (gl : ∀ _, _
    →ₗ[ℂ] _), (∀ ϑ, γ ϑ ≠ 0 ∧ ‖γ ϑ / γ 1‖ ^ 2 = Data.heckeValueProd j ϑ / Data.heckeValueProd j 1) ∧
  (∀ ϑ : D.Twist, (D.goodLift ϑ j).adjoint ∘ₗ gl ϑ = γ ϑ • A) ∧ Function.Surjective A ∧ (∀ (ϑ :
  D.Twist) y, AuxPair.IsTested _ D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ (A.adjoint y))) ∧
  (∀ ϑ ζ l [Fact l.Prime] (φ : PadicPlace l), l.Coprime ϑ.levelNorm → (∀ a, weylGauge (ι :=
  ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) → gl ϑ ζ ∈ LevelForm.integralForms φ) ∧ ∀ ζ σ,
  smallHookNumber j * (gl 1 ζ).normSqAt σ ≤ exp (2 * (D.r * D.B₀)) * ∑ a, weylNormSq (σ ∘ ζ a)
```

## Lean context

```lean
noncomputable section

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair

variable {P} {D : Data P} (j : D.LiftIndex)
seal Subgroup.one levelSpace weylGauge

variable (ϑ : D.Twist)

attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum

attribute [-simp] star_smul sum_ite_irrel ite_smul Sum.elim_inl isUnit_map_iff

set_option backward.isDefEq.respectTransparency false in

set_option backward.isDefEq.respectTransparency false in
```
