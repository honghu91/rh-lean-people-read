# Mathematical notes on `HeckeValueHeight.lean`

Source file `src/New/Rows/HeckeValueHeight.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Each ratio of Hecke values repays one direction. At the chosen twists, with valuations bounded
> by test forms and class group characters, the inverse of a ratio of twisted to untwisted Hecke
> L-values has height at most a small error minus the cost of one direction of a lift, so the product
> of about k such ratios has height at most a small error minus k·`Data.dirCost`. Norms of lifts of
> Hecke characters as
> L-values, their divisibility via congruences and divisibility at inert primes are known. Related
> work: Prasanna, Integrality of a ratio of Petersson norms, 2006; Coates–Liang–Sujatha,
> Tate–Shafarevich group for elliptic curves with CM II, 2010 (after Katz, 1977); Y.-S. Lee, Hida
> family of theta lift from U(1) to definite U(2), 2024.
> 
> This file: Inverse ratio of twisted Hecke values has height repaying one direction; product
> version.

## `exists_twisted_classSum_ge`

> Let K ⊂ U(1)(𝔸_f) contain the principal level at places w_i ∈ S, with trivial stabilisers, and n
> the class number. Then for some z and some weight-zero χ tame on S, the class sum of
> (χs)(gz), divided by n, is ι-adically at least as large as s(1).

**Lemma**

For any parameter of type $\kappa \to \mathord{\text{\_}}$ $w$, parameter $S$, parameter of type $\mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[l\right]$ $\iota$, parameter of type $\mathord{\text{Gf}}\left(E, \mathord{\text{Unit}}\right) \to \mathbb{C}$ $s$, parameter $\Gamma$, $K$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and For any parameter $i$, $w\left(i\right)$ belongs to $S$ (denoted by $\mathord{\text{hS}}$) and $\mathord{\text{stdRatPoints}}$ is less than or equal to $\Gamma$ (denoted by $\mathord{\text{hΓ}}$) and $\mathord{\text{levelOf}}\left(w, \bot\right)$ is less than or equal to $K$ (denoted by $\mathord{\text{hK}}$) and an instance of $\mathord{\text{HasFiniteType}}\left(\Gamma, K\right)$ is available and For any parameter $g$, $\mathord{\text{classAut}}\left(\Gamma, K, g\right)$ equals $\bot$ (denoted by $a$), There exists parameter $z$ such that There exists parameter of type $\mathord{\text{tameChars}}\left(S\right)$ $\chi$ such that $\left\lVert \iota\left(s\left(1\right)\right) \right\rVert$ is less than or equal to $\left\lVert \iota\left(\frac{\mathord{\text{classSum}}\left(\Gamma, K, g \mapsto \mathord{\text{χ.1.1.1}}\left(\mathord{\text{detFin}}\left(1, g \cdot z\right)\right) \cdot s\left(g \cdot z\right)\right)}{\mathord{\text{classSum}}\left(\Gamma, K, 1\right)}\right) \right\rVert$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; w : \kappa \to \mathord{\text{\_}},\; S,\; \mathord{\text{hS}} : \forall\, i,\quad w\left(i\right) \in S,\; \iota : \mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[l\right],\; s : \mathord{\text{Gf}}\left(E, \mathord{\text{Unit}}\right) \to \mathbb{C},\; \Gamma, K,\; \mathord{\text{hΓ}} : \mathord{\text{stdRatPoints}} \le \Gamma,\; \mathord{\text{hK}} : \mathord{\text{levelOf}}\left(w, \bot\right) \le K,\; \left[\mathord{\text{HasFiniteType}}\left(\Gamma, K\right)\right],\; a : \forall\, g,\quad \mathord{\text{classAut}}\left(\Gamma, K, g\right) = \bot, \\
\exists\, z,\quad \exists\, \chi : \mathord{\text{tameChars}}\left(S\right),\quad \left\lVert \iota\left(s\left(1\right)\right) \right\rVert \le \left\lVert \iota\left(\frac{\mathord{\text{classSum}}\left(\Gamma, K, g \mapsto \mathord{\text{χ.1.1.1}}\left(\mathord{\text{detFin}}\left(1, g \cdot z\right)\right) \cdot s\left(g \cdot z\right)\right)}{\mathord{\text{classSum}}\left(\Gamma, K, 1\right)}\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma exists_twisted_classSum_ge [Field E] [CMType E] (w : κ → _) S (hS : ∀ i,
  w i ∈ S) (ι : ℂ →+* ℂ_[l]) (s : Gf E Unit → ℂ) {Γ K} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤
  K) [HasFiniteType Γ K] (a : ∀ g, classAut Γ K g = ⊥) : ∃ z, ∃ χ : tameChars S, ‖ι (s 1)‖ ≤ ‖ι
  (classSum Γ K (fun g ↦ χ.1.1.1 (detFin 1 (g * z)) * s (g * z)) / classSum Γ K 1)‖
```

## `exists_factorisation_le`

> Multiplicative pigeonhole: let G be a finite group, ι: ℂ → F a ring homomorphism to a normed
> field, and V^|G| = ∏_χ a(χ)b(χ). Then every ψ in G is a product φχ with ‖ι V‖ ≤
> ‖ι(a(φ)b(χ))‖.

**Lemma**

For any parameter $G$, $F$, parameter of type $\mathbb{C} \mathbin{\text{→+*}} F$ $\iota$, parameter of type $G \to \mathbb{C}$ $a$, $b$, parameter $V$, parameter $\psi$, assuming $G$ is a group and $G$ is a finite type and an instance of $\mathord{\text{NormedField}}\left(F\right)$ is available and $V^{\mathord{\text{card}}\left(G\right)}$ equals $\prod_{\chi} a\left(\chi\right) \cdot b\left(\chi\right)$ (denoted by $e$), There exists parameter $\varphi$, $\chi$ such that $\varphi \cdot \chi$ equals $\psi$ and $\left\lVert \iota\left(V\right) \right\rVert$ is less than or equal to $\left\lVert \iota\left(a\left(\varphi\right) \cdot b\left(\chi\right)\right) \right\rVert$.

$$
\begin{gathered}
\forall\, G, F,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{Fintype}}\left(G\right)\right],\; \left[\mathord{\text{NormedField}}\left(F\right)\right],\; \iota : \mathbb{C} \mathbin{\text{→+*}} F,\; a, b : G \to \mathbb{C},\; V,\; e : V^{\mathord{\text{card}}\left(G\right)} = \prod_{\chi} a\left(\chi\right) \cdot b\left(\chi\right),\; \psi, \\
\exists\, \varphi, \chi,\quad \varphi \cdot \chi = \psi \land \left\lVert \iota\left(V\right) \right\rVert \le \left\lVert \iota\left(a\left(\varphi\right) \cdot b\left(\chi\right)\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma exists_factorisation_le {G F} [Group G] [Fintype G] [NormedField F] (ι : ℂ →+* F) {a b :
  G → ℂ} {V} (e : V ^ card G = ∏ χ, a χ * b χ) ψ : ∃ φ χ, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖
```

## `Pair.xiSum`

> For a pair q with c = ⌊m/2⌋: `Data.chosenGroupOrder` times the class sum over h of den·(∏_{w∈Q}
> Nw)^{1−m}·⟨1, den·Ξ(h)⟩·F(h), with Ξ = `Data.Pair.trivialLift` and den = `Data.Pair.denomBound`.

**Definition**

Given parameter $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{X.auxPair.FormV}}$ $F$, define $\mathord{\text{Pair.xiSum}}\left(\mathord{\text{ϑ}}, F\right)$ as $\mathord{\text{D.chosenGroupOrder}} \cdot \mathord{\text{stdClassSum}}\left(\mathord{\text{lValueData}}\left(\mathord{\text{H.2}}, \mathord{\text{ϑ}}\right).\mathord{\text{auxPair.levelGroup}}, h \mapsto \left(\frac{\mathord{\text{q.denomBound}}}{\mathord{\text{ϑ.levelNorm}}^{m - 1}} \cdot \mathord{\text{gramForm}}\left(1, \left(\mathord{\text{q.denomBound}} : \mathbb{C}\right) \cdot \mathord{\text{trivialLift}}\left(\mathord{\text{H.2}}, \mathord{\text{ϑ}}, h\right)\right)\right) \cdot F\left(h\right)\right)$.

$$
\mathord{\text{Pair.xiSum}}\left(\mathord{\text{ϑ}}, F\right) = \mathord{\text{D.chosenGroupOrder}} \cdot \mathord{\text{stdClassSum}}\left(\mathord{\text{lValueData}}\left(\mathord{\text{H.2}}, \mathord{\text{ϑ}}\right).\mathord{\text{auxPair.levelGroup}}, h \mapsto \left(\frac{\mathord{\text{q.denomBound}}}{\mathord{\text{ϑ.levelNorm}}^{m - 1}} \cdot \mathord{\text{gramForm}}\left(1, \left(\mathord{\text{q.denomBound}} : \mathbb{C}\right) \cdot \mathord{\text{trivialLift}}\left(\mathord{\text{H.2}}, \mathord{\text{ϑ}}, h\right)\right)\right) \cdot F\left(h\right)\right)
$$

**Lean declaration (line 60)**

```lean
noncomputable def Pair.xiSum ϑ (F : _ → X.auxPair.FormV) :=
  D.chosenGroupOrder • stdClassSum (lValueData H.2 ϑ).auxPair.levelGroup fun h ↦ (q.denomBound /
  ϑ.levelNorm ^ (m - 1) * gramForm 1 ((q.denomBound : ℂ) • trivialLift H.2 ϑ h)) • F h
```

## `Pair.xiSum_mem`

**Lemma**

For any parameter of type $\mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ $\mathord{\text{hl}}$, parameter of type $\mathord{\text{Submodule}}\left(\mathord{\text{embValRing}}, \mathord{\text{\_}}\right)$ $N$, assuming an instance of $\mathord{\text{PadicPlace}}\left(l\right)$ is available and For any parameter $h$, $F\left(h\right)$ belongs to $N$ (denoted by $h$), $\mathord{\text{xiSum}}\left(H, \mathord{\text{ϑ}}, F\right)$ belongs to $N$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicPlace}}\left(l\right)\right],\; \mathord{\text{hl}} : \mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right),\; N : \mathord{\text{Submodule}}\left(\mathord{\text{embValRing}}, \mathord{\text{\_}}\right),\; h : \forall\, h,\quad F\left(h\right) \in N, \\
\mathord{\text{xiSum}}\left(H, \mathord{\text{ϑ}}, F\right) \in N
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma Pair.xiSum_mem [PadicPlace l] (hl : l.Coprime ϑ.levelNorm) {N : Submodule embValRing _} (h :
  ∀ h, F h ∈ N) : xiSum H ϑ F ∈ N
```

## `Pair.smul_apply_xiSum`

This declaration is shown in the original Lean. Unsupported term ⋆.

**Lean declaration (line 71)**

```lean
lemma Pair.smul_apply_xiSum g {A B} {L : _ →L⋆[ℂ] ℂ} (e : ∀ h i, L (F h) =
  B * (A * (lValueData H.2 ϑ).kernelForm g h i)) : ((stdClassSum (lValueData H.2 ϑ).chosenLevel 1 *
  P.vacuumScale D.s ^ m) • L) (xiSum H ϑ F) = B * intAlgPart H.2 ϑ * A := by
  have t := congr(star $(inner_trivialLift _ g (lValueData H.2 ϑ).trivialLift))
  simp [theta_eq_inner_kernelForm, mul_comm' _ g, ← twistedCentralOp_kernelForm,
    ← inner_twistedCentralOp, twistedCentralOp_trivialLift] at t
  simp [inner, LevelForm.innerAt_eq_stdClassSum, xiSum, intAlgPart, trivialLift, norm_smul, mul_pow,
    t, ← Complex.mul_conj', apply_eq_evalForm,
    map_classSum, ↓classSum_mul, mul_classSum, division_def, H.1, gramForm_apply, mul_sum, sum_mul,
    dot_mulVec_eq_sum_sum, -norm_pow]; congr! 6; rw [e]; ring!

seal Finset.univ Finset.sum Finset.prod in
```

## `exists_test_form_inner_kernelForm`

> Let p have rank one, blocks of ranks 12, 4, 4 and 2z − 20, ϑ a twist prime to l, degrees and
> characters matching. Some integral test form at l pairs with the theta kernel to explicit constants
> times three norms `Data.Pair.intAlgPart` times the rank-12 kernel of monomial α.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 87)**

```lean
lemma exists_test_form_inner_kernelForm (H : q.IsFlat (Fin (2 * p.z - 20))) (H₂ : q₂.IsFlat (Fin 4))
  (H₃ : q₃.IsFlat (Fin 4)) {j α b} [PadicPlace l] (hE : p.IsRankOne j) (ϑ : D.Twist) (hl :
  l.Coprime ϑ.levelNorm) x₀ : let X := lValueData hE.1 ϑ; let u := @.one P D; (∀ τ, ∑ i, α (τ, i,
      ()) = X.jetDeg τ) → b * ((lValueData H₂.2 ϑ).auxPair.b * (lValueData H₃.2 u).auxPair.b) *
      (lValueData H.2 u).auxPair.b = X.auxPair.b → ∃ Ξ, (∀ g, inner ℂ Ξ (X.kernelForm g) *
      (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.s ^ (2 * p.z - 20 + 8)) = (∏ τ, (X.jetDeg
      τ)! :) / α.prod (fun _ k ↦ ↑k !) * q.intAlgPart H.2 u * q₃.intAlgPart H₃.2 u * q₂.intAlgPart
      H₂.2 ϑ * modKernel (stdSpace ..) (stdSpace _ (Fin 12)) 1 b (X.levelModulus 1 false)
      (Pi.single x₀ 1) (.monomial α 1) (1, g) (1, 1)) ∧ X.auxPair.IsTestForm l Ξ := by
  intro X u hα hb; have hG i : ¬D.IsChosen (X.twistPlace i) :=
    (D.levelNorm_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
  obtain ⟨⟨c, hc, hr⟩, k, e⟩ := exists_int_vector_harmonicPoly_eq X (.trans .inl .inl) hα,
    (.prod_right nofun : l.Coprime u.levelNorm), (⟨nofun⟩ : IsEmpty (D.levelPlaces u).TwistIndex)
  let F h₁ h₂ h₃ := pointForm (O := X.auxPair) (Y := fun i ↦
    fromRows (fromRows (x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨_,
    rfl⟩))) (fromRows (inclMatrix _ chosenIndexEmb) (inclMatrix _ chosenIndexEmb)))
    (inclMatrix _ (lValueData H.2 u).auxPair.incl)) (U.blockSumOne (U.blockSumOne (1, U.blockSumOne
    (h₂, h₃)), h₁)) (fun _ _ _ h ↦ inclMatrix_mulVecLin_injective _ _ congr($h ∘ .inr))
    (chosenIndexEmb.trans (.trans .inl (.trans .inr .inl))) ((↑) ∘ c)
  refine ⟨xiSum H₂ ϑ fun h₂ ↦ xiSum H₃ u fun h₃ ↦ xiSum H u (F · h₂ h₃), fun g ↦ .trans (by
    simp [-classSum_mul]; ring!) (smul_apply_xiSum _ g fun _ _ ↦ smul_apply_xiSum _ g fun _ _ ↦
    smul_apply_xiSum (L := innerSLFlip ℂ _) _ g fun _ _ ↦ ?_), fun _ ↦ xiSum_mem _ hl fun _ ↦
    xiSum_mem _ k fun _ ↦ xiSum_mem _ k fun _ _ ↦
    (weylGauge_deltaForm_le isOfFinOrder_level_char).trans ?_, fun w hw hS ↦ (restrictScalars_mem
    embValRing ..).1 (xiSum_mem _ hl fun _ ↦ xiSum_mem _ k fun _ y hy ↦ inner_eq_zero_symm.1 ?_)⟩
  · erw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.theta_eq_inner_kernelForm, theta_pointForm,
      hc, ← modKernelBilin_apply]
    rw [mul_assoc (modKernel ..), ← hb]
    simp +singlePass (disch := simp +instances [levelModulus, levelPlaces, X, sq, ↓prod_of_isEmpty,
      *, funext_iff, Ideal.mul_le_left.trans]) only [↓kernelForm_of_jetDeg_eq_zero, modKernel,
      ← modDatum_factor (𝔪' := X.levelModulus 2), ← modKernel.eq_1]
    simp_rw [← modKernelI_block (.refl _)]
    simp [prod_eq_zero_iff, AuxPair.a]; congr! 2; obtain ⟨T, rfl⟩ :=
      _root_.Ideal.Quotient.mk_surjective.comp_left.comp_left ‹_›
    simp [(X.levelModulus 1 false).matrix_ext_modulusResidue X.isConjApart_chosenPlace.1, ← ext_iff,
      AuxPair.resDetDatum, X, ψ_eq_one, hG, univ_eq_empty, forall_and, ← ite_and]; congr! 1; tauto
  · erw [weylGauge_mul _ (Kf_le_localLevel _), weylGauge, hr] <;> simp [← map_inv, U.sum,
      funext_iff, pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
  simp [xiSum, Pair.trivialLift, apply_eq_evalForm, LValueData.trivialLift, map_classSum, mul_assoc,
    ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]; repeat right
  refine finsum_eq_zero_of_forall_eq_zero fun g ↦
    smul_eq_zero_of_right _ (stdClassSum_period_eq_zero X.fitsParams_auxPair (by simpa [X, ψ_eq_one,
    hG] using! (ϑ.psi_ne_one _ ·.2)) (fun i _ v ↦ hy.1.1.choose_spec ▸ ?_) hy.2
    hy.1.2 (by simp; grind [IsRankOne, le_m]) (.refl _) _ (.toSpanSingleton .. ∘ₛₗ gramForm (κ :=
    (lValueData H.2 u).auxPair.κ).flip 1) (fun _ _ _ f ↦ ?_) ?_ (one_mem _) (fun _ ↦ by
    simp [kernelForm_of_jetDeg_eq_zero, kernelVector, nablaBasis_eq_one, H.1, funext_iff,
      gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum,
    ← mul_sum, ← sum_mul, AuxPair.a]; ring!) rfl fun j hj ↦ ?_)
  · erw [← Module.End.mul_apply, ← map_mul,
      piTensorElem_mul_eq_zero i (reflectionSum_mul_labelIdem ((isApt_rank_one _
      hE).isLabel_twistedLabel (O := X.auxPair) i ∘ by simp +contextual [twistedLabel]) v)]; simp
  simp [conjWeylRep, hr, f]
  iterate 2 simp [weylRep, schur_eq_one, H.1, places_levelModulus, X, u, levelPlaces,
    twist_one_spec]
  have J i := mem_stabilizer_col_iff.1 ((mem_levelOf.1 hj).2 (.inl i) ⟨⟩)
  use by simp_all [AuxPair.resDetDatum, ↓Matrix.map_mul, ↓reductionK₀_map_modulusResidue,
    inv_mul_eq_iff_eq_mul_of_invertible, Kf.reduceFamily, univ_eq_empty, -Sum.elim_inl], by
    simpa using (map_block_eq_blockGL (reduceAt w) _ 1 j).1, fun i ↦ ?_
  simp; erw [(map_block_eq_blockGL _ _ 1 j).2, fromBlocks_mul_fromRows]
  simpa +instances [fromRows_ext_iff] using! J i

seal Finset.univ Finset.sum Finset.prod in
```

## `heightLe_inv_ratio`

> For m-fold twists θ(ι) satisfying `Data.IsFitFamily`, 1 ≤ j ≤ m and a pair p of rank one for j
> (`Data.Pair.IsRankOne`), the inverse L-value ratios 1/ρ_p(θ(ι)^j), ρ = `Data.Pair.ratio`, have
> height (`HeightLe`) at most 6B₀ − 𝖴, 𝖴 = `Data.dirCost`.
> 
> Each ratio of Hecke values repays one direction.

**Lemma**

For any parameter $\theta$, parameter of type $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ $o$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, parameter of type $\mathord{\text{D.Pair}}$ $p$, parameter of type $\mathord{\text{p.IsRankOne}}\left(j\right)$ $\mathord{\text{hE}}$, $\mathord{\text{HeightLe}}\left(6 \cdot \mathord{\text{D.B₀}} - \mathord{\text{D.dirCost}}, \iota \mapsto \mathord{\text{p.ratio}}\left(\theta\left(\iota\right).\mathord{\text{powTwist}}\left(j\right)\right)^{-1}\right)$ holds.

$$
\begin{gathered}
\forall\, \theta,\; o : \mathord{\text{D.IsFitFamily}}\left(\theta\right),\; j : \mathord{\text{D.LiftIndex}},\; p : \mathord{\text{D.Pair}},\; \mathord{\text{hE}} : \mathord{\text{p.IsRankOne}}\left(j\right), \\
\mathord{\text{HeightLe}}\left(6 \cdot \mathord{\text{D.B₀}} - \mathord{\text{D.dirCost}}, \iota \mapsto \mathord{\text{p.ratio}}\left(\theta\left(\iota\right).\mathord{\text{powTwist}}\left(j\right)\right)^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma heightLe_inv_ratio {θ} (o : D.IsFitFamily θ) (j : D.LiftIndex) (p : D.Pair) (hE :
  p.IsRankOne j) : HeightLe (6 * D.B₀ - D.dirCost) fun ι ↦ (p.ratio ((θ ι).powTwist j))⁻¹
```

## `heightLe_inv_heckeValueProd_div`

> For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the numbers
> (Γ(θ(ι)^j)/Γ(1))⁻¹, Γ = `Data.heckeValueProd`, have height (`HeightLe`) at most
> 10m·x^999 + k(6B₀ − 𝖴), 𝖴 = `Data.dirCost`.
> 
> Each ratio of Hecke values repays one direction.

**Lemma**

For any parameter $\theta$, parameter of type $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ $\mathord{\text{hf}}$, parameter $j$, $\mathord{\text{HeightLe}}\left(10 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.x}}^{999} + \mathord{\text{D.k}} \cdot \left(6 \cdot \mathord{\text{D.B₀}} - \mathord{\text{D.dirCost}}\right), \iota \mapsto \frac{\mathord{\text{heckeValueProd}}\left(j, \theta\left(\iota\right).\mathord{\text{powTwist}}\left(j\right)\right)}{\mathord{\text{heckeValueProd}}\left(j, 1\right)}^{-1}\right)$ holds.

$$
\begin{gathered}
\forall\, \theta,\; \mathord{\text{hf}} : \mathord{\text{D.IsFitFamily}}\left(\theta\right),\; j, \\
\mathord{\text{HeightLe}}\left(10 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.x}}^{999} + \mathord{\text{D.k}} \cdot \left(6 \cdot \mathord{\text{D.B₀}} - \mathord{\text{D.dirCost}}\right), \iota \mapsto \frac{\mathord{\text{heckeValueProd}}\left(j, \theta\left(\iota\right).\mathord{\text{powTwist}}\left(j\right)\right)}{\mathord{\text{heckeValueProd}}\left(j, 1\right)}^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
lemma heightLe_inv_heckeValueProd_div {θ} (hf : D.IsFitFamily θ) j :
  HeightLe (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) fun ι ↦ (heckeValueProd j
  ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹
```

## Lean context

```lean
open AutChar DoubleCoset Finset Fintype IsUltrametricDist LValueData Matrix LevelPlaces
  QuotientGroup Real Submodule Data.Pair

variable {P} {D : Data P} {l : ℕ} [Fact l.Prime] {E κ n : Type} [Fintype n] {X :
  LValueData D.E n} {m}
  {q : D.Pair} {ϑ} {F : Gf D.E (Fin m) → X.auxPair.FormV} (H : q.IsFlat (Fin m)) {p q₂ q₃ : D.Pair}

open IsMulCommutative in

namespace Data

open _root_.Nat in
```
