# Mathematical notes on `SharpData.lean`

Source file `src/Lib/SiegelWeil/RallisInner/SharpData.lean`

Declarations identified: 38.
Declarations shown in the original Lean: 19.

See the Lean context at the end for file-level parameters and notation.

> Known result: Rallis inner product formula by doubling. Only Weil's range is treated here, and
> the forms are rapidly decreasing, not cuspidal. The boundary orbits are removed by the test datum,
> and the unramified integrals are left as a convergent sum over cosets. Source: S. Rallis,
> L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428 (1992); unitary
> unfolding written out in Y. Liu (2011) Prop 2.3 and Eischen–Harris–Li–Skinner 4.1.4.
> 
> Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1).
> Source: G. Shimura, On some arithmetic properties of modular forms of one and several variables,
> Ann. of Math. 102 (1975); method: T. Yang, Theta liftings and Hecke L-functions, J. reine angew.
> Math. 485 (1997); Harris, Li, Skinner, The Rallis inner product formula and p-adic L-functions
> (2005); Finis, Ann. of Math. 163 (2006). Form here: Values at integers k at least 2. The trivial
> character of U(1) is lifted to a definite U(2k), the tame Hecke character entering through the
> splitting; the squared norm is an explicit constant times the L-value, the lift is integral, and
> Galois conjugates belong to conjugate characters.
> 
> Part of: Non-vanishing of theta lifts in large rank (known result; see
> Lib.Weil.CompactLift.RallisFormula).
> 
> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
> Lib.Weil.Lift.Edge).
> 
> This file: Doubling: inner product of theta lifts as integral of matrix coefficients; dual datum.
> Reversing a pair: kernel equals reversed kernel with finite Fourier transformed datum. Lifts and
> descents between discrete series types for families of characters; other polynomials scale. Rank-one
> unramified doubling sum as Euler factor; sharpness of level data.

## `vacuumCoeff`

> The coefficient ρ(g) = b(det g)⁻¹·conj(Δ_f(g⁻¹))^{−M} of a finite point g; for M = rk T it
> is the matrix coefficient of the vacuum.

**Definition**

Given parameter $M$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $b$, parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, define $\mathord{\text{vacuumCoeff}}\left(M, b, g\right)$ as $\left(\mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(1, g\right)\right) \cdot \mathord{\text{finMultiplier}}\left(g\right)^{M}\right)^{-1}$.

$$
\mathord{\text{vacuumCoeff}}\left(M, b, g\right) = \left(\mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(1, g\right)\right) \cdot \mathord{\text{finMultiplier}}\left(g\right)^{M}\right)^{-1}
$$

**Lean declaration (line 47)**

```lean
def vacuumCoeff M (b : AutChar E) (g : Gf E n) := (b.1 (detFin 1 g) * finMultiplier g ^ M)⁻¹
```

## `cosetRep`

> For a coset γ of the elements of G_f integral at A, the component above A ∪ Ā of a chosen
> element of γ; it represents γ.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 51)**

```lean
def cosetRep {A} (γ : Gf E n ⧸ localLevel n A) : supportedOn n A :=
  ⟨componentOn n A γ.out, by aesop⟩
```

## `doubleDatum`

> The doubling map sending (f', f) to the datum f ⊠ conj f' on Hom(S ⊕ S⁻, T),
> conjugate-linear in f' and linear in f.

This declaration is shown in the original Lean. Unsupported term ⋆.

**Lean declaration (line 56)**

```lean
def doubleDatum : 𝒮 (S.hom T) →L⋆[ℂ] 𝒮 (S.hom T) →L[ℂ] 𝒮 ((S.sum S.neg).hom T) :=
  (boxProd homSigns_sum_source).flip.comp ((exists_theta_negSource S T).choose • negSource.map (V :=
  S.neg.hom T))
```

## `graphSplitting`

> For a rational isometry δ of S, the complete splitting of S ⊕ S⁻ whose Lagrangian kE^n is
> {(δu, −u)}.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 65)**

```lean
@[simp] def graphSplitting (S : Space E n s) (δ : U S.J) : CompleteSplitting (S.sum S.neg) n := by
  use fromRows δ (-1), fromRows δ.1.1 1 * (2⁻¹ : E) • S.J⁻¹, 0 <;> simp [← U.form_mul_inv_eq,
    S.isHermitian_J.inv.eq, two_mul, ← two_smul E]; ext ⟨⟩
```

## `cosetTerm`

> The term ρ(g)⟨y′, R(g)y⟩ of a coset γ of the elements integral at A, with g = `cosetRep` γ,
> R = `formRep` (right translation) and ρ
> = `vacuumCoeff` M b.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 72)**

```lean
def cosetTerm M b A {e} (y' y : S.Form e) (γ : Gf E n ⧸ localLevel n A) := vacuumCoeff M b
    (cosetRep γ).1 * inner ℂ y' (S.formRep _ (cosetRep γ) y)
```

## `weilMatrixCoeff`

> The matrix coefficient g ↦ ⟨f′, ω(g, 1)f⟩ on the adelic unitary group of S, for ω = `pairWeil`
> with characters 1 and b; by default f′ = f.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 77)**

```lean
abbrev weilMatrixCoeff f (f' := f) g := dataInner _ f' (pairWeil S T 1 b (g, 1) f)
```

## `IsClean`

> F is clean: S is definite, or F is named by a Schwartz–Bruhat function Ψ on places A
> disjoint from Ā, supported on matrices that are injective at one place w.

**Definition of the proposition**

For any parameter $F$, (For any parameter $i$, $j$, $s\left(i\right)$ equals $s\left(j\right)$) or (There exists parameter $A$, $\Psi$, $w$, $f$ such that $\mathord{\text{Set.IsConjDisjoint}}\left(A\right)$ holds and ($\mathord{\text{IsSchwartzBruhat}}\left(A, \Psi\right)$ holds and ((For any parameter $y$, if $\Psi\left(y\right)$ does not equal $0$, then $\mathord{\text{HasLeftInv}}\left(\mathord{\text{vecToMat}}\left(y\right).\mathord{\text{map}}\left(\mathord{\text{\_root\_.evalAt}}\left(w\right)\right)\right)$ holds) and $F$ equals $\mathord{\text{S.hom}}\left(T\right).\mathord{\text{name}}\left(A, \Psi, f\right)$))).

$$
\begin{gathered}
\forall\, F, \\
\left(\forall\, i, j,\quad s\left(i\right) = s\left(j\right)\right) \lor \left(\exists\, A, \Psi, w, f,\quad \mathord{\text{Set.IsConjDisjoint}}\left(A\right) \land \mathord{\text{IsSchwartzBruhat}}\left(A, \Psi\right) \land \left(\forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{HasLeftInv}}\left(\mathord{\text{vecToMat}}\left(y\right).\mathord{\text{map}}\left(\mathord{\text{\_root\_.evalAt}}\left(w\right)\right)\right)\right) \land F = \mathord{\text{S.hom}}\left(T\right).\mathord{\text{name}}\left(A, \Psi, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
def IsClean F := (∀ i j, s i = s j) ∨ ∃ A Ψ w f, Set.IsConjDisjoint A ∧ IsSchwartzBruhat A Ψ ∧
    (∀ y, Ψ y ≠ 0 → HasLeftInv ((vecToMat y).map (_root_.evalAt w))) ∧ F = (S.hom T).name A Ψ f
```

## `IsSharp`

> F is a finite datum, ⟨F,F⟩ ≠ 0, vacuum off S₀, all v ⊗ F clean (`IsClean`); for g
> integral off S₀, ⟨F, ω(g)F⟩/[K₀ : J∩K₀] is c on J∩K₀ and ⟨F, ω(g)F⟩ = 0 elsewhere.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 86)**

```lean
structure IsSharp S₀ (F : 𝒮 (S.hom T)) J c where
  self_ne_zero : dataInner _ F F ≠ 0
  mem_finitePart : F ∈ finitePart _
  vacuum_off A v : Disjoint S₀ A → projOn _ A (integrated _ v F) = integrated _ v F
  coeffIntegrand_eq : ∀ g ∈ localLevel n S₀ᶜ,
    weilMatrixCoeff b F F g = if g ∈ J ⊓ Kf E n then dataInner _ F F else 0
  mass_eq : dataInner _ F F / stdLevelIndex J = c
  clean v : IsClean (integrated _ v F)
```

## `zeroTerm_graphSplitting`

**Lemma**

For any parameter $\delta$, $f$, $f'$, $\mathord{\text{graphSplitting}}\left(S, \delta\right).\mathord{\text{lagrangian.zeroTerm}}\left(T, \mathord{\text{doubleDatum}}\left(f', f\right)\right)$ equals $\mathord{\text{weilMatrixCoeff}}\left(b, f, f', \mathord{\text{S.ratEmbed}}\left(\delta^{-1}\right)\right)$.

$$
\begin{gathered}
\forall\, \delta, f, f', \\
\mathord{\text{graphSplitting}}\left(S, \delta\right).\mathord{\text{lagrangian.zeroTerm}}\left(T, \mathord{\text{doubleDatum}}\left(f', f\right)\right) = \mathord{\text{weilMatrixCoeff}}\left(b, f, f', \mathord{\text{S.ratEmbed}}\left(\delta^{-1}\right)\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma zeroTerm_graphSplitting δ f f' : (graphSplitting S δ).lagrangian.zeroTerm T
  (doubleDatum f' f) = weilMatrixCoeff b f f' (S.ratEmbed δ⁻¹)
```

## `exists_graph_eq_of_zeroTerm_ne_zero`

> Let f be clean (`IsClean`). If the zero term along a Lagrangian L of S ⊕ S⁻ is nonzero on
> ω(g, 1)f ⊠ conj f′, then L is a graph {(u, −δu)} for a rational isometry δ of S.

**Lemma**

For any parameter $a$, $b$, $f$, $g$, $f'$, parameter of type $\mathord{\text{IsClean}}\left(f\right)$ $\mathord{\text{hf}}$, parameter $L$, assuming $\mathord{\text{Lagrangian.zeroTerm}}\left(T, L, \mathord{\text{doubleDatum}}\left(f', \mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, 1\right), f\right)\right)\right)$ does not equal $0$ (denoted by $h$), There exists parameter $\delta$ such that $\mathord{\text{graphSplitting}}\left(S, \delta^{-1}\right).\mathord{\text{lagrangian}}$ equals $L$.

$$
\begin{gathered}
\forall\, a, b, f, g, f',\; \mathord{\text{hf}} : \mathord{\text{IsClean}}\left(f\right),\; L,\; h : \mathord{\text{Lagrangian.zeroTerm}}\left(T, L, \mathord{\text{doubleDatum}}\left(f', \mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, 1\right), f\right)\right)\right) \ne 0, \\
\exists\, \delta,\quad \mathord{\text{graphSplitting}}\left(S, \delta^{-1}\right).\mathord{\text{lagrangian}} = L
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma exists_graph_eq_of_zeroTerm_ne_zero {a b f g f'} (hf : IsClean f) L (h :
  Lagrangian.zeroTerm T L (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0) :
  ∃ δ, (graphSplitting S δ⁻¹).lagrangian = L
```

## `graphSplitting_lagrangian_injective`

**Lemma**

$\left(\mathord{\text{graphSplitting}}\left(S, \mathord{\cdot}^{-1}\right) \mathbin{|\!>} \mathord{\text{.lagrangian}}\right).\mathord{\text{Injective}}$ holds.

$$
\left(\mathord{\text{graphSplitting}}\left(S, \mathord{\cdot}^{-1}\right) \mathbin{|\!>} \mathord{\text{.lagrangian}}\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 141)**

```lean
lemma graphSplitting_lagrangian_injective : (graphSplitting S ·⁻¹ |>.lagrangian).Injective
```

## `inner_product_formula`

> Rallis inner product formula, doubling form. Let rk T > 2 rk S, f clean (`IsClean`), f′
> arbitrary, y, y′ rapidly decreasing automorphic. Then ⟨f′, ω(g,1)f⟩⟨y′, R(g)y⟩ is integrable
> on U(S)(𝔸), and ⟨θ_{f′}y′, θ_f y⟩ is vol[U(T)] times its integral.
> 
> Known result: Rallis inner product formula by doubling.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 150)**

```lean
lemma inner_product_formula (h : 2 * card n < card m) a b {f} (hf : IsClean f) {y y'} (hy :
  y ∈ S.rapidFunctions) (hy' : y' ∈ S.rapidFunctions) (f' :=
  f) : let k g := weilMatrixCoeff b f f' g * S.petersson y' (rightRegular ℂ _ ℂ g y); Integrable k ∧
    T.petersson (lift (pairThetaKer S T a b) f' y') (lift (pairThetaKer S T a b) f y) =
    T.quotMeasure.real .univ * ∫ g, k g := by
  choose _ η hη hB using ((pairThetaKer S T 1 b).swap.exists_rat_norm_le_height 1).exists
  let u (y : _ → ℂ) g := y g • (pairThetaKer S T 1 b).swap.ω (1, η g * g)
  let d g g' := doubleDatum (u y' g' f') (u y g f)
  have q g g' h : θ _ (splitWeil _ T (1, h) (d g g')) =
    conj (θ _ (pairWeil S T a b (g', h) f') * y' g') * (θ _ (pairWeil S T a b (g, h) f) * y g) := by
    dsimp [d, u, -θ_apply]; rw [show ∀ c, splitWeil _ T _ =
      pairWeil _ T (a * (a⁻¹ * upsilonU1 ^ card n)) c (.sum (1, G.neg 1), h) by simp [pairWeil,
      ← two_mul], pairWeil_boxProd_source, theta_boxProd_source, mul_comm, _root_.smul_apply,
      map_smul, pairWeil_negSource a b, (exists_theta_negSource ..).choose_spec.2,
      ← (pairThetaKer ..).theta_rat_mul _ (hη g') g', ← (pairThetaKer ..).theta_rat_mul _ (hη g) g]
    simp [pairWeil, ← map_mul]; ring_nf
  obtain ⟨⟨V, W⟩, ⟨N, i, o, H⟩, _, _⟩ := siegel_weil T (graphSplitting S 1) h,
    theta_normalisedTorus_le T (graphSplitting S 1) h, hy.1.1, hy'.1.1
  let Φ := fun (x, g) ↦ weilMatrixCoeff b f f' g * (conj (y' x) * y (x * g))
  let ε g g' := Equiv.trans (β := S.Γ) (.ofInjective _ S.ratEmbed_injective) (.trans
    (.mulLeft ⟨_, hη g'⟩⁻¹) (.mulRight ⟨_, hη g⟩))
  have e g g' δ : (graphSplitting S δ⁻¹).lagrangian.zeroTerm T (d g g') =
    Φ (g', g'⁻¹ * (ε g g' δ * g)) := by
    rw [zeroTerm_graphSplitting b, weilMatrixCoeff, ← dataInner_pairWeil _ _ 1 b ((η g' * g')⁻¹, 1)]
    simp [Φ, u, hy.1.2]; erw [Equiv.trans_apply]; simp; ring!
  have k {y} (r : S.IsRapid y) g := show ‖u y g‖ₑ ≤ .ofReal _ by
    grw [← ofReal_norm, norm_smul, hB, mul_left_comm, (r _).choose_spec]
  have l {c} (_ : c ≠ ⊤) : ∫⁻ g, c * ‖d g.2 g.1‖ₑ ∂S.quotMeasure.prod S.quotMeasure < ⊤ := by
    grw [le_opENorm₂, le_opENorm, le_opENorm, k hy.2, k hy'.2, lintegral_const]; finiteness
  have P := (measurePreserving_prod_inv_mul S.quotMeasure _).comp (.comp (.prod (.id _)
    measurePreserving_orbitMeasure) (measurePreserving_prodAssoc _ S.quotMeasure _))
  have J : Integrable Φ _ := ⟨Continuous.aestronglyMeasurable (by fun_prop),
    (l (tsum_enorm_ne_top_iff_summable_norm.2
    (V.comp_injective graphSplitting_lagrangian_injective))).trans_le' (by
    grw [← P.lintegral_comp (by fun_prop), lintegral_prod_le]; gcongr
    grw [lintegral_count, ← (ε ..).tsum_eq, ← ENNReal.tsum_mul_right, ← le_opENorm]
    simp_rw [e]; rfl)⟩
  simp_rw [petersson, lift, ← integral_const_mul (dataInner _ f' _), ← integral_conj,
    ← integral_prod_mul]
  use J.integral_prod_right; erw [← integral_prod_symm _ J, ← (P.fubini J).2,
    ← integral_integral_swap ⟨by fun_prop, (l o).trans_le' (by
    simp_rw [← lintegral_mul_const _ i]; grw [lintegral_prod_le, ← H _ 0]; simp [q])⟩]
  simp_rw [← q, integral_count_eq_tsum, ← integral_const_mul, W]
  congr!; rw [← (ε ..).tsum_eq, ← graphSplitting_lagrangian_injective.tsum_eq fun L ↦ by
    simpa [d, u, -doubleDatum] using fun _ _ ↦ exists_graph_eq_of_zeroTerm_ne_zero hf L,
    funext (e _ _)]; rfl
```

## `isOpen_localLevel`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 198)**

```lean
lemma isOpen_localLevel A : IsOpen {g : G E s | g.2 ∈ localLevel n A} :=
    (Subgroup.isOpen_mono (by simp_all [LE.le]) isOpen_Kf).preimage_of_continuous
```

## `partialIntegral`

> The integral of Φ over the points of the adelic unitary group G whose finite part is
> integral at every place of A.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 203)**

```lean
def partialIntegral A (Φ : G E s → ℂ) := ∫ g in {g | g.2 ∈ localLevel n A}, Φ g
```

## `hasSum_partialIntegral_coset`

> Let f be vacuum at A, Φ_c(g) = ⟨f, ω(g)f⟩c(g) integrable, G_A integral at B, K_D = K_A ∩
> K_B, the t_γ ∈ G_A representing G_f/K_A. Then ∑ ρ(t_γ)∫_D Φ_{c(t_γ ·)} sums to ∫_B Φ_c, with
> ρ = `vacuumCoeff`, ∫_B = `partialIntegral` B.

**Lemma**

For any parameter $B$, parameter $D$, $A$, $\iota$, $b$, $f$, $c$, parameter of type $\iota \to \mathord{\text{supportedOn}}\left(n, A\right)$ $t$, parameter of type $\mathord{\text{Integrable}}\left(\mathord{\text{weilMatrixCoeff}}\left(b, f\right) \cdot c\right)$ $\mathord{\text{hΦ}}$, assuming $\mathord{\text{projOn}}\left(\mathord{\text{S.hom}}\left(T\right), A, f\right)$ equals $f$ (denoted by $\mathord{\text{hf}}$) and $\mathord{\text{supportedOn}}\left(n, A\right)$ is less than or equal to $\mathord{\text{localLevel}}\left(n, B\right)$ (denoted by $o$) and $\mathord{\text{localLevel}}\left(n, D\right)$ equals $\mathord{\text{localLevel}}\left(n, A\right) \sqcap \mathord{\text{localLevel}}\left(n, B\right)$ (denoted by $e$) and For any parameter $g$, There is a unique parameter $\gamma$ such that $t\left(\gamma\right).1^{-1} \cdot g$ belongs to $\mathord{\text{localLevel}}\left(n, A\right)$ (denoted by $\mathord{\text{ht}}$), $\mathord{\text{HasSum}}\left(\left(\gamma \mapsto \mathord{\text{vacuumCoeff}}\left(\mathord{\text{card}}\left(m\right), b, t\left(\gamma\right).1\right) \cdot \mathord{\text{partialIntegral}}\left(D, \left(\mathord{\text{weilMatrixCoeff}}\left(b, f\right) \cdot \left(c \mathbin{<\!|} t\left(\gamma\right).1 \cdot \mathord{\cdot}\right)\right)\right)\right), \mathord{\text{partialIntegral}}\left(B, \mathord{\text{weilMatrixCoeff}}\left(b, f\right) \cdot c\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B,\; D, A, \iota, b, f, c,\; t : \iota \to \mathord{\text{supportedOn}}\left(n, A\right),\; \mathord{\text{hf}} : \mathord{\text{projOn}}\left(\mathord{\text{S.hom}}\left(T\right), A, f\right) = f,\; \mathord{\text{hΦ}} : \mathord{\text{Integrable}}\left(\mathord{\text{weilMatrixCoeff}}\left(b, f\right) \cdot c\right),\; o : \mathord{\text{supportedOn}}\left(n, A\right) \le \mathord{\text{localLevel}}\left(n, B\right),\; e : \mathord{\text{localLevel}}\left(n, D\right) = \mathord{\text{localLevel}}\left(n, A\right) \sqcap \mathord{\text{localLevel}}\left(n, B\right),\; \mathord{\text{ht}} : \forall\, g,\quad \exists!\, \gamma,\quad t\left(\gamma\right).1^{-1} \cdot g \in \mathord{\text{localLevel}}\left(n, A\right), \\
\mathord{\text{HasSum}}\left(\left(\gamma \mapsto \mathord{\text{vacuumCoeff}}\left(\mathord{\text{card}}\left(m\right), b, t\left(\gamma\right).1\right) \cdot \mathord{\text{partialIntegral}}\left(D, \left(\mathord{\text{weilMatrixCoeff}}\left(b, f\right) \cdot \left(c \mathbin{<\!|} t\left(\gamma\right).1 \cdot \mathord{\cdot}\right)\right)\right)\right), \mathord{\text{partialIntegral}}\left(B, \mathord{\text{weilMatrixCoeff}}\left(b, f\right) \cdot c\right)\right)
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma hasSum_partialIntegral_coset B {D A ι b f c} (t : ι → supportedOn n A) (hf :
  projOn (S.hom T) A f = f) (hΦ : Integrable (weilMatrixCoeff b f * c)) (o : supportedOn n A ≤
  localLevel n B) (e : localLevel n D = localLevel n A ⊓ localLevel n B) (ht : ∀ g, ∃! γ, (t
  γ).1⁻¹ * g ∈ localLevel n A) : HasSum (fun γ ↦ vacuumCoeff (card m) b (t γ).1 * partialIntegral D
  (weilMatrixCoeff b f * (c <| (t γ).1 * ·))) (partialIntegral B (weilMatrixCoeff b f * c))
```

## `tendsto_partialIntegral`

> For Φ integrable, the integral of Φ over the points integral at the places of R outside B
> tends, as the finite set R exhausts the places, to its integral over the points integral at
> all places outside B.

This declaration is shown in the original Lean. Expected ), found \.

**Lean declaration (line 229)**

```lean
lemma tendsto_partialIntegral B {Φ : G E s → ℂ} (hΦ : Integrable Φ) : Tendsto (fun R :
  Finset (FinPlace E) ↦ partialIntegral (R \ B) Φ) atTop (nhds (partialIntegral Bᶜ Φ)) :=
  (tendsto_setIntegral_of_antitone (fun _ ↦ (isOpen_localLevel _).measurableSet) (fun _ ↦ by aesop)
  ⟨∅, by simpa⟩).trans_eq (by congr with; simpa using ⟨(· {·} _ (by simp)), by tauto⟩)
```

## `exists_integral_isotropic_frame`

> If 2n ≤ m, there is an m×n matrix x over Ô with xᴴx = 0 (an integral isotropic frame), some
> n of whose rows form the identity matrix.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 236)**

```lean
lemma exists_integral_isotropic_frame (h : 2 * card n ≤ card m) : ∃ x : Matrix m n _,
  (∀ i j, x i j ∈ Ô E) ∧ xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i, x (u i) = Pi.single i 1 := by
  have ⟨ι⟩ := @Function.Embedding.nonempty_of_card_le (n ⊕ n) m _ _ (by simp; lia)
  use inclMatrix _ (ι ∘ .inl) + (inclMatrix _ (ι ∘ .inr)).map (Weil.normNegOne.1.1 * ·), ?_, ?_,
    .trans .inl ι <;> simp [inclMatrix, entrywise, apply_ite star, ite_add_ite, funext_iff, eq_comm]
```

## `exists_dual_datum`

> Let rk T > 2 rk S, and let f be a vacuum above the finite set A (fixed by
> `Space.projOn`). There is f' with ⟨f', ω(g,1)f⟩ = ⟨f, ω(g,1)f⟩ for g integral at A, and
> 0 for other g.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 245)**

```lean
lemma exists_dual_datum (h : 2 * card n < card m) {f A} (hf : projOn (S.hom T) A f = f) (hA :
  A.Finite) : ∃ f', ∀ g,
  weilMatrixCoeff b f f' g = if g.2 ∈ localLevel n A then weilMatrixCoeff b f f g else 0 := by
  obtain ⟨⟨x, _, _, u, _⟩, N, _, hN⟩ := exists_integral_isotropic_frame (E := E) h.le,
    @exists_forall_mul_mem_Ô E _ _ _ hA.cj (singleAdele ·.1 (uniformizer _).1⁻¹ * (j⁻¹ : E))
  let z := idem A.conjClosure * (j / N : E)
  let κ := G.onHom (s := s) (s' := t) (1, 1, U.of (by simp) (1 + z • x * xᴴ) (by
    simp [z, ← xᴴ.mul_assoc, neg_div, *]))
  have V p q y (h : (p⁻¹ * q : G ..).2.1.1 *ᵥ y ∈ _) := by
    simpa [*] using congr(ω _ p $(finHeisOp_projOn _ (S := A) h f))
  use finHeisOp _ (idem A.conjClosure • ∑ k, Pi.single (u k,
    k) 1) (ω _ κ (finMultiplier κ.2⁻¹ • f)), inv_surjective.forall.2 fun g ↦ ?_; split_ifs with c
  · unfold κ; erw [G.onHom_fin]
    rw [weilMatrixCoeff, ← projOn_pairWeil hf _, ← finHeisOp_projOn, dataInner_finHeisOp,
      ← dataInner_projOn, projOn_ω] <;>
      simp +contextual [atPlace, *, z, finMultiplier_ne_zero, Units.ext_iff, ← ext_iff, apply_ite]
  simp [weilMatrixCoeff, pairWeil, finMultiplier_ne_zero]; contrapose c
  have K w (_ : w ∈ A.conjClosure) i k : v (g.2.1 i k w) ≤ 1 := (@Finite.exists_max _ _ _ ⟨k⟩ _
    (v <| g.2.1 i · w)).elim fun l hp ↦ (hp k).trans (_root_.not_lt.1 fun o ↦
    have Z : 1 < v (z w) := by simpa [z, ← map_natCast (algebraMap E (𝔸f E)), -map_natCast, field,
      ← WithZero.lt_mul_exp_iff_le, *] using mem_Ô.1 (hN ⟨w, ‹_›⟩) w
    have ⟨μ, _⟩ := w.valuedAdicCompletion_surjective E (v (z w) ⊔ v (g.2.1 i l w))
    let σ := singleAdele w μ⁻¹
    have I y : y * σ ∈ Ô E ↔ v (y w) ≤ v μ := by
      rw [mem_Ô, ← and_forall_ne w]; aesop (add simp field)
    mt (forall_psi₀_mul_eq_one_iff (idem A.conjClosure * idem A.conjClosure * z * g.2.1 i l * σ)).1
      (by simp [↓I, *, o.pos, Z.pos]) fun d hd ↦ star_inj.1 (mul_right_cancel₀ c (by
    nth_rw 2 [← dataInner_finHeisOp _
      (idem A.conjClosure • (κ * G.onHom (g⁻¹, 1)).2 *ᵥ Pi.single (u l, i) (d * σ))]
    rw [V, finHeisOp_comm, V] <;> simp (maxDischargeDepth := 4) [κ, ← map_inv, ← map_mul,
      G.onHom_snd, psi₀_eq_one_of_mem, sum_dotProduct, apply_ite star, mul_apply,
      (psi₀ E).map_add_eq_mul, mul_left_comm _ d, mul_mem,
      mul_left_comm z, mul_comm σ, (mem_Ô.1 hd w).trans Z.le, *])))
  exact fun w h ↦ mem_intGL.2 ⟨by rw [atPlace_star (star_star w)]; simp [atPlace, *], by tauto⟩
```

## `Modulus.flipScalar`

> The scalar matrix ū / u in the finite adelic unitary group of rank n, where u is α times the
> chosen idele generating 𝔪.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 288)**

```lean
def Modulus.flipScalar (n := Unit) [Fintype n] := scalarFin n (divStar (star (𝔪.generator * α)))
```

## `Modulus.exists_modKernel_flip`

> Let c ∈ Ô, cc̄ = −1, T of rank m, V of opposite signs with point (1,c) times that of T, n = rk
> S. Then θ^{V,S}_{a,b}[D,P](g,h) = C θ^{S,T}_{b⁻¹υⁿ,a⁻¹υᵐ}[D̂,P′](h,gu), |C|² = N𝔪^(−nm), C
> independent of D, P, g, h; D̂(ρ) = ∑_v D(v)ψ_𝔪(−c̄ tr ρv), P′ = `flipPoly` of P,
> u = `Modulus.flipScalar`.

**Lemma**

For any parameter of type $\mathord{\text{Ô}}\left(E, \mathord{\text{ˣ}}\right)$ $c$, parameter $V$, parameter $a$, $b$, assuming $\mathord{\text{star}}\left(\mathord{\text{c.1.1}}\right) \cdot c$ equals $-1$ (denoted by $\mathord{\text{hc}}$) and $\left(\left(1, c\right) : \mathord{\text{𝔸}}\left(E\right)\right) \cdot \mathord{\text{T.x.1}}$ equals $\mathord{\text{V.x}}$ (denoted by $\mathord{\text{hl}}$), There exists parameter $C$ such that $\left\lVert C \right\rVert^{2} \cdot \mathord{\text{card}}\left(\mathord{\text{𝔪.ResRing}}\right)^{\mathord{\text{card}}\left(m\right) \cdot \mathord{\text{card}}\left(n\right)}$ equals $1$ and (For any parameter $D$, $P$, $g$, $h$, $\mathord{\text{modKernel}}\left(V, S, a, b, \mathord{\text{𝔪}}, D, P, \mathord{\text{.neg}}\left(g\right), h\right)$ equals $C \cdot \mathord{\text{modKernel}}\left(S, T, b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, a^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(m\right)}, \mathord{\text{𝔪}}, \mathord{\text{matrixFourier}}\left(\mathord{\text{𝔪.primAddChar.mulShift}}\left(\mathord{\text{𝔪.reduction}}\left(-\mathord{\text{star}}\left(c\right)\right)\right), D\right), \mathord{\text{flipPoly}}\left(t, s, P\right), h, g \cdot \left(1, \mathord{\text{𝔪.flipScalar}}\left(m\right)\right)\right)$).

$$
\begin{gathered}
\forall\, c : \mathord{\text{Ô}}\left(E, \mathord{\text{ˣ}}\right),\; \mathord{\text{hc}} : \mathord{\text{star}}\left(\mathord{\text{c.1.1}}\right) \cdot c = -1,\; V,\; \mathord{\text{hl}} : \left(\left(1, c\right) : \mathord{\text{𝔸}}\left(E\right)\right) \cdot \mathord{\text{T.x.1}} = \mathord{\text{V.x}},\; a, b, \\
\exists\, C,\quad \left\lVert C \right\rVert^{2} \cdot \mathord{\text{card}}\left(\mathord{\text{𝔪.ResRing}}\right)^{\mathord{\text{card}}\left(m\right) \cdot \mathord{\text{card}}\left(n\right)} = 1 \land \left(\forall\, D, P, g, h,\quad \mathord{\text{modKernel}}\left(V, S, a, b, \mathord{\text{𝔪}}, D, P, \mathord{\text{.neg}}\left(g\right), h\right) = C \cdot \mathord{\text{modKernel}}\left(S, T, b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, a^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(m\right)}, \mathord{\text{𝔪}}, \mathord{\text{matrixFourier}}\left(\mathord{\text{𝔪.primAddChar.mulShift}}\left(\mathord{\text{𝔪.reduction}}\left(-\mathord{\text{star}}\left(c\right)\right)\right), D\right), \mathord{\text{flipPoly}}\left(t, s, P\right), h, g \cdot \left(1, \mathord{\text{𝔪.flipScalar}}\left(m\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 296)**

```lean
lemma Modulus.exists_modKernel_flip (c : (Ô E)ˣ) (hc : star c.1.1 * c = -1) V
  (hl : ((1, c) : 𝔸 E) • T.x.1 = V.x) a b : ∃ C, ‖C‖ ^ 2 * card 𝔪.ResRing ^ (card m * card n) = 1 ∧
    ∀ D P g h, modKernel V S a b 𝔪 D P (.neg g) h = C * modKernel S T (b⁻¹ * upsilonU1 ^ card n)
  (a⁻¹ * upsilonU1 ^ card m) 𝔪 (matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-star c))) D)
  (flipPoly t s P) h (g * (1, 𝔪.flipScalar m))
```

## `exists_conj_modKernel_eq_swap`

> Reversal of a pair: the conjugate of θ^{S,T}_{a,b}[D,P](g,h) is c
> θ^{T,S}_{b,a}[D′,P′](h,gu), D′ the Fourier transform of D̄ for `Modulus.primAddChar`, P′ the signed
> transpose `flipPoly` of P̄, u = `Modulus.flipScalar`, |c|² = N𝔪^(−nm), c independent of D, P,
> g, h.

**Lemma**

For any parameter $a$, $b$, There exists parameter $c$ such that $\left\lVert c \right\rVert^{2} \cdot \mathord{\text{card}}\left(\mathord{\text{𝔪.ResRing}}\right)^{\mathord{\text{card}}\left(n\right) \cdot \mathord{\text{card}}\left(m\right)}$ equals $1$ and (For any parameter $D$, $P$, $g$, $h$, $\mathord{\text{conj}}\left(\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, D, P, g, h\right)\right)$ equals $c \cdot \mathord{\text{modKernel}}\left(T, S, b, a, \mathord{\text{𝔪}}, \left(\mathord{\text{matrixFourier}}\left(\mathord{\text{𝔪.primAddChar}}, \left(\mathord{\text{conj}} \mathbin{<\!|} D\left(\mathord{\cdot}\right)\right)\right)\right), \mathord{\text{flipPoly}}\left(s, t, \mathord{\text{P.map}}\left(\mathord{\text{conj}}\right)\right), h, g \cdot \mathord{\text{𝔪.flipScalar}}\left(n\right)\right)$).

$$
\begin{gathered}
\forall\, a, b, \\
\exists\, c,\quad \left\lVert c \right\rVert^{2} \cdot \mathord{\text{card}}\left(\mathord{\text{𝔪.ResRing}}\right)^{\mathord{\text{card}}\left(n\right) \cdot \mathord{\text{card}}\left(m\right)} = 1 \land \left(\forall\, D, P, g, h,\quad \mathord{\text{conj}}\left(\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, D, P, g, h\right)\right) = c \cdot \mathord{\text{modKernel}}\left(T, S, b, a, \mathord{\text{𝔪}}, \left(\mathord{\text{matrixFourier}}\left(\mathord{\text{𝔪.primAddChar}}, \left(\mathord{\text{conj}} \mathbin{<\!|} D\left(\mathord{\cdot}\right)\right)\right)\right), \mathord{\text{flipPoly}}\left(s, t, \mathord{\text{P.map}}\left(\mathord{\text{conj}}\right)\right), h, g \cdot \mathord{\text{𝔪.flipScalar}}\left(n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 330)**

```lean
lemma exists_conj_modKernel_eq_swap a b : ∃ c, ‖c‖ ^ 2 * card 𝔪.ResRing ^ (card n * card m) = 1 ∧
  ∀ D P g h, conj (modKernel S T a b 𝔪 D P g h) = c * modKernel T S b a 𝔪 (matrixFourier
  𝔪.primAddChar (conj <| D ·)) (flipPoly s t (P.map conj)) h (g * 𝔪.flipScalar n)
```

## `exists_modKernel_flip_line`

> For a sign u, S of rank n, k finite, there are an additive character ψ of O_E/𝔪 and c, |c|²
> = N𝔪^(−n), with θ^{⟨−u⟩,S}_{1,b}[D,P](k,h) = c·θ^{S,⟨u⟩}_{a′,υ}[D̂,P′](h,k𝗎) for all P, D,
> h; D̂ the ψ-Fourier transform, P′ = `flipPoly` P, 𝗎 = `Modulus.flipScalar`.

**Lemma**

For any parameter $u$, $\mathord{\text{𝔪}}$, $b$, $a'$, $k$, There exists parameter $\psi$ such that There exists parameter of type $\mathord{\text{ℂˣ}}$ $c$ such that $\left\lVert \mathord{\text{c.1}} \right\rVert^{2} \cdot \mathord{\text{card}}\left(n \to \mathord{\text{𝔪.ResRing}}\right)$ equals $1$ and (For any parameter $P$, $D$, $h$, $\mathord{\text{modKernel}}\left(\mathord{\text{signedSpace}}\left(E, \mathord{\text{\_}} \mapsto -u\right), S, 1, b, \mathord{\text{𝔪}}, D, P, \left(1, k\right), h\right)$ equals $c \cdot \mathord{\text{modKernel}}\left(S, \mathord{\text{signedSpace}}\left(E, \mathord{\text{\_}} \mapsto u\right), a', \mathord{\text{upsilonU1}}, \mathord{\text{𝔪}}, \mathord{\text{matrixFourier}}\left(\psi, D\right), \mathord{\text{flipPoly}}\left(\mathord{\text{\_}} \mapsto u, s, P\right), h, \left(1, k \cdot \mathord{\text{𝔪.flipScalar}}\right)\right)$).

$$
\begin{gathered}
\forall\, u, \mathord{\text{𝔪}}, b, a', k, \\
\exists\, \psi,\quad \exists\, c : \mathord{\text{ℂˣ}},\quad \left\lVert \mathord{\text{c.1}} \right\rVert^{2} \cdot \mathord{\text{card}}\left(n \to \mathord{\text{𝔪.ResRing}}\right) = 1 \land \left(\forall\, P, D, h,\quad \mathord{\text{modKernel}}\left(\mathord{\text{signedSpace}}\left(E, \mathord{\text{\_}} \mapsto -u\right), S, 1, b, \mathord{\text{𝔪}}, D, P, \left(1, k\right), h\right) = c \cdot \mathord{\text{modKernel}}\left(S, \mathord{\text{signedSpace}}\left(E, \mathord{\text{\_}} \mapsto u\right), a', \mathord{\text{upsilonU1}}, \mathord{\text{𝔪}}, \mathord{\text{matrixFourier}}\left(\psi, D\right), \mathord{\text{flipPoly}}\left(\mathord{\text{\_}} \mapsto u, s, P\right), h, \left(1, k \cdot \mathord{\text{𝔪.flipScalar}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 342)**

```lean
lemma exists_modKernel_flip_line u 𝔪 b a' k : ∃ ψ, ∃ c : ℂˣ, ‖c.1‖ ^ 2 * card (n → 𝔪.ResRing) = 1 ∧
  ∀ P D h, modKernel (signedSpace E fun _ ↦ -u) S 1 b 𝔪 D P (1, k) h = c
  * modKernel S (signedSpace E fun _ ↦ u) a' upsilonU1 𝔪 (matrixFourier ψ D) (flipPoly (fun _ ↦
  u) s P) h (1, k * 𝔪.flipScalar)
```

## `kernelPair`

> The pair formed by the kernels `typeKernel` of the parameter l (at false) and of −l (at
> true).

**Definition**

Given parameter $d$, define $\mathord{\text{kernelPair}}\left(d\right)$ as $\mathord{\text{typeKernel}}\left(\mathord{\text{negIf}}\left(d, l\right), s\right)$.

$$
\mathord{\text{kernelPair}}\left(d\right) = \mathord{\text{typeKernel}}\left(\mathord{\text{negIf}}\left(d, l\right), s\right)
$$

**Lean declaration (line 357)**

```lean
def kernelPair d := typeKernel (negIf d l) s
```

## `modLift`

> The theta lift of forms of type e on S to type e′ on T, with characters a(n), a(n′) and
> datum the polynomial P at infinity, Ψ modulo 𝔪.

**Abbreviation**

Given parameter $e$, $e'$, define $\mathord{\text{modLift}}\left(e, e'\right)$ as $\mathord{\text{formLift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a\left(n\right), a\left(n'\right)\right), e, e', \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right)\right)$.

$$
\mathord{\text{modLift}}\left(e, e'\right) = \mathord{\text{formLift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a\left(n\right), a\left(n'\right)\right), e, e', \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right)\right)
$$

**Lean declaration (line 364)**

```lean
abbrev modLift e e' :=
  formLift (pairThetaKer S T (a n) (a n')) e e' (modDatum S T 𝔪 Ψ (polyVector _ P))
```

## `modDescent`

> The descent: the theta lift of forms of type e′ on T to forms of type e on S, for the same
> kernel and datum as `modLift`.

**Abbreviation**

Given parameter $e'$, $e$, define $\mathord{\text{modDescent}}\left(e', e\right)$ as $\mathord{\text{formLift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a\left(n\right), a\left(n'\right)\right).\mathord{\text{swap}}, e', e, \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right)\right)$.

$$
\mathord{\text{modDescent}}\left(e', e\right) = \mathord{\text{formLift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a\left(n\right), a\left(n'\right)\right).\mathord{\text{swap}}, e', e, \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right)\right)
$$

**Lean declaration (line 369)**

```lean
abbrev modDescent e' e :=
  formLift (pairThetaKer S T (a n) (a n')).swap e' e (modDatum S T 𝔪 Ψ (polyVector _ P))
```

## `pairWeil_modDatum_single`

> Let k, k' be integral finite points of the two unitary groups and x = k'⁻¹yk modulo 𝔪. Then
> (k, k') sends the datum v ⊗ 1_x ⊗ vac to a(det k') b(det k)⁻¹ times the datum v ⊗ 1_y ⊗ vac.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 377)**

```lean
lemma pairWeil_modDatum_single {a b x y v} k k' (h : x =
  (𝔪.reductionK₀ k')⁻¹.1 * y * (𝔪.reductionK₀ k).1 := by simp; rfl) :
  let g := ((1, k.1), 1, k'.1); pairWeil S T a b g (modDatum S T 𝔪 (Pi.single x 1) v) =
  pairChar a b g • modDatum S T 𝔪 (Pi.single y 1) v := by simp [pairWeil_modDatum_Kf, h, funext
  (Pi.single_apply _ _), Matrix.mul_left_inj_of_invertible, Matrix.mul_right_inj_of_invertible]
```

## `IsConjKernelPair`

> The two functions k(false), k(true) on G_∞ are complex conjugates of each other, and each
> satisfies `IsCuspKernel` of order 0.

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 385)**

```lean
def IsConjKernelPair := ∀ d, IsCuspKernel 0 (k d) ∧ k (!d) = star (k d)
```

## `IsEdgeFamily`

> k, k′ are conjugate cuspidal pairs; a(i, n), a(i, n′) have weights γ, γ′ free of i and equal
> tame parts; (k d, k′ d, v_Φ) is a `IsEdge` for `realPairWeil`.

**Definition of the proposition**

For any parameter $d$, $\Phi$, $\mathord{\text{IsConjKernelPair}}\left(k\right)$ holds and ($\mathord{\text{IsConjKernelPair}}\left(k'\right)$ holds and (There exists parameter $\gamma$, $\mathord{\text{γ'}}$ such that There exists parameter of type $I \to \mathord{\text{\_}}$ $\psi$ such that (For any parameter $i$, $a\left(i, n\right).\mathord{\text{HasWeight}}\left(\gamma, \psi\left(i\right)\right)$ holds) and ((For any parameter $i$, $a\left(i, n'\right).\mathord{\text{HasWeight}}\left(\mathord{\text{γ'}}, \psi\left(i\right)\right)$ holds) and $\mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), k\left(d\right), k'\left(d\right), \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \Phi\right)\right)$ holds))).

$$
\begin{gathered}
\forall\, d, \Phi, \\
\mathord{\text{IsConjKernelPair}}\left(k\right) \land \mathord{\text{IsConjKernelPair}}\left(k'\right) \land \left(\exists\, \gamma, \mathord{\text{γ'}},\quad \exists\, \psi : I \to \mathord{\text{\_}},\quad \left(\forall\, i,\quad a\left(i, n\right).\mathord{\text{HasWeight}}\left(\gamma, \psi\left(i\right)\right)\right) \land \left(\forall\, i,\quad a\left(i, n'\right).\mathord{\text{HasWeight}}\left(\mathord{\text{γ'}}, \psi\left(i\right)\right)\right) \land \mathord{\text{IsEdge}}\left(\mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}\right), k\left(d\right), k'\left(d\right), \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \Phi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 389)**

```lean
def IsEdgeFamily d Φ := IsConjKernelPair k ∧ IsConjKernelPair k' ∧ ∃ γ γ', ∃ ψ : I → _,
  (∀ i, (a i n).HasWeight γ (ψ i)) ∧
  (∀ i, (a i n').HasWeight γ' (ψ i)) ∧ IsEdge (realPairWeil γ γ') (k d) (k' d) (polyVector _ Φ)
```

## `isConjKernelPair_kernelPair`

**Lemma**

For any parameter $d$, parameter of type $\forall\, w,\quad \mathord{\text{toHCParam}}\left(s, \mathord{\text{negIf}}\left(d, l, w\right)\right).\mathord{\text{HasLargeGap}}\left(0\right)$ $h$, assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available, $\mathord{\text{IsConjKernelPair}}\left(\mathord{\text{kernelPair}}\left(l, s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, d,\; \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; h : \forall\, w,\quad \mathord{\text{toHCParam}}\left(s, \mathord{\text{negIf}}\left(d, l, w\right)\right).\mathord{\text{HasLargeGap}}\left(0\right), \\
\mathord{\text{IsConjKernelPair}}\left(\mathord{\text{kernelPair}}\left(l, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 394)**

```lean
lemma isConjKernelPair_kernelPair {d} [Nonempty n] (h : ∀ w,
  (toHCParam s (negIf d l w)).HasLargeGap 0) : IsConjKernelPair (kernelPair l s)
```

## `isEdgeFamily_of_paramsCorrespond`

**Lemma**

For any parameter of type $\forall\, n,\;\left[\mathord{\text{Fintype}}\left(n\right)\right],\quad \mathord{\text{\_}}$ $\gamma$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $\psi$, parameter $d$, parameter of type $\mathord{\text{ParamsCorrespond}}\left(\gamma\left(n\right), \gamma\left(n'\right), \mathord{\text{negIf}}\left(d, l\right), \mathord{\text{negIf}}\left(d, l'\right), s, s'\right)$ $h$, assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available and an instance of $\mathord{\text{Nonempty}}\left(n'\right)$ is available and an instance of $\forall\, i, n,\;\left[\mathord{\text{Fintype}}\left(n\right)\right],\quad a\left(i, n\right).\mathord{\text{HasWeight}}\left(\gamma\left(n\right), \psi\left(i\right)\right)$ is available, $\mathord{\text{IsEdgeFamily}}\left(a, \mathord{\text{kernelPair}}\left(l, s\right), \mathord{\text{kernelPair}}\left(l', s'\right), d, \mathord{\text{jointHarmonic}}\left(\gamma\left(n\right), \gamma\left(n'\right), \mathord{\text{negIf}}\left(d, l\right), \mathord{\text{negIf}}\left(d, l'\right), s, s'\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; \left[\mathord{\text{Nonempty}}\left(n'\right)\right],\; \gamma : \forall\, n,\;\left[\mathord{\text{Fintype}}\left(n\right)\right],\quad \mathord{\text{\_}},\; \psi : \mathord{\text{\_}} \to \mathord{\text{\_}},\; d,\; \left[H : \forall\, i, n,\;\left[\mathord{\text{Fintype}}\left(n\right)\right],\quad a\left(i, n\right).\mathord{\text{HasWeight}}\left(\gamma\left(n\right), \psi\left(i\right)\right)\right],\; h : \mathord{\text{ParamsCorrespond}}\left(\gamma\left(n\right), \gamma\left(n'\right), \mathord{\text{negIf}}\left(d, l\right), \mathord{\text{negIf}}\left(d, l'\right), s, s'\right), \\
\mathord{\text{IsEdgeFamily}}\left(a, \mathord{\text{kernelPair}}\left(l, s\right), \mathord{\text{kernelPair}}\left(l', s'\right), d, \mathord{\text{jointHarmonic}}\left(\gamma\left(n\right), \gamma\left(n'\right), \mathord{\text{negIf}}\left(d, l\right), \mathord{\text{negIf}}\left(d, l'\right), s, s'\right)\right)
\end{gathered}
$$

**Lean declaration (line 400)**

```lean
lemma isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ : ∀ n [Fintype n], _} {ψ : _ →
  _} d [H : ∀ i n [Fintype n], (a i n).HasWeight (γ n) (ψ i)] (h : ParamsCorrespond (γ n) (γ n')
  (negIf d l) (negIf d l') s s') : IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
  (jointHarmonic (γ n) (γ n') (negIf d l) (negIf d l') s s')
```

## `IsConjKernelPair.form_mem_rapidFunctions`

**Lemma**

For any parameter of type $\mathord{\text{IsConjKernelPair}}\left(k\right)$ $h$, parameter of type $\mathord{\text{S.Form}}\left(k\left(d\right)\right)$ $y$, $\uparrow y$ belongs to $\mathord{\text{S.rapidFunctions}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsConjKernelPair}}\left(k\right),\; y : \mathord{\text{S.Form}}\left(k\left(d\right)\right), \\
\uparrow y \in \mathord{\text{S.rapidFunctions}}
\end{gathered}
$$

**Lean declaration (line 410)**

```lean
lemma IsConjKernelPair.form_mem_rapidFunctions (h : IsConjKernelPair k) (y : S.Form (k d)) :
  ↑y ∈ S.rapidFunctions
```

## `IsEdgeFamily.isArrow_modDatum`

> Along an edge, the datum with real part v_P and any finite part Ψ mod 𝔪 lifts forms of type
> k d on S to forms of type k′ d on T, and descends forms of the conjugate types from T to S
> (`IsArrow`).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 418)**

```lean
lemma IsEdgeFamily.isArrow_modDatum : let K := pairThetaKer S T (a i n) (a i
    n'); let φ := modDatum S T 𝔪 Ψ (polyVector _ P)
    IsArrow K (k d) (k' d) φ ∧ IsArrow K.swap (k' !d) (k !d) φ := have ⟨A, B, _, _, _, _, _, v⟩ := h
  by simp [A d, B d, modDatum, v.isArrow, name_mem_finitePart]
```

## `IsEdgeFamily.exists_lift_eq_realConv`

**Lemma**

For any parameter $Q$, There exists parameter of type $\mathord{\text{C\_c}}\left(\left(\mathord{\text{\_}}, \mathbb{C}\right)\right)$ $\alpha$ such that For any parameter $i$, $S$, $T$, $\mathord{\text{𝔪}}$, $x$, $y$, $\mathord{\text{lift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a\left(i, n\right), a\left(i, n'\right)\right), \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, x, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right)\right), \mathord{\text{y.1}}\right)$ equals $\mathord{\text{realConv}}\left(\alpha, \mathord{\text{modLift}}\left(S, T, a\left(i\right), P, x, k\left(d\right), k'\left(d\right), y\right)\right)$.

$$
\begin{gathered}
\forall\, Q, \\
\exists\, \alpha : \mathord{\text{C\_c}}\left(\left(\mathord{\text{\_}}, \mathbb{C}\right)\right),\quad \forall\, i, S, T, \mathord{\text{𝔪}}, x, y,\quad \mathord{\text{lift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a\left(i, n\right), a\left(i, n'\right)\right), \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, x, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right)\right), \mathord{\text{y.1}}\right) = \mathord{\text{realConv}}\left(\alpha, \mathord{\text{modLift}}\left(S, T, a\left(i\right), P, x, k\left(d\right), k'\left(d\right), y\right)\right)
\end{gathered}
$$

**Lean declaration (line 423)**

```lean
lemma IsEdgeFamily.exists_lift_eq_realConv Q : ∃ α : C_c(_, ℂ), ∀ i S T 𝔪 x y,
  lift (pairThetaKer S T (a i n) (a i n')) (modDatum S T 𝔪 x (polyVector _ Q)) y.1 =
  realConv α (modLift S T (a i) P x (k d) (k' d) y)
```

## `IsEdgeFamily.petersson_descent_eq`

> Along an edge with polynomial P, each polynomial Q has a constant κ, free of spaces and
> finite data, such that the Petersson product on T of z with the conjugate of the Q-lift of ȳ
> is κ⟨descent of z with P, y⟩.

This declaration is shown in the original Lean. Expected ), found !.

**Lean declaration (line 433)**

```lean
lemma IsEdgeFamily.petersson_descent_eq Q : ∃ κ, ∀ i S T 𝔪 x y z,
  T.petersson z.1 (star (lift (pairThetaKer S T (a i n) (a i n')) (modDatum S T
  𝔪 x (polyVector _ Q)) (star y.1))) = κ * inner ℂ (modDescent S T (a i) P x (k' !d) (k !d) z) y :=
  (h.exists_lift_eq_realConv Q).imp' _ (by introv m; erw [m (y := conjForm _ y),
  h.isArrow_modDatum.2.inner_formLift_adjoint h.isArrow_modDatum.1,
  ← z.2.petersson_realConv_realConv (h.2.1 _).1 (Subtype.prop _) _ (star a).integrable, z.2.3] <;>
  simp [Space.petersson, realConv, ← integral_conj, h.1 d, h.2.1 d, ↓(h.2.1 _).1.1.2]; rfl)
```

## `isSharp_modDatum`

> Suppose the signs of S agree or 𝔪 ≠ (1), b has trivial tame part off 𝔪, and F ≠ 0 on
> matrices mod 𝔪 has Ly = 1 on its support, L fixed. Then F ⊗ vac is sharp for principal level
> 𝔪, at the places dividing 𝔪𝔪̄.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 451)**

```lean
lemma isSharp_modDatum b (hn : (∀ i j, s i = s j) ∨ Nonempty 𝔪.places) (L : Matrix n m 𝔪.ResRing)
  {F : Matrix m n _ → ℂ} (u : ∀ y, F y ≠ 0 → L * y = 1) {γ ψ} [hb : AutChar.HasWeight b γ ψ] (hψ :
  ∀ w ∉ 𝔪.places, ψ w = 1) (ne : star F ⬝ᵥ F ≠ 0) : IsSharp b 𝔪.places.conjClosure
  ((S.hom T).name 𝔪.places (𝔪.liftFn (F ∘ vecToMat)) (Space.vacElem _)) (𝔪.levelOfSubgroup ⊥)
  (star F ⬝ᵥ F / Fintype.card (m × n → 𝔪.ResRing) / Fintype.card (GL n 𝔪.ResRing)) := by
  erw [← comp_equiv_dotProduct_comp_equiv _ _ (.curry ..)] at *
  have q := isPrimitiveMatrix_of_liftFn_ne_zero Prod.mk fun _ ↦ (⟨L, u _ ·⟩)
  refine ⟨by simpa, Space.name_mem_finitePart .., by simp_all [Space.projOn_name_vacElem], fun g _ ↦
    ?_, by simp [Modulus.stdLevelIndex_levelOfSubgroup]; rfl, fun _ ↦ hn.imp_right fun ⟨w⟩ ↦ ⟨_, _,
    _, _, by simp, inferInstance, fun _ ↦ (q w.2 ·|>.2.imp (by tauto)), Space.integrated_name ..⟩⟩
  by_cases k :
    g ∈ Kf E n; erw [weilMatrixCoeff, ← modDatum_vacVector, pairWeil_modDatum_Kf _ _ _ _ _ ⟨g, k⟩ 1]
  split <;> simp_all [hb.apply_det_eq_charOfTamePart hψ ⟨g, k⟩]
  exact .inr (Finset.sum_eq_zero (by simp; grind [=_ Matrix.mul_assoc, Units.val_eq_one]))
  rw [weilMatrixCoeff, pairWeil_apply, (Space.omega_name ..).2, map_smul, Space.dataInner_name,
    localInner, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero] <;> simp_intro .. [k]
  by_contra! c
  have o w h : IsPrimitiveMatrix _ (g.atPlace w).1 :=
    (q h c.1).mul_iff.1 (Matrix.map_mul.subst (q h c.2 :))
  grind [mem_Kf_iff, Gf.atPlace_star_mem_iff, mem_localLevel, isPrimitiveMatrix_iff_mem_intGL]
```

## `realZetaCoeff`

> The sign −1 if w precedes w̄ in a fixed well-ordering, else 1: so 1 if w = w̄, and one of
> each sign on a split pair.

**Definition**

Given parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, define $\mathord{\text{realZetaCoeff}}\left(w\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{WellOrderingRel}}\left(w, \mathord{\text{star}}\left(w\right)\right), -1, 1\right)$ with values of type $\mathbb{C}$.

$$
\mathord{\text{realZetaCoeff}}\left(w\right) = \mathord{\text{ite}}\left(\mathord{\text{WellOrderingRel}}\left(w, \mathord{\text{star}}\left(w\right)\right), -1, 1\right)
$$

**Lean declaration (line 474)**

```lean
def realZetaCoeff (w : FinPlace E) : ℂ := ite (WellOrderingRel w (star w)) (-1) 1
```

## `realZetaCoeff_factor_mul`

**Lemma**

For any parameter of type $\mathord{\text{w.IsSplit}}$ $\mathord{\text{hw}}$, parameter $x$, $\left(1 - \mathord{\text{realZetaCoeff}}\left(\mathord{\text{star}}\left(w\right)\right) \cdot x\right) \cdot \left(1 - \mathord{\text{realZetaCoeff}}\left(w\right) \cdot x\right)$ equals $1 - x^{2}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \mathord{\text{w.IsSplit}},\; x, \\
\left(1 - \mathord{\text{realZetaCoeff}}\left(\mathord{\text{star}}\left(w\right)\right) \cdot x\right) \cdot \left(1 - \mathord{\text{realZetaCoeff}}\left(w\right) \cdot x\right) = 1 - x^{2}
\end{gathered}
$$

**Lean declaration (line 477)**

```lean
lemma realZetaCoeff_factor_mul (hw : w.IsSplit) x :
  (1 - realZetaCoeff (star w) * x) * (1 - realZetaCoeff w * x) = 1 - x ^ 2
```

## `exists_hasSum_vacuumCoeff_at_place`

> Let ν have trivial tame part at w, w̄, and k > 1. Over some representatives, supported at w,
> w̄, of U(1)(𝔸_f) modulo elements integral at w, `vacuumCoeff`(2k, νυ^k) sums to
> ∏_{u∈{w,w̄}} (1 − ε_u q_u^{−k})/(1 − ν̃(ϖ_u)⁻¹q_u^{−k}), ε = `realZetaCoeff`, ν̃ =
> `AutChar.baseChange` ν.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 485)**

```lean
lemma exists_hasSum_vacuumCoeff_at_place {ν l ψ k} (hν : ν.HasWeight l ψ) (hψ : ψ w = 1) (hψ' :
  ψ (star w) = 1) (hk : 1 < k) : ∃ (ι : Type) (t : ι → Gf.supportedOn _ {w}), (∀ g, ∃! γ,
  (t γ).1⁻¹ * g ∈ localLevel Unit {w}) ∧ HasSum (vacuumCoeff (2 * k) (ν * WeilData.upsilonU1 ^ k) <|
  t ·|>.1) (∏ u ∈ {w, star w}, (1 - realZetaCoeff u / u.q ^ k) / (1 - (ν.baseChange.atUnif u)⁻¹ /
  u.q ^ k)) := have m g : g ∈ Kw Unit w ↔ (Valued.v g.1.det).log =
    0 := mem_intGL_iff_det.trans (by simp [← @WithZero.exp_eq_one ℤ, -Matrix.det_unique]; aesop)
  if h : _ then ⟨Unit, 1, fun g ↦ by simpa [m, self_eq_neg, localLevel] using congr((Valued.v
    $(g.atPlace_star h).det).log), by simp [vacuumCoeff, finMultiplier_eq_one_of_mem, irrefl,
    HeckeChar.atUnif, hk.ne_zero, realZetaCoeff, *, (hν.exists_baseChange_finPart_locIdele ..).2,
    MulChar.one_apply, w.one_lt_q.ne']⟩ else ⟨ℤ, (⟨_, atSplit_mem_supportedOn h <| diagGL fun _ ↦
    uniformizer w ^ ·⟩), by simp [m, localLevel, add_eq_zero_iff_eq_neg, -Matrix.det_unique], by
    have d (z : ℤ) := by apply glMultiplier_eq_pow_of_local (b := locGL w (diagGL fun () ↦
      uniformizer w ^ z)) (y := diagGL fun _ ↦ uniformizer w ^ (-z).toNat) _ ⟨_, _, _, _, 1, _,
      eq_add_of_sub_eq rfl⟩ <;> cases z <;> simp_all
      [mem_subring_matrix_iff, sub_mem, (LocInt w).pow_mem ((v_uniformizer w).trans_le (by decide))]
    have B u : ‖ν.baseChange.atUnif u / u.q ^ k‖ < 1 := by simp [field, one_lt_pow₀, hk.ne_zero]
    convert! have H u := hasSum_geometric_of_norm_lt_one (B u)
      (H (star w)).int_rec ((hasSum_nat_add_iff' 1).2 (H w))
    erw [vacuumCoeff, finMultiplier, glMultiplier_mul (by grind [evalAt_star_locGL,
      evalAt_locGL_of_ne]), G.det_of_supportedOn, detOn_eq_prod _ {w}, Finset.prod_singleton,
      ((hν.mul_upsilonU1_pow k).charUnramifiedAt _ _).apply_locFullIdele] <;> simp [*,
      ↓hν.atUnif_star, ← map_inv, Pi.inv_def, ← zpow_neg, HeckeChar.atUnif, HeckeChar.finPart,
      glMultiplier_star]; cases ‹ℤ› <;> simp [zpow_add_one₀, mul_pow, div_pow, add_nonneg,
      ← Circle.coe_inv_eq_conj, w.q_eq_sqrt_sq] <;> field
    simp [*, hν.atUnif_star, Ne.symm]
    grind [norm_one, q_star, HeckeChar.norm_atUnif, hν.atUnif_star,
      realZetaCoeff_factor_mul h (w.q ^ k)⁻¹]⟩
```

## Lean context

```lean
noncomputable section

section

open ComplexConjugate ContinuousLinearMap Filter Fintype Gf Kronecker Lagrangian stdLattice MatMul
  Matrix MeasureTheory Space Valued WeilData Splitting Std Weil NumberField CompactlySupported

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s t}
  {S : Space E n s} {T : Space E m t} (b : AutChar E)

attribute [local simp] add_mem localLevel mem_stdLattice coordMatrix add_mul doubleDatum ite_mem
  mem_Kf_iff mem_LocInt mul_add mul_assoc pos_iff_ne_zero finMultiplier_inv rep_apply_apply

attribute [-simp] conjTranspose_map_toAdele

omit [WeilData E] in

omit [WeilData E] in

attribute [local simp] G.mat_scalarFin Modulus.disjoint_places_star dataInner_name coe_divStar
  matToVec

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [Fintype m]
  {s t : _} [WeilData E] (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

attribute [-simp] boxIndicator_apply

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype n'] (l : InfinitePlace E → _) (s : n → _) {s'}

variable {l l' s} (S : Space E n s) (T : Space E n' s') (a : ∀ n [Fintype n], AutChar E) {𝔪 :
  _} (P Ψ)

variable {S T P Ψ} {I : Type*} (a : I → ∀ n [Fintype n], AutChar E) (k : Bool → GInf E s → ℂ)
  (k' : Bool → GInf E s' → ℂ)

omit [WeilData E] in

variable {a k k' d} (h : IsEdgeFamily a k k' d P) {i}

omit [WeilData E] in

include h

end

attribute [local simp↓] Modulus.disjoint_places_star Modulus.localInner_liftFn Space.dataInner_name

variable {E n m : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [Fintype m] {s t}
  [WeilData E] {S : Space E n s} (T : Space E m t) {w : FinPlace E}

omit [WeilData E] in
```
