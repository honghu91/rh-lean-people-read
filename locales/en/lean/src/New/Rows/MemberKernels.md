# Mathematical notes on `MemberKernels.lean`

Source file `src/New/Rows/MemberKernels.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Crude denominators and conjugate bounds for theta jets. For theta kernels between definite
> unitary groups given by jets of finite sums of translates of the standard theta function, one
> non-zero constant makes the values integral away from the denominators of the data and all
> conjugates obey a Cauchy-type bound, and this bounds lifts, crude rows and test forms. Algebraicity
> and integrality of jets of CM theta functions are known, and the crude clearing of denominators with
> a Cauchy bound on conjugates is a standard computation, up to the explicit constants. Related work:
> Bannai–Kobayashi, Algebraic theta functions and Eisenstein–Kronecker numbers, 2010; Kings–Sprang,
> Eisenstein–Kronecker classes and integrality of critical values, 2019; Katz, p-adic L-functions for
> CM fields, 1978.
> 
> Part of: Integral comparison forms seeing the twist through one number (see
> New.Rows.ComparisonForms).
> 
> This file: Cauchy-type bounds for all conjugates of theta jets and Schur jets. Regular parameters
> come from weights; bounds for rows and boxes. Integrality and conjugate bounds for theta kernels of
> definite pairs; rational automorphy law. Point forms with prescribed residue datum: pairing, and
> theta descent as a kernel. Kernel as a vector, the free level, and one class sum at that level.

## `FitsRanks.sum_diagramWeight_eq_boxes`

> If at every τ in Φ one has |n| ≤ |n'| and κ_τ(h) = 0 for |n| < h < |n'|, then ∑_τ
> ∑_{0≤i<|n|} ∑_{i<h<|n'|} κ_τ(h) equals the number of boxes ∑_τ ∑_{h<|n'|} h·κ_τ(h).

**Lemma**

For any parameter $n$, $n'$, $\Phi$, parameter $\kappa$, parameter of type $\mathord{\text{FitsRanks}}\left(n, n', \kappa\right)$ $h$, assuming $n$ is a finite type and $n'$ is a finite type and $\Phi$ is a finite type, $\sum_{x : \Phi \times \mathord{\text{Fin}}\left(\mathord{\text{card}}\left(n\right)\right)} \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n'\right), \kappa, \left(\mathord{\text{x.1}}, \mathord{\text{x.2}}\right)\right)$ equals $\mathord{\text{boxes}}\left(\kappa, \mathord{\text{card}}\left(n'\right)\right)$.

$$
\begin{gathered}
\forall\, n, n', \Phi,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(n'\right)\right],\; \left[\mathord{\text{Fintype}}\left(\Phi\right)\right],\; \kappa,\; h : \mathord{\text{FitsRanks}}\left(n, n', \kappa\right), \\
\sum_{x : \Phi \times \mathord{\text{Fin}}\left(\mathord{\text{card}}\left(n\right)\right)} \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n'\right), \kappa, \left(\mathord{\text{x.1}}, \mathord{\text{x.2}}\right)\right) = \mathord{\text{boxes}}\left(\kappa, \mathord{\text{card}}\left(n'\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ} [Fintype n] [Fintype n'] [Fintype Φ] {κ} (h :
  FitsRanks n n' κ) : ∑ x :
  Φ × Fin (card n), diagramWeight (rankAt n') κ (x.1, x.2) = boxes κ (card n')
```

## `Parameters.exists_algEquiv_norm_eq`

**Lemma**

For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, There exists parameter of type $\mathord{\text{Gal}}\left(\frac{\mathbb{C}}{\mathord{\text{P.K}}}\right)$ $\mathord{\text{σ'}}$ such that For any parameter $z$, $\left\lVert \sigma\left(z\right) \right\rVert$ equals $\left\lVert \mathord{\text{σ'}}\left(z\right) \right\rVert$.

$$
\begin{gathered}
\forall\, \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}, \\
\exists\, \mathord{\text{σ'}} : \mathord{\text{Gal}}\left(\frac{\mathbb{C}}{\mathord{\text{P.K}}}\right),\quad \forall\, z,\quad \left\lVert \sigma\left(z\right) \right\rVert = \left\lVert \mathord{\text{σ'}}\left(z\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma Parameters.exists_algEquiv_norm_eq (σ : ℂ ≃+* ℂ) : ∃ σ' : Gal(ℂ/P.K), ∀ z, ‖σ z‖ = ‖σ' z‖
```

## `Parameters.norm_jet_le_of_isAdmissibleComb`

> Crude bounds for σ-conjugates of jets of ω(g,h)f, g, h finite, f a combination of translated
> vacua of size B: at most B_L·A·e^w along Q if |σQ(z)| ≤ A·e^{w+LR} on balls of squared radius
> (2L+2)R·e^u, u = log(|σc|²/Ω); likewise an operator bound for `schurJet`.
> 
> Crude denominators and conjugate bounds for theta jets.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 47)**

```lean
lemma Parameters.norm_jet_le_of_isAdmissibleComb {s n n'} [Fintype n] [Fintype n'] {ea eb a b ψ ψ'}
  [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ'] {B f} (H :
  IsAdmissibleComb (finHeisOp _ · (intVacuum _)) .univ 0 0 True B f) {σ : ℂ ≃+* ℂ} {c}
  g h : let u := log (‖σ c‖ ^ 2 / P.bigOmega s)
  let M L w := B * exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)
  let F := jetSeries _ (c * P.jetScale s)
    (pairWeil (stdSpace (P.E s) n) (stdSpace _ n') a b ((1, g), 1, h) f)
  (∀ Q (L : ℕ) w {A}, 0 ≤ A → (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R → ‖σ (eval z Q)‖
    ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A) ∧ ∀ (L : ℕ+) {κ e}, IsLiftWeight n n' κ eb
    e → ∀ ξ, √(weylNormSq (σ ∘ (schurJet κ F *ᵥ ξ))) ≤ M L ((∑ τ, ∑ i ∈ Finset.range (card n),
    (diagramWeight (rankAt n') κ (τ, i) / L + log (diagramWeight (rankAt n') κ (τ, i)).factorial +
    diagramWeight (rankAt n') κ (τ, i) * u)) / 2) * √(weylNormSq (σ ∘ ξ)) := by
  obtain ⟨⟨r, hr, ⟨⟩⟩, υ, hA⟩ := H, P.exists_algEquiv_norm_eq σ
  intro u; refine .symm ⟨fun L _ _ U ξ ↦ sqrt_weylNormSq_le_of_dual _ fun y k ↦ ?_, ?H⟩
  choose ρ i j using by simpa using weylNormSq_schur_le U.1
  grw [dotProduct_schurJet_mulVec, ?H]; simp; introv m
  grw [eval_schurCoeffPoly U, k, funext (f := σ ∘ _) (σ.toRingHom.map_mulVec _ _), ← schur_map U.1,
    j, sqrt_mul (by positivity), pow_le_exp_log_factorial_add _ _ (u + (↑L)⁻¹)]
  simp [← exp_sum, ← exp_half, sum_prod_type, ← sum_div, ↓← sum_mul] at *
  grw (transparency := default) [mul_comm, exp_add, ← add_one_le_exp _⁻¹, i, m]; congr! 2; field
  simp_intro Q L w A hY H [↓hA, -card_prod, Finsupp.sum, ω_ϱ, mulVec_finVec, finHeisOp, smul_smul,
    ↓pairWeil_apply, AutChar.HasWeight.norm_map_eq_one, funext_iff]
  choose t _ _ Λ _ _ l₁ _ l₃ _ using
    exists_semilinear_isJetConjugate ((stdSpace (P.E s) n).hom (stdSpace _ n')) disjoint_bot_left υ
  grw [← hr.3 ⟨⟩ υ, Finsupp.sum, sum_mul, sum_mul, norm_sum_le, add_right_comm]; gcongr
  erw [G.onHom_fin, norm_mul, (?_ : Q.bind₁ _ = bind₁ _ (Q.aeval (c • X))),
    ← jet_jetSeries_eq_theta, map_jet
    υ.toRingHom, l₁, jet_rename (Equiv.prodCongr _ 1).toEmbedding ((renameEquiv ..).right_inv _),
    jet_jetSeries_eq_theta, theta_integrated, integral_smul_measure, exp_add, exp_nat_mul]
  grw [norm_smul, norm_integral_le_of_norm_le
    (.const_mul (.of_integral_ne_zero ((HasGaussianIntegral.integral_exp_eq (t :=
    (2 * L + 2)⁻¹) (by bound)).trans_ne (by positivity))) (A * exp _)) (.of_forall fun y ↦ ?_)]
  simp (disch := positivity) [↓HasGaussianIntegral.integral_exp_eq, -card_prod, mul_pow,
    field, stdLattice.semichar, ↓integral_const_mul, exp_log]
  grw [polyVector_apply, norm_mul₃_le, l₃, (H (c • υ.symm ∘ (t • star y) ∘ (placePerm ..).prodCongr
    1) ((∑ i, ‖y i‖ ^ 2) / (2 * L + 2)) (by grw [← le_exp_log]; simp [mul_pow, ← mul_sum, field, *,
    -Equiv.prodCongr_apply, Equiv.sum_comp _ (‖y ·‖ ^ 2)])).trans_eq' (congrArg _ ?_)]
  simp [realVac, star_dot_self_eq_sum, mul_assoc, sq, ← exp_add]; congr! 2; field
  any_goals rw [Q.as_sum]; simp [monomial_eq, ← C_mul', mul_assoc, holCoord_eq]
  repeat apply_rules [rho_finVec_mem_finitePart, omega_mem_finitePart, Submodule.smul_mem,
    vacElem_mem_finitePart]
```

## `boxes_le_of_isHCParam`

**Lemma**

For any parameter of type $N \to \mathbb{Z}$ $e$, parameter of type $N \to L \to \mathbb{Z}$ $l$, parameter $\kappa$, parameter of type $\mathord{\text{IsHCParam}}\left(\kappa, e, l\right)$ $h$, natural number $\beta$, assuming an instance of $\mathord{\text{Nonempty}}\left(L\right)$ is available and For any parameter $w$, $i$, $\left\lvert l\left(w, i\right) \right\rvert$ is less than or equal to $\beta$ (denoted by $\mathord{\text{hβ}}$), $\mathord{\text{boxes}}\left(\kappa, \mathord{\text{card}}\left(L\right)\right)$ is less than or equal to $\mathord{\text{card}}\left(N\right) \cdot \mathord{\text{card}}\left(L\right) \cdot \beta$ and (For any parameter $w$, $e\left(w\right).\mathord{\text{natAbs}}$ is less than or equal to $\beta$).

$$
\begin{gathered}
\forall\, e : N \to \mathbb{Z},\; l : N \to L \to \mathbb{Z},\; \kappa,\; \left[\mathord{\text{Nonempty}}\left(L\right)\right],\; h : \mathord{\text{IsHCParam}}\left(\kappa, e, l\right),\; \beta\in \mathbb{N},\; \mathord{\text{hβ}} : \forall\, w, i,\quad \left\lvert l\left(w, i\right) \right\rvert \le \beta, \\
\mathord{\text{boxes}}\left(\kappa, \mathord{\text{card}}\left(L\right)\right) \le \mathord{\text{card}}\left(N\right) \cdot \mathord{\text{card}}\left(L\right) \cdot \beta \land \left(\forall\, w,\quad e\left(w\right).\mathord{\text{natAbs}} \le \beta\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma boxes_le_of_isHCParam {e : N → ℤ} {l : N → L → ℤ} {κ} [Nonempty L] (h :
  IsHCParam κ e l) {β : ℕ} (hβ : ∀ w i, |l w i| ≤ β) : boxes κ (card L) ≤ card N * card L * β ∧ ∀ w,
  (e w).natAbs ≤ β
```

## `exists_isHCParam_of_le`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 98)**

```lean
lemma exists_isHCParam_of_le {Φ n : Type} [Fintype Φ] [Fintype n] {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e :
  Φ → ℤ} {c : ℝ} {l : Φ → n → ℤ} (hc : ∀ w, (toHCParam s (l w)).HasGap c) (hg : ∀ w i, e w ≤
  l w i / 2 + card n /
  2) : ∃ f, IsHCParam f (fun w ↦ e w + f w (card n)) l ∧ ∀ᵉ (w) (k > card n), f w k = κ w k := by
  choose! f _ p _ using fun w ↦ (induction_on_min_value (l w) · (by aesop) fun a S _ _ ih g f
    _ ↦ (ih (l w a / 2 + 1) (Function.update f (#S + 1) (l w a / 2 - g).toNat) (by grind)).imp
    (by simp; grind [Ioc_self, sum_Ioc_succ_top]) : ∀ S g f, (∀ i ∈ S, g ≤ l .. / 2) → ∃ κ,
    (∀ k > #S, κ k = f k) ∧ ∀ i ∈ S, ∃ p < #S, l .. / 2 + p + 1 = g +
    ↑(#S + (Ioc p #S).sum κ)) univ (e w - card n / 2) (κ w) (by grind)
  use f, fun w ↦ ⟨?_, (⟨p w ·, ?_⟩)⟩ <;> grind [Ioo_insert_right]
```

## `exists_isHCParam_of_hasGap`

> If every l_w satisfies `HasGap` (in particular has distinct entries ≡ n − 1 mod 2), then l
> is twice the Harish-Chandra parameter of some weight (κ,e).

**Lemma**

For any parameter of type $L \to \mathord{\text{ℤˣ}}$ $s$, real number $c$, parameter of type $N \to L \to \mathbb{Z}$ $l$, parameter of type $\forall\, w,\quad \mathord{\text{toHCParam}}\left(s, l\left(w\right)\right).\mathord{\text{HasGap}}\left(c\right)$ $\mathord{\text{hc}}$, There exists parameter $\kappa$, $e$ such that $\mathord{\text{IsHCParam}}\left(\kappa, e, l\right)$ holds.

$$
\begin{gathered}
\forall\, s : L \to \mathord{\text{ℤˣ}},\; c\in \mathbb{R},\; l : N \to L \to \mathbb{Z},\; \mathord{\text{hc}} : \forall\, w,\quad \mathord{\text{toHCParam}}\left(s, l\left(w\right)\right).\mathord{\text{HasGap}}\left(c\right), \\
\exists\, \kappa, e,\quad \mathord{\text{IsHCParam}}\left(\kappa, e, l\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma exists_isHCParam_of_hasGap {s : L → ℤˣ} {c : ℝ} {l : N → L → ℤ} (hc : ∀ w,
  (toHCParam s (l w)).HasGap c) :
  ∃ κ e, IsHCParam κ e l
```

## `modKernel_embFin_mul`

> For characters a, b of weights e, e′ and rational γ ∈ U(I_L), γ′ ∈ U(I_N), left translating
> the finite arguments of the theta kernel by γ, γ′ multiplies it by ∏_τ Φ_τ(det
> γ′)^{−e_τ}Φ_τ(det γ)^{e′_τ} and substitutes (γ′⁻¹, γ) into the polynomial Q.

**Lemma**

For any parameter $a$, $b$, $e$, $e'$, $\psi$, $\mathord{\text{ψ'}}$, parameter of type $\mathord{\text{a.HasWeight}}\left(e, \psi\right)$ $\mathord{\text{ha}}$, parameter of type $\mathord{\text{b.HasWeight}}\left(e', \mathord{\text{ψ'}}\right)$ $\mathord{\text{hb}}$, parameter $\mathord{\text{𝔪}}$, $\Psi$, $Q$, $\gamma$, $\mathord{\text{γ'}}$, $g$, $h$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{modKernelI}}\left(\mathord{\text{stdSpace}}\,\ldots, a, b, \mathord{\text{𝔪}}, \Psi, Q, \left(1, \mathord{\text{stdSpace}}\left(E, L\right).\mathord{\text{embFin}}\left(\gamma\right) \cdot g\right), \mathord{\text{stdSpace}}\left(E, N\right).\mathord{\text{embFin}}\left(\mathord{\text{γ'}}\right) \cdot h\right)$ equals $\left(\prod_{\tau} \Phi\left(\tau, \mathord{\text{γ'.1.1.det}}\right)^{-e\left(\tau\right)} \cdot \Phi\left(\tau, \mathord{\text{γ.1.1.det}}\right)^{e'\left(\tau\right)}\right) \cdot \mathord{\text{modKernelI}}\left(\mathord{\text{stdSpace}}\,\ldots, a, b, \mathord{\text{𝔪}}, \Psi, \left(\mathord{\text{twoSidedSubst}}\left(\left(\mathord{\text{γ'}}^{-1}.1.1.\mathord{\text{map}} \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right), \left(\mathord{\text{γ.1.1.map}} \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right), Q\right)\right), \left(1, g\right), h\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; a, b, e, e', \psi, \mathord{\text{ψ'}},\; \mathord{\text{ha}} : \mathord{\text{a.HasWeight}}\left(e, \psi\right),\; \mathord{\text{hb}} : \mathord{\text{b.HasWeight}}\left(e', \mathord{\text{ψ'}}\right),\; \mathord{\text{𝔪}}, \Psi, Q, \gamma, \mathord{\text{γ'}}, g, h, \\
\mathord{\text{modKernelI}}\left(\mathord{\text{stdSpace}}\,\ldots, a, b, \mathord{\text{𝔪}}, \Psi, Q, \left(1, \mathord{\text{stdSpace}}\left(E, L\right).\mathord{\text{embFin}}\left(\gamma\right) \cdot g\right), \mathord{\text{stdSpace}}\left(E, N\right).\mathord{\text{embFin}}\left(\mathord{\text{γ'}}\right) \cdot h\right) = \left(\prod_{\tau} \Phi\left(\tau, \mathord{\text{γ'.1.1.det}}\right)^{-e\left(\tau\right)} \cdot \Phi\left(\tau, \mathord{\text{γ.1.1.det}}\right)^{e'\left(\tau\right)}\right) \cdot \mathord{\text{modKernelI}}\left(\mathord{\text{stdSpace}}\,\ldots, a, b, \mathord{\text{𝔪}}, \Psi, \left(\mathord{\text{twoSidedSubst}}\left(\left(\mathord{\text{γ'}}^{-1}.1.1.\mathord{\text{map}} \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right), \left(\mathord{\text{γ.1.1.map}} \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right), Q\right)\right), \left(1, g\right), h\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma modKernel_embFin_mul [WeilData E]
    {a b e e' ψ ψ'} (ha : a.HasWeight e ψ) (hb : b.HasWeight e' ψ') 𝔪 Ψ Q γ
  γ' g h : modKernelI (stdSpace ..) a b 𝔪 Ψ Q (1, (stdSpace E L).embFin γ * g)
  ((stdSpace E N).embFin γ' * h) = (∏ τ, Φ τ γ'.1.1.det ^ (-e τ) * Φ τ γ.1.1.det ^ e' τ) *
  modKernelI (stdSpace ..) a b 𝔪 Ψ (twoSidedSubst (γ'⁻¹.1.1.map <| Φ ·) (γ.1.1.map <| Φ ·) Q) (1, g)
  h
```

## `sum_mem_integralAbove`

**Lemma**

For any parameter $\gamma$, $g$, parameter $p$, $\mathord{\text{γ'}}$, $g'$, assuming $\mathord{\text{stdSpace}}\left(E, L\right).\mathord{\text{embFin}}\left(\gamma\right) \cdot g$ belongs to $\mathord{\text{integralAbove}}\left(L, p\right)$ (denoted by $h$) and $\mathord{\text{stdEmbFin}}\left(\mathord{\text{γ'}}\right) \cdot g'$ belongs to $\mathord{\text{integralAbove}}\left(N, p\right)$ (denoted by $h'$), $\mathord{\text{stdEmbFin}}\left(\mathord{\text{U.blockSumOne}}\left(\left(\gamma, \mathord{\text{γ'}}\right)\right)\right) \cdot \mathord{\text{U.blockSumOne}}\left(\left(g, g'\right)\right)$ belongs to $\mathord{\text{integralAbove}}\left(\mathord{\text{\_}}, p\right)$.

$$
\begin{gathered}
\forall\, \gamma, g,\; p, \mathord{\text{γ'}}, g',\; h : \mathord{\text{stdSpace}}\left(E, L\right).\mathord{\text{embFin}}\left(\gamma\right) \cdot g \in \mathord{\text{integralAbove}}\left(L, p\right),\; h' : \mathord{\text{stdEmbFin}}\left(\mathord{\text{γ'}}\right) \cdot g' \in \mathord{\text{integralAbove}}\left(N, p\right), \\
\mathord{\text{stdEmbFin}}\left(\mathord{\text{U.blockSumOne}}\left(\left(\gamma, \mathord{\text{γ'}}\right)\right)\right) \cdot \mathord{\text{U.blockSumOne}}\left(\left(g, g'\right)\right) \in \mathord{\text{integralAbove}}\left(\mathord{\text{\_}}, p\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma sum_mem_integralAbove γ g {p γ' g'} (h : (stdSpace E L).embFin γ * g ∈ integralAbove L p)
  (h' : stdEmbFin γ' * g' ∈ integralAbove N p) : stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne
  (g, g') ∈ integralAbove _ p
```

## `exists_modKernel_integral_bound`

> For each d some c ≠ 0 serves all kernels θ of definite pairs with Q homogeneous of degree d, qg²
> ∈ 𝔪, Ψ integral off q: c·θ is p-integral for p ∤ q, Q and points integral at p; for q = 1, ranks ≤
> 40k, d ≤ g, |σ(c·θ)| ≤ exp(x₁)MB if M bounds all conjugates of Ψ and B bounds σQ on entries ≤ g⁴.
> 
> Crude denominators and conjugate bounds for theta jets.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 143)**

```lean
lemma exists_modKernel_integral_bound {P} (D : Data P) d : ∃ c ≠ 0, ∀ {a b ea eb ψ ψ'} 𝔪 q Ψ,
  a.HasWeight ea ψ → b.HasWeight eb ψ' → ↑(q * D.gProd ^ 2) ∈ 𝔪.ideal →
  (∀ x, Ψ x ∈ integralAway q) → ∀ Q g h, (∀ c ≠ (0 : ℂ), Q.aeval (c • X ·) = c ^ d • Q) →
  let v := c * modKernelI (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h; (∀ p [Fact p.Prime] [PadicPlace p],
  p.Coprime q → g ∈ integralAbove L p → h ∈ integralAbove N p → Q ∈ (MvPolynomial.map
  embValRing.subtype).range → ‖ιₚ v‖ ≤ 1) ∧ (card L ≤ 40 * D.k → card N ≤ 40 * D.k → d ≤ D.gProd →
  q = 1 → ∀ (σ : ℂ ≃+* ℂ) (M : ℕ) B, (∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) → (∀ z, (∀ i, ‖σ (z i)‖ ≤
  D.gProd ^ 4) → ‖σ (Q.eval z)‖ ≤ B) → ‖σ v‖ ≤ exp D.x₁ * M * B) := by
  repeat constructor
  swap; introv ha hb hk hΨ hQ v; rw [← (?_ : _ = v)]
  use fun p _ _ hp hg hh ⟨_, k⟩ ↦ norm_jet_jetSeries_le_one ?_
    (pairWeil_mem_standardData ha hb (smul_vacuumDatum_mem_standardData hk hΨ hp) hg hh) k
  rintro l n hd rfl σ M B hM hB; have := (norm_nonneg _).trans (hB 0 (by simp))
  grw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul,
    (P.norm_jet_le_of_isAdmissibleComb (isAdmissibleComb_vacuumDatum M
    hM) g h).1 Q d 0 this fun z R e ↦ by simpa [exp_nat_mul, field, mul_comm B, ↓hQ] using (
    comp_aeval_apply (σ.symm (exp R)⁻¹ • X ·) (aeval z) Q ▸ hB _ fun i ↦ le_of_sq_le_sq (by
      simp [field]; grw [(single_le_sum (by simp) (mem_univ i)).trans e, mul_comm]; gcongr
      nlinarith [add_one_le_exp R]; grw [hd]
      simpa [exp_log_eq_abs, bigOmega_pos.ne', ne] using D.le_of_hasLogBound) (by simp) :)]
  simp [mul_right_comm _ (M : ℝ), ← mul_assoc]
  grw [@card_eq_nat_card 𝔪.ResRing, 𝔪.card_resRing_le hk one_le, ← le_exp_of_log_le]
  simp [ne, log_mul]; norm_cast; grw [le_abs_self P.c, hd, l, n]; use D.le_of_hasLogBound
  swap; simp [↓hQ, ne, ← pairWeil_integrated_fin, ← mul_assoc]; rfl
  all_goals simp [ne]
```

## `exists_reduceAt_mul_incl_eq`

**Lemma**

There exists parameter $k$ such that $\uparrow k$ belongs to $\mathord{\text{Gf.supportedOn}}\left(n, \mathord{\text{O.places}}\right)$ and ((For any parameter $i$, $\mathord{\text{Kf.reduceAt}}\left(\mathord{\text{\_}}, k\right).1 \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right)$ equals $Y\left(i\right)$) and (For any parameter $i$, $\mathord{\text{Kf.reduceAt}}\left(\mathord{\text{O.placeAt}}\left(\mathord{\text{.inr}}\left(i\right)\right), k\right).1\left(\mathord{\text{ᵀ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, e\right)$ equals $\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right)$)).

$$
\exists\, k,\quad \uparrow k \in \mathord{\text{Gf.supportedOn}}\left(n, \mathord{\text{O.places}}\right) \land \left(\forall\, i,\quad \mathord{\text{Kf.reduceAt}}\left(\mathord{\text{\_}}, k\right).1 \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right) = Y\left(i\right)\right) \land \left(\forall\, i,\quad \mathord{\text{Kf.reduceAt}}\left(\mathord{\text{O.placeAt}}\left(\mathord{\text{.inr}}\left(i\right)\right), k\right).1\left(\mathord{\text{ᵀ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, e\right) = \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right)\right)
$$

**Lean declaration (line 172)**

```lean
lemma exists_reduceAt_mul_incl_eq : ∃ k, ↑k ∈ Gf.supportedOn n O.places ∧
  (∀ i, (Kf.reduceAt _ k).1 * inclMatrix _ O.incl = Y i) ∧ ∀ i,
  (Kf.reduceAt (O.placeAt (.inr i)) k).1ᵀ * inclMatrix _ e = inclMatrix _ O.incl
```

## `pointForm`

> The point form: v ↦ `deltaForm` of v at hk, for a chosen k in K₀ with columns `O.incl` equal to
> Y at M and rows e equal to the rows `O.incl` of 1 at Q.

**Definition**

define $\mathord{\text{pointForm}}$ as $\mathord{\text{deltaForm}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, h \cdot \mathord{\text{exists\_reduceAt\_mul\_incl\_eq}}\left(\mathord{\text{hY}}, e\right).\mathord{\text{choose}}\right)$ with values of type $\left(\mathord{\text{WeylIndex}}\left(n, \mathord{\text{O.κ}}\right) \to \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{O.FormV}}$.

$$
\mathord{\text{pointForm}} = \mathord{\text{deltaForm}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, h \cdot \mathord{\text{exists\_reduceAt\_mul\_incl\_eq}}\left(\mathord{\text{hY}}, e\right).\mathord{\text{choose}}\right)
$$

**Lean declaration (line 183)**

```lean
noncomputable def pointForm : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm _ _ _ (h * (exists_reduceAt_mul_incl_eq hY e).choose)
```

## `inner_pointForm`

**Lemma**

For any parameter $\varphi$, $v$, $\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{pointForm}}\left(h, \mathord{\text{hY}}, e, v\right), \varphi\right)$ equals $\mathord{\text{gramForm}}\left(v, \varphi\left(h \cdot \mathord{\text{exists\_reduceAt\_mul\_incl\_eq}}\left(\mathord{\text{hY}}, e\right).\mathord{\text{choose}}\right)\right)$.

$$
\begin{gathered}
\forall\, \varphi, v, \\
\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{pointForm}}\left(h, \mathord{\text{hY}}, e, v\right), \varphi\right) = \mathord{\text{gramForm}}\left(v, \varphi\left(h \cdot \mathord{\text{exists\_reduceAt\_mul\_incl\_eq}}\left(\mathord{\text{hY}}, e\right).\mathord{\text{choose}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 186)**

```lean
lemma inner_pointForm φ v : inner ℂ (pointForm h hY e v) φ =
  gramForm v (φ (h * (exists_reduceAt_mul_incl_eq hY e).choose))
```

## `theta_pointForm`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 194)**

```lean
lemma theta_pointForm [WeilData E]
    v g : O.θ (pointForm h hY e v) g = conj (modKernel O.W (stdSpace ..) O.a O.b
  (O.levelModulus 2) (fun T ↦ if ∀ i, T.map (levelResidueAt _) = Y i then ∏ i,
  O.ψ _ ((T.map (levelResidueAt (.inr i))).submatrix e _root_.id).det else 0)
  (O.harmonicPoly (star v)) g h) := (classSum_deltaForm (O.conjKernel g · |>.toAddMonoidHom)
  (O.conjKernel_equivariant · · ..)).trans ((congrArg star (modKernel_mul_Kf_right ..)).trans (by
  have ⟨s, t⟩ := (exists_reduceAt_mul_incl_eq hY e).choose_spec.2
  set A := Exists.choose _; simp [← map_inv]
  simp [AuxPair.resDetDatum, s, ← inclMatrix_transpose_mul, ← t,
    inv_mul_eq_iff_eq_mul_of_invertible]))
```

## `kernelVector`

> The vector whose i-th coordinate is the conjugate theta kernel of (W, I_m) at (g, h), with
> datum Ψ modulo 𝔪 and basis polynomial i of weight κ in the negative letters.

**Definition**

Given parameter $\mathord{\text{𝔪}}$, $\Psi$, $\kappa$, $g$, $h$, parameter of type $\mathord{\text{WeylIndex}}\left(m, \kappa\right)$ $i$, define $\mathord{\text{kernelVector}}\left(\mathord{\text{𝔪}}, \Psi, \kappa, g, h, i\right)$ as $\mathord{\text{star}}\left(\mathord{\text{modKernelI}}\left(\mathord{\text{O'.W}}, \mathord{\text{O'.a}}, b, \mathord{\text{𝔪}}, \Psi, \mathord{\text{fockLetters}}\left(\mathord{\text{O'.signs}}, \mathord{\text{O'.ord}}, -1, \mathord{\text{nablaBasis}}\left(\mathbb{C}, \mathord{\text{\_}}, \kappa, i\right)\right), g, h\right)\right)$.

$$
\mathord{\text{kernelVector}}\left(\mathord{\text{𝔪}}, \Psi, \kappa, g, h, i\right) = \mathord{\text{star}}\left(\mathord{\text{modKernelI}}\left(\mathord{\text{O'.W}}, \mathord{\text{O'.a}}, b, \mathord{\text{𝔪}}, \Psi, \mathord{\text{fockLetters}}\left(\mathord{\text{O'.signs}}, \mathord{\text{O'.ord}}, -1, \mathord{\text{nablaBasis}}\left(\mathbb{C}, \mathord{\text{\_}}, \kappa, i\right)\right), g, h\right)\right)
$$

**Lean declaration (line 207)**

```lean
noncomputable def kernelVector 𝔪 Ψ κ g h (i : WeylIndex m κ) := star
    (modKernelI O'.W O'.a b 𝔪 Ψ (fockLetters O'.signs O'.ord (-1) (nablaBasis ℂ _ κ i)) g h)
```

## `rowFixingLevel`

> The subgroup of K₀ of points whose reduction mod M²Q has the columns of 1 off e and whose
> reduction A mod M² satisfies wA = w.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 212)**

```lean
noncomputable abbrev rowFixingLevel {E r m} [Field E] [CMType E] [Fintype r] [Fintype m] {c} (S :
  LevelPlaces E) (w : Matrix c m _) (e : r ↪ m) :=
  (S.levelModulus 2).levelOfSubgroup (rowStabilizer reduceToR₀ w e)
```

## `cosetKernelSum`

> The class sum, at level `rowFixingLevel`, over h of the theta kernel of (W, I_m) at (g, h) with
> datum `columnDatum` and the polynomial of y(h) in the positive letters.

**Definition**

Given parameter $c$, parameter of type $\mathord{\text{Matrix}}\left(c, m, \mathord{\text{O'.chosenModulusSq.ResRing}}\right)$ $w$, parameter $e$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{WeylIndex}}\left(m, \mathord{\text{O'.colsPlus}}\right) \to \mathbb{C}$ $y$, parameter $g$, define $\mathord{\text{cosetKernelSum}}\left(c, w, e, y, g\right)$ as $\mathord{\text{stdClassSum}}\left(\mathord{\text{rowFixingLevel}}\left(\mathord{\text{\_}}, w, e\right), h \mapsto \mathord{\text{modKernelI}}\left(\mathord{\text{O'.W}}, \mathord{\text{O'.a}}, b, \mathord{\text{\_}}, \mathord{\text{columnDatum}}\left(\mathord{\text{Modulus.charOfTamePart}}\left(\mathord{\text{\_}}, \mathord{\text{O'.ψ}}\right), \mathord{\text{reduceToR₀}}, w, e\right), \mathord{\text{letterPoly}}\left(\mathord{\text{O'.signs}}, \mathord{\text{O'.ord}}, 1, \mathord{\text{\_}}, y\left(h\right)\right), g, h\right)\right)$.

$$
\mathord{\text{cosetKernelSum}}\left(c, w, e, y, g\right) = \mathord{\text{stdClassSum}}\left(\mathord{\text{rowFixingLevel}}\left(\mathord{\text{\_}}, w, e\right), h \mapsto \mathord{\text{modKernelI}}\left(\mathord{\text{O'.W}}, \mathord{\text{O'.a}}, b, \mathord{\text{\_}}, \mathord{\text{columnDatum}}\left(\mathord{\text{Modulus.charOfTamePart}}\left(\mathord{\text{\_}}, \mathord{\text{O'.ψ}}\right), \mathord{\text{reduceToR₀}}, w, e\right), \mathord{\text{letterPoly}}\left(\mathord{\text{O'.signs}}, \mathord{\text{O'.ord}}, 1, \mathord{\text{\_}}, y\left(h\right)\right), g, h\right)\right)
$$

**Lean declaration (line 218)**

```lean
noncomputable def cosetKernelSum {c} (w : Matrix c m O'.chosenModulusSq.ResRing) e (y : _ →
  WeylIndex m O'.colsPlus → ℂ) g := stdClassSum (rowFixingLevel _ w
  e) fun h ↦ modKernelI O'.W O'.a b _ (columnDatum (Modulus.charOfTamePart _ O'.ψ) reduceToR₀ w e)
  (letterPoly O'.signs O'.ord 1 _ (y h)) g h
```

## Lean context

```lean
open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space

variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)

attribute [local grind] HasGap hcParameter diagramWeight_apply

variable {E : Type} {r n} [Field E] [CMType E] [Fintype r]
  [Fintype n] {O : AuxPair E r n} (h : Gf E n) {Y : ∀ i,
  Matrix n r (ResField (O.placeAt (.inl i)))} (hY : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
  (L N : Type) [Fintype L] [Fintype N] {E' r' n'} {m : Type} [Field E'] [CMType E'] [Fintype r']
  [Fintype n'] [Fintype m] [WeilData E'] (O' : AuxPair E' r' n') (b)

attribute [-simp] Sum.elim_inl Sum.elim_inr

include hY in

set_option backward.isDefEq.respectTransparency false in
```
