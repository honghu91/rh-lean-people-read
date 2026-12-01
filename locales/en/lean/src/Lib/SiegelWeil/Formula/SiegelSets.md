# Mathematical notes on `SiegelSets.lean`

Source file `src/Lib/SiegelWeil/Formula/SiegelSets.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Siegel–Weil formula in the convergent range (known result; see
> Lib.SiegelWeil.Formula.SiegelWeilFormula).
> 
> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
> (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: Invariant functional small against the positive Eisenstein series vanishes, by one Hecke
> operator. Normal form, Siegel sets and uniform convergence of the Siegel Eisenstein series.

## `eq_zero_of_le_tsum_zeroTerm`

> Let S ≠ 0 be split, rk T > rk S, ∑_L|ev_L f| finite for each f (L Lagrangian). A continuous
> U(T)(𝔸)-invariant functional ℓ vanishes if, for each f, |ℓ(ω(g)f)| − ∑_L|ev_L ω(g)vac| is
> bounded above for g in U(S)(𝔸).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 19)**

```lean
lemma eq_zero_of_le_tsum_zeroTerm {E n m p} [Field E] [CMType E] {s t} [WeilData E] [Fintype n]
  [Fintype m] {S : Space E n s} {T : Space E m t} [Fintype p] [Nonempty n] (D : CompleteSplitting S
  p) (hm : 2 * card p < card m) {ℓ : _ →L[ℂ] ℂ} (hℓ : ∀ h f, ℓ (splitWeil S T (1, h) f) = ℓ f) (hs :
  ∀ f, Summable (‖Lagrangian.zeroTerm (S := S) T · f‖)) (hB : ∀ f,
  BddAbove (.range fun g ↦ ‖ℓ (splitWeil S T (g, 1) f)‖ - ∑' L, ‖Lagrangian.zeroTerm T L (splitWeil
  S T (g, 1) (vacElem _))‖)) {f} : ℓ f = 0 := ext_integrated _ (projOn_empty ..) fun P z _ ↦ by
  obtain ⟨⟨k, k0, hk⟩, hs, w, hw, hf⟩ := lt_iff_exists_add.1 hm, (hs · |>.hasSum.mul_left),
    ((frequently_prime_q.mono fun _ ↦ isSplit_of_q_prime).and_eventually (.all fun i ↦
    (z i).2.and (star_injective.tendsto_cofinite.eventually (z i).2))).exists
  have K {f} hf {ℓ : _ →L[ℂ] ℂ} (hℓ : ∀ h f, ℓ (splitWeil S T (1, h) f) = ℓ f) := by
    choose h _ H using hecke_transfer_of_equivariant (f :=
      f) (by simpa [D.card_eq]) ((hasWeight_upsilonU1_pow (card n / 2)).charUnramifiedAt rfl rfl)
      (HasWeight.one.charUnramifiedAt rfl rfl) hw hf (.pi fun g ↦
      (ℓ ∘L splitWeil S T (g, 1)).1) (finRightRep ..) 1 fun x h ↦
      funext fun g ↦ .trans (by simp [splitWeil, rep_apply_apply]) (hℓ h _)
    simpa [(isSphericalWith_trivialHecke ..).2, ↓heckePolyOp_eq_sum hw h, frobValue,
      AutChar.spaceChar, ← pow_mul, atUnif, finPart,
      D.card_eq, mul_sum, ← mul_assoc, -Prod.forall, -map_inv] using (congr(‖$(H (-1)) ·‖))
  refine by_contra fun c ↦ (congr(‖$((hℓ ..).trans ((ℓ.map_smul ..).trans (div_mul_cancel₀ _
    c)))‖).trans_gt (NormedField.exists_lt_norm ..).choose_spec).not_ge (sub_nonpos.1
    (maximum_principle (hB _) _ _ ?_ (fun g ↦ (by simpa only [mul_sub, sum_sub_distrib] using id :
    _ → _) (sub_le_sub ((K (by rw [map_smul, projOn_integrated, projOn_finHeisOp, boxIndicator,
    ite_eq_left] <;> simp [mem_integralBox, idem_mul_mem_Ô, star_eq_iff_star_eq]; simpa
      using! hf) hℓ
    g).trans_le (norm_sum_le_of_le _ fun _ _ ↦ norm_mul_le ..)) (hasSum_le (fun L ↦ (K (by simp)
    (by simp [Lagrangian.zeroTerm, mixedValue_splitWeil]) g).trans_ge ?_) (hasSum_sum fun _ _ ↦
    hs ..) (hs ..)))) _))
  · have h : 1 < √w.q := by simp [lt_sqrt]
    have := q_binomial_submodule n (ResField w) ⊤ (-√w.q ^ k)
    simp [heckePolyCoeff, w.q_eq_sqrt_sq, -mul_self_sqrt, sq, pow_add, ← div_div, ← div_pow, *,
      D.card_eq, mul_assoc, ← mul_sum, card_ResField] at this ⊢
    norm_cast at *
    simp (disch := positivity) only [*, norm_of_nonneg, two_mul, add_right_comm,
      prod_range_add, ← prod_mul_distrib, mul_comm _ ((range k).prod _), mul_assoc]
    apply mul_lt_mul' (by congr!; ring) (prod_lt_prod_of_nonempty₀ _ (fun j _ ↦ by
      linear_combination _ ^ (2 * j) * mul_add_mul_lt_mul_add_mul (pow_lt_pow_right₀ h k0)
        (hk ▸ one_lt_pow₀ h hm.ne_bot)) ⟨0, by simpa using card_pos.trans_eq D.card_eq⟩)
      <;> intros <;> positivity
  simp [↓fun u ↦ (by rewrite [← Prod.mk_one_mul_mk_one, pairWeil_apply, G.onHom.map_mul,
    ← rep_apply_apply, ← projOn_vacElem (S := {w}), ← name_boxIndicator, show G.onHom (_, 1) =
    _ from onHom_fin .., ω_name_on, map_smul, map_smul, map_smul, ← mul_inv_cancel_left _ (G.onHom
    (g, _)), ← rep_apply_apply] <;> (try erw [RingHom.map_mul, ← Circle.coe_inv_eq_conj, (omega_name
    ..).2, (θ _).comp_apply, sourceTerm_zero, ← mixedTerm_zero, ← mulVec_zero (1 : GL _ _).1⁻¹ᴴ,
    ← finVec_zero, (exists_isAdapted_and_frame_eq ..).choose_spec.1.omega_name_of_isMixedLaw
    isMixedLaw_mixedTerm _ _ _ ((IsSchwartzBruhat.comp_mulVec _).comp_mulVec _),
    (name ..).pi_apply_eq_sum_univ, sum_unique, sliceDatum,
    eq_coe_norm_of_nonneg (MeasureTheory.integral_nonneg _)]) <;> simp [*, ite_nonneg, Pi.le_def] :
    L.zeroTerm T (splitWeil S T (g * (1, atSplit hw u), 1) (vacElem _)) = _), ← coe_singleton,
    detOn_eq_prod, (charUnramifiedAt_upsilon _).apply_locFullIdele, (basicCosetRep_spec _).1.2,
    mul_pow, mul_assoc, ← mul_sum, atUnif, finPart, div_pow, det_kronecker', _root_.zpow_mul]
  field_simp; simp [← sum_mul, mul_div_right_comm]; norm_cast
  gcongr; rw [mul_comm]; apply le_norm_self
```

## `radicalElt_eq_conj_levi`

**Lemma**

For any parameter $a$, $b$, $\mathord{\text{P.radicalElt}}\left(0, \mathord{\text{a.1}} \cdot \left(b \cdot \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right)\right)\right)$ equals $\mathord{\text{MulAut.conj}}\left(\mathord{\text{P.levi}}\left(\left(a, 1\right)\right), \mathord{\text{P.radicalElt}}\left(0, b\right)\right)$.

$$
\begin{gathered}
\forall\, a, b, \\
\mathord{\text{P.radicalElt}}\left(0, \mathord{\text{a.1}} \cdot \left(b \cdot \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right)\right)\right) = \mathord{\text{MulAut.conj}}\left(\mathord{\text{P.levi}}\left(\left(a, 1\right)\right), \mathord{\text{P.radicalElt}}\left(0, b\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
@[local simp] lemma radicalElt_eq_conj_levi a b : P.radicalElt 0 (a.1 * (b * a.1ᴴ)) =
    MulAut.conj (P.levi (a, 1)) (P.radicalElt 0 b)
```

## `exists_compact_parabolic_normal_form`

**Lemma**

There exists parameter $\Omega$ such that $\mathord{\text{IsCompact}}\left(\Omega\right)$ holds and (For any parameter $g$, $\gamma$, There exists parameter $\delta$, $x$, $y$, $\nu$ such that $\left(\nu, \mathord{\text{P.levi}}\left(\left(\mathord{\text{dyadicDiag}}\left(x\right), 1\right)\right) \cdot \mathord{\text{radicalElt}}\left(P, 0, \nu\right)^{-1} \cdot \mathord{\text{S.ratEmbed}}\left(\delta^{-1}\right) \cdot g\right)$ belongs to $\Omega$ and $\mathord{\text{P.ActsOnFrame}}\left(\mathord{\text{S.ratEmbed}}\left(\delta^{-1} \cdot \gamma\right), \left(y : \mathord{\text{GL}}\left(p, E\right)\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right).1\right)$ holds).

$$
\exists\, \Omega,\quad \mathord{\text{IsCompact}}\left(\Omega\right) \land \left(\forall\, g, \gamma,\quad \exists\, \delta, x, y, \nu,\quad \left(\nu, \mathord{\text{P.levi}}\left(\left(\mathord{\text{dyadicDiag}}\left(x\right), 1\right)\right) \cdot \mathord{\text{radicalElt}}\left(P, 0, \nu\right)^{-1} \cdot \mathord{\text{S.ratEmbed}}\left(\delta^{-1}\right) \cdot g\right) \in \Omega \land \mathord{\text{P.ActsOnFrame}}\left(\mathord{\text{S.ratEmbed}}\left(\delta^{-1} \cdot \gamma\right), \left(y : \mathord{\text{GL}}\left(p, E\right)\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right).1\right)\right)
$$

**Lean declaration (line 86)**

```lean
lemma exists_compact_parabolic_normal_form : ∃ Ω, IsCompact Ω ∧ ∀ g γ, ∃ δ x y ν,
  (ν, P.levi (dyadicDiag x, 1) * (radicalElt P 0 ν)⁻¹ *
  S.ratEmbed δ⁻¹ * g) ∈ Ω ∧ P.ActsOnFrame (S.ratEmbed (δ⁻¹ * γ)) ((y : GL p E).map toAdele).1
```

## `exists_siegel_set`

> Siegel-set decomposition for split S: there is a compact Ω such that every adelic g equals γ
> · levi(diag(2^{x_i})) · κ with γ rational, x ∈ ℕ^p and κ ∈ Ω, where 2 is the archimedean
> idele.

**Lemma**

There exists parameter $\Omega$ such that $\mathord{\text{IsCompact}}\left(\Omega\right)$ holds and (For any parameter $g$, There exists parameter $\gamma$ such that There exists parameter of type $p \to \mathbb{N}$ $x$ such that There exists parameter $\kappa$ such that $\kappa$ belongs to $\Omega$ and $g$ equals $\mathord{\text{S.ratEmbed}}\left(\gamma\right) \cdot \mathord{\text{P.levi}}\left(\left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right), 1\right)\right) \cdot \kappa$).

$$
\exists\, \Omega,\quad \mathord{\text{IsCompact}}\left(\Omega\right) \land \left(\forall\, g,\quad \exists\, \gamma,\quad \exists\, x : p \to \mathbb{N},\quad \exists\, \kappa,\quad \kappa \in \Omega \land g = \mathord{\text{S.ratEmbed}}\left(\gamma\right) \cdot \mathord{\text{P.levi}}\left(\left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right), 1\right)\right) \cdot \kappa\right)
$$

**Lean declaration (line 102)**

```lean
lemma exists_siegel_set : ∃ Ω, IsCompact Ω ∧ ∀ g, ∃ γ, ∃ x : p → ℕ, ∃ κ ∈ Ω,
    g = S.ratEmbed γ * P.levi (dyadicDiag (x ·), 1) * κ
```

## `exists_summable_zeroTerm_bound`

> If rk T > 2p, there is a summable function c on the Lagrangians L of the split space S bounding,
> uniformly in x, the operator norm of the zero term ev_L composed with the operator `normalisedTorus`
> T P x.

**Lemma**

assuming $2 \cdot \mathord{\text{card}}\left(p\right)$ is less than $\mathord{\text{card}}\left(m\right)$ (denoted by $\mathord{\text{hm}}$), There exists parameter $c$ such that $\mathord{\text{Summable}}\left(c\right)$ holds and (For any parameter $x$, $L$, $\left\lVert \mathord{\text{Lagrangian.zeroTerm}}\left(T, L\right) \circ L\left(\mathord{\text{normalisedTorus}}, T, P, x\right) \right\rVert$ is less than or equal to $c\left(L\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hm}} : 2 \cdot \mathord{\text{card}}\left(p\right) < \mathord{\text{card}}\left(m\right), \\
\exists\, c,\quad \mathord{\text{Summable}}\left(c\right) \land \left(\forall\, x, L,\quad \left\lVert \mathord{\text{Lagrangian.zeroTerm}}\left(T, L\right) \circ L\left(\mathord{\text{normalisedTorus}}, T, P, x\right) \right\rVert \le c\left(L\right)\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma exists_summable_zeroTerm_bound (hm : 2 * card p < card m) :
    ∃ c, Summable c ∧ ∀ x L, ‖Lagrangian.zeroTerm T L ∘L normalisedTorus T P x‖ ≤ c L
```

## Lean context

```lean
open Finset Matrix Real Fintype ComplexOrder WeilData Space Splitting AutChar HeckeChar Lagrangian G
  Complex

attribute [-simp] Matrix.coe_units_inv

open ENNReal Set MonoidHom Int Classical Subsingleton

variable {E n m p} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] [Fintype p] {s t}
  {S : Space E n s} (T : Space E m t) (P : CompleteSplitting S p)

attribute [local simp] radicalElt_mul_kAdelic levi_mul_kAdelic Matrix.mul_assoc _root_.zpow_add
  dyadicDiag mul_assoc

attribute [local simp↓ ←] radicalElt_zero_mul Matrix.map_mul
```
