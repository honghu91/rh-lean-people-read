# Mathematical notes on `ThetaProducts.lean`

Source file `src/New/Curve/ThetaProducts.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Normal form of theta series at non-split primes (see New.Curve.FormalParameter).
> 
> This file: Theta products along tight frames: integral up to one exponential coupling partner
> places.

## `sum_pow_eq_zero_of_null`

> In characteristic p, let e = 2, or e = 1 and ρ hold; let t_i − t_i^{p^e} = L_i and t_i^{p^n}
> = 0 for n ≥ B. If ∑L_i^{p^j+1} = 0 for odd j (all j if ρ), then ∑t_i^{p+1} = 0 and
> ∑t_i^{p+p^e} = 0.

**Lemma**

For any parameter $B$, $e$, $\rho$, parameter of type $J \to Q$ $t$, $L$, assuming ($e$ equals $1$ and $\rho$ holds) or $e$ equals $2$ (denoted by $\mathord{\text{he}}$) and For any parameter $i$, $t\left(i\right) - t\left(i\right)^{p^{e}}$ equals $L\left(i\right)$ (denoted by $\mathord{\text{ht}}$) and For any parameter $i$, For any parameter $n$, if $n$ is greater than or equal to $B$, then $t\left(i\right)^{p^{n}}$ equals $0$ (denoted by $\mathord{\text{t0}}$) and For any parameter $j$, if ($\mathord{\text{Odd}}\left(j\right)$ holds or $\rho$ holds), then $\sum_{i} L\left(i\right)^{p^{j}} \cdot L\left(i\right)$ equals $0$ (denoted by $\mathord{\text{hq}}$), $\sum_{i} t\left(i\right)^{p + 1}$ equals $0$ and $\sum_{i} t\left(i\right)^{p + p^{e}}$ equals $0$.

$$
\begin{gathered}
\forall\, B, e, \rho,\; t, L : J \to Q,\; \mathord{\text{he}} : e = 1 \land \rho \lor e = 2,\; \mathord{\text{ht}} : \forall\, i,\quad t\left(i\right) - t\left(i\right)^{p^{e}} = L\left(i\right),\; \mathord{\text{t0}} : \forall\, i,\quad \forall\, n,\quad n \ge B \Longrightarrow t\left(i\right)^{p^{n}} = 0,\; \mathord{\text{hq}} : \forall\, j,\quad \mathord{\text{Odd}}\left(j\right) \lor \rho \Longrightarrow \sum_{i} L\left(i\right)^{p^{j}} \cdot L\left(i\right) = 0, \\
\sum_{i} t\left(i\right)^{p + 1} = 0 \land \sum_{i} t\left(i\right)^{p + p^{e}} = 0
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma sum_pow_eq_zero_of_null {B e ρ} {t L : J → Q} (he : e = 1 ∧ ρ ∨ e = 2) (ht : ∀ i,
  t i - t i ^ p ^ e = L i) (t0 : ∀ i, ∀ n ≥ B, t i ^ p ^ n = 0) (hq : ∀ j, Odd j ∨ ρ → ∑ i, L i ^
  p ^ j * L i = 0) : ∑ i, t i ^ (p + 1) = 0 ∧ ∑ i, t i ^ (p + p ^ e) = 0
```

## `coeff_sum_frob_ne_zero_iff`

> Over a commutative ring of prime characteristic p, let power series t_i have t_i(0) = 0, t_i
> − t_i^{p²} = ∑_v r_{v,i}X_{v,c}. Then ∑_i r_{x,i}t_i^p has nonzero coefficients exactly at
> the X_{y,c}^{p^j} with j odd and ∑_i r_{y,i}^{p^j}r_{x,i} ≠ 0.

**Lemma**

For any parameter $\Phi$, $I$, parameter of type $\Phi \to J \to Q$ $r$, parameter of type $J \to \mathord{\text{MvPowerSeries}}\left(\Phi \times I, Q\right)$ $t$, parameter $x$, parameter $c$, parameter $d$, assuming $\Phi$ is a finite type and For any parameter $i$, $\mathord{\text{constantCoeff}}\left(t\left(i\right)\right)$ equals $0$ (denoted by $\mathord{\text{t0}}$) and For any parameter $i$, $t\left(i\right) - t\left(i\right)^{p^{2}}$ equals $\sum_{v} C\left(r\left(v, i\right)\right) \cdot X\left(\left(v, c\right)\right)$ (denoted by $\mathord{\text{ht}}$), $\mathord{\text{coeff}}\left(d, \sum_{i} t\left(i\right)^{p} \cdot C\left(r\left(x, i\right)\right)\right)$ does not equal $0$ if and only if (There exists parameter $n$, $y$ such that $\sum_{i} r\left(y, i\right)^{p^{2 \cdot n + 1}} \cdot r\left(x, i\right)$ does not equal $0$ and $d$ equals $\mathord{\text{.single}}\left(\left(y, c\right), p^{2 \cdot n + 1}\right)$).

$$
\begin{gathered}
\forall\, \Phi, I,\; \left[\mathord{\text{Fintype}}\left(\Phi\right)\right],\; r : \Phi \to J \to Q,\; t : J \to \mathord{\text{MvPowerSeries}}\left(\Phi \times I, Q\right),\; \mathord{\text{t0}} : \forall\, i,\quad \mathord{\text{constantCoeff}}\left(t\left(i\right)\right) = 0,\; x,\; c,\; \mathord{\text{ht}} : \forall\, i,\quad t\left(i\right) - t\left(i\right)^{p^{2}} = \sum_{v} C\left(r\left(v, i\right)\right) \cdot X\left(\left(v, c\right)\right),\; d, \\
\mathord{\text{coeff}}\left(d, \sum_{i} t\left(i\right)^{p} \cdot C\left(r\left(x, i\right)\right)\right) \ne 0 \iff \left(\exists\, n, y,\quad \sum_{i} r\left(y, i\right)^{p^{2 \cdot n + 1}} \cdot r\left(x, i\right) \ne 0 \land d = \mathord{\text{.single}}\left(\left(y, c\right), p^{2 \cdot n + 1}\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma coeff_sum_frob_ne_zero_iff {Φ I} [Fintype Φ] {r : Φ → J → Q} {t : J → MvPowerSeries (Φ × I) Q}
    (t0 : ∀ i, constantCoeff (t i) = 0) x {c} (ht : ∀ i, t i - t i ^ p ^ 2 = ∑ v, C (r v i) * X
    (v, c)) d : coeff d (∑ i, t i ^ p * C (r x i)) ≠ 0 ↔ ∃ n y,
    ∑ i, r y i ^ p ^ (2 * n + 1) * r x i ≠ 0 ∧ d = .single (y, c) (p ^ (2 * n + 1))
```

## `thetaProducts`

> The set of series ∏ι(U_{y_{j,k}}θ)(ι(b w_j†)z_k) over ℂ_p, over j and k ∈ c, with (w_j) a
> tight frame of length M, |ιb| = r, nδy_{j,k} ∈ Λ, p prime to Mn;
> U_y = `CMLattice.twistedTranslate` 1 y, and θ, Λ are those of `Parameters.cmCurve`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 48)**

```lean
def thetaProducts (δ : 𝓞 P.K) r c [Fintype c] := {Θ | ∃ J, ∃ (_ : Fintype J) (w : J → P.E s), ∃ M n
  b, ∃ y : J × c → ℂ, IsTightFrame w 1 M ∧ Θ = ∏ i, (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (y
  i) P.cmCurve.θ)).subst (linearSeries fun (τ, k) ↦ ite (k = i.2) (ιₚ (b * conj (Φ τ (w i.1)))) 0) ∧
  (p.Coprime M ∧ p.Coprime n) ∧ ‖ιₚ b‖ = r ∧ ∀ i, n * δ * y i ∈ P.cmCurve.Λ}
```

## `exists_frame_rows_frob`

> Let (p/d) ≠ 1, (w_i) a tight frame of length M, β ∈ 𝔬. Then z_{v,i} = βι(w̄_{i,v}) ∈ 𝔬, and in
> characteristic p, modulo elements of valuation ≥ (1 − (p/d))/2,
> ∑_i z_{v,i}^{p^j} z_{v′,i} is β^{p^j+1}M if
> v′ = −p^j v, else 0 (j odd or p = d).

**Lemma**

For any parameter of type $J \to \mathord{\text{\_}}$ $w$, parameter $M$, parameter of type $\mathord{\text{IsTightFrame}}\left(w, 1, M\right)$ $\mathord{\text{hw}}$, parameter $\beta$, assuming $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ does not equal $1$ (denoted by $\mathord{\text{hp}}$), There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathord{\text{valRingCp}}\left(p\right)$ $z$ such that (For any parameter $v$, $i$, $z\left(v, i\right)$ equals $\mathord{\text{β.1}} \cdot \mathord{\text{ιₚ}}\left(\mathord{\text{conj}}\left(\Phi\left(v, w\left(i\right)\right)\right)\right)$) and (For any type $Q$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+*}} Q$ $g$, assuming $Q$ is a commutative ring and an instance of $\mathord{\text{CharP}}\left(Q, p\right)$ is available, if (For any parameter $x$, if $\left\lVert \mathord{\text{x.1}} \right\rVert$ is less than or equal to $p^{\left(\frac{\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) - 1}{2} : \mathbb{R}\right)}$, then $g\left(x\right)$ equals $0$), then For any parameter $j$, if ($\mathord{\text{Odd}}\left(j\right)$ holds or $p$ equals $\mathord{\text{P.d}}$), then For any parameter $v$, $v'$, $\sum_{i} g\left(z\left(v, i\right)\right)^{p^{j}} \cdot g\left(z\left(v', i\right)\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{P.placeOfInt}}\left(s, -p^{j}\right) \cdot v = v', g\left(\beta\right)^{p^{j}} \cdot g\left(\beta\right) \cdot M, 0\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) \ne 1,\; w : J \to \mathord{\text{\_}},\; M,\; \mathord{\text{hw}} : \mathord{\text{IsTightFrame}}\left(w, 1, M\right),\; \beta, \\
\exists\, z : \mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathord{\text{valRingCp}}\left(p\right),\quad \left(\forall\, v, i,\quad z\left(v, i\right) = \mathord{\text{β.1}} \cdot \mathord{\text{ιₚ}}\left(\mathord{\text{conj}}\left(\Phi\left(v, w\left(i\right)\right)\right)\right)\right) \land \left(\forall\, Q : \mathord{\text{Type}},\;\left[\mathord{\text{CommRing}}\left(Q\right)\right],\;\left[\mathord{\text{CharP}}\left(Q, p\right)\right],\;g : \mathord{\text{\_}} \mathbin{\text{→+*}} Q,\quad \left(\forall\, x,\quad \left\lVert \mathord{\text{x.1}} \right\rVert \le p^{\left(\frac{\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) - 1}{2} : \mathbb{R}\right)} \Longrightarrow g\left(x\right) = 0\right) \Longrightarrow \left(\forall\, j,\quad \mathord{\text{Odd}}\left(j\right) \lor p = \mathord{\text{P.d}} \Longrightarrow \left(\forall\, v, v',\quad \sum_{i} g\left(z\left(v, i\right)\right)^{p^{j}} \cdot g\left(z\left(v', i\right)\right) = \mathord{\text{ite}}\left(\mathord{\text{P.placeOfInt}}\left(s, -p^{j}\right) \cdot v = v', g\left(\beta\right)^{p^{j}} \cdot g\left(\beta\right) \cdot M, 0\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma exists_frame_rows_frob (hp : chiK P.d p ≠ 1) {w : J → _} {M} (hw : IsTightFrame w 1 M) β :
  ∃ z : _ → _ → valRingCp p, (∀ v i, z v i = β.1 * ιₚ (conj (Φ v (w i)))) ∧ ∀ (Q : Type)
  [CommRing Q] [CharP Q p] (g : _ →+* Q), (∀ x, ‖x.1‖ ≤ p ^ ((chiK P.d p - 1) / 2 : ℝ) → g x = 0) →
  ∀ j, Odd j ∨ p = P.d → ∀ v v', ∑ i, g (z v i) ^ p ^ j * g (z v' i) =
  ite (P.placeOfInt s (-p ^ j) * v = v') (g β ^ p ^ j * g β * M) 0
```

## `thetaProducts_normal_form`

> For (p/d) ≠ 1, some ϖ, π with |ϖ| = p^{−ρ_p} (ρ_p = `nonsplitWeight`),
> |π| = p^{((p/d)−1)/2} serve all r ≤ 1 and Θ in
> `Parameters.thetaProducts` (δ = 1): `IsIntegralOnNullCone` holds for each B, with couplings
> j ≤ log_p B, j odd or p = d. If (p/d) = −1 and r = 1, Θ(ϖz) = exp(κΨ)V with |κ| = p^{1−1/(p−1)}, Ψ,
> V integral, Ψ(0) = 0, and ∂_xΨ has unit coefficients exactly at the z_y^{p^j}, j odd, −p^j y = x.
> 
> Normal form of theta series at non-split primes.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 86)**

```lean
lemma thetaProducts_normal_form (hp : chiK P.d p ≠ 1) : ∃ ϖ π, ‖ϖ‖ = p ^ (-nonsplitWeight P.d
  p) ∧ ‖π.1‖ = p ^ ((chiK P.d p - 1) / 2 : ℝ) ∧ ∀ {I} [Fintype I], ∀ r ≤ 1, ∀ Θ ∈ P.thetaProducts
  s 1 r I, (∀ B, IsIntegralOnNullCone (fun j v ↦ P.placeOfInt s (-p ^ j) * v) {j ≤ p.log B | Odd j ∨
  p = P.d} ϖ π B Θ) ∧ (chiK P.d p = -1 → r = 1 → ∃ (κ : ℂ_[p]) (Ψ V : MvPowerSeries _
  (valRingCp p)), ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) ∧ constantCoeff Ψ = 0 ∧ Θ.rescale (fun _ ↦ ϖ) =
  expSubst (κ • seriesToCp Ψ) * seriesToCp V ∧ ∀ x d, (pderiv x (Ψ.map (residue _))).coeff d ≠ 0 ↔
  ∃ j y, Odd j ∧ (P.placeOfInt s (-p ^ j) * y.1, y.2) = x ∧ d = .single y (p ^ j)) := by
  obtain ⟨⟨e, ϖ, π, S, E, ⟨-, hϖ, hπ, π1, S0, ε, _⟩, H⟩, hP⟩ := P.cmCurve.exists_formal_parameter,
    fp.1
  obtain ⟨_, _, _, R, _, hπ', he, ⟨⟩, ψ0, hV⟩ := H hp (P.thirteen_le_of_chiK_ne_one hP hp)
  set ψ := _ + π • R; use ϖ, π, hϖ, hπ'; rintro I _ _ ha Θ ⟨J, _, w, M, n, b, y, hw, _, hM, ⟨⟩, hy⟩
  choose N κ hκ v ev using hV n hM.2
  obtain ⟨z, hz, hF⟩ := hπ' ▸ P.exists_frame_rows_frob s hp hw ⟨_, mul_mem hκ.1.le ha⟩
  simp [hP.coprime_iff_not_dvd] at hM S0 ψ0 hy
  let c (i : J × I) := @PowerSeries.substAlgHom (valRingCp p) _ _ (valRingCp p) _ _
    (∑ v, z v i.1 • X (v, i.2)) (by simp); let Ψ := ∑ i, c i ψ
  have cX i : c i .X = _ := substAlgHom_X ..
  refine Exists.elim ?_ fun V (⟨Ψ0, eV, cS⟩ : _ ∧ _ ∧ ∀ i, constantCoeff (c i S) = 0) ↦
    ⟨fun B τ Z Z0 hq m hm ↦ ?_, fun h _ ↦ ⟨κ, Ψ, V, by simp [*], Ψ0, eV, fun x d ↦ ?_⟩⟩
  use ∏ i, c i (v (y i) (hy _ _))
  simp (disch := simp [*]) [c, Ψ, map_subst, expSubst_sum, *, PowerSeries.substAlgHom, -map_mul]
  simp [linearSeries, *, PowerSeries.subst, Fintype.sum_prod_type, mul_smul]
  let σ := substAlgHom (R := valRingCp p) (hasSubst_of_constantCoeff_zero Z0)
  have ⟨Q, φ, K⟩ : ∃ Q : CommRingCat, ∃ φ : _ →+* Q, RingHom.ker φ = (basis τ (valRingCp p)
    ((Valuation.leIdeal _ ‖π.1‖₊).toTwoSided, m)).asIdeal := ⟨.of _, _, Ideal.mk_ker⟩
  simp [Ideal.ext_iff, basis, ← NNReal.coe_le_coe] at K
  have hT := (K (σ Ψ)).1 (by
    nontriviality
    have K0 x := by simpa [coeff_C, apply_ite, ite_apply, @forall_comm (_ ≤ m)] using (K (C x)).2
    have := of_eq_zero hP (by simpa [hπ] using K0 p)
    have t0 f e n hn := (K (f ^ p ^ n)).2 fun d h ↦ by
      rw [coeff_eq_zero_of_constantCoeff_nilpotent e (Nat.one_add_le_iff.2 (((d.degree_mono
        h).trans hm).trans_lt (p.lt_pow_of_log_lt hP.one_lt hn)))]; simp
    obtain ⟨E, hq⟩ := (congr(φ <| σ <| c · $ε)), hq φ
    simp [cX, K0, @smul_eq_C_mul τ, -Prod.forall, Fintype.sum_prod_type_right] at E t0 hq
    obtain ⟨hq⟩ := (iff_self_and.2 (sum_pow_eq_zero_of_null (he.imp_right (·.1)) E fun _ ↦ t0 _ (by
      simp [σ, cS, Z0]))).1 fun j h ↦ by
      simp [σ, ↓substAlgHom_X, mul_pow, sum_mul_sum, by simpa using hF _ (φ.comp C) K0 j h,
        mul_mul_mul_comm _ (φ _ ^ _), @sum_comm _ _ J, ← sum_mul, ← mul_sum, Fintype.sum_prod_type]
      by_cases! j ≤ p.log B <;> simp [*]
    simp [ψ, Ψ, *, ← mul_sum, @smul_eq_C_mul τ, sq]
    cases he <;> simp [by simpa using hq 0, *])
  apply_fun subst (seriesToCp <| Z ·) at eV
  simp [σ, ← map_subst, Ψ0, Z0, rescale_eq_subst, PowerSeries.subst] at eV hT
  refine eV ▸ sum_mem fun d h ↦ mul_mem ((PowerSeries.coeff_subst (by simp [*]) ..).symm.subst
    (finsum_induction _ (by simp) @(valRingCp p).add_mem fun k ↦ ?_)) (by simp)
  simp [coeff_pow, mul_sum]; refine sum_mem fun l e ↦ (?_ : ‖_‖ ≤ 1)
  simp at h e ⊢; grw [← rpow_le_norm_factorial, hT] <;> (try simp [*, hP.pos, ← Real.rpow_add,
            ← Real.rpow_mul_natCast, Real.rpow_pos_of_pos]); ring_nf; simp
  grw [← h, ← e.1, ← single_le_sum _ ‹_›] <;> simp
  obtain ⟨⟨⟩⟩ := he.resolve_left (by simp [·, chiK] at h)
  have K (x : valRingCp p) h := (residue_eq_zero_iff x).2 (π1.not_ge <|
    isUnit_integer_iff_norm_eq_one.1 · ▸ h)
  have E i := congr((fun f ↦ (f, pderiv x f)) (map (residue _) (c i $ε)))
  simp [cX, @smul_eq_C_mul (_ × I), K, ← map_natCast C, cast_eq_zero] at E
  simpa [ψ, cast_eq_zero, Ψ, *, ← mul_sum, @smul_eq_C_mul (_ × I), ← map_natCast C, Odd, ite_and,
    Fintype.sum_prod_type, Prod.ext_iff, cast_eq_zero_iff, hF _ _ K] using
    coeff_sum_frob_ne_zero_iff (by simp [cS]) x.1 (E · x.2 |>.1) d
```

## Lean context

```lean
open MvPowerSeries Finset ComplexConjugate LinearTopology NumberField IsLocalRing CharP

attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv

variable {p Q J} [fp : Fact p.Prime] [CommRing Q] [CharP Q p] [Fintype J] (P : Parameters) (s)

namespace Parameters

variable [PadicPlace p]
```
