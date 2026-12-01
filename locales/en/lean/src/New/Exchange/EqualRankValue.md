# Mathematical notes on `EqualRankValue.lean`

Source file `src/New/Exchange/EqualRankValue.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> This file: Removing hyperbolic planes from both sides preserves the exchange identity. Exchange
> identity for all partners, constant known up to the equal-rank constant lambda. Modulus of the
> equal-rank theta constant is a nonzero multiple of Hecke L-values.

## `exists_isBaseAdapted`

> If t is a sign vector of length rk W + 2|p| with |p| more negative signs than W, then some
> space W′ of signs t has an adapted splitting over W with |p| hyperbolic planes.

**Lemma**

For any parameter $t$, assuming $\mathord{\text{card}}\left(r\right)$ equals $\mathord{\text{card}}\left(n\right) + 2 \cdot \mathord{\text{card}}\left(p\right)$ (denoted by $h$) and $\mathord{\text{negCount}}\left(t\right)$ equals $\mathord{\text{card}}\left(p\right) + \mathord{\text{negCount}}\left(s\right)$ (denoted by $h'$), There exists parameter of type $\mathord{\text{Space}}\left(E, r, t\right)$ $W'$, parameter of type $\mathord{\text{W'.Splitting}}\left(W, p\right)$ $A$ such that $\mathord{\text{IsBaseAdapted}}\left(A\right)$ holds.

$$
\begin{gathered}
\forall\, t,\; h : \mathord{\text{card}}\left(r\right) = \mathord{\text{card}}\left(n\right) + 2 \cdot \mathord{\text{card}}\left(p\right),\; h' : \mathord{\text{negCount}}\left(t\right) = \mathord{\text{card}}\left(p\right) + \mathord{\text{negCount}}\left(s\right), \\
\exists\, W' : \mathord{\text{Space}}\left(E, r, t\right),\;A : \mathord{\text{W'.Splitting}}\left(W, p\right),\quad \mathord{\text{IsBaseAdapted}}\left(A\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma exists_isBaseAdapted t (h : card r = card n + 2 * card p) (h' : negCount t =
  card p + negCount s) : ∃ (W' : Space E r t) (A : W'.Splitting W p), IsBaseAdapted A
```

## `slice_zero_congr`

**Lemma**

For any parameter of type $\mathord{\text{W'.Splitting}}\left(W, r\right)$ $B$, parameter $e$, assuming $\mathord{\text{B.k}}$ equals $\mathord{\text{A.k.submatrix}}\left(\mathord{\text{id}}, e\right)$ and $\mathord{\text{B.i}}$ equals $\mathord{\text{A.i}}$ (denoted by $k$) and an instance of $\mathord{\text{IsBaseAdapted}}\left(B\right)$ is available, $\mathord{\text{realSlice}}\left(A, U, 0\right)$ equals $\mathord{\text{realSlice}}\left(B, U, 0\right)$.

$$
\begin{gathered}
\forall\, B : \mathord{\text{W'.Splitting}}\left(W, r\right),\; e,\; k : \mathord{\text{B.k}} = \mathord{\text{A.k.submatrix}}\left(\mathord{\text{id}}, e\right) \land \mathord{\text{B.i}} = \mathord{\text{A.i}},\; \left[\mathord{\text{IsBaseAdapted}}\left(B\right)\right], \\
\mathord{\text{realSlice}}\left(A, U, 0\right) = \mathord{\text{realSlice}}\left(B, U, 0\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma slice_zero_congr {B : W'.Splitting W r} {e} (k : B.k = A.k.submatrix id e ∧ B.i =
  A.i) [IsBaseAdapted B] : realSlice A U 0 = realSlice B U 0
```

## `slice_zero_comp`

**Lemma**

For any parameter $y$, assuming an instance of $\mathord{\text{IsBaseAdapted}}\left(B\right)$ is available, $\mathord{\text{realSlice}}\left(\mathord{\text{A.comp}}\left(B\right), U, 0, y\right)$ equals $\mathord{\text{realSlice}}\left(B, U, 0, \mathord{\text{realSlice}}\left(A, U, 0, y\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsBaseAdapted}}\left(B\right)\right],\; y, \\
\mathord{\text{realSlice}}\left(\mathord{\text{A.comp}}\left(B\right), U, 0, y\right) = \mathord{\text{realSlice}}\left(B, U, 0, \mathord{\text{realSlice}}\left(A, U, 0, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma slice_zero_comp [IsBaseAdapted B] y : realSlice (A.comp B) U 0 y = realSlice B U 0
  (realSlice A U 0 y)
```

## `exists_stdExchange_removing_planes`

> Descent: let W′ split adaptedly over W of even rank with |p| ≥ 1 planes, and V′ have |p|
> more signs of each kind than V. Some map f carries `StdExchange` for (x, y) to (f x, zero
> term of y) and, for matching weights and ranks, every determinant vector is f of one.

**Lemma**

For any parameter $\mu$, parameter $\mathord{\text{ℓ}}$, parameter $k$, $j$, parameter of type $\mathord{\text{Space}}\left(E, r, t\right)$ $V$, parameter $\sigma$, $\mathord{\text{σ'}}$, assuming an instance of $\mathord{\text{Nonempty}}\left(p\right)$ is available and $\mathord{\text{negCount}}\left(t'\right)$ equals $\mathord{\text{card}}\left(p\right) + \mathord{\text{negCount}}\left(t\right)$ (denoted by $\mathord{\text{hs}}$) and $2$ divides $\mathord{\text{card}}\left(n\right)$ (denoted by $\mathord{\text{hn}}$), There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $f$ such that (For any parameter $x$, $y$, if $\mathord{\text{StdExchange}}\left(W', V', U, \mu, \mathord{\text{σ'}}, x, y, \mathord{\text{ℓ}}\right)$ holds, then $\mathord{\text{StdExchange}}\left(W, V, U, \mu, \sigma, f\left(x\right), \mathord{\text{realSlice}}\left(A, U, 0, y\right), \mathord{\text{ℓ}}\right)$ holds) and $\left(\mathord{\text{card}}\left(n\right) = 2 \cdot \left(k + \mathord{\text{negCount}}\left(s\right)\right) \to \mathord{\text{card}}\left(n'\right) = 2 \cdot \left(k + \mathord{\text{negCount}}\left(s'\right)\right) \to \mu = \left(\left(k : \mathbb{Z}\right) + j\left(\mathord{\cdot}\right)\right) \to \mathord{\text{detVectors}}\left(k, j\right).\mathord{\text{SurjOn}}\left(f, \mathord{\text{detVectors}}\left(k, j\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(p\right)\right],\; \mu,\; \mathord{\text{ℓ}},\; k, j,\; V : \mathord{\text{Space}}\left(E, r, t\right),\; \sigma, \mathord{\text{σ'}},\; \mathord{\text{hs}} : \mathord{\text{negCount}}\left(t'\right) = \mathord{\text{card}}\left(p\right) + \mathord{\text{negCount}}\left(t\right),\; \mathord{\text{hn}} : 2 \mid \mathord{\text{card}}\left(n\right), \\
\exists\, f : \mathord{\text{\_}} \to \mathord{\text{\_}},\quad \left(\forall\, x, y,\quad \mathord{\text{StdExchange}}\left(W', V', U, \mu, \mathord{\text{σ'}}, x, y, \mathord{\text{ℓ}}\right) \Longrightarrow \mathord{\text{StdExchange}}\left(W, V, U, \mu, \sigma, f\left(x\right), \mathord{\text{realSlice}}\left(A, U, 0, y\right), \mathord{\text{ℓ}}\right)\right) \land \left(\mathord{\text{card}}\left(n\right) = 2 \cdot \left(k + \mathord{\text{negCount}}\left(s\right)\right) \to \mathord{\text{card}}\left(n'\right) = 2 \cdot \left(k + \mathord{\text{negCount}}\left(s'\right)\right) \to \mu = \left(\left(k : \mathbb{Z}\right) + j\left(\mathord{\cdot}\right)\right) \to \mathord{\text{detVectors}}\left(k, j\right).\mathord{\text{SurjOn}}\left(f, \mathord{\text{detVectors}}\left(k, j\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma exists_stdExchange_removing_planes [Nonempty p] μ {ℓ} k j (V : Space E r t) σ σ'
  (hs : negCount t' = card p + negCount t) (hn : 2 ∣ card n) : ∃ f : _ → _,
  (∀ x y, StdExchange W' V' U μ σ' x y ℓ → StdExchange W V U μ σ (f x) (realSlice A U 0 y) ℓ) ∧
  (card n = 2 * (k + negCount s) → card n' = 2 * (k + negCount s') → μ = ((k : ℤ) + j ·) →
  (detVectors k j).SurjOn f (detVectors k j))
```

## `exchange_of_partners`

> Exchange with implicit constant: let rk W = rk U + rk V be even, W₁ = ℍ ⊕ X be W plus
> adapted planes, signs add, z, y rapid. For some real C and rapid v, each tame ν has c with I
> = cI′ on partners (Ψ locally constant) and C|c|² = Π(rk V − rk W/2)·`equalRankThetaRatio`(W₁, z);
> I, I′ are the theta integrals over [U(V)], [U(U)], and Π = `lValueProdInt`.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 97)**

```lean
lemma exchange_of_partners {E} [Field E] [CMType E] [WeilData E] {n m r p b} [Fintype n] [Fintype m]
    [Fintype r] [Fintype p] [Fintype b] {s s' t u} {W : Space E n s} {X : Space E m s'} (U : Space E
    b u) μ [Nonempty p] (A : (hypSum Unit X).Splitting W p) [IsBaseAdapted A] (V : Space E r t) (σ :
  b ⊕ r ≃ n) {z y} (r₁ : IsRapidDatum z) (hy : IsRapidDatum y) (hs : 1 + negCount s' = card p +
  negCount t + negCount u := by simp) (hn : 2 ∣ card n := by simp) : ∃ C v, IsRapidDatum v ∧ ∀ 𝔠 :
  SplitTameChar E μ, let γ := rankTwist 𝔠.ν⁻¹ n; ∃ c, C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card r - card
    n / 2) * equalRankThetaRatio (hypSum Unit X) 𝔠 z ∧ ∀ Φ Ψ, IsLocallyConstant Ψ → IsPartner
    SemilocalField.O σ 𝔠.χ Φ Ψ → ∀ g, thetaIntegral W V γ 1 (localDatum W V v Φ 𝔠.readsAt) g =
    c * ∫ h, pairTheta U W γ γ (localDatum U W y Ψ 𝔠.readsAt) (h, g) ∂U.quotMeasure := by
  let f := flipCoords (E := E) (s := s) star_normNegOne_mul_self (t := u) rfl
  have : IsRapidDatum
    (f.realMap y) := by simpa [IsRapidDatum, weightedNorm, enorm, fun x ↦ (eq_of_forall_ge_iff (by
    simp [f, flipCoords, starCoordEquiv, ↓pi_nnnorm_le_iff, nnnorm]; tauto) : ‖f.realEquiv
    x‖₊ = ‖x‖₊), ← (Heisenberg.IsVacuum.measurePreserving_equiv (realHeis 1) (realHeis 1)
    f.vac_realEquiv).lintegral_comp_emb f.realEquiv.measurableEmbedding] using! hy
  obtain ⟨_, w, a, e, -⟩ := exists_rapid_with_realSlice A.symm _ _ (u_smooth _) this
    (u_compact_support _) u_nonneg 0 ((u_support _).ge (by simp))
  obtain ⟨⟨x, u, rfl, H⟩, _, k⟩ := exists_stdExchange_top (removePlanes ..) (removePlanes _ X)
    (flipSpace U) (.symm (.sumAssoc ..)) (by grind [A.card_eq]) μ a r₁, id hn
  choose rv _ C c _ K using e ▸ slice_zero_comp _ _ (removePlanes ..).symm A u ▸
    (exists_stdExchange_removing_planes _ _ _ μ 0 0 V σ _
    (by simp; grind [negCount_neg_add]) hn).choose_spec.1 _ _ H
  refine ⟨C, _, rv, fun 𝔠 ↦ ?_⟩
  let t := normNegOne.map ((evalPlaces 𝔠.S).restrict _ _ evalPlaces_mem_O).1
  obtain ⟨⟨d, _, H⟩, r, _, 𝒟, h, R⟩ := exists_pairTheta_flip star_normNegOne_mul_self rfl U W
    (flipSpace U) 1 (by simp [flipSpace, ← ext_iff]) _, 𝔠.readsAt,
    exists_isEquivariantLift W V (flipSpace U) 𝔠 σ hn rv this (c 𝔠)
  use c 𝔠 * 𝔠.χ t ^ card b * d, by simp [*, TameLocalChar.norm_eq_one, isIntegralUnit_iff_isUnit.2],
    fun Φ Ψ m P g ↦ ?_
  rw [mul_assoc, ← integral_const_mul, ← funext fun l ↦ H _ _ l _ l.neg (by simp)]
  have : localDatum W (flipSpace U) (f.realMap y) (Ψ ·ᵀ) r.star =
    𝔠.χ t ^ card b • f.map (localDatum U W y Ψ r) := by
    rw [map_integrated, map_name _ _ _ r.1 r.star.1 (hΨ :=
      r.isSchwartzBruhat (h.le_schwartzBruhat (R m P).1)), ← map_smul, Space.smul_name]
    congr!; dsimp; rw [← P.right_mul _ ⟨.scalar _ t, rfl⟩, mul_comm]; congr
    all_goals (try unfold f flipCoords starCoordEquiv); simp [vecToMat, funext_iff, mul_left_comm,
      star_idem, starRingEnd_apply, Set.conjClosure, ← ext_iff, field, t]
  convert congr((rankTwist 𝔠.ν⁻¹ n).1 g.det * $(sub_eq_zero.1
    ((R m P).2.symm.trans ((isPrimitiveMatrix_firstCols σ (one_mem _)).rec fun j ⟨s, i, e⟩ ↦
    (partner_mem_of_stdColDatum h.comp_mul_mem_ker (inf_le_left.trans h.le_schwartzBruhat) m P ((R
    (stdColDatum_mem_schwartzBruhat _ i).1 (isPartner_stdRowDatum_stdColDatum σ i)).imp_right
    (by simp [*])) j i e 1 (by simp) _).2)))
    g) using 1 <;> simp [thetaIntegral, isForm_neg_iff_and_integral_neg U (flipSpace U), pairTheta,
    pairWeil, rankTwist, ↓this, *, ← integral_const_mul]
  repeat congr with <;> field
```

## `name_vacElem_of_isEmpty`

**Lemma**

For any parameter of type $\mathord{\text{SplitTameChar}}\left(E, \mu\right)$ $\mathord{\text{𝔠}}$, parameter $\Phi$, assuming an instance of $\mathord{\text{IsEmpty}}\left(n\right)$ is available, $\mathord{\text{W.name}}\left(\mathord{\text{𝔠.S}}, \Phi, \mathord{\text{W.vacElem}}\right)$ equals $\Phi\left(0\right) \cdot \mathord{\text{W.vacElem}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsEmpty}}\left(n\right)\right],\; \mathord{\text{𝔠}} : \mathord{\text{SplitTameChar}}\left(E, \mu\right),\; \Phi, \\
\mathord{\text{W.name}}\left(\mathord{\text{𝔠.S}}, \Phi, \mathord{\text{W.vacElem}}\right) = \Phi\left(0\right) \cdot \mathord{\text{W.vacElem}}
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma name_vacElem_of_isEmpty [IsEmpty n] (𝔠 : SplitTameChar E μ) Φ : W.name 𝔠.S Φ W.vacElem =
  Φ 0 • W.vacElem
```

## `exists_equalRankThetaRatio_value`

> Let W have rank n = 2k + 2q, q negative signs, and weights μ ≥ k. Some rapid v and C ≠ 0 give
> |λ(v)|² = CΠ(n/2+1) on ℍ ⊕ W for all tame characters of weight μ (`equalRankThetaRatio`,
> `lValueProdInt`).

**Lemma**

For any parameter $k$, assuming $\mathord{\text{card}}\left(n\right)$ equals $2 \cdot k + 2 \cdot \mathord{\text{negCount}}\left(s\right)$ (denoted by $\mathord{\text{hk}}$) and For any parameter $v$, $k$ is less than or equal to $\mu\left(v\right)$ (denoted by $\mathord{\text{hm}}$), There exists parameter $v$ such that $\mathord{\text{IsRapidDatum}}\left(v\right)$ holds and (There exists parameter $C$ such that $C$ does not equal $0$ and (For any parameter of type $\mathord{\text{SplitTameChar}}\left(E, \mu\right)$ $\mathord{\text{𝔠}}$, $\mathord{\text{equalRankThetaRatio}}\left(\mathord{\text{hypSum}}\left(\mathord{\text{Unit}}, W\right), \mathord{\text{𝔠}}, v\right)$ equals $C$)).

$$
\begin{gathered}
\forall\, k,\; \mathord{\text{hk}} : \mathord{\text{card}}\left(n\right) = 2 \cdot k + 2 \cdot \mathord{\text{negCount}}\left(s\right),\; \mathord{\text{hm}} : \forall\, v,\quad k \le \mu\left(v\right), \\
\exists\, v,\quad \mathord{\text{IsRapidDatum}}\left(v\right) \land \left(\exists\, C,\quad C \ne 0 \land \left(\forall\, \mathord{\text{𝔠}} : \mathord{\text{SplitTameChar}}\left(E, \mu\right),\quad \mathord{\text{equalRankThetaRatio}}\left(\mathord{\text{hypSum}}\left(\mathord{\text{Unit}}, W\right), \mathord{\text{𝔠}}, v\right) = C\right)\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma exists_equalRankThetaRatio_value k (hk : card n = 2 * k + 2 * negCount s) (hm : ∀ v, k ≤
  μ v) : ∃ v, IsRapidDatum v ∧
  ∃ C ≠ 0, ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hypSum Unit W) 𝔠 v = C
```

## Lean context

```lean
section

open Matrix Fintype Space Splitting MeasureTheory MatMul MixedModel

variable {E} [Field E] [CMType E] [WeilData E] {n n' r r' p b} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] [Fintype p] [Fintype b] {s s' t t' u} {W : Space E n s} {W' : Space E n' s'} (U :
  Space E b u) (V' : Space E r' t') (A : W'.Splitting W p) (B : W.Splitting V' r) [IsBaseAdapted A]

attribute [-simp] θ_apply Matrix.smul_apply card_unique card_punit

variable (p W) in

end

open Matrix MeasureTheory Fintype Std Weil ExistsContDiffBumpBase

open Space Equiv Subsingleton ENNReal MixedModel Heisenberg Sum OrthogonalSum IsIntMatrix Finset

variable {E n} [Field E] [CMType E] [WeilData E] [Fintype n] {s} (W : Space E n s) (μ : _ → ℤ)

attribute [local simp] name_vacElem_of_isEmpty localDatum stdColDatum pairTheta pairWeil_apply
  funext_iff vacElem_apply_eq_prod_lineTheta measureReal_univ_ne_zero
  IsIntMatrix.one lValueProdInt_pos invOnUnits thetaIntegral dvd_add

attribute [-simp] measure_univ_of_isAddLeftInvariant probReal_univ
```
