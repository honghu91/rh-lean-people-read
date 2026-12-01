# Mathematical notes on `GaussSums.lean`

Source file `src/Lib/Cyclotomic/Stickelberger/GaussSums.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Stickelberger's factorisation of Gauss sums and the Davenport–Hasse product
> relation. Only prime fields are treated, and characters are named by the valuation of their Gauss
> sum. The product relation is proved for Jacobi-type quotients of Gauss sums and only up to a root of
> unity. Source: L. Washington, Introduction to Cyclotomic Fields, 2nd ed. 1997, 6.2 and Thm 15.1; for
> the product relation, H. Davenport, H. Hasse, J. reine angew. Math. 172 (1935).
> 
> This file: Valuations of Gauss sums, Jacobi-type quotients, distribution relation up to roots of
> unity.

## `floorDiff`

> For c in ℕ and x in ℚ/ℤ, the integer ⌊c⟨x⟩⌋ − ⌊c⟨−x⟩⌋, where ⟨·⟩ is the representative in
> [0,1).

This declaration is shown in the original Lean. Unsupported term ⌊.

**Lean declaration (line 27)**

```lean
noncomputable def floorDiff x := ⌊c * QZ.fracRep x⌋ - ⌊c * (-x).fracRep⌋
```

## `sum_floorDiff`

**Lemma**

if $\mathord{\text{m.Coprime}}\left(r\right)$ holds, then For any parameter $x$, if $\mathord{\text{IsUnit}}\left(v\right)$ holds, then $\sum_{b} \mathord{\text{floorDiff}}\left(m, x + \mathord{\text{ofZMod}}\left(r, v \cdot b\right)\right)$ equals $\mathord{\text{floorDiff}}\left(m, r \cdot x\right)$.

$$
\begin{gathered}
\mathord{\text{m.Coprime}}\left(r\right)\;\Longrightarrow \\
\forall\, x, \\
\mathord{\text{IsUnit}}\left(v\right)\;\Longrightarrow \\
\sum_{b} \mathord{\text{floorDiff}}\left(m, x + \mathord{\text{ofZMod}}\left(r, v \cdot b\right)\right) = \mathord{\text{floorDiff}}\left(m, r \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma sum_floorDiff : m.Coprime r → ∀ x, IsUnit v → ∑ b, floorDiff m (x + ofZMod r (v * b)) =
  floorDiff m (r • x)
```

## `isOfFinOrder_of_norm_eq_one`

> Kronecker's theorem in an algebraic extension of `ℚ`: an element that lies in every
> valuation ring and has absolute value one in every complex embedding is a root of unity.

**Lemma**

For any parameter $x$, assuming For any parameter of type $\mathord{\text{ClosurePlace}}$ $A$, $x$ belongs to $A$ (denoted by $h$) and For any parameter of type $\Omega \mathbin{\text{→+*}} \mathbb{C}$ $\tau$, $\left\lVert \tau\left(x\right) \right\rVert$ equals $1$ (denoted by $N$), $\mathord{\text{IsOfFinOrder}}\left(x\right)$ holds.

$$
\begin{gathered}
\forall\, x,\; h : \forall\, A : \mathord{\text{ClosurePlace}},\quad x \in A,\; N : \forall\, \tau : \Omega \mathbin{\text{→+*}} \mathbb{C},\quad \left\lVert \tau\left(x\right) \right\rVert = 1, \\
\mathord{\text{IsOfFinOrder}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma isOfFinOrder_of_norm_eq_one {x} (h : ∀ A : ClosurePlace, x ∈ A) (N : ∀ τ : Ω →+* ℂ, ‖τ
  x‖ = 1) : IsOfFinOrder x
```

## `smul_gaussSum`

> Galois action on non-zero Gauss sums g(t) of χ_t and ψ over 𝔽_p, with t ↦ χ_t a homomorphism
> on ℤ/r: there are homomorphisms K_σ from ℤ/r to Ω^× with σg(t) = K_σ(at)·g(at), where a is
> the cyclotomic character of σ modulo r.

**Lemma**

assuming For any parameter $t$, $g\left(t\right).\mathord{\text{toMul.1}}$ equals $\mathord{\text{gaussSum}}\left(\chi\left(t\right), \psi\right)$ (denoted by $\mathord{\text{hg}}$), There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{ZMod}}\left(r\right) \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\Omega\right)$ $K$ such that For any parameter $\sigma$, $t$, $\mathord{\text{galUnitsRep}}\left(\sigma, g\left(t\right)\right)$ equals $\left(K\left(\sigma\right) + g\right)\left(\mathord{\text{cycCharMod}}\left(\Omega, r, \sigma\right) \cdot t\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \forall\, t,\quad g\left(t\right).\mathord{\text{toMul.1}} = \mathord{\text{gaussSum}}\left(\chi\left(t\right), \psi\right), \\
\exists\, K : \mathord{\text{\_}} \to \mathord{\text{ZMod}}\left(r\right) \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\Omega\right),\quad \forall\, \sigma, t,\quad \mathord{\text{galUnitsRep}}\left(\sigma, g\left(t\right)\right) = \left(K\left(\sigma\right) + g\right)\left(\mathord{\text{cycCharMod}}\left(\Omega, r, \sigma\right) \cdot t\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma smul_gaussSum (hg : ∀ t, (g t).toMul.1 = gaussSum (χ t) ψ) : ∃ K :
    _ → ZMod r →+ DiscreteUnits Ω, ∀ σ t, galUnitsRep σ (g t) = (K σ + g) (cycCharMod Ω r σ * t)
```

## `residue_eq_one_of_pow_prime_eq_one`

> Let B be a place of Ω above the prime p. An algebraic integer x with x^p = 1 is congruent to
> 1 modulo the prime ideal that B defines.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 61)**

```lean
lemma residue_eq_one_of_pow_prime_eq_one {x : 𝓞 Ω} (e : x ^ p = 1) : ↑x =
  (1 : _ ⧸ centrePrime Ω B) := by_contra (orderOf_eq_prime (congrArg _ e) · ▸
  IsPrimitiveRoot.orderOf _ |>.neZero'.1 (Ideal.mk_ker.ge (mem_centrePrime.2 hB)))
```

## `stickelberger`

> Weak form of Stickelberger's theorem: for the Gauss sums g(t) of χ^t over 𝔽_p (χ of order r
> prime to p, ψ non-trivial) and B above p with ord p = 1, 0 ≤ ord g(t) < 1, and t ↦ ord g(t)
> is an injective homomorphism ℤ/r → ℚ/ℤ.
> 
> Known result: Stickelberger's factorisation of Gauss sums; Davenport–Hasse product relation.

**Lemma**

For any parameter of type $\mathord{\text{ψ.IsPrimitive}}$ $\mathord{\text{hψ}}$, parameter of type $\mathord{\text{χ.IsPrimitive}}$ $w$, parameter of type $\mathord{\text{p.Coprime}}\left(r\right)$ $\mathord{\text{cp}}$, assuming For any parameter $t$, $g\left(t\right).\mathord{\text{toMul.1}}$ equals $\mathord{\text{gaussSum}}\left(\chi\left(t\right), \psi\right)$ (denoted by $\mathord{\text{hg}}$), There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{QZ}}$ $S$ such that $\Uparrow S.\mathord{\text{Injective}}$ holds and (For any parameter $t$, $S\left(t\right).\mathord{\text{fracRep}}$ equals $\mathord{\text{ordRat}}\left(\mathbb{Q}, B, g\left(t\right)\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \forall\, t,\quad g\left(t\right).\mathord{\text{toMul.1}} = \mathord{\text{gaussSum}}\left(\chi\left(t\right), \psi\right),\; \mathord{\text{hψ}} : \mathord{\text{ψ.IsPrimitive}},\; w : \mathord{\text{χ.IsPrimitive}},\; \mathord{\text{cp}} : \mathord{\text{p.Coprime}}\left(r\right), \\
\exists\, S : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{QZ}},\quad \Uparrow S.\mathord{\text{Injective}} \land \left(\forall\, t,\quad S\left(t\right).\mathord{\text{fracRep}} = \mathord{\text{ordRat}}\left(\mathbb{Q}, B, g\left(t\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma stickelberger (hg : ∀ t, (g t).toMul.1 = gaussSum (χ t) ψ) (hψ : ψ.IsPrimitive)
    (w : χ.IsPrimitive) (cp : p.Coprime r) : ∃ S :
    _ →+ QZ, (⇑S).Injective ∧ ∀ t, (S t).fracRep = ordRat ℚ B (g t)
```

## `exists_jacobi_family`

> Stickelberger: for B above p, some J : ℚ/ℤ → ℚ̄^× satisfies, if M ∣ p−1 and Mx = 0: σJ(x) =
> J(cyc_M(σ)x); J(x) is a unit off p, of order `floorDiff` c x at B, of absolute value 1 in
> all complex embeddings; J(x+b)/J(x) ≡ 1 above primes q ∣ p−1 if qb = 0; ∏_{b mod r}
> J(x+b/r)/J(rx) is a root of unity for r ∣ M prime to c.
> 
> Known result: Stickelberger's factorisation of Gauss sums; Davenport–Hasse product relation.

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 96)**

```lean
lemma exists_jacobi_family : ∃ J : _ → _, ∀ {M} [NeZero M], p ≡ 1 [MOD M] → ∀ ⦃x⦄, M • x = 0 →
  (∀ r [NeZero r], r ∣ M → c.Coprime r → IsOfFinAddOrder (∑ b, J (x + ofZMod r b) - J (r • x))) ∧
  (∀ σ (a : ℕ), (cycCharMod Ω M σ).1 = a → galUnitsRep σ (J x) = J (a • x)) ∧ (∀ A : ClosurePlace,
  A.valuation p = 1 → A.valuation (J x).toMul.1 = 1) ∧ ordRat ℚ B (J x) = floorDiff c x ∧ (∀ τ :
  Ω →+* ℂ, ‖τ (J x).toMul.1‖ = 1) ∧ ∀ q [Fact q.Prime] A b, q • b = 0 → q ∣ p - 1 →
  A.valuation q < 1 → J (x + b) - J x ∈ principalUnits A := by
  let n := p.pred; have := of_pos hp.1.pred_pos
  have {m} [NeZero m] := (@HasEnoughRootsOfUnity.prim Ω _ m).choose_spec.toInteger_isPrimitiveRoot
  obtain ⟨hψ, ⟨χ, w⟩, cp, _, _, _, R⟩ := zmodChar_primitive_of_primitive_root p this, PSigma.mk _
    (zmodChar_primitive_of_primitive_root n (.iff_orderOf.2 (exists_mulChar_orderOf (ZMod p)
    (by aesop) this).choose_spec)), n.coprime_of_lt_prime out (p.pred_lt out) Fact.out,
    exists_rat_place_of_prime hp.1
  have := gaussSum_one_left (@hψ 1 out)
  have gn t := by_cases (by aesop) (Dvd.intro _ <| gaussSum_mul_gaussSum_eq_card (χ := χ t) · hψ)
  let G t := DiscreteUnits.ofNeZero _ (RingOfIntegers.ext.mt (ne_zero_of_dvd_ne_zero out (gn t)))
  have {A} h t : valuation A (G t).toMul.1 = 1 := (valuation_eq_one_iff ..).1
    (by_contra (h ∘ mem_centrePrime.1 ∘ (centrePrime ..).mem_of_dvd (gn t)))
  obtain ⟨⟨K, H⟩, S, hS, L⟩ := smul_gaussSum G (by tauto), stickelberger hB G (by tauto) hψ w cp
  have {x m} h d : x ∈ S.range := ((bijective_ofZMod_comp (by simp)).2 S).rec (fun _ e ↦ e ▸
    (·.of_comp (f := ofZMod _).bijective_of_finite.2.exists.1
    (exists_ofZMod (Submodule.torsionBy_le_torsionBy_of_dvd m _ d h)))) hS
  let j := c • G - G ∘ (c • ·)
  use (⇑S).extend (j - j ∘ (-·)) 0, fun hM ↦ forall₂_and.2 ((fun E ↦ ⟨?_, E⟩) fun _ h ↦ ?_)
  obtain ⟨t, ⟨⟩⟩ := this h hM.symm.dvd'
  simp_rw [← map_nsmul, hS.extend_apply]
  and_intros <;> intros; simp [j, H, (rootPowHom ..).2.1 ((map_cycCharMod_mul _ _ t).trans
    (by rw [cycCharMod_eq_iff_unitsRep.1 ‹_› (by simp_all), map_nsmul])), -nsmul_eq_mul]
  simp [*, j, valuationVia]; simp [floorDiff, map_nsmul, ← nsmul_eq_mul, ← L, j]
  obtain ⟨g, e⟩ := exists_smul_emb_eq Gal(Ω/ℚ) ‹_› (star ‹_›) (by bound)
  simp [e, -AlgEquiv.smul_def, (by simp [j, H, IsComplexConj.cycCharMod_eq_neg_one ⟨_, e⟩] :
    j (-t) = galUnitsRep g (j t))]
  obtain ⟨_, ⟨⟩⟩ := this ‹_› ‹_›
  have (t) s (_ : ‹ℕ› • s = 0) : G (t + s) - G t ∈ principalUnits ‹_› := show valuation _ _ < 1 by
    simp [*, valuationVia, (cp.symm.of_dvd_left ‹_›).valuation_eq_one]; exact mem_centrePrime (x :=
    (_ - _ : 𝓞 Ω)).1 (by simp [gaussSum, residue_eq_one_of_pow_prime_eq_one ‹_›, *,
      sum_eq_add_sum_units])
  simp_all [← map_add, ← eq_iff_sub_mem, add_comm, mul_add, mul_right_comm, j]
  rintro x _ r _ ⟨_, ⟨⟩⟩ k
  apply Units.isOfFinOrder_val.1 (isOfFinOrder_of_norm_eq_one (fun A ↦ (A.valuation_le_one
    p).eq_or_lt.rec ?_ ((fun h ↦ (h.ordRat_nonneg_iff _).1 ((h.exists_smul Gal(Ω/ℚ) (R B hB)).rec
    (by simp +contextual [← h.ordRat_smul ·, (E ..).1 _ _ zmod_eq_natCast_val, isUnit_cast_of_dvd,
    smul_comm (r * _), *, smul_comm r, sum_floorDiff k]))) ∘ R A)) ?_) <;> erw
    [toMul_sub] <;> simp +contextual [*, smul_comm]
```

## Lean context

```lean
open AddChar Int MulChar NeZero NumberField QZ QuotientAddGroup ValuationSubring ZMod
  ComplexEmbedding Embeddings

attribute [local simp ←] map_nsmul_eq_pow Finset.mul_sum cast_sum self_sub_fract pow_apply_coe
  QZ.fracRep_mk RingHom.map_pow Submodule.Quotient.mk_eq_zero valuation_le_one_iff map_nsmul
  mul_assoc

attribute [local simp] map_add_eq_mul ne add_div div_sub_one map_eq_zero_iff

variable {r m p : ℕ} [NeZero r] [hp : Fact p.Prime] {B : ClosurePlace} (hB :
  B.valuation p < 1) {v} (c : ℕ) {ψ : AddChar (ZMod p) (𝓞 Ω)} {χ :
  AddChar (ZMod r) (MulChar (ZMod p) (𝓞 Ω))} (g : ZMod r → DiscreteUnits Ω)

include hB
```
