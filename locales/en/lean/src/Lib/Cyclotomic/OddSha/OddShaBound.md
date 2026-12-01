# Mathematical notes on `OddShaBound.lean`

Source file `src/Lib/Cyclotomic/OddSha/OddShaBound.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Bound for the odd part of a twisted Tate–Shafarevich group of an abelian CM field.
> Only an upper bound is proved here, without the main conjecture, and small primes are handled by a
> crude count of ray class group generators. One non-zero integer, at most an explicit quantity times
> the class number, bounds the lengths at all primes including 2. Source: B. Mazur, A. Wiles, Class
> fields of abelian extensions of Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42
> (1992), Thm 3.2.
> 
> This file: Ray class group generators detect cocycles unramified off l; crude count by Minkowski.
> One non-zero integer, at most an explicit quantity times the class number, bounds lengths of odd
> Tate-twisted Sha groups at all primes.

## `exists_detecting_points_cocycles`

> For E ⊆ ℚ(ζ_N) and l prime, some finite s ⊆ G_E, with #s ≤ y²⁰ whenever N ≤ y and l ≤ y²,
> detects the locally constant O/lⁿ(−e)-valued cocycles unramified off l, for all n, e and O
> with `PadicIntegerRing` O l.

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 19)**

```lean
lemma exists_detecting_points_cocycles {N E} [NeZero N] [Field E] [EmbeddedNumberField E] (h : ∀ x,
  algebraMap E Ω x ∈ cycloField N) l [ThePrime l] : ∃ s : Finset _, (∀ y, N ≤ y → l ≤ y ^ 2 →
  s.card ≤ y ^ 20) ∧ ∀ {O} [CommRing O] [PadicIntegerRing O l] {n e}, ∀ z ∈ selmerModule (tateTwist
  l E O e) (placesDividing E l) ∅ (QuotSpan (l ^ n : O)), (∀ g ∈ s, z g = 0) → z = 0 := by
  set M := N * l ^ 2 with hM
  let r (g : cycloGalGroup M) :=
    {g.1 with commutes' := (h · ⟨_, cycCharMod_eq_one_of_dvd ⟨_, hM⟩ g.2⟩)}
  let f := cycCharMod (Γ := Gal(Ω/E)) Ω M
  have : 2 < M := by nlinarith [pos N, (Fact.out : 1 < l)]
  obtain ⟨⟨i, j⟩, _⟩ := index_pow_at_places_le M (placesDividing (cycloField M) l),
    isTotallyComplex (cycloField M) this
  choose ι _ b m hm hh H using exists_detecting_points_hom (cycloGalGroup M) _ M i
  refine ⟨.image (Sum.elim (invFun f) (r ∘ b)) .univ, fun y a c ↦ Finset.card_image_le.trans ?_,
    @fun O _ _ n _ z s t ↦
    (fun k (h : l ^ k • z = 0) ↦ ?_) n (funext₂ (by simp [↓nsmul_quot_eq_zero]))⟩
  · have d {p : Ideal ℤ} [p.IsMaximal] (h : p ≠ ⊥) : (IsDedekindDomain.primesOverFinset p
        (NumberField.RingOfIntegers (cycloField M))).card ≤ Module.finrank ℚ (cycloField M) := by
      rw [← NumberField.RingOfIntegers.rank, ← sum_ramification_inertia_eq_finrank p,
        ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset h, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
      exact Finset.sum_le_sum fun q _ ↦ mul_pos (ramificationIdx_pos ..) (inertiaDeg_pos ..)
    apply Nat.le_of_dvd at hh
    grw [classNumber_le, j, natAbs_discr M, Nat.div_le_self, M.lt_two_pow_self.le, ← hm,
      Set.ncard_congr' (.trans (.subtypeEquivRight (by simp [placesDividing]))
      (equivPrimesOver _ (p := span {(l : ℤ)}) _)), ← IsDedekindDomain.coe_primesOverFinset] at hh
    simp [← pow_mul, ← pow_add, pow_le_pow_iff_right₀] at *
    grw [d, finrank M, Nat.totient_le, hM, a, c] at *
    nlinarith [Nat.zero_le (y ^ 15)]
    all_goals first | omega | simp [ne, NumberField.classNumber, Ne.pos, i]
  induction' k with _ ih generalizing z <;> ext1 g; simp [↓← h]
  replace h := ih _ (nsmul_mem s M) (by simp [t · ·]) (by grind)
  obtain ⟨A, u, -, c⟩ := (mem_selmerModule_iff.1 s).imp_left fun m x y ↦ (m (r x) y).trans (congrArg
    _ (by simpa [cycPowDirichlet, tateTwist, -map_inv] using! (cycPowDirichlet_smul_eq_self (O :=
    O) (ψ := 1) (cycCharMod_eq_one_of_dvd (one_mul M).dvd x⁻¹.2) congr($h y)).1))
  erw [← div_mul_cancel g, A ⟨(g / _).restrictScalars _, f.div_mem_ker_iff.2 _⟩, t (invFun f (f g)),
    congrFun ((@H _ _ (z <| r ·) (c.comp_continuous (continuous_of_equivariant_emb 1)) (A · <| r ·)
    congr($h ∘ r) (FinPlace.isPlaceOver_placeOver · |> fun o k y a ↦ u (r y) (o.isPlaceOver_below
    (K := ℚ).exists_above.imp fun w ⟨p, _⟩ ↦ ⟨k ∘ o.valuation_natCast_lt_one_iff.1 ∘
    p.valuation_natCast_lt_one_iff.2, _, p, a⟩))).2 (by simp [t]))] <;> simp [invFun_eq]
```

## `exists_length_shaOdd_le`

> For a CM field E in ℚ(ζ_N), some integer 1 ≤ X ≤ 2^{4(N+t+3)^27}·h_E, h_E the class number,
> has length of `shaOdd` in O/lⁿ(−e) at most v(X), for all primes l, 0 ≤ e < t, n,
> and characteristic zero discrete valuation rings (O, v) over ℤ_l with all O/l^m finite,
> containing a primitive root of unity of order the exponent of (ℤ/N)^×.
> 
> Known result: Bound for the odd part of a twisted Tate–Shafarevich group of an abelian CM field.

**Lemma**

For any parameter $N$, $t$, parameter $E$, assuming $N$ is nonzero and $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(E, \Omega\right)$ is available and For any parameter $x$, $\mathord{\text{algebraMap}}\left(E, \Omega, x\right)$ belongs to $\mathord{\text{cycloField}}\left(N\right)$ (denoted by $h$), There exists parameter $X$ such that $X$ does not equal $0$ and ($X$ is less than or equal to $2^{4 \cdot \left(N + t + 3\right)^{27}} \cdot \mathord{\text{classNumber}}\left(E\right)$ and (For any parameter $l$, parameter $O$, assuming an instance of $\mathord{\text{ThePrime}}\left(l\right)$ is available and $O$ is a commutative ring and an instance of $\mathord{\text{PadicIntegerRing}}\left(O, l\right)$ is available, if $\mathord{\text{HasEnoughRootsOfUnity}}\left(O, \mathord{\text{Monoid.exponent}}\left(\mathord{\text{ZMod}}\left(N\right), \mathord{\text{ˣ}}\right)\right)$ holds, then For any parameter $e$, if $e$ is less than $t$, then For any parameter $n$, $\mathord{\text{Module.length}}\left(O, \mathord{\text{shaOdd}}\left(l, E, O, e, n\right)\right)$ is less than or equal to $\mathord{\text{addVal}}\left(O, X\right)$)).

$$
\begin{gathered}
\forall\, N, t,\; \left[N\ne 0\right],\; E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; \left[\mathord{\text{IsCMField}}\left(E\right)\right],\; \left[\mathord{\text{Algebra}}\left(E, \Omega\right)\right],\; h : \forall\, x,\quad \mathord{\text{algebraMap}}\left(E, \Omega, x\right) \in \mathord{\text{cycloField}}\left(N\right), \\
\exists\, X,\quad X \ne 0 \land X \le 2^{4 \cdot \left(N + t + 3\right)^{27}} \cdot \mathord{\text{classNumber}}\left(E\right) \land \left(\forall\, l,\;\left[\mathord{\text{\_L}} : \mathord{\text{ThePrime}}\left(l\right)\right],\;O,\;\left[\mathord{\text{CommRing}}\left(O\right)\right],\;\left[\mathord{\text{PadicIntegerRing}}\left(O, l\right)\right],\quad \mathord{\text{HasEnoughRootsOfUnity}}\left(O, \mathord{\text{Monoid.exponent}}\left(\mathord{\text{ZMod}}\left(N\right), \mathord{\text{ˣ}}\right)\right) \Longrightarrow \left(\forall\, e,\quad e < t \Longrightarrow \left(\forall\, n,\quad \mathord{\text{Module.length}}\left(O, \mathord{\text{shaOdd}}\left(l, E, O, e, n\right)\right) \le \mathord{\text{addVal}}\left(O, X\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma exists_length_shaOdd_le N t [NeZero N] E [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (h : ∀ x, algebraMap E Ω x ∈ cycloField N) : ∃ X ≠ 0, X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber
  E ∧ ∀ l [_L : ThePrime l] O [CommRing O] [PadicIntegerRing O l], HasEnoughRootsOfUnity O
  (Monoid.exponent (ZMod N)ˣ) → ∀ e < t, ∀ n, Module.length O (shaOdd l E O e n) ≤ addVal O X
```

## Lean context

```lean
open Function Ideal NeZero IsCyclotomicExtension.Rat IsDedekindDomain.HeightOneSpectrum

open Nat DirichletCharacter Finset IsDiscreteValuationRing MulAut NumberField Pointwise

attribute [local simp] smul_sum classNumber_ne_zero cycInv mul_assoc smul_smul smul_sub tateTwist
```
