# Mathematical notes on `AlbertBrauerHasseNoether.lean`

Source file `src/Lib/ClassField/Global/AlbertBrauerHasseNoether.lean`

Declarations identified: 23.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Known result: Global class field theory, covering Albert–Brauer–Hasse–Noether, reciprocity,
> existence and norms. Only finite ideles are used, real places are handled by total positivity, and
> existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
> of prime conductor, and the auxiliary character is chosen by B. H. Neumann's covering lemma. Source:
> J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
> theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
> Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).
> 
> Analytic second inequality for norm index; primes of degree one in every coset. Global Artin map as
> product of local symbols: continuity, norm compatibility, splitting of places.
> Albert–Brauer–Hasse–Noether: locally trivial Brauer classes vanish; Artin symbol kills norms.

## `Instance 1`

**Typeclass instance**

Given parameter $K$, $L$, $K$ is a field, $L$ is a field, an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available, parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $w$, provide an instance of $\mathord{\text{w.1.LiesOver}}\left(\mathord{\text{w.below}}\left(K\right).1\right)$.

$$
\mathord{\text{w.1.LiesOver}}\left(\mathord{\text{w.below}}\left(K\right).1\right)
$$

**Lean declaration (line 20)**

```lean
instance {K L} [Field K] [Field L] [Algebra K L] (w : FinPlace L) : w.1.LiesOver (w.below K).1
```

## `FinPlace.ncard_above_mul_ef_eq_finrank`

> The formula efg = n: for L/K a Galois extension of number fields and w a prime of L, the
> number of primes of L over the same prime of K, times e(w)f(w), equals [L:K].

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 27)**

```lean
lemma FinPlace.ncard_above_mul_ef_eq_finrank [Algebra K L] (w : FinPlace L) [IsGalois K L] :
  {u : FinPlace L | u.below K = w.below
  K}.ncard * (w.1.ramificationIdx (𝓞 K) * w.1.inertiaDeg (𝓞 K)) = finrank K L := by
  rw [← card_aut_eq_finrank, ← (w.below K).1.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (𝓞 L), Ideal.ramificationIdxIn_eq_ramificationIdx _ w Gal(L/K), Ideal.inertiaDegIn_eq_inertiaDeg
    _ w Gal(L/K), ← Set.ncard_congr' (.trans (.subtypeEquivRight _) (equivPrimesOver _ (ne_bot _)))]
  simp [← Ideal.liesOver_iff_dvd_map (isPrime _).1, Ideal.liesOver_iff,
    IsDedekindDomain.HeightOneSpectrum.ext_iff]; tauto
```

## `exists_mul_prod_eq_one`

> Let ψ and finitely many c_i be homomorphisms from a monoid to ℂ, with ψ(x) = 1 whenever no
> c_i(x) is −1. Then ψ times the product of some subset of the c_i is trivial.

**Lemma**

For any parameter $G$, $\iota$, parameter of type $G \mathbin{\text{→*}} \mathbb{C}$ $\psi$, parameter $c$, assuming $G$ is a monoid and $\iota$ is a finite type and For any parameter $x$, if (For any parameter $i$, $c\left(i, x\right)$ does not equal $-1$), then $\psi\left(x\right)$ equals $1$ (denoted by $h$), There exists parameter of type $\mathord{\text{Finset}}\left(\iota\right)$ $T$ such that $\psi \cdot \mathord{\text{T.prod}}\left(c\right)$ equals $1$.

$$
\begin{gathered}
\forall\, G, \iota,\; \left[\mathord{\text{Monoid}}\left(G\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \psi : G \mathbin{\text{→*}} \mathbb{C},\; c,\; h : \forall\, x,\quad \left(\forall\, i,\quad c\left(i, x\right) \ne -1\right) \Longrightarrow \psi\left(x\right) = 1, \\
\exists\, T : \mathord{\text{Finset}}\left(\iota\right),\quad \psi \cdot \mathord{\text{T.prod}}\left(c\right) = 1
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma exists_mul_prod_eq_one {G ι} [Monoid G] [Fintype ι] (ψ : G →* ℂ) c
    (h : ∀ x, (∀ i, c i x ≠ -1) → ψ x = 1) : ∃ T : Finset ι, ψ * T.prod c = 1
```

## `exists_hasPrimeDensity_ray_char`

> Let W be an open subgroup of the finite ideles containing the totally positive elements of
> K, f a complex character of the quotient. The f(ϖ_v) have density 1 − m (f trivial) or −m
> (otherwise), for some m ≥ 0.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 48)**

```lean
lemma exists_hasPrimeDensity_ray_char (h : W.IsOpen) (h' : ∀ x, IsTotallyPositive x.1 →
  principalIdele (x : Kˣ) ∈ W) (f : AddChar (Additive (_ ⧸ W)) ℂ) : ∃ m : ℕ,
  HasPrimeDensity (fun v ↦ f (.ofMul ⟦locIdele v (uniformizer v)⟧)) (ite (f = 0) 1 0 - m) := by
  split; use 0; simp_all [hasPrimeDensity_const]
  let ψ := f.toMonoidHom.comp (mk' W)
  have l := le_comap_mk' W f.toMonoidHom.ker
  cases exists_mul_prod_eq_one (ψ.comp principalIdele) (fun w ↦
    ⟨⟨fun x ↦ Φ w x.1 / ‖Φ w x‖, by simp⟩, by simp [field]⟩) fun x H ↦ l (h' x fun φ ↦ not_le.1
    (H (.mk (Complex.ofRealHom.comp φ)) <| by simp [Φ, abs_of_nonpos ·, IsSelfAdjoint, ext_iff]))
  exact (IsHeckeOfType.exists_hasPrimeDensity (n := piecewise ‹_› 1 0)
    ⟨ψ.ker_toHomUnits.substr (isOpen_mono l h), by simp_all [piecewise, ext_iff]⟩ Set.finite_empty
    (‹¬_› <| by ext ⟨⟩; congrm $(·) _)).2.imp (by simp [heckeCoeff]; tauto)
```

## `second_inequality`

> Second inequality: for L/K Galois, an open subgroup W of the finite ideles containing
> totally positive elements and norms from L has finite index at most [L:K], and every coset
> contains ϖ_v for infinitely many v of prime norm.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 64)**

```lean
lemma second_inequality L [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (h : W.IsOpen)
    (h' : ∀ x, IsTotallyPositive x.1 → principalIdele (x : Kˣ) ∈ W) (h₁ : ∀ y,
  .map (adeleNorm K L) y ∈ W) : FiniteIndex W ∧ W.index ≤ finrank K L ∧ ∀ a, ∃ᶠ v in .cofinite,
  v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W := by
  choose _ m hm using
    And.intro (finiteIndex_idele_subgroup_of_isOpen W h h') (exists_hasPrimeDensity_ray_char h h')
  have := (hasPrimeDensity_card_degree_one L W.index).re_le_re (.sum (finrank K L) hm)
    ((eventually_unramified (mk' W)
    (by simpa)).mono fun v h _ ↦ (Set.ofPred _).eq_empty_or_nonempty.elim
    (· ▸ by simp [← mul_sum, sum_apply_eq_ite, apply_ite, mul_nonneg]) (by
    rintro ⟨w, ⟨⟩, q⟩
    specialize h (uniformizer _ / localNorm K w (uniformizer w))
    simp_all [v_localNorm (f := 1), ← adeleNorm_locIdele, index, (eq_one_iff _).2]
    grw [(Finite.card_range_le _).trans' (Set.ncard_le_ncard fun _ ↦
      (w.exists_gal_comap_eq ·.1.symm)), card_aut_eq_finrank]))
  have := (Nat.cast_pos.2 Nat.card_pos).trans_le this
  use ‹_›, ?_, fun c H ↦ ((HasPrimeDensity.sum (· (.ofMul c⁻¹)) hm).re_le_re
    (hasPrimeDensity_const 0) (H.mono ?_)).not_gt ?_ <;> simp_all [← Nat.cast_sum, ← mul_sum,
    finrank_pos, ← map_add_eq_mul, sum_apply_eq_ite, neg_add_eq_sub, eq_iff_div_mem]
```

## `IsPlaceOver.ncard_above_mul_relIndex`

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 91)**

```lean
lemma IsPlaceOver.ncard_above_mul_relIndex : {u : FinPlace L | u.below K =
  v}.ncard * U.relIndex (decompGroup Γ A) = finrank K L := h.exists_above.elim fun u H ↦
  .trans (by grind [h.ramification_in_tower U H.1]) u.ncard_above_mul_ef_eq_finrank
```

## `IsPlaceOver.split_completely`

> Let L ⊂ Ω be finite Galois over K, and let U = Gal(Ω/L) contain the decomposition group of a
> place A over v. Then every prime u of L above v has the norm of v and is fixed by no σ ≠ 1
> in Gal(L/K).

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $u$, assuming $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ is less than or equal to $U$ (denoted by $H$) and $\mathord{\text{FinPlace.below}}\left(K, u\right)$ equals $v$ (denoted by $k$), $\mathord{\text{u.q}}$ equals $\mathord{\text{v.q}}$ and (For any parameter $\sigma$, if $\sigma$ does not equal $\left(1 : \mathord{\text{Gal}}\left(\frac{L}{K}\right)\right)$, then $\mathord{\text{u.comap}}\left(\sigma\right)$ does not equal $u$).

$$
\begin{gathered}
\forall\, H : \mathord{\text{decompGroup}}\left(\Gamma, A\right) \le U,\; u : \mathord{\text{FinPlace}}\left(L\right),\; k : \mathord{\text{FinPlace.below}}\left(K, u\right) = v, \\
\mathord{\text{u.q}} = \mathord{\text{v.q}} \land \left(\forall\, \sigma,\quad \sigma \ne \left(1 : \mathord{\text{Gal}}\left(\frac{L}{K}\right)\right) \Longrightarrow \mathord{\text{u.comap}}\left(\sigma\right) \ne u\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma IsPlaceOver.split_completely (H : decompGroup Γ A ≤ U) (u : FinPlace L) (k :
  FinPlace.below K u = v) : u.q = v.q ∧ ∀ σ ≠ (1 : Gal(L/K)), u.comap σ ≠
  u
```

## `IsPlaceOver.range_abelianLift_artinAt`

> For A lying over v and a character χ of Γ, the image of K_v^× under χ∘Art_v equals the image
> under χ of the decomposition group of A.

**Lemma**

$\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(\mathord{\text{artinAt}}\left(\Gamma, v\right)\right).\mathord{\text{range}}$ equals $\mathord{\text{decompGroup}}\left(\Gamma, A\right).\mathord{\text{map}}\left(\mathord{\text{toHom}}\left(\chi\right)\right)$.

$$
\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(\mathord{\text{artinAt}}\left(\Gamma, v\right)\right).\mathord{\text{range}} = \mathord{\text{decompGroup}}\left(\Gamma, A\right).\mathord{\text{map}}\left(\mathord{\text{toHom}}\left(\chi\right)\right)
$$

**Lean declaration (line 110)**

```lean
lemma IsPlaceOver.range_abelianLift_artinAt : ((abelianLift χ).comp (artinAt Γ v)).range =
  (decompGroup Γ A).map (toHom χ)
```

## `IsPlaceOver.artinAt_trivial_iff_decompGroup_le`

**Lemma**

(For any parameter $x$, $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, v, x\right)\right)$ equals $1$) if and only if $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ is less than or equal to $\mathord{\text{ker}}\left(\chi\right)$.

$$
\left(\forall\, x,\quad \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, v, x\right)\right) = 1\right) \iff \mathord{\text{decompGroup}}\left(\Gamma, A\right) \le \mathord{\text{ker}}\left(\chi\right)
$$

**Lean declaration (line 116)**

```lean
lemma IsPlaceOver.artinAt_trivial_iff_decompGroup_le : (∀ x, abelianLift χ (artinAt Γ v x) = 1) ↔
  decompGroup Γ A ≤ ker χ
```

## `IsPlaceOver.artinAt_units_trivial_iff_unramified`

**Lemma**

(For any parameter $x$, if $\mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\right)$ equals $1$, then $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, v, x\right)\right)$ equals $1$) if and only if $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ is less than or equal to $\mathord{\text{ker}}\left(\chi\right)$.

$$
\left(\forall\, x,\quad \mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\right) = 1 \Longrightarrow \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, v, x\right)\right) = 1\right) \iff \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \le \mathord{\text{ker}}\left(\chi\right)
$$

**Lean declaration (line 120)**

```lean
lemma IsPlaceOver.artinAt_units_trivial_iff_unramified :
  (∀ x, Valued.v x.1 = 1 → abelianLift χ (artinAt Γ v x) = 1) ↔ inertiaGroup Γ A ≤ ker
  χ
```

## `IsPlaceOver.abelianLift_artinAt_of_unramified`

> Let A lie over v, χ be trivial on the inertia group of A and φ an arithmetic Frobenius at A.
> Then χ(Art_v x) = −ord_v(x)·χ(φ) for x ∈ K^×.

**Lemma**

For any parameter $\varphi$, parameter of type $\mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \varphi\right)$ $\mathord{\text{hφ}}$, parameter $x$, assuming $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ is less than or equal to $\mathord{\text{ker}}\left(\chi\right)$ (denoted by $c$), $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, v, \mathord{\text{ideleAt}}\left(v, \mathord{\text{principalIdele}}\left(x\right)\right)\right)\right)$ equals $\mathord{\text{.ofAdd}}\left(-\left(-\mathord{\text{v.valuation}}\left(K, x\right).\mathord{\text{log}} \cdot \mathord{\text{χ.1}}\left(\varphi\right)\right)\right)$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \le \mathord{\text{ker}}\left(\chi\right),\; \varphi,\; \mathord{\text{hφ}} : \mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \varphi\right),\; x, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, v, \mathord{\text{ideleAt}}\left(v, \mathord{\text{principalIdele}}\left(x\right)\right)\right)\right) = \mathord{\text{.ofAdd}}\left(-\left(-\mathord{\text{v.valuation}}\left(K, x\right).\mathord{\text{log}} \cdot \mathord{\text{χ.1}}\left(\varphi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma IsPlaceOver.abelianLift_artinAt_of_unramified (c : inertiaGroup Γ A ≤ ker χ) {φ} (hφ :
  IsFrob A v.q φ) x : abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) =
  .ofAdd (-(-(v.valuation K x).log • χ.1 φ))
```

## `QZChar.eventually_artinAt_eq_one`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 138)**

```lean
lemma QZChar.eventually_artinAt_eq_one : ∀ᶠ a in nhds 1, a ∈ idelesUnitOff ∅ ∧ ∀ v,
  abelianLift χ (artinAt Γ v (ideleAt v a)) = 1 := .mono (((isOpen_idelesUnitOff _).inter
  (Finite.isOpen_biInter (finite_ramified (isOpen_ker χ)) fun v _ ↦ (continuous_iff_isOpen_ker.1
  (continuous_hom_locField_units _) χ).preimage_of_continuous)).mem_nhds (by simp)) fun a ⟨h, H⟩ ↦
  ⟨h, fun v ↦ by_cases (fun n ↦ (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_unramified χ).2
  (n _ v.isPlaceOver_placeOver) _ (mem_idelesUnitOff.1 h _ id)) (mem_iInter₂.1 H _)⟩
```

## `abelianLift_artinMap_eq_finprod`

> For every character χ of Γ and finite idele a, χ(Art a) is the finitely supported product
> over the finite places v of χ(Art_v a_v).

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 147)**

```lean
@[local simp] lemma abelianLift_artinMap_eq_finprod : ∀ χ a, abelianLift χ (artinMap Γ a) = ∏ᶠ v,
  abelianLift χ (artinAt Γ v (ideleAt
  v a)) := have s χ a := (finite_ramified (isOpen_ker χ)).mp (.mono (finite_idele_val_ne_one a)
    fun v e n ↦ ((FinPlace.isPlaceOver_placeOver v).artinAt_units_trivial_iff_unramified χ).2
    (n _ (FinPlace.isPlaceOver_placeOver v)) (ideleAt v a) e)
  Classical.epsilon_spec (exists_hom_abelianLift_eq (.mk' (fun a ↦ .mk' _ fun χ ξ ↦
    .symm ((finprod_mul_distrib _ (s ξ a.toMul)).symm.trans (finprod_congr
    (by rcases artinAt _ · _; rfl)))) (by aesop (add simp (finprod_mul_distrib (s ..) (s ..))))))
```

## `continuous_artinMap`

> The global Artin map from the finite ideles of K to the abelianisation of Γ is continuous.

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right)
$$

**Lean declaration (line 157)**

```lean
@[fun_prop] lemma continuous_artinMap : Continuous (artinMap Γ)
```

## `artinMap_locIdele`

> The global Artin map sends the idele with the single component x at v to the local Artin
> symbol Art_v x.

**Lemma**

For any parameter $v$, $x$, $\mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{locIdele}}\left(v, x\right)\right)$ equals $\mathord{\text{artinAt}}\left(\Gamma, v, x\right)$.

$$
\begin{gathered}
\forall\, v, x, \\
\mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{locIdele}}\left(v, x\right)\right) = \mathord{\text{artinAt}}\left(\Gamma, v, x\right)
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
@[simp] lemma artinMap_locIdele v x : artinMap Γ (locIdele v x) = artinAt Γ v x
```

## `artinMap_adeleNorm`

> Norm compatibility: let j: Ω → Ω extend K → L, and g ∈ Gal(Ω/K), g' ∈ Gal(Ω/L) satisfy jg =
> g'j. If Art_L y is the class of g', then Art_K of the norm of y is the class of g.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 169)**

```lean
lemma artinMap_adeleNorm {L} [Field L] [EmbeddedNumberField L] [Algebra K L] [MulSemiringAction Γ Ω]
  [G : IsProGalois Γ K Ω] {Γ'} [Group Γ'] [TopologicalSpace Γ'] [MulSemiringAction Γ' Ω]
  [IsProGalois Γ' L Ω] {y} {g : Γ} {g' : Γ'} (hy : artinMap Γ' y = g') (j : Ω →+* Ω := 1) (hj : ∀ x,
  j (algebraMap K Ω x) = algebraMap L Ω (algebraMap K L x) := by simp) (h : ∀ z, j (g • z) =
  g' • j z := by tauto) : artinMap Γ (y.map (adeleNorm K L)) = g := (exists_galois_restrict ..).elim
  fun φ hφ ↦ G.faithful.1 (j.injective <| h _ ▸ hφ _ ·) ▸ abelianization_ext fun χ ↦ .trans
  (mem_of_locIdele_mem (H := ((abelianLift χ).comp (.comp ..)).eqLocus ((abelianLift (QZChar.comap φ
  _)).comp _)) (by apply isClosed_eq <;> simp <;> fun_prop) (FinPlace.isPlaceOver_placeOver · |>
  fun h ↦ congr(id $(by simpa [adeleNorm_locIdele, h.artinAt_eq_of_localArtin_eq (Quotient.out_eq
  _).symm] using! (congrArg _ (IsPlaceOver.artinAt_eq_of_localArtin_eq (by simp [hj ·,
  val_comap_lt_one, ← h _]) ((h.localArtin_adeleNorm _ j hφ hj).1 (by simp)))))))) (congrArg _ hy)
```

## `map_adeleNorm_principalIdele`

**Lemma**

For any type $K$, $L$, parameter $x$, assuming $K$ is a field and an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available and $L$ is a field and an instance of $\mathord{\text{NumberField}}\left(L\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available, $\mathord{\text{principalIdele}}\left(x\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right)\right)$ equals $\mathord{\text{principalIdele}}\left(\mathord{\text{x.map}}\left(\mathord{\text{Algebra.norm}}\left(K\right)\right)\right)$.

$$
\begin{gathered}
\forall\, K, L : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{NumberField}}\left(K\right)\right],\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{NumberField}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, L\right)\right],\; x, \\
\mathord{\text{principalIdele}}\left(x\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right)\right) = \mathord{\text{principalIdele}}\left(\mathord{\text{x.map}}\left(\mathord{\text{Algebra.norm}}\left(K\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
@[local simp] lemma map_adeleNorm_principalIdele {K L : Type} [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L] x : (principalIdele x).map (adeleNorm K L) =
  principalIdele (x.map (Algebra.norm K))
```

## `adeleNorm_mem_closure`

**Lemma**

For any type $K$, $L$, parameter $y$, $v$, assuming $K$ is a field and an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available and $L$ is a field and an instance of $\mathord{\text{NumberField}}\left(L\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available, $\mathord{\text{adeleNorm}}\left(K, L, y, v\right)$ belongs to $\mathord{\text{\_root\_.closure}}\left(\left(\mathord{\text{.range}}\left(\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right) \mathbin{<\!|} \mathord{\text{Algebra.norm}}\left(K, \left(S := L\right), \mathord{\cdot}\right)\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, K, L : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{NumberField}}\left(K\right)\right],\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{NumberField}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, L\right)\right],\; y, v, \\
\mathord{\text{adeleNorm}}\left(K, L, y, v\right) \in \mathord{\text{\_root\_.closure}}\left(\left(\mathord{\text{.range}}\left(\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right) \mathbin{<\!|} \mathord{\text{Algebra.norm}}\left(K, \left(S := L\right), \mathord{\cdot}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
lemma adeleNorm_mem_closure {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] {y v} : adeleNorm K L y v ∈ _root_.closure (.range (algebraMap K _ <| Algebra.norm K
    (S := L) ·))
```

## `abelianLift_artinAt_of_mem_closure`

> Let the continuous character χ : Γ → ℚ/ℤ cut out the finite extension L of K. If u ∈ K_v^×
> is a limit in K_v of norms from L to K, then χ vanishes on the local Artin symbol Art_v(u).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 196)**

```lean
lemma abelianLift_artinAt_of_mem_closure {v : FinPlace K} {u} (h : u.1 ∈ _root_.closure
    (.range (algebraMap K _ <| Algebra.norm K (S := L) ·)) := by exact adeleNorm_mem_closure) :
  abelianLift χ (artinAt Γ v u) = 1 := Units.isOpenMap_val.preimage_closure_subset_closure_preimage
  h _ ⟨⟨((continuous_abelianLift χ).comp (continuous_hom_locField_units _)).1 {1}ᶜ ⟨⟩⟩, fun w ⟨z,
  e⟩ ↦ (Units.ext e : ideleAt v (principalIdele (.map (Algebra.norm K) (.mk0 z (by simpa [·] using
  e.symm)))) = w) ▸ v.isPlaceOver_placeOver.abelianLift_artinAt_eq_one_iff.2
  (congrArg _ ((cyclicClass_eq_zero_iff_norm _).2 ⟨_, rfl⟩))⟩
```

## `abelianLift_artinMap_adeleNorm`

**Lemma**

For any parameter $y$, $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), y\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), y\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 204)**

```lean
@[simp] lemma abelianLift_artinMap_adeleNorm y :
  abelianLift χ (artinMap Γ (.map (adeleNorm K L) y)) = 1
```

## `exists_localNorm_of_abelianLift_artinAt`

> Let L be the field cut out by the character χ, w a finite place of L above v. Every x in
> K_v^× with χ(Art_v x) trivial is the local norm of an element of L_w^×.

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $w$, parameter $x$, assuming $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, \mathord{\text{\_}}, x\right)\right)$ equals $1$ (denoted by $\mathord{\text{hx}}$), There exists parameter $y$ such that $\mathord{\text{localNorm}}\left(K, w, y\right)$ equals $x$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{FinPlace}}\left(L\right),\; x,\; \mathord{\text{hx}} : \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, \mathord{\text{\_}}, x\right)\right) = 1, \\
\exists\, y,\quad \mathord{\text{localNorm}}\left(K, w, y\right) = x
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma exists_localNorm_of_abelianLift_artinAt {w : FinPlace L} {x} (hx : abelianLift χ (artinAt Γ _
  x) = 1) : ∃ y, localNorm K w y = x
```

## `relIndex_mul_index_sup`

> Let f : E → G be a homomorphism to a commutative group, J, N subgroups of G with f(E)·J = G,
> and U = f⁻¹J. Then [G : f(E)(N ∩ J)] · [U : U ∩ f⁻¹N] = [J : J ∩ N].

**Lemma**

For any parameter $E$, $G$, parameter of type $E \mathbin{\text{→*}} G$ $f$, parameter $J$, $N$, $U$, assuming $E$ is a group and $G$ is a commutative group and $\mathord{\text{f.range}} \sqcup J$ equals $\top$ (denoted by $h$) and For any parameter $x$, $f\left(x\right)$ belongs to $J$ if and only if $x$ belongs to $U$ (denoted by $e$), $\mathord{\text{N.comap}}\left(f\right).\mathord{\text{relIndex}}\left(U\right) \cdot \left(\mathord{\text{f.range}} \sqcup N \sqcap J\right).\mathord{\text{index}}$ equals $\mathord{\text{N.relIndex}}\left(J\right)$.

$$
\begin{gathered}
\forall\, E, G,\; \left[\mathord{\text{Group}}\left(E\right)\right],\; \left[\mathord{\text{CommGroup}}\left(G\right)\right],\; f : E \mathbin{\text{→*}} G,\; J, N, U,\; h : \mathord{\text{f.range}} \sqcup J = \top,\; e : \forall\, x,\quad f\left(x\right) \in J \iff x \in U, \\
\mathord{\text{N.comap}}\left(f\right).\mathord{\text{relIndex}}\left(U\right) \cdot \left(\mathord{\text{f.range}} \sqcup N \sqcap J\right).\mathord{\text{index}} = \mathord{\text{N.relIndex}}\left(J\right)
\end{gathered}
$$

**Lean declaration (line 217)**

```lean
lemma relIndex_mul_index_sup {E G} [Group E] [CommGroup G] {f : E →* G} {J N U} (h :
  f.range ⊔ J = ⊤) (e : ∀ {x}, f x ∈ J ↔ x ∈ U) : (N.comap f).relIndex U * (f.range ⊔ N ⊓ J).index =
  N.relIndex J
```

## `albert_brauer_hasse_noether`

> Albert–Brauer–Hasse–Noether: a class in Br(K) = H²(Γ, Ω^×), K a number field, is zero if it
> dies on every decomposition group at a finite place and on some open subgroup containing all
> complex conjugations.
> 
> Known result: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence,
> norms.

**Lemma**

For any parameter $\alpha$, parameter of type $\mathord{\text{OpenSubgroup}}\left(\Gamma\right)$ $U$, assuming For any parameter of type $\mathord{\text{ClosurePlace}}$ $A$, parameter of type $\mathord{\text{FinPlace}}\left(K\right)$ $v$, if $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ holds, then $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \alpha\right)$ equals $0$ (denoted by $h$) and For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $c$ belongs to $U$ (denoted by $c$) and $\mathord{\text{resH2}}\left(\mathord{\text{\_}}, U, \alpha\right)$ equals $0$ (denoted by $e$), $\alpha$ equals $0$.

$$
\begin{gathered}
\forall\, \alpha,\; h : \forall\, A : \mathord{\text{ClosurePlace}},\;v : \mathord{\text{FinPlace}}\left(K\right),\quad \mathord{\text{IsPlaceOver}}\left(A, v\right) \Longrightarrow \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \alpha\right) = 0,\; U : \mathord{\text{OpenSubgroup}}\left(\Gamma\right),\; c : \forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow c \in U,\; e : \mathord{\text{resH2}}\left(\mathord{\text{\_}}, U, \alpha\right) = 0, \\
\alpha = 0
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
lemma albert_brauer_hasse_noether α (h : ∀ {A : ClosurePlace} {v : FinPlace K}, IsPlaceOver A v →
  (unitsModule Γ).resH2 (decompGroup Γ A) α = 0)
  (U : OpenSubgroup Γ) (c : ∀ c, IsComplexConj c → c ∈ U) (e : resH2 _ U α = 0) : α = 0
```

## Lean context

```lean
open NumberField InfinitePlace AddChar QZChar DFunLike DiscreteModule Finset Fint Function IsGalois
  Module MulSemiringAction NeZero QuotientGroup SUnit Subgroup IsDedekindDomain.HeightOneSpectrum

variable {K L} [Field K] [Field L] [NumberField K] [NumberField L] {W : Subgroup (𝔸f K)ˣ}

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K] {A :
  ClosurePlace} {v : FinPlace K} (χ : QZChar Γ) {L : Type*} [Field L] [EmbeddedNumberField L]
  [Algebra K L] (h : IsPlaceOver A v) [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] (U :
  Subgroup Γ) [IsGalois K L] [IsScalarTower K L Ω] [Fact U.IsOpen] [IsProGalois U L Ω]

include h

variable {U}

omit h

open _root_.Set in

omit [MulSemiringAction Γ Ω] G

variable {Γ K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] {χ : QZChar Γ} [IsProGalois (ker χ) L Ω]
```
