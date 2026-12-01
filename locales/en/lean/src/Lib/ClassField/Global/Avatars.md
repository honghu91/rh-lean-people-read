# Mathematical notes on `Avatars.lean`

Source file `src/Lib/ClassField/Global/Avatars.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
> (known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).
> 
> This file: Existence theorem of class field theory for totally complex fields, by Kummer counting.
> p-adic avatar of algebraic Hecke characters over totally complex fields; values off p.

## `adeleNorm_adeleNorm`

**Lemma**

assuming an instance of $\mathord{\text{Algebra}}\left(K, M\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(L, M\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(K, L, M\right)$ is available, For any parameter $y$, $\mathord{\text{adeleNorm}}\left(K, L, \mathord{\text{adeleNorm}}\left(L, M, y\right)\right)$ equals $\mathord{\text{adeleNorm}}\left(K, M, y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(K, M\right)\right],\; \left[\mathord{\text{Algebra}}\left(L, M\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(K, L, M\right)\right], \\
\forall\, y, \\
\mathord{\text{adeleNorm}}\left(K, L, \mathord{\text{adeleNorm}}\left(L, M, y\right)\right) = \mathord{\text{adeleNorm}}\left(K, M, y\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
@[simp] lemma adeleNorm_adeleNorm [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    ∀ y, adeleNorm K L (adeleNorm L M y) = adeleNorm K M y
```

## `idelesPowAt`

> The group of finite ideles of K whose component at every place v in S is an n-th power in
> K_v^×.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 21)**

```lean
noncomputable abbrev idelesPowAt := ⨅ v : S, (powMonoidHom n').range.comap (ideleAt v.1)
```

## `index_range_pow_eq`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 23)**

```lean
lemma index_range_pow_eq {Y} [CommGroup Y] {n t : ℕ} (h : let q := cokerKerIndex (n : Module.End ℤ
    (Additive Y)); q ≠ 0 ∧ q = t) : let f := @powMonoidHom Y _ n; f.range.index ≠ 0 ∧ f.range.index
    = t * .card f.ker := (div_ne_zero_iff.1 h.1).imp (by tauto) (mod_cast div_eq_iff · |>.1 h.2)
```

## `index_pow_local_le`

> For n ≠ 0 the n-th powers have finite index in K_v^×, at most n²/|n|_v, that is n² times the
> norm of the v-part of the ideal (n).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 29)**

```lean
lemma index_pow_local_le (v : FinPlace K) : let i :=
    (@powMonoidHom (LocField v)ˣ _ n).range.index; i ≠ 0 ∧ i ≤ n ^
    2 * (v.1 ^ multiplicity v.1 (.span {↑n})).absNorm := let := (Ω.fieldEmb K).toAlgebra
  (v.isPlaceOver_placeOver.exists_isCompletionEmb Gal(Ω/K)).rec fun _ ⟨_, _, _, ⟨F⟩⟩ ↦ by
             rw [map_pow, ← FinPlace.q, ← F.residueCard_eq,
               ← (F.isUniformiser_iff.2 (v_uniformizer _)).card_quot F.2 _, sq, mul_right_comm]
             exact (index_range_pow_eq (mod_cast cokerKerIndex_local_units F.2 _ 0)).imp_right
               (·.trans_le (mul_right_mono (card_rootsOfUnity ..)))
             erw [← map_pow, ← map_pow,
               ((Valuation.isEquiv_iff_valuationSubring ..).2 F.valRingBelow_eq).eq_iff]
             simpa [v.intValuation_eq_exp_neg_multiplicity, NeZero.ne] using
               @v_algebraMap_eq_intValuation K _ _ v n
```

## `index_pow_at_places_le`

> For n ≠ 0 and a finite set S of finite places, the finite ideles that are n-th powers at all
> places of S have finite index, at most n^(2|S| + [K:ℚ]).

**Lemma**

assuming $S$ is a finite type, $\mathord{\text{idelesPowAt}}\left(S, n\right).\mathord{\text{index}}$ does not equal $0$ and $\mathord{\text{idelesPowAt}}\left(S, n\right).\mathord{\text{index}}$ is less than or equal to $n^{2 \cdot \mathord{\text{S.ncard}} + \mathord{\text{Module.finrank}}\left(\mathbb{Q}, K\right)}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(S\right)\right], \\
\mathord{\text{idelesPowAt}}\left(S, n\right).\mathord{\text{index}} \ne 0 \land \mathord{\text{idelesPowAt}}\left(S, n\right).\mathord{\text{index}} \le n^{2 \cdot \mathord{\text{S.ncard}} + \mathord{\text{Module.finrank}}\left(\mathbb{Q}, K\right)}
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma index_pow_at_places_le [Fintype S] :
  (idelesPowAt S n).index ≠ 0 ∧ (idelesPowAt S n).index ≤ n ^ (2 * S.ncard + Module.finrank ℚ K)
```

## `QZChar.sup_le_ker_abelianLift_artinMap`

> Let χ kill all complex conjugations, the inertia groups off S, and let nχ kill the
> decomposition groups at S. Then χ∘Art kills the principal finite ideles and the ideles that
> are n-th powers at S and units off S.

**Lemma**

For any parameter $n$, $\chi$, assuming For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $\mathord{\text{χ.1}}\left(c\right)$ equals $0$ (denoted by $\mathord{\text{hc}}$) and For any parameter $w$, if $w$ belongs to $S$, then For any parameter $g$, if $g$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right)$, then $n \cdot \mathord{\text{χ.1}}\left(g\right)$ equals $0$ (denoted by $h$) and For any parameter $w$, if $w$ does not belong to $S$, then For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right)$, then $\mathord{\text{χ.1}}\left(g\right)$ equals $0$ (denoted by $h'$), $\mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesPowAt}}\left(S, n\right) \sqcap \mathord{\text{idelesUnitOff}}\left(S\right)$ is less than or equal to $\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{ker.comap}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right)$.

$$
\begin{gathered}
\forall\, n, \chi,\; \mathord{\text{hc}} : \forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow \mathord{\text{χ.1}}\left(c\right) = 0,\; h : \forall\, w,\quad w \in S \Longrightarrow \left(\forall\, g,\quad g \in \mathord{\text{decompGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right) \Longrightarrow n \cdot \mathord{\text{χ.1}}\left(g\right) = 0\right),\; h' : \forall\, w,\quad w \notin S \Longrightarrow \left(\forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right) \Longrightarrow \mathord{\text{χ.1}}\left(g\right) = 0\right), \\
\mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesPowAt}}\left(S, n\right) \sqcap \mathord{\text{idelesUnitOff}}\left(S\right) \le \mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{ker.comap}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma QZChar.sup_le_ker_abelianLift_artinMap n χ (hc : ∀ {c}, IsComplexConj c → χ.1 c = 0) (h :
  ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), n • χ.1 g = 0) (h' : ∀ w ∉ S,
  ∀ g ∈ inertiaGroup Γ (placeOver w), χ.1 g = 0) : principalIdele.range ⊔ idelesPowAt S n ⊓
  idelesUnitOff S ≤ (abelianLift χ).ker.comap (artinMap Γ)
```

## `QZChar.eq_zero_of_unramified_off`

> Let K^× and the ideles that are units outside S generate the finite ideles. A continuous
> homomorphism from Γ to a discrete abelian group killing complex conjugations, the chosen
> decomposition groups over S and inertia groups outside S is zero.

**Lemma**

For any parameter $V$, parameter of type $\mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, \Gamma, V\right)\right)$ $z$, parameter $g$, assuming $\mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesUnitOff}}\left(S\right)$ equals $\top$ (denoted by $\mathord{\text{hd}}$) and an instance of $\mathord{\text{AddCommGroup}}\left(V\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(V\right)$ is available and an instance of $\mathord{\text{DiscreteTopology}}\left(V\right)$ is available and For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $\mathord{\text{z.1}}\left(c\right)$ equals $0$ (denoted by $\mathord{\text{hc}}$) and For any parameter $w$, if $w$ belongs to $S$, then For any parameter $g$, if $g$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right)$, then $\mathord{\text{z.1}}\left(g\right)$ equals $0$ (denoted by $h$) and For any parameter $w$, if $w$ does not belong to $S$, then For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right)$, then $\mathord{\text{z.1}}\left(g\right)$ equals $0$ (denoted by $h'$), $\mathord{\text{z.1}}\left(g\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hd}} : \mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesUnitOff}}\left(S\right) = \top,\; V,\; \left[\mathord{\text{AddCommGroup}}\left(V\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(V\right)\right],\; \left[\mathord{\text{DiscreteTopology}}\left(V\right)\right],\; z : \mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, \Gamma, V\right)\right),\; \mathord{\text{hc}} : \forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow \mathord{\text{z.1}}\left(c\right) = 0,\; h : \forall\, w,\quad w \in S \Longrightarrow \left(\forall\, g,\quad g \in \mathord{\text{decompGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right) \Longrightarrow \mathord{\text{z.1}}\left(g\right) = 0\right),\; h' : \forall\, w,\quad w \notin S \Longrightarrow \left(\forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(w\right)\right) \Longrightarrow \mathord{\text{z.1}}\left(g\right) = 0\right),\; g, \\
\mathord{\text{z.1}}\left(g\right) = 0
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma QZChar.eq_zero_of_unramified_off (hd : principalIdele.range ⊔ idelesUnitOff S = ⊤) {V}
  [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] (z : Z1 (.trivial ℤ Γ V)) (hc : ∀ c,
  IsComplexConj c → z.1 c = 0) (h : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), z.1 g = 0) (h' :
  ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), z.1 g = 0) g : z.1 g =
  0
```

## `sum_ord_smul_frob_eq_zero`

> Let nχ = 0, χ(Art x) = 0, χ unramified at distinct w_j with Frobenii φ_j. At each other v
> let χ(Art_v x) = 0, or χ be unramified and x/r^n a unit for some inertia-fixed r ∈ Ω^×. Then
> ∑_j ord_{w_j}(x)χ(φ_j) = 0.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 83)**

```lean
lemma sum_ord_smul_frob_eq_zero {n : ℕ} {χ} (hn : n • χ = 0) {x} (hc : abelianLift χ
  (artinMap Γ (principalIdele x)) = 1) {J} [Fintype J] {w} (i : @Injective J (FinPlace K) w) {A :
  J → ClosurePlace} {s : J → Γ} (hA : ∀ j, IsPlaceOver (A j) (w j) ∧
  IsFrob (A j) (w j).q (s j) ∧ inertiaGroup Γ (A j) ≤ ker χ) (h : ∀ v ∉ range w,
  let B := placeOver v; abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 ∨ (∃ r, B
    ((ofBase Γ Ω (.ofMul x)).1 - n • r).toMul.1 = 1 ∧ ∀ g ∈ inertiaGroup Γ B, unitsRep g r = r) ∧
    inertiaGroup Γ B ≤ ker χ) : ∑ j, -((w j).valuation K x).log • χ.1 (s j) = 0 := by
  rw [abelianLift_artinMap_eq_finprod,
    finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_iff'.2 fun v _ ↦
    (h v (by aesop)).rec id fun ⟨⟨_, a, h⟩, c⟩ ↦ ?_) (s := .map ⟨w, i⟩ ⊤)] at hc
  simp_all [(hA _).1.abelianLift_artinAt_of_unramified χ (hA _).2.2 (hA _).2.1, ← toAdd_eq_zero]
  obtain ⟨⟨k, e⟩, _, F⟩ := v.isPlaceOver_placeOver.ordRat_int_of_inertia_fixed h,
    v.isPlaceOver_placeOver.exists_isFrob Γ
  simp [↓← v.isPlaceOver_placeOver.ordRat_eq_zero_iff, e,
    v.isPlaceOver_placeOver.ordRat_ofBase] at a
  norm_cast at a
  simpa [v.isPlaceOver_placeOver.abelianLift_artinAt_of_unramified _ c F, mul_zsmul',
    a] using! congr(k • $hn.1 _)
```

## `IsPlaceOver.smul_root_eq_of_local_pow`

> Let A lie over v, x ∈ K^× be an n-th power in K_v, and r^n = x. Every g in the decomposition
> group of A that fixes the n-th roots of unity fixes r.

**Lemma**

For any nonzero natural number $n$, parameter of type $\mathord{\text{ClosurePlace}}$ $A$, parameter of type $\mathord{\text{FinPlace}}\left(K\right)$ $v$, parameter of type $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ $h$, parameter $x$, parameter $r$, parameter $g$, assuming $\mathord{\text{ideleAt}}\left(v, \mathord{\text{principalIdele}}\left(x\right)\right)$ belongs to $\mathord{\text{powMonoidHom}}\left(n\right).\mathord{\text{range}}$ (denoted by $z$) and $r^{n}$ equals $\mathord{\text{algebraMap}}\left(K, \Omega, x\right)$ (denoted by $R$) and $g$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ (denoted by $\mathord{\text{hg}}$) and $\mathord{\text{cycCharMod}}\left(\Omega, n, g\right)$ equals $1$ (denoted by $e$), $g \cdot r$ equals $r$.

$$
\begin{gathered}
\forall\, n\in \mathbb{N}\setminus\{0\},\; A : \mathord{\text{ClosurePlace}},\; v : \mathord{\text{FinPlace}}\left(K\right),\; h : \mathord{\text{IsPlaceOver}}\left(A, v\right),\; x,\; z : \mathord{\text{ideleAt}}\left(v, \mathord{\text{principalIdele}}\left(x\right)\right) \in \mathord{\text{powMonoidHom}}\left(n\right).\mathord{\text{range}},\; r,\; R : r^{n} = \mathord{\text{algebraMap}}\left(K, \Omega, x\right),\; g,\; \mathord{\text{hg}} : g \in \mathord{\text{decompGroup}}\left(\Gamma, A\right),\; e : \mathord{\text{cycCharMod}}\left(\Omega, n, g\right) = 1, \\
g \cdot r = r
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma IsPlaceOver.smul_root_eq_of_local_pow {n : ℕ} [NeZero n] {A : ClosurePlace} {v : FinPlace K}
  (h : IsPlaceOver A v) {x} (z : ideleAt v (principalIdele x) ∈ (powMonoidHom n).range) {r} (R : r ^
  n = algebraMap K Ω x) g (hg : g ∈ decompGroup Γ A) (e : cycCharMod Ω n g = 1) : g • r = r
```

## `exists_kummer_chars`

> Let ζ ∈ μ_n ⊂ K be primitive. Kummer characters κ_x, ζ^{κ_x(g)} = ga/a for a^n = x, exist;
> for K totally complex, finite S ⊃ {v ∣ n} generating the class group, an idele killed by all
> κ_u∘Art (u an S-unit) is principal times one that is an n-th power at S, a unit elsewhere.

**Lemma**

For any nonzero natural number $n$, assuming For any parameter of type $\Gamma$ $g$, $\mathord{\text{cycCharMod}}\left(\Omega, n, g\right)$ equals $1$ (denoted by $e$), There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}}$ $\kappa$ such that (For any parameter $x$, $a$, if $n \cdot a$ equals $\uparrow x$, then For any parameter $g$, $\mathord{\text{rootPowHom}}\left(\Omega, n\right).1\left(\kappa\left(x\right).1\left(g\right)\right)$ equals $\mathord{\text{unitsRep}}\left(g, a\right) - a$) and (For any parameter $S$, assuming an instance of $\mathord{\text{IsTotallyComplex}}\left(K\right)$ is available, if $\mathord{\text{S.Finite}}$ holds and $\mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesUnitOff}}\left(S\right)$ equals $\top$ and (For any parameter $v$, if $\uparrow n$ belongs to $\mathord{\text{v.1}}$, then $v$ belongs to $S$), then For any parameter $a$, if (For any parameter of type $\mathord{\text{S.unit}}\left(K\right)$ $u$, $\mathord{\text{abelianLift}}\left(\mathord{\text{ofZModCocycle}}\left(n, \kappa\left(\mathord{\text{ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(\mathord{\text{u.1}}\right)\right)\right)\right), \mathord{\text{artinMap}}\left(\Gamma, a\right)\right)$ equals $1$), then $a$ belongs to $\mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesPowAt}}\left(S, n\right) \sqcap \mathord{\text{idelesUnitOff}}\left(S\right)$).

$$
\begin{gathered}
\forall\, n\in \mathbb{N}\setminus\{0\},\; e : \forall\, g : \Gamma,\quad \mathord{\text{cycCharMod}}\left(\Omega, n, g\right) = 1, \\
\exists\, \kappa : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}},\quad \left(\forall\, x, a,\quad n \cdot a = \uparrow x \Longrightarrow \left(\forall\, g,\quad \mathord{\text{rootPowHom}}\left(\Omega, n\right).1\left(\kappa\left(x\right).1\left(g\right)\right) = \mathord{\text{unitsRep}}\left(g, a\right) - a\right)\right) \land \left(\forall\, \left[\mathord{\text{IsTotallyComplex}}\left(K\right)\right],\;S,\quad \mathord{\text{S.Finite}} \Longrightarrow \mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesUnitOff}}\left(S\right) = \top \Longrightarrow \left(\forall\, v,\quad \uparrow n \in \mathord{\text{v.1}} \Longrightarrow v \in S\right) \Longrightarrow \left(\forall\, a,\quad \left(\forall\, u : \mathord{\text{S.unit}}\left(K\right),\quad \mathord{\text{abelianLift}}\left(\mathord{\text{ofZModCocycle}}\left(n, \kappa\left(\mathord{\text{ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(\mathord{\text{u.1}}\right)\right)\right)\right), \mathord{\text{artinMap}}\left(\Gamma, a\right)\right) = 1\right) \Longrightarrow a \in \mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesPowAt}}\left(S, n\right) \sqcap \mathord{\text{idelesUnitOff}}\left(S\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma exists_kummer_chars {n : ℕ} [NeZero n] (e : ∀ g : Γ, cycCharMod Ω n g = 1) : ∃ κ : _ →+ _,
  (∀ x a, n • a = ↑x → ∀ g, (rootPowHom Ω n).1 ((κ x).1 g) = unitsRep g a - a) ∧ ∀ [IsTotallyComplex
  K] {S}, S.Finite → principalIdele.range ⊔ idelesUnitOff S = ⊤ → (∀ v, ↑n ∈ v.1 → v ∈ S) → ∀ a,
  (∀ u : S.unit K, abelianLift (ofZModCocycle n (κ (ofBase Γ Ω (.ofMul u.1)))) (artinMap Γ a) = 1) →
  a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S
```

## `exists_comp_artinMap`

> Existence theorem: for K totally complex, a continuous homomorphism θ from the finite ideles
> to a group C with a T₁ topology, trivial on K^×, is μ∘Art for a continuous homomorphism μ: Γ
> → C.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→*}} C$ $\theta$, parameter of type $\mathord{\text{Continuous}}\left(\theta\right)$ $h$, assuming an instance of $\mathord{\text{IsTotallyComplex}}\left(K\right)$ is available and an instance of $\mathord{\text{T1Space}}\left(C\right)$ is available and For any parameter $x$, $\theta\left(\mathord{\text{principalIdele}}\left(x\right)\right)$ equals $1$ (denoted by $h'$), There exists parameter of type $\Gamma \mathbin{\text{→*}} C$ $\mu$ such that $\mathord{\text{Continuous}}\left(\mu\right)$ holds and (For any parameter $x$, parameter of type $\Gamma$ $g$, if $\mathord{\text{artinMap}}\left(\Gamma, x\right)$ equals $g$, then $\mu\left(g\right)$ equals $\theta\left(x\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTotallyComplex}}\left(K\right)\right],\; \left[\mathord{\text{T1Space}}\left(C\right)\right],\; \theta : \mathord{\text{\_}} \mathbin{\text{→*}} C,\; h : \mathord{\text{Continuous}}\left(\theta\right),\; h' : \forall\, x,\quad \theta\left(\mathord{\text{principalIdele}}\left(x\right)\right) = 1, \\
\exists\, \mu : \Gamma \mathbin{\text{→*}} C,\quad \mathord{\text{Continuous}}\left(\mu\right) \land \left(\forall\, x,\;g : \Gamma,\quad \mathord{\text{artinMap}}\left(\Gamma, x\right) = g \Longrightarrow \mu\left(g\right) = \theta\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma exists_comp_artinMap [IsTotallyComplex K] [T1Space C] (θ : _ →* C) (h : Continuous θ) (h' :
  ∀ x, θ (principalIdele x) = 1) : ∃ μ : Γ →* C, Continuous μ ∧ ∀ x (g : Γ), artinMap Γ x = g →
  μ g = θ x
```

## `exists_detecting_points_hom`

> Let K be totally complex and let the ideles that are m-th powers at all places of S have
> finite index I. Then some finitely many p_i in Γ and n_i ≥ 2 with ∏n_i ∣ h_K·I detect each
> locally constant homomorphism x killed by m and unramified outside S: n_i x(p_i) = 0, and x
> = 0 if all x(p_i) = 0.

**Lemma**

For any parameter $m$, assuming $\mathord{\text{idelesPowAt}}\left(S, m\right).\mathord{\text{index}}$ does not equal $0$ (denoted by $h$), There exists type $\iota$, parameter of type $\mathord{\text{Fintype}}\left(\iota\right)$ $\mathord{\text{\_}}$, parameter of type $\iota \to \mathord{\text{\_}}$ $p$, $n$ such that (For any parameter $i$, $2$ is less than or equal to $n\left(i\right)$) and ($\prod_{i} n\left(i\right)$ divides $\mathord{\text{classNumber}}\left(K\right) \cdot \mathord{\text{idelesPowAt}}\left(S, m\right).\mathord{\text{index}}$ and (For any parameter $B$, parameter of type $\Gamma \to B$ $x$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(B\right)$ is available, if $\mathord{\text{IsLocallyConstant}}\left(x\right)$ holds and (For any parameter $g$, $h$, $x\left(g \cdot h\right)$ equals $x\left(g\right) + x\left(h\right)$) and $m \cdot x$ equals $0$ and (For any parameter $v$, if $v$ does not belong to $S$, then For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(v\right)\right)$, then $x\left(g\right)$ equals $0$), then (For any parameter $i$, $n\left(i\right) \cdot x\left(p\left(i\right)\right)$ equals $0$) and (if (For any parameter $i$, $x\left(p\left(i\right)\right)$ equals $0$), then $x$ equals $0$))).

$$
\begin{gathered}
\forall\, m,\; h : \mathord{\text{idelesPowAt}}\left(S, m\right).\mathord{\text{index}} \ne 0, \\
\exists\, \iota : \mathord{\text{Type}},\;\mathord{\text{\_}} : \mathord{\text{Fintype}}\left(\iota\right),\;p, n : \iota \to \mathord{\text{\_}},\quad \left(\forall\, i,\quad 2 \le n\left(i\right)\right) \land \prod_{i} n\left(i\right) \mid \mathord{\text{classNumber}}\left(K\right) \cdot \mathord{\text{idelesPowAt}}\left(S, m\right).\mathord{\text{index}} \land \left(\forall\, B,\;\left[\mathord{\text{AddCommGroup}}\left(B\right)\right],\;x : \Gamma \to B,\quad \mathord{\text{IsLocallyConstant}}\left(x\right) \Longrightarrow \left(\forall\, g, h,\quad x\left(g \cdot h\right) = x\left(g\right) + x\left(h\right)\right) \Longrightarrow m \cdot x = 0 \Longrightarrow \left(\forall\, v,\quad v \notin S \Longrightarrow \left(\forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, \mathord{\text{placeOver}}\left(v\right)\right) \Longrightarrow x\left(g\right) = 0\right)\right) \Longrightarrow \left(\forall\, i,\quad n\left(i\right) \cdot x\left(p\left(i\right)\right) = 0\right) \land \left(\left(\forall\, i,\quad x\left(p\left(i\right)\right) = 0\right) \Longrightarrow x = 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 213)**

```lean
lemma exists_detecting_points_hom m (h : (idelesPowAt S m).index ≠ 0) : ∃ (ι : Type) (_ :
  Fintype ι) (p n : ι → _), (∀ i, 2 ≤ n i) ∧ ∏ i, n i ∣ classNumber K * (idelesPowAt S m).index ∧
  ∀ {B} [AddCommGroup B] {x : Γ → B}, IsLocallyConstant x → (∀ g h, x (g * h) = x g + x h) →
  m • x = 0 → (∀ v ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver v), x g = 0) → (∀ i, n i • x (p i) = 0) ∧
  ((∀ i, x (p i) = 0) → x = 0)
```

## `exists_avatar`

> For K' totally complex and ι : ℂ ≅ Q̄_p, some homomorphism sends each algebraic Hecke character
> (θ, n) to a continuous μ : Gal(Ω/K') → Q̄_p^× with μ(g) = ι(θ(x)) ∏_σ (ισ)(x_p)^{n_σ} whenever g has
> image Art x in Gal(Ω/K')^ab.
> 
> Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 242)**

```lean
lemma exists_avatar : ∃ av : AlgHeckeChar K' →* Gal(Ω/K') →* _ˣ, ∀ θ, Continuous (av θ) ∧ ∀ x g,
  artinMap _ x = ⟦g⟧
  → (av θ g).1 = ιℓ (θ.1.1 x) * ∏ σ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.1.2.toAdd σ := by
  choose μ h using fun θ : AlgHeckeChar K' ↦ exists_comp_artinMap Gal(Ω/K') ((Units.map ιℓ).comp
    θ.1.1 * ∏ σ, Units.map (adeleExtension (ιℓ.toRingHom.comp σ)).1 ^ θ.1.2.toAdd σ) (.mul
    (.of_isOpen_ker _ (isOpen_mono (by aesop_cat) θ.2.1)) (by
   eta_expand; simpa using continuous_finsetProd _ fun _ _ ↦ (continuous_adeleExtension
     _).units_map.zpow _)) (by
    simp [Units.ext_iff, θ.2.2, inv_mul_cancel₀, Finset.prod_ne_zero_iff, zpow_ne_zero])
  use .mk' μ fun a b ↦ by ext; simp [(h _).2 _ _ (artinMap_surjective ..).choose_spec,
    zpow_add, field], by simpa [Units.ext_iff] using h
```

## `AlgHeckeChar.avatar`

> The p-adic avatar: a chosen homomorphism sending the algebraic Hecke character (θ, n) to the
> continuous character μ of Gal(Ω/K') with μ(Art x) = ι(θ(x)) ∏_σ (ισ)(x_p)^{n_σ}.

**Definition**

define $\mathord{\text{AlgHeckeChar.avatar}}$ as $\mathord{\text{exists\_avatar}}\left(\left(K' := K'\right).\mathord{\text{choose}}\right)$.

$$
\mathord{\text{AlgHeckeChar.avatar}} = \mathord{\text{exists\_avatar}}\left(\left(K' := K'\right).\mathord{\text{choose}}\right)
$$

**Lean declaration (line 256)**

```lean
noncomputable def AlgHeckeChar.avatar := exists_avatar (K' := K').choose
```

## `AlgHeckeChar.continuous_avatar`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{avatar}}\left(\theta\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{avatar}}\left(\theta\right)\right)
$$

**Lean declaration (line 258)**

```lean
@[fun_prop] lemma AlgHeckeChar.continuous_avatar : Continuous (avatar θ)
```

## `AlgHeckeChar.avatar_localArtin`

> Let A lie over v, with v ∤ p or n_σ = 0 whenever ιℓ∘σ induces v. If g in the decomposition
> group D of A has class Art_v(x) in D^ab, the avatar of (θ, n) at g is ιℓ(θ(x)), x an idele
> at v.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 263)**

```lean
lemma AlgHeckeChar.avatar_localArtin {A v} (h : IsPlaceOver A v) (hv : ↑p ∉ v.1 ∨ ∀ σ, inducedPrime
  σ = v → θ.1.2.toAdd σ = 0) {x g} (hg : localArtin Gal(Ω/K') A v x = ⟦g⟧) : (avatar θ g).1 =
  ιℓ (θ.1.1 (locIdele v x)) := by erw [(exists_avatar.choose_spec θ).2 (locIdele v x),
  Finset.prod_eq_one fun σ _ ↦ by by_cases inducedPrime σ = v <;> subst_vars <;> simp_all
  [adeleExtension, -RingEquiv.toRingHom_eq_coe]] <;> simp [h.artinAt_eq_of_localArtin_eq hg]
```

## Lean context

```lean
open Function Nat Set QZChar Fact Fint NumberField Pi QZ QuotientGroup Subgroup DiscreteUnits

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S :
  Set (FinPlace K)) {L M} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M] (n' : ℕ)

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] {C} [Group C]
  [TopologicalSpace C]

variable (Γ)

variable [IsTotallyComplex K] {K'} [Field K'] [EmbeddedNumberField K'] {p : ℕ} [Fact p.Prime]
  [PadicIso p] [IsTotallyComplex K'] (θ : AlgHeckeChar K')
```
