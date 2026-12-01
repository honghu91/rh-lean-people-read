# Mathematical notes on `BaseChangeWeight.lean`

Source file `src/Lib/GaloisRep/BaseChange/BaseChangeWeight.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
> matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).
> 
> This file: Matching of spherical Hecke functions at places splitting completely in the extension.
> Twisted character of base-changed weight equals character at the norm.

## `IsStep.isNormRoot_of_one_side`

> Let μ be trivial at T, T contain no place with its conjugate, B be the places above T and their
> conjugates. If z = 1 off T and P ∣ Nm z − X above T, z is a root on B, and z(γ)/z(γ)* is z(γ) above
> T.

**Lemma**

For any parameter $\mu$, parameter of type $\mathord{\text{IsStep}}\left(E', \mu\right)$ $\mathord{\text{hμ}}$, parameter $B$, $T$, parameter $p$, $P$, $z$, assuming $B$ equals $\mathord{\text{placesAbove}}\left(E', T\right)$ (denoted by $e$) and For any parameter $w$, if $w$ belongs to $T$, then For any parameter $x$, $\mu\left(\mathord{\text{locIdele}}\left(w, x\right)\right)$ equals $1$ (denoted by $\mathord{\text{hD}}$) and For any parameter $w$, if $w$ belongs to $T$, then $\mathord{\text{star}}\left(w\right)$ does not belong to $T$ (denoted by $s$) and $p$ is nonzero and For any parameter $u$, if $\mathord{\text{.below}}\left(E, u\right)$ does not belong to $T$, then $\mathord{\text{z.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $1$ (denoted by $\mathord{\text{hz}}$) and For any parameter $u$, if $\mathord{\text{.below}}\left(E, u\right)$ belongs to $T$, then $\mathord{\text{P.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ divides $\mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\mathord{\text{adeleMap}}\left(\sigma\right)\right), p, z\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) - X$ (denoted by $N$), $\mathord{\text{IsNormRoot}}\left(n, \mathord{\text{adeleMap}}\left(\sigma\right), p, \mathord{\text{idem}}\left(B\right), \mathord{\text{normKer}}\left(\mathord{\text{\_}}, \mu\right), P, z\right)$ holds and (For any parameter of type $\mathord{\text{Gf}}\left(E', n\right)$ $\gamma$, $a$, if $\mathord{\text{IsRootQuotient}}\left(\gamma, \mathord{\text{idem}}\left(B\right) \cdot z, a\right)$ holds, then For any parameter $u$, if $\mathord{\text{.below}}\left(E, u\right)$ belongs to $T$, then $\mathord{\text{a.atPlace}}\left(u\right)$ equals $\mathord{\text{aeval}}\left(\mathord{\text{γ.atPlace}}\left(u\right).1, \mathord{\text{z.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)\right)$).

$$
\begin{gathered}
\forall\, \mu,\; \mathord{\text{hμ}} : \mathord{\text{IsStep}}\left(E', \mu\right),\; B, T,\; e : B = \mathord{\text{placesAbove}}\left(E', T\right),\; \mathord{\text{hD}} : \forall\, w,\quad w \in T \Longrightarrow \left(\forall\, x,\quad \mu\left(\mathord{\text{locIdele}}\left(w, x\right)\right) = 1\right),\; s : \forall\, w,\quad w \in T \Longrightarrow \mathord{\text{star}}\left(w\right) \notin T,\; p, P, z,\; \left[p\ne 0\right],\; \mathord{\text{hz}} : \forall\, u,\quad \mathord{\text{.below}}\left(E, u\right) \notin T \Longrightarrow \mathord{\text{z.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = 1,\; N : \forall\, u,\quad \mathord{\text{.below}}\left(E, u\right) \in T \Longrightarrow \mathord{\text{P.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) \mid \mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\mathord{\text{adeleMap}}\left(\sigma\right)\right), p, z\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) - X, \\
\mathord{\text{IsNormRoot}}\left(n, \mathord{\text{adeleMap}}\left(\sigma\right), p, \mathord{\text{idem}}\left(B\right), \mathord{\text{normKer}}\left(\mathord{\text{\_}}, \mu\right), P, z\right) \land \left(\forall\, \gamma, a : \mathord{\text{Gf}}\left(E', n\right),\quad \mathord{\text{IsRootQuotient}}\left(\gamma, \mathord{\text{idem}}\left(B\right) \cdot z, a\right) \Longrightarrow \left(\forall\, u,\quad \mathord{\text{.below}}\left(E, u\right) \in T \Longrightarrow \mathord{\text{a.atPlace}}\left(u\right) = \mathord{\text{aeval}}\left(\mathord{\text{γ.atPlace}}\left(u\right).1, \mathord{\text{z.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma IsStep.isNormRoot_of_one_side {μ} (hμ : IsStep E' μ) {B T} (e : B = placesAbove E' T) (hD :
  ∀ w ∈ T, ∀ x, μ (locIdele w x) = 1) (s : ∀ w ∈ T, star w ∉ T) {p P z} [NeZero p] (hz : ∀ u,
  .below E u ∉ T → z.map (evalAt u) = 1) (N : ∀ u, .below E u ∈ T →
  P.map (evalAt u) ∣ (twistedNorm (.map (adeleMap σ)) p z).map (evalAt u) - X) :
  IsNormRoot n (adeleMap σ) p (idem B) (normKer _ μ) P z ∧ ∀ γ a : Gf E' n, IsRootQuotient γ
  (idem B • z) a → ∀ u, .below E u ∈ T → a.atPlace u = aeval (γ.atPlace u).1 (z.map (evalAt u))
```

## `heckeSplit_comp_baseChangeGf`

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 46)**

```lean
lemma heckeSplit_comp_baseChangeGf hu hw (s : (⇑(locMap _ (.refl (u.below E)))).Surjective) {j x}
  (hx : x ∈ sphericalAt π u) (h : ∀ k ∈ supportedOn n (.below E ⁻¹' {u.below E} \ {u}), π k x = x) :
  heckeSplit (π.comp baseChangeGf) (w :=
  u.below E) hw j x = heckeSplit π (w := u) hu j x := heckeFun_comp _ (by simp)
  ((mem_sphericalAt_iff _).1 hx) (by simp) (GL_map_surjective _ s) (by apply locMap_mem_Kw) (fun _ ↦
  by erw [← π.inv_apply_eq_iff, ← End.mul_apply, ← map_mul, h _ (mem_supportedOn.2 fun v _ _ ↦ ?_)]
     by_cases star v = u <;> [rw [← atPlace_star_eq_one_iff]; by_cases v = u] <;> aesop)
  (by simp [basicDoubleCoset, indicator_apply, ← map_inv, -coe_units_inv, ← map_det,
  ← mapMatrix_apply, v_locMap_eq_of_isUnit_log _ rfl ((s (uniformizer u)).imp (by simp_all))])
```

## `exists_hecke_stable_matching`

> For a step E'/E, σ ≠ 1 and a set S of split matched places (`IsMatched`), some set of
> matching pairs (`IsMatchingPairAbove`) contains the pair of level indicators and, for each w ∈ S, is
> stable under all (T_{w,j}, T_{u,j}) for some place u above w.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 61)**

```lean
lemma exists_hecke_stable_matching {μ} (hσ : σ ≠ 1) [hμ : IsStep E' μ] {S} (h : ∀ w ∈ S, w.IsSplit ∧
  IsMatched E' μ w) : let B := localLevel n (placesAbove _ S); ∃ St : Set _, (indicator B 1 ∘
    baseChangeGf (E' := E'), indicator B 1) ∈ St ∧ (∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2) ∧
    ∀ w : S, ∃ u, .below E u = w.1 ∧ ∀ x ∈ St, ∀ hw hu j, (heckeSplit
  leftTranslation (w := w) hw j x.1, heckeSplit leftTranslation (w := u) hu j x.2) ∈ St := by
  intro B
  obtain ⟨V, hV, -, b, c⟩ := exists_subset_bijOn (.below E ⁻¹' S) fun u : FinPlace E' ↦
    s(u.below E, (star u).below E)
  let A := FinPlace.below E ⁻¹' .below E '' V \ V
  have s : placesAbove E' S =
    placesAbove _ (.below E '' V) := by simp [SurjOn] at c ⊢; grind [=_ below_star]
  have l {g} : g ∈ B ↔ g ∈ localLevel n V ∧
    g ∈ localLevel n A := by grind [mem_localLevel, placesAbove, =_ atPlace_star_mem_iff]
  use {(F ∘ baseChangeGf, indicator (localLevel n A) 1 * F) | (F) (_ : ∀ k ∈ localLevel n V,
    leftTranslation k F = F ∧ ∀ g, F (g * k)
    = F g)}, ⟨indicator (localLevel n V) 1, by simp +contextual [indicator], by
    ext <;> simp [indicator, l, ite_and, mem_localLevel,
      A]; congr! with H; erw [ite_eq_left fun _ _ a e _ ↦
    (locMap_mem_Kw (w := .below E _) _).2 (e ▸ (locMap_mem_Kw _).1 (H _ a))]⟩, ?_, fun ⟨w, m⟩ ↦ ?_
  rintro _ ⟨F, hF, rfl⟩; have ⟨β, η⟩ := bijective_pow_gal hσ
  have key {u : FinPlace E'} {g d : Gal(E'/E)} (a : u.comap g ∈ V) : u.comap d ∈ V ↔ d = g :=
    (mul_left_surjective g d).rec fun d e ↦ e ▸ ⟨(mul_eq_left.2 <| (((h _ (hV a)).2.2 _ rfl).2
    _).mtr <| b · a (by grind)), by grind⟩
  have t i {u} : ∀ ⦃k⦄, atPlace (.comap ↑(σ ^ i) u) k ∈ Kw n _ → ((galoisGf σ)^[i] k).atPlace u ∈
    Kw .. := i.rec (by tauto) fun _ a _ ↦ @a _ ∘ (locMap_mem_Kw _).2
  use fun k hk ↦ ?_, fun P _ _ ↦ ⟨1 + idem V • (X - 1),
    (hμ.isNormRoot_of_one_side s (forall_mem_image.2 fun _
    a ↦ (h _ (hV a)).2.1) (by grind) (by simp; tauto) fun u ⟨v, a, e⟩ ↦ ?_).imp_right fun H γ a _ d
    ↦ ?_⟩; simp_all [indicator, (@l (galoisGf σ k)).1 fun u a ↦ t 1 (hk _ (by simpa))]
  obtain ⟨i, rfl⟩ := η.exists.1 (FinPlace.exists_gal_comap_eq e.symm)
  simp [Finset.prod_range, add_ite, key a, β.eq_iff]
  have ⟨_, a₂⟩ : a ∈ localLevel n A ∧ γ⁻¹ * a ∈ localLevel n V :=
    .imp (trivialOn_le_localLevel ·) (trivialOn_le_localLevel ·) (by
    simp +contextual [↓mem_trivialOn, Units.ext_iff, H _ _ d, ↓mem_image_of_mem, A])
  rw [← Nat.succ_pred_prime hμ.out] at *
  simp +contextual [← (hF _ a₂).2 γ, *]
  rintro δ _ rfl h _; simpa [twistedNorm, mul_div_assoc] using div_mem (inv_mem a₂) (list_prod_mem
    (List.forall_mem_map.2 fun i m u a ↦ t _ (h _ ⟨⟨u, by simpa⟩, β.ne
    (Fin.succ_ne_zero ⟨i, List.mem_range.1 m⟩) ∘ (@key u 1 _ a).1⟩)))
  obtain ⟨u, rfl, e⟩ : ∃ u, .below E u = w ∧ u ∈ V.conjClosure := by
    simp at s; grind [w.comap_surjective (algebraMap E E')]
  use u, rfl; rintro _ ⟨F, hF, rfl⟩ hw hu j
  have o a : atSplit hu a ∈ localLevel n A :=
    trivialOn_le_localLevel (supportedOn_le_trivialOn (by grind) (atSplit_mem_supportedOn hu a))
  use heckeSplit leftTranslation hu j F, fun k hk ↦ ⟨(heckeSplit_comm_of_atPlace_mem hu j ?_ (by
    grind [mem_localLevel])).symm.trans (congrArg _ ?_), ?_⟩, Prod.ext (heckeSplit_comp_baseChangeGf
    hu hw (fun y ↦ ⟨_, congr(evalAt u $(finAdeleIncl_adeleNorm E _ (1 + singleAdele u
    (y - 1)))).trans (by erw [map_prod, Fintype.prod_eq_single 1, adeleMap_id] <;> simp +contextual
    [(h _ m).2.2])⟩) ?_ (fun k a ↦
    (hF _ (trivialOn_le_localLevel (supportedOn_le_trivialOn (by grind) a))).1) ▸ map_heckeSplit _ _
    (LinearMap.funLeft ℂ ℂ baseChangeGf) ?_) ?_ <;> simp +contextual [heckeSplit, *, by simpa using
    hF, heckeGL, heckeFun_sum, ← mul_assoc, mem_localLevel, mem_Kf_iff, Finset.mul_sum]
```

## `Weight.baseChange`

> Base change of a weight κ from E to E': its column numbers and determinant exponent at an
> infinite place are those of κ at the place of E below.

**Definition**

Given parameter of type $\mathord{\text{Weight}}\left(E\right)$ $\kappa$, define $\mathord{\text{Weight.baseChange}}\left(\kappa\right)$ as $\left(\left(\mathord{\text{κ.1}} \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right), \left(\mathord{\text{κ.2}} \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)\right)$ with values of type $\mathord{\text{Weight}}\left(E'\right)$.

$$
\mathord{\text{Weight.baseChange}}\left(\kappa\right) = \left(\left(\mathord{\text{κ.1}} \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right), \left(\mathord{\text{κ.2}} \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)\right)
$$

**Lean declaration (line 123)**

```lean
noncomputable def Weight.baseChange (κ : Weight E) : Weight E' :=
  ((κ.1 <| ·.comap (algebraMap ..)), (κ.2 <| ·.comap (algebraMap ..)))
```

## `exists_twisted_weightRep_trace`

> For E'/E Galois of prime degree p, σ ≠ 1, compatible CM types and ρ the pulled-back weight
> representation, some s has sρ(δ) = ρ(σδ)s, and tr(ρ(δ)s) is the character of weight κ at γ
> whenever δσ(δ)⋯σ^{p−1}(δ) = γ.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 129)**

```lean
lemma exists_twisted_weightRep_trace (hσ : σ ≠ 1) [hp : Fact (finrank E E').Prime] [CMType E] [c :
  CMOver E E'] (κ : Weight E) : let j := U.map (J := 1) (algebraMap E E') (map_star_CM _)
  let ω := U.mapEnd (map_star_CM σ)
  let ρ := (stdSpace _ n).weightRep κ.baseChange.1 κ.baseChange.2
  ∃ s, (∀ δ, s * ρ δ = ρ (ω δ) * s) ∧ ∀ δ γ, twistedNorm ω (finrank E E') δ = j γ →
    (s * ρ δ).trace ℂ _ =
  ((stdSpace ..).weightRep κ.1 κ.2 γ).trace ℂ _ := (Nat.exists_eq_add_one.2 hp.1.pos).elim (by
  intro k hE j ω ρ
  choose i hi using fun u ↦ (AlgEquiv.symm_bijective.comp (hE ▸ bijective_pow_gal hσ)).2.exists.1
    (exists_comp_symm_eq_of_comp_eq (lift _ ((Φ (u.comap (algebraMap E _))).comp conj)) ((Φ u).comp
    conj) (RingHom.ext (by simp [@starRingEnd_apply E, @starRingEnd_apply E', by
    simpa [RingHom.ext_iff] using c.2 (Φ u)])))
  let e := ofBijective _ ((Nat.bijective_iff_injective_and_card fun u ↦ (⟨i u, u.comap (algebraMap E
    _)⟩ : Σ _, _)).2 ⟨fun _ ↦ by grind [mk_Φ, cancel_right, surjective], by simp [mul_comm, *, (⟨by
    simp [InfinitePlace.IsUnramified]⟩ : IsUnramifiedAtInfinitePlaces E E').card_infinitePlace]⟩)
  let A : WeylIndex n κ.baseChange.1 ≃ (_ → WeylIndex ..) :=
    .trans (.symm (e.symm.piCongrLeft' _)) (piCurry _)
  let G l := (weylRep κ.1 κ.2).comp (.pi fun v ↦ GeneralLinearGroup.map (n := n)
    ((lift _ ((Φ v).comp conj)).comp (σ ^ l).toRingHom))
  use (submatrix 1 (A.trans ((finRotate _).piCongrLeft' _)) A).toLin'
  simp_rw [fun δ ↦ ((LinearMap.ext (stdSpace_weightRep_apply δ)).trans (congrArg _ (Matrix.ext
    (by simp [reindex_equiv A.symm, ← hi, G, weylRep, @schur_apply_eq_prod (InfinitePlace _),
    prod_smul, ← Fintype.prod_sigma', reindex_equiv e]; tauto))) : ρ δ = (of fun a b ↦ ∏ l, G l.1 δ
    (A a l) (A b l)).toLin'), End.mul_eq_comp, ← toLin'_mul, mul_submatrix_one, one_submatrix_mul]
  use fun δ ↦ congrArg _ (Matrix.ext fun i _ ↦ .trans (.symm (Equiv.prod_comp (finRotate _) _)) (by
    simp [G, val_add, ← hE, ← IsGalois.card_aut_eq_finrank]; rfl)), fun δ γ h ↦ .symm ?_
  simp [trace, reindex_equiv A.symm, prod_univ_succ, ← cycleRange_last]
  trans (G 0 (j γ)).trace
  simp [LinearMap.ext (g := toLin' _) (stdSpace_weightRep_apply γ), G, j, U.map, weylRep,
    Units.smul_def, comp_def]
  simp [*, twistedNorm, ← h]
  refine k.rec ?_ ?_ δ (G 0 δ) <;> intros <;> simp [reindex_equiv (consEquiv _), ← mul_assoc,
    mul_apply, sum_mul, Fintype.sum_prod_type_right, prod_univ_succ, *, univ_eq_empty] <;> rfl)
```

## Lean context

```lean
open Set Matrix RingHom Polynomial Gf Module

variable {E E' n W} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n] {σ :
  Gal(E'/E)} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E' n) W} {u : FinPlace E'}

attribute [local simp] map_aeval_matrix map_smul' adeleMap_apply star_idem Matrix.map_add
  atPlace_baseChangeGf twistedNorm_map_eq_prod adeleMap_gal_pow indicator_subgroup_mul_left
  idem_apply Polynomial.map_prod cutGL Set.ext_iff below_star atPlace_atSplit_of_ne
  placesAbove mul_mem_cancel_left mul_mem_cancel_right leftTranslation funext_iff

attribute [-simp] evalAt_apply in

omit [CMType E'] in

attribute [local grind =] star_star below_star below_comap atPlace_star_mem_iff InjOn

open NumberField ComplexEmbedding ComplexConjugate Finset Fin Equiv Function

attribute [local implicit_reducible] stdSpace

variable {E E' n : _} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n] {σ :
  Gal(E'/E)}
```
