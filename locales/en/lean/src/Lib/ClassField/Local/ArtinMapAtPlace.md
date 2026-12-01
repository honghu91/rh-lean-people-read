# Mathematical notes on `ArtinMapAtPlace.lean`

Source file `src/Lib/ClassField/Local/ArtinMapAtPlace.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Known result: Local class field theory, covering the invariant of the Brauer group, the Artin
> map, norms and the tame symbol. It is proved here for henselian fields such as fixed fields of
> decomposition groups, and the norm index in prime degree comes from Tate's lemma on the Herbrand
> quotient. The Artin map sends uniformisers to geometric Frobenii. Source: J.-P. Serre, Local Fields
> (1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.
> 
> This file: Local Artin map: norm functoriality, density, units to inertia, tame symbol, tame
> generator.

## `isOpen_of_forall_pow_mem`

> For a finite place w of a number field K and n ≠ 0, every subgroup T of K_w^× that contains all
> n-th powers is open.

**Lemma**

For any parameter $n$, parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{LocField}}\left(w\right), \mathord{\text{ˣ}}\right)$ $T$, assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$) and For any parameter $y$, $y^{n}$ belongs to $T$ (denoted by $h$), $\mathord{\text{T.IsOpen}}$ holds.

$$
\begin{gathered}
\forall\, n,\; \mathord{\text{hn}} : n \ne 0,\; T : \mathord{\text{Subgroup}}\left(\mathord{\text{LocField}}\left(w\right), \mathord{\text{ˣ}}\right),\; h : \forall\, y,\quad y^{n} \in T, \\
\mathord{\text{T.IsOpen}}
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma isOpen_of_forall_pow_mem {n} (hn : n ≠ 0) {T : Subgroup (LocField w)ˣ} (h : ∀ y, y ^ n ∈ T) :
    T.IsOpen
```

## `continuous_hom_locField_units`

> Every homomorphism from K_w^× to the topological abelianisation of a profinite group is
> continuous.

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathord{\text{TopologicalAbelianization}}\left(\Gamma\right)$ $f$, assuming an instance of $\mathord{\text{IsTopologicalGroup}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{TotallyDisconnectedSpace}}\left(\Gamma\right)$ is available, $\mathord{\text{Continuous}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTopologicalGroup}}\left(\Gamma\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(\Gamma\right)\right],\; \left[\mathord{\text{TotallyDisconnectedSpace}}\left(\Gamma\right)\right],\; f : \mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathord{\text{TopologicalAbelianization}}\left(\Gamma\right), \\
\mathord{\text{Continuous}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma continuous_hom_locField_units [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] (f : (LocField w)ˣ →* TopologicalAbelianization Γ) : Continuous f
```

## `inertiaAbove`

> The union of the inertia groups in Gal(Ω/K) of all valuation subrings of Ω lying over a
> prime of the set S of primes of K.

**Definition**

Given parameter of type $\mathord{\text{Set}}\left(\mathord{\text{FinPlace}}\left(K\right)\right)$ $S$, define $\mathord{\text{inertiaAbove}}\left(S\right)$ as $\left\{ g \;\middle|\; \exists\, v,\quad v \in S \land \left(\exists\, A : \mathord{\text{ClosurePlace}},\quad \mathord{\text{IsPlaceOver}}\left(A, v\right) \land g \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}, A\right)\right) \right\}$.

$$
\mathord{\text{inertiaAbove}}\left(S\right) = \left\{ g \;\middle|\; \exists\, v,\quad v \in S \land \left(\exists\, A : \mathord{\text{ClosurePlace}},\quad \mathord{\text{IsPlaceOver}}\left(A, v\right) \land g \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}, A\right)\right) \right\}
$$

**Lean declaration (line 38)**

```lean
def inertiaAbove (S : Set (FinPlace K)) :=
  {g | ∃ v ∈ S, ∃ A : ClosurePlace, IsPlaceOver A v ∧ g ∈ inertiaGroup Gal(Ω/K) A}
```

## `isLocalArtin_localArtin`

> For A over w and an embedding of Ω in ℚ̄_p inducing A, f = `localArtin` satisfies χ(f
> x) = −inv(χ, x): on K_w^× for the invariant of K_w, and on K^× for the invariant of the
> decomposition field of A.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 50)**

```lean
lemma isLocalArtin_localArtin {p} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)] {j}
    (F : IsCompletionEmb w p Γ A j) : let f := localArtin Γ A w
  IsLocalArtin _ (LocField w) (intQpBar p) f ∧
    IsLocalArtin _ (fixedFieldOf (decompGroup Γ A)) A (f.comp (map (algebraMap K _).1)) := by
  obtain ⟨⟨L⟩, ⟨f, e⟩, π, hπ, u⟩ := h.decompGroup_spec Γ, exists_hom_abelianLift_eq (((-cyclicClass
    _).compr₂ (AddEquiv.ofBijective _ F.classOfInv_bijective).symm.toAddMonoidHom).flip.comp
    (DiscreteUnits.ofBase (K := LocField w) ..)), h.exists_uniformiser Γ
  suffices _ from have G := @epsilon_spec _ (IsLocalArtin _ _ A <| .comp · _) ⟨f, this⟩
    ⟨by simp [IsLocalArtin, e, (continuous_hom_locField_units (localArtin ..)).ext_on
      ((w.denseRange_algebraMap K).preimage isOpenMap_val) (continuous_hom_locField_units f) fun y
      ⟨x, e⟩ ↦ abelianization_ext (L.isClassOfInv_classOfInv.1 <| by
      erw [← ext (u := .map _ (mk0 x (by grind [ne_zero]))) e, G ·, this])], G⟩
  refine fun χ x ↦ (L.classOfInv_bijective.2 _).rec fun s t ↦
    .trans (congrArg _ (F.isClassOfInv_classOfInv.1 ?_)) t
  simp [*, ← one_nsmul s ▸ L.pairMapH2_classOfInv (L' := F.2) (f := 1) (.id _) j F.comap_eq
    F.equivariant ⟨u.ordRat_eq_one L, (congrArg _ (ext (F.map_algebraMap π))).trans
    ((F.isUniformiser_iff.2 (hπ ▸ v_algebraMap_eq_valuation _)).ordRat_eq_one F.2
    (π := π.map _))⟩ (by bound [F.residueCard_eq]) s]
  exact congr(⟦$(by ext; simp [F.map_algebraMap])⟧)
```

## `localArtin_adeleNorm`

> Let A lie over w in K, j: Ω → Ω extend k → K. If jg = g'j and Art_w y = g', the local norm of y
> has symbol g. If ker χ consists of the g admitting such g', χ(Art x) = 0 makes x a local norm from
> K_w.
> 
> Known result: Local class field theory: invariant of the Brauer group, Artin map, norms, tame
> symbol.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 76)**

```lean
lemma localArtin_adeleNorm {Γ' k : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k]
  [EmbeddedNumberField k] [MulSemiringAction Γ' Ω] [IsProGalois Γ' k Ω] [Algebra k K] (ψ : Γ →* Γ')
  (j : Ω →+* Ω := 1) (hψ : ∀ g x, j (ψ g • x) = g • j x := by tauto) (hj : ∀ x, j (algebraMap k Ω
  x) = algebraMap K Ω (algebraMap k K x) := by simp) : (∀ {y} {g : decompGroup Γ A}, localArtin Γ A
  w y = g → localArtin Γ' (A.comap j) _ (localNorm k w y) = (⟨_, decompGroup.map hψ g.2⟩ :
  decompGroup ..)) ∧ ∀ {χ x}, (∀ g' : decompGroup Γ' (A.comap j), χ.1 g' = 0 ↔ ∃ g : decompGroup Γ
  A, ψ g = g') → abelianLift χ (localArtin Γ' _ _ x) = 1 → ∃ y, localNorm k w y = x := by
  set u := w.below k
  algebraize [locMap _ (refl u), evalAt u, (locMap _ rfl).comp (evalAt u)]
  let π := (⟨evalAt w, by aesop⟩ : _ →ₐ[𝔸f k] _).toLinearMap.liftBaseChange (LocField u)
  let ε := π.quotKerEquivOfSurjective (⟨1 ⊗ₜ singleAdele w ·, by aesop⟩)
  have N {y} : localNorm k w y = y.map (Algebra.norm (LocField u)) :=
    let M := (mulLeft (𝔸f k) (locIdele w y).1).baseChange (LocField u)
    have : ∀ x ∈ π.ker, M x = x := (TensorProduct.mk_surjective _ _ _
      (⟨singleAdele u ·, dite_eq_left
      rfl⟩)).forall.2 fun z h ↦ congr(1 ⊗ₜ $(ext_iff.2 ((and_forall_ne w).1 (by aesop))))
    ext ((det_baseChange _).symm.trans ((det_conj _ ε.symm).subst (by
    erw [M.det_eq_det_mul_det π.ker (by aesop_cat), (by bound : M.restrict _ = 1)]
    simp; congr with
    exact ε.eq_symm_apply.2 (by aesop : π (1 ⊗ₜ _) = _ * π (1 ⊗ₜ _)))))
  obtain ⟨_, _, _, a, i, ⟨F⟩⟩ := Finite.equiv ε, h.exists_isCompletionEmb Γ
  algebraize [a.2.comp (locMap _ (refl u))]
  obtain ⟨_, ⟨f⟩⟩ := F.2.1, nonempty_isCompletionEmb_of_isPadicAt Γ' (v :=
    u) (i.comp j) ⟨F.continuous.comp (by fun_prop), congr(($F.valRingBelow_eq).comap _).trans
    (by ext; apply v_locMap_le_one), congr(($F.comap_eq).comap j),
    by simp_all [F.map_algebraMap, ← locMap_algebraMap]; tauto⟩
  obtain ⟨_, ⟨φ, hφ⟩, E, -⟩ := f.2.1, exists_galois_restrict _ (G :=
    f.2.1) (decompGroup Γ A) (.id _) fun g _ ↦ smul_algebraMap g (_ : LocField w),
    isLocalArtin_localArtin (by simp [hj ·, ← h _, u, val_comap_lt_one]) f
  have o := Fact.mk (φ.coe_range ▸ (isOpenEmbedding_galois_restrict _ hφ).2)
  have := of_fixingSubgroup_eq (isClosedEmbedding_galois_restrict _ hφ).2.1.symm
  simp_rw [fun g : decompGroup Γ A ↦ show ψ g = φ g from (IsGaloisGroup.faithful k).1 fun _ ↦
    j.injective (i.injective (by erw [hψ, F.equivariant, f.equivariant, ← hφ]; rfl))]
  use fun hy ↦ abelianization_ext fun χ ↦ f.isClassOfInv_classOfInv.1 ?_, fun h hx ↦
    ((cyclicClass_eq_zero_iff_norm (J := (ext (by simpa using! h) : QZChar.ker _ =
    φ.range) ▸ this) _).1 (neg_eq_zero.1 (E .. ▸ hx ▸ map_zero _))).imp fun _ ↦ N.trans
  obtain ⟨⟨_, ⟨⟨_, _, ⟨⟨b, q, _⟩⟩⟩⟩⟩, P⟩ := f.of_finite ⟨_, o.1⟩ _,
    (f.isUniformiser_iff.2 (v_uniformizer _)).ordRat_eq_one f.2
  choose r s using f.exists_resH2_classOfInv_eq ⟨_, o.1⟩
  erw [N, E, DiscreteModule.cyclicClass_corestrictH0 _ χ _ (corestrictH0_ofBase_eq_norm ..) _ (s _),
    ← map_nsmul, ← map_neg, f.isClassOfInv_classOfInv.1.eq_iff,
    ← F.isClassOfInv_classOfInv.1.eq_iff, map_neg, ← (b ▸ f.pairMapH2_classOfInv φ (.id _) rfl hφ
    ⟨P, by simp [*]⟩ q :), (Quot.ind (by bound) : ∀ x y, (unitsModule _).resH2 _ x = y →
    pairMapH2 φ _ _ x = pairMapH2 ⟨φ.rangeRestrict, φ.2.subtype_mk _⟩ .id _ y) _ _ (s _),
    ← (h.isLocalArtin_localArtin F).1 (comap φ _), hy]; bound
```

## `denseRange_localArtin`

> For A lying over w, the local Artin map from K_w^× to the abelianised decomposition group of A
> has dense image.

**Lemma**

$\mathord{\text{DenseRange}}\left(\mathord{\text{localArtin}}\left(\Gamma, A, w\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\mathord{\text{localArtin}}\left(\Gamma, A, w\right)\right)
$$

**Lean declaration (line 124)**

```lean
lemma denseRange_localArtin :
  DenseRange (localArtin Γ A w)
```

## `exists_frob_inv_eq_localArtin`

> For A lying over w and a uniformiser x of K_w, the local Artin symbol of x is the class of s⁻¹
> for some arithmetic Frobenius s in the decomposition group of A.

**Lemma**

For any parameter $x$, assuming $v\left(\mathord{\text{x.1}}\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ (denoted by $\mathord{\text{hx}}$), There exists parameter of type $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ $s$ such that $\mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}, \mathord{\text{s.1}}\right)$ holds and $\mathord{\text{localArtin}}\left(\Gamma, A, w, x\right)$ equals $s^{-1}$.

$$
\begin{gathered}
\forall\, x,\; \mathord{\text{hx}} : v\left(\mathord{\text{x.1}}\right) = \mathord{\text{exp}}\left(-1\right), \\
\exists\, s : \mathord{\text{decompGroup}}\left(\Gamma, A\right),\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}, \mathord{\text{s.1}}\right) \land \mathord{\text{localArtin}}\left(\Gamma, A, w, x\right) = s^{-1}
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma exists_frob_inv_eq_localArtin {x} (hx : v x.1 = exp (-1)) : ∃ s : decompGroup Γ A, IsFrob A
  w.q s.1 ∧ localArtin Γ A w x = s⁻¹
```

## `exists_inertia_eq_localArtin`

> The local Artin map sends units into inertia: for A over w and a unit x of K_w, the Artin image
> of x is the class of an element of the inertia group of A.

**Lemma**

For any parameter $x$, assuming $v\left(\mathord{\text{x.1}}\right)$ equals $1$ (denoted by $\mathord{\text{hx}}$), There exists parameter of type $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ $s$ such that $\uparrow s$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ and $\mathord{\text{localArtin}}\left(\Gamma, A, w, x\right)$ equals $s$.

$$
\begin{gathered}
\forall\, x,\; \mathord{\text{hx}} : v\left(\mathord{\text{x.1}}\right) = 1, \\
\exists\, s : \mathord{\text{decompGroup}}\left(\Gamma, A\right),\quad \uparrow s \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \land \mathord{\text{localArtin}}\left(\Gamma, A, w, x\right) = s
\end{gathered}
$$

**Lean declaration (line 139)**

```lean
lemma exists_inertia_eq_localArtin {x} (hx : v x.1 = 1) : ∃ s : decompGroup Γ A, ↑s ∈ inertiaGroup Γ
  A ∧ localArtin Γ A w x = s
```

## `exists_localArtin_eq`

> For A lying over w, if s in the decomposition group acts on residues as the (N w)^n-th
> power, n ≥ 0, then its class is the local Artin symbol of some x ∈ K_w^× of order −n.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 146)**

```lean
lemma exists_localArtin_eq {q g} (hs : IsFrob A q g⁻¹) (n : ℕ) (e : q = w.q ^ n := by simp) : ∃ x,
    v x.1 = exp (-↑n) ∧ localArtin Γ A w x = ⟦⟨g, inv_mem_iff.1 hs.1⟩⟧ := by
  obtain ⟨⟨_, ⟨q⟩⟩, φ, hφ, H⟩ := h.decompGroup_spec Γ,
    h.exists_frob_inv_eq_localArtin (Γ := Γ) (v_uniformizer w)
  exact (mem_of_forall_abelianLift (H := .map _ (.map _ _)) ((isCompact_idelesUnitOff_empty.image
    (by fun_prop)).image (continuous_hom_locField_units _)).isClosed ⟦⟨_, inv_mem hs.1⟩ * φ ^ n⟧
    fun χ hχ ↦ have ⟨ψ, ⟨hψ, k⟩, _⟩ := existsUnique_unramified_char (q ▸ hφ) _
    (h.denseRange_localArtin.eq fun x ↦ (mul_mem_cancel_right (zpow_mem (by simpa [H] :
      uniformizer w ∈ ((abelianLift ψ).eqLocus _).comap _) (v x.1).log)).1
      (.trans ((h.exists_inertia_eq_localArtin (by simp [exp_neg, -inv_exp])).rec fun t a ↦ a.2 ▸ hψ
        t a.1) (hχ _ ⟨_,
      ⟨_, locIdele_mem_idelesUnitOff (by simp [exp_neg, -inv_exp]), ideleAt_locIdele ..⟩,
      rfl⟩).symm)) _ ▸
    hψ _ (hs.inv_mul (e ▸ hφ.pow n))).imp' (· * uniformizer w ^ n) (by aesop)
```

## `artinAt_eq_of_localArtin_eq`

> For A lying over w, if the local Artin symbol of x is the class of g in the abelianised
> decomposition group of A, then `artinAt` sends x to the class of g in the abelianisation of Γ.

**Lemma**

For any parameter $x$, parameter of type $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ $g$, assuming $\mathord{\text{localArtin}}\left(\Gamma, A, w, x\right)$ equals $g$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{artinAt}}\left(\Gamma, w, x\right)$ equals $g$.

$$
\begin{gathered}
\forall\, x,\; g : \mathord{\text{decompGroup}}\left(\Gamma, A\right),\; \mathord{\text{hg}} : \mathord{\text{localArtin}}\left(\Gamma, A, w, x\right) = g, \\
\mathord{\text{artinAt}}\left(\Gamma, w, x\right) = g
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma artinAt_eq_of_localArtin_eq {x} {g : decompGroup Γ A} (hg : localArtin Γ A w x = g) :
  artinAt Γ w x = g
```

## `abelianLift_artinAt`

**Lemma**

For any parameter $\chi$, $x$, $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, w, x\right)\right)$ equals $\mathord{\text{abelianLift}}\left(\mathord{\text{comap}}\left(\mathord{\text{subgroupIncl}}\left(\mathord{\text{\_}}\right), \chi\right), \mathord{\text{localArtin}}\left(\Gamma, A, w, x\right)\right)$.

$$
\begin{gathered}
\forall\, \chi, x, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, w, x\right)\right) = \mathord{\text{abelianLift}}\left(\mathord{\text{comap}}\left(\mathord{\text{subgroupIncl}}\left(\mathord{\text{\_}}\right), \chi\right), \mathord{\text{localArtin}}\left(\Gamma, A, w, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma abelianLift_artinAt χ x : abelianLift χ (artinAt Γ w x) =
  abelianLift (comap (subgroupIncl _) χ) (localArtin Γ A w x)
```

## `abelianLift_artinAt_principal`

**Lemma**

For any parameter $\chi$, $x$, $\mathord{\text{classOfInv}}\left(\mathord{\text{\_}}, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A, \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, w, \mathord{\text{ideleAt}}\left(w, \mathord{\text{principalIdele}}\left(x\right)\right)\right)\right).\mathord{\text{toAdd}}\right)$ equals $-\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \chi, x, \\
\mathord{\text{classOfInv}}\left(\mathord{\text{\_}}, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A, \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, w, \mathord{\text{ideleAt}}\left(w, \mathord{\text{principalIdele}}\left(x\right)\right)\right)\right).\mathord{\text{toAdd}}\right) = -\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma abelianLift_artinAt_principal χ x : classOfInv _ (fixedFieldOf (decompGroup Γ A)) A
  (abelianLift χ (artinAt Γ w (ideleAt w (principalIdele x)))).toAdd = -(unitsModule Γ).resH2
  (decompGroup Γ A) (cyclicClass _ χ (DiscreteUnits.ofBase Γ Ω (.ofMul x)))
```

## `abelianLift_artinAt_eq_one_iff`

**Lemma**

For any parameter $\chi$, $x$, $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, w, \mathord{\text{ideleAt}}\left(w, \mathord{\text{principalIdele}}\left(x\right)\right)\right)\right)$ equals $1$ if and only if $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \chi, x, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinAt}}\left(\Gamma, w, \mathord{\text{ideleAt}}\left(w, \mathord{\text{principalIdele}}\left(x\right)\right)\right)\right) = 1 \iff \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma abelianLift_artinAt_eq_one_iff {χ x} : abelianLift χ (artinAt Γ w
  (ideleAt w (principalIdele x))) = 1 ↔ (unitsModule Γ).resH2 (decompGroup Γ A) (cyclicClass _ χ
  (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0
```

## `localArtin_tame_symbol`

> Tame symbol: let π ∈ K be a uniformiser at A over w, y^(N w − 1) = π, and u a unit of K_w with
> local Artin symbol s. Then for x ∈ K, u ≡ x at w iff sy/y ≡ x at A.

**Lemma**

For any parameter $\pi$, parameter of type $\mathord{\text{IsUniformiser}}\left(A, \pi\right)$ $\mathord{\text{hπ}}$, parameter of type $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ $s$, parameter $u$, parameter $y$, parameter $x$, assuming $v\left(\mathord{\text{u.1}}\right)$ equals $1$ (denoted by $\mathord{\text{hu}}$) and $\mathord{\text{localArtin}}\left(\Gamma, A, w, u\right)$ equals $s$ (denoted by $e$) and $y^{\mathord{\text{w.q}} - 1}$ equals $\mathord{\text{algebraMap}}\left(K, \Omega, \pi\right)$ (denoted by $\mathord{\text{hy}}$), $v\left(\mathord{\text{u.1}} - \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}, x\right)\right)$ is less than $1$ if and only if $\mathord{\text{A.valuation}}\left(\frac{\mathord{\text{s.1}} \cdot y}{y} - \mathord{\text{algebraMap}}\left(K, \Omega, x\right)\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, \pi,\; \mathord{\text{hπ}} : \mathord{\text{IsUniformiser}}\left(A, \pi\right),\; s : \mathord{\text{decompGroup}}\left(\Gamma, A\right),\; u,\; \mathord{\text{hu}} : v\left(\mathord{\text{u.1}}\right) = 1,\; e : \mathord{\text{localArtin}}\left(\Gamma, A, w, u\right) = s,\; y,\; \mathord{\text{hy}} : y^{\mathord{\text{w.q}} - 1} = \mathord{\text{algebraMap}}\left(K, \Omega, \pi\right),\; x, \\
v\left(\mathord{\text{u.1}} - \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}, x\right)\right) < 1 \iff \mathord{\text{A.valuation}}\left(\frac{\mathord{\text{s.1}} \cdot y}{y} - \mathord{\text{algebraMap}}\left(K, \Omega, x\right)\right) < 1
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma localArtin_tame_symbol {π} (hπ : IsUniformiser A π) {s : decompGroup Γ A} {u} (hu :
  v u.1 = 1) (e : localArtin Γ A w u = s) {y} (hy : y ^ (w.q - 1) = algebraMap K Ω π) {x} :
  v (u.1 - algebraMap K _ x) < 1 ↔ A.valuation (s.1 • y / y - algebraMap K Ω x) < 1
```

## `exists_tameGenerator`

> A tame generator exists: for A over w, some γ in the inertia group has, for every n prime to w,
> a uniformiser π ∈ K and y with yⁿ = π and γy/y a primitive n-th root of unity.

**Lemma**

There exists parameter of type $\mathord{\text{inertiaGroup}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}, A\right)$ $\gamma$ such that For any natural number $n$, if $\mathord{\text{A.valuation}}\left(n\right)$ equals $1$, then There exists parameter of type $\mathord{\text{Kˣ}}$ $\pi$ such that There exists parameter $y$ such that $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ holds and ($y^{n}$ equals $\mathord{\text{algebraMap}}\left(K, \Omega, \pi\right)$ and $\mathord{\text{IsPrimitiveRoot}}\left(\frac{\gamma \cdot y}{y}, n\right)$ holds).

$$
\exists\, \gamma : \mathord{\text{inertiaGroup}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}, A\right),\quad \forall\, n\in \mathbb{N},\quad \mathord{\text{A.valuation}}\left(n\right) = 1 \Longrightarrow \left(\exists\, \pi : \mathord{\text{Kˣ}},\quad \exists\, y,\quad \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right) \land y^{n} = \mathord{\text{algebraMap}}\left(K, \Omega, \pi\right) \land \mathord{\text{IsPrimitiveRoot}}\left(\frac{\gamma \cdot y}{y}, n\right)\right)
$$

**Lean declaration (line 234)**

```lean
lemma exists_tameGenerator : ∃ γ : inertiaGroup Gal(Ω/K) A, ∀ n : ℕ, A.valuation n = 1 → ∃ π : Kˣ,
  ∃ y, IsUniformiser A π.1 ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n
```

## `tameGenerator`

> A chosen generator of tame inertia at the place A above w, as an element of the inertia
> group.

**Definition**

define $\mathord{\text{tameGenerator}}$ as $\mathord{\text{h.exists\_tameGenerator.choose}}$.

$$
\mathord{\text{tameGenerator}} = \mathord{\text{h.exists\_tameGenerator.choose}}
$$

**Lean declaration (line 249)**

```lean
noncomputable def tameGenerator := h.exists_tameGenerator.choose
```

## `tame_inertia`

> Let n be prime to w and f a homomorphism on Gal(Ω/K), trivial near 1 in inertia, with fⁿ = 1 on
> inertia. For s in inertia, f(s) is a power of f at the chosen tame generator, and f(φsφ⁻¹) = f(s)^q
> for a q-Frobenius φ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 254)**

```lean
lemma tame_inertia {P} [Monoid P] (f : Gal(Ω/K) →* P) (hf : ∀ᶠ g in nhds 1, g ∈ inertiaGroup _ A →
  f g = 1) {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup _ A, f g ^ n = 1) (s :
  inertiaGroup Gal(Ω/K) A) : (∃ i, f s = f h.tameGenerator ^ i) ∧ ∀ q φ, IsFrob A q φ →
  f (φ * s * φ⁻¹) = f s ^ q := (h.exists_tameGenerator.choose_spec n hn).rec fun π ⟨y, u, e,
  p⟩ ↦ have H (g : inertiaGroup ..) := ((h.decompGroup_spec _).1.tame_inertia ((h.decompGroup_spec
    _).2.2 u) hn e ((f.domRestrict _).domRestrict _) (isOpen_of_mem_nhds _ ((nhds _).3
  (continuous_subtype_val.subtype_val.tendsto 1 hf) (by aesop_cat))) (by bound)).2 ⟨⟨_, g.2.1⟩, g.2⟩
  ⟨(H _).1 p ⟨⟨_, s.2.1⟩, s.2⟩, fun q φ a ↦ ((H s).2 q ⟨φ, a.1⟩ a).2⟩
```

## `exists_localArtin_eq_tameGenerator`

> For A above w, there is a unit u of K_w whose local Artin image is the class of the chosen tame
> generator of inertia and whose residue generates the multiplicative group of the residue field.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 265)**

```lean
lemma exists_localArtin_eq_tameGenerator : ∃ u a, localArtin _ A w u = ⟦⟨_, h.tameGenerator.2.1⟩⟧ ∧
  (∀ z, z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, a⟩)) ∧ v u.1 = 1 := by
  have ⟨g, hg, e⟩ := h.exists_localArtin_eq (inv_mem h.tameGenerator.2) 0
  have ⟨π, y, u, Y, p⟩ := h.exists_tameGenerator.choose_spec (w.q - 1) ?N
  use g, (mem_unitGroup_iff ..).2 hg, e, (eq_top_iff' _).1 (eq_top_of_le_card _ (by
    erw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact let r := _; Nat.le_of_dvd (orderOf_pos r) (p.2 _ ((eq_of_val_sub_lt_one ?N (by rw
        [pow_right_comm, p.1, one_pow]) (by simp [exp_neg, -inv_exp])
        (inertia_pow_smul_div h.tameGenerator.2 ?N Y _ ▸ (h.localArtin_tame_symbol u
      (by aesop) (e ▸ map_pow ..) Y).1 (residue_eq_iff_valuation_sub_lt_one.1 (val_inj.2
      (pow_orderOf_eq_one r))))).trans (map_one _))))), hg
  simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
```

## Lean context

```lean
attribute [-simp] map_smul one_apply

open Filter WithZero Units Module LinearMap Classical Subgroup DFunLike QZChar IsProGalois Valued

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

variable [Algebra K Ω]

namespace IsPlaceOver

variable [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] {A : ClosurePlace} (h : IsPlaceOver A w)

include h

open Valuation

attribute [-simp] _root_.valuation_intQpBar_lt_one_iff in

end IsPlaceOver

namespace IsPlaceOver

open Valuation

variable {A : ClosurePlace} (h : IsPlaceOver A w) [IsGalois K Ω]

include h
```
