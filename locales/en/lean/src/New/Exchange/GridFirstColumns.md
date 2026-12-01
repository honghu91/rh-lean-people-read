# Mathematical notes on `GridFirstColumns.lean`

Source file `src/New/Exchange/GridFirstColumns.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).
> 
> This file: Twist-free restriction projected to level g; periods under translation; index ratios.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLocalHom}}\left(\mathord{\text{reduceToTriangle}}\left(\mathord{\text{ϑ}}, \mathord{\text{false}}\right)\right)$.

$$
\mathord{\text{IsLocalHom}}\left(\mathord{\text{reduceToTriangle}}\left(\mathord{\text{ϑ}}, \mathord{\text{false}}\right)\right)
$$

**Lean declaration (line 15)**

```lean
instance : IsLocalHom (reduceToTriangle ϑ false)
```

## `triangleOrder_eq_mul_levelIndex`

> At node (0, j) of the grid V, the order `Data.triangleOrder` of GL modulo `Data.triangleModulus`
> is C times the index `Data.levelIndex` of the level, with C independent of ϑ.

**Lemma**

For any parameter $j$, There exists parameter $C$ such that For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{D.triangleOrder}}\left(\mathord{\text{false}}, \mathord{\text{ϑ}}, j\right)$ equals $C \cdot \mathord{\text{levelIndex}}\left(\mathord{\text{ϑ}}, \mathord{\text{false}}, 0, j\right)$.

$$
\begin{gathered}
\forall\, j, \\
\exists\, C,\quad \forall\, \mathord{\text{ϑ}},\quad \mathord{\text{D.triangleOrder}}\left(\mathord{\text{false}}, \mathord{\text{ϑ}}, j\right) = C \cdot \mathord{\text{levelIndex}}\left(\mathord{\text{ϑ}}, \mathord{\text{false}}, 0, j\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma triangleOrder_eq_mul_levelIndex j : ∃ C, ∀ ϑ, D.triangleOrder false ϑ j =
  C * levelIndex ϑ false 0 j
```

## `diagonalPeriodForm_formRep`

> For j ≤ m, the period `Data.diagonalPeriodForm` of forms y on V_{j,j} and φ on Z_{j,j} = V_{j,j}
> ⊕ ⟨(−1)^j⟩, at a real point g, is unchanged when y is translated by a finite point u and φ by
> u ⊕ 1.

**Lemma**

For any parameter $j$, $h$, $g$, parameter $u$, $y$, $\varphi$, $\mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, h, g, \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, u, y\right), \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{U.block}}\left(\mathord{\text{D.gridDiagEquiv}}\left(j\right), \left(u, 1\right)\right), \varphi\right)\right)$ equals $\mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, h, g, y, \varphi\right)$.

$$
\begin{gathered}
\forall\, j, h, g,\; u, y, \varphi, \\
\mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, h, g, \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, u, y\right), \mathord{\text{formRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{U.block}}\left(\mathord{\text{D.gridDiagEquiv}}\left(j\right), \left(u, 1\right)\right), \varphi\right)\right) = \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, h, g, y, \varphi\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma diagonalPeriodForm_formRep {j h g} u y φ : diagonalPeriodForm ϑ h g (formRep _ _ u y)
  (formRep _ _ (U.block (D.gridDiagEquiv j) (u, 1)) φ) = diagonalPeriodForm ϑ h g y φ
```

## `exists_restrict_bordered`

> For g real, some linear r from `Data.gridLevelForms` 0 (forms on Y₀ ⊕ ⟨1⟩) to forms of level
> K(g₀g₁) = `Data.chosenLevel` on Y₀ has ⟨y, rφ⟩ = ∫ ȳ(x) φ((x ⊕ 1)g) dx for all φ, ϑ and y of
> principal level `Data.levelPlaces` ϑ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 47)**

```lean
lemma exists_restrict_bordered g : ∃ r : D.gridLevelForms 0 →ₗ[ℂ] levelSpace ((gridSpace ..).formRep
  (D.gridKernel false 0 0 false)) chosenLevel, ∀ φ (ϑ : D.MFoldTwist), ∀ y ∈ levelSpace (formRep ..)
  (levelOf (D.levelPlaces ϑ).placeAt ⊥), (gridSpace ..).petersson y (r φ) = diagonalPeriodForm ϑ
  zero_le g (conjForm (isConjKernelPair_gridKernel (by simp) false).2 y) φ := by
  have he := @isConjKernelPair_gridKernel _ D false 0 0 (by simp) false
  rcases (⟨(·.2.exists_level.elim fun K h ↦ .mono K.mem_nhds_one (Subtype.ext ∘ funext ∘ h ·))⟩ :
    IsSmoothRep ((gridSpace ..).formRep (D.gridKernel false 0 0 false))),
    (gridSpace ..).finite_levelSpace he.1 ⟨D.chosenLevel, isOpen_levelOf⟩
  refine let A :=
      (diagonalPeriodForm 1 zero_le g ∘ₛₗ conjForm he.2).flip.compr₂ₛₗ (starLinearEquiv ℂ).1
    let r := .applyₗ 1 ∘ₗ .adjoint.1 ∘ₛₗ A.domRestrict₁₂ ..
    ⟨r, fun φ ϑ y m ↦ star_injective ((map_compactMean_of_const (innerₛₗ _ (r φ).1) fun u c ↦
    ?_).symm.trans
      ((((A φ).domRestrict _).adjoint_inner_left ⟨_, compactMean_mem_levelSpace y⟩ _).trans ?_))⟩
  simpa [(r φ).2 ⟨u, c⟩] using! inner_formRep u (r φ) y
  simp [-diagonalPeriodForm]; apply map_compactMean_of_const; rintro _ ⟨u, c, rfl⟩
  have ⟨v, b, e⟩ := exists_reductionK₀_eq ((gridModulus 1).reductionK₀ u)⁻¹
  have w := (Modulus.mem_principalLevel_iff gridModulus_one_ideal (u * v)).2 (by simp [e])
  rw [← D.diagonalPeriodForm_formRep ϑ (u * v), φ.2 ⟨_, _⟩]
  simp [A, periodPairing, ← mem_levelSpace_formRep_iff.1 m v (D.chosenLevel_inf_trivialOn_le ϑ
    ⟨(D.chosenLevel.mul_mem_cancel_left ⟨u, c, rfl⟩).1 (principalLevel_le_chosenLevel
    piGBar_dvd_gridLevelGen w), by simp_all [places_modulus_eq_union, IsChosen,
    Gf.mem_supportedOn.1 b, twist_one_spec, levelNorm_mem_and_notMem_of_mem_Q _ ϑ.1.1]⟩) (_ * u.1)]
  simp_all [principalLevel, mem_Kf, reindex_equiv (D.gridDiagEquiv 0)]; exact ⟨0, by simp⟩
```

## `formRep_legDescents_tupleAction`

> Let g be 1 at both nodes (0, m), and k in K_0 reduce to g(0, b), with k = 1 if b = m. Then k
> translates the descent `Data.legDescents` for the moved tuple g·S to that for S, times
> `Data.edgeCharProd` over its edges.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 79)**

```lean
lemma formRep_legDescents_tupleAction {z b} S F k (e : g (z, 0, b) = (gridModulus ϑ).reductionK₀ k)
  (n : b = D.m → k = 1 := by simp [m_eq_two_mul_varrho_add_two]) : formRep _ _ k.1 (legDescents
  (tupleAction g S) z b F) = edgeCharProd g (D.legEdges z b) • legDescents S z b F := by
  fun_induction legDescents S z b <;> rw [legDescents]
  rename_i b l i
  let u := ite (b + 1 = D.m) 1 (liftMod (g (z, 0, b + 1)))
  have U : g _ = Modulus.reductionK₀ _ u := by grind [reductionK₀_liftMod]
  simp [tupleAction, *]
  refine ((isEdgeFamily_grid id false rfl zero_le l).isArrow_modDatum.2.formRep_formLift_of_eq_smul
    (pairWeil_modDatum_single k u) _).trans (congr(_ • descentMove _
      $(i u U (ite_eq_left ·))).trans ?_)
  simp [gridChar_det, smul_smul, edgeCharProd, legEdges, prod_eq_prod_Ico_succ_bot,
    edgeChar, *]; ring
  by_cases ‹ℕ› = D.m <;> simp_all [legEdges, edgeCharProd, not_lt.2]
```

## `diagonalPeriodForm_tupleAction`

> Let g be 1 at both nodes (0, m), and its value at (0, 0) in Z be that in V extended by 1.
> Moving S by g multiplies the period over U(Y₀) of the descents of Ξ, φ by `Data.edgeCharProd`
> over their edges.

**Lemma**

For any parameter $r$, $\Xi$, $\varphi$, $S$, assuming For any parameter $z$, $g\left(\left(z, 0, \mathord{\text{D.m}}\right)\right)$ equals $1$ (denoted by $h$) and $g\left(\left(\mathord{\text{true}}, 0, 0\right)\right)$ equals $\mathord{\text{blockInlGL}}\left(\mathord{\text{D.gridDiagEquiv}}\left(0\right), g\left(\left(\mathord{\text{\_}}, 0, 0\right)\right)\right)$ (denoted by $k$), $\mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, \mathord{\text{zero\_le}}, r, \mathord{\text{legDescents}}\left(\mathord{\text{tupleAction}}\left(g, S\right), \mathord{\text{\_}}, 0, \Xi\right), \mathord{\text{legDescents}}\left(\mathord{\text{tupleAction}}\left(g, S\right), \mathord{\text{\_}}, 0, \varphi\right)\right)$ equals $\mathord{\text{edgeCharProd}}\left(g, \mathord{\text{D.path}}\left(0\right)\right) \cdot \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, \mathord{\text{zero\_le}}, r, \mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, 0, \Xi\right), \mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, 0, \varphi\right)\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, z,\quad g\left(\left(z, 0, \mathord{\text{D.m}}\right)\right) = 1,\; k : g\left(\left(\mathord{\text{true}}, 0, 0\right)\right) = \mathord{\text{blockInlGL}}\left(\mathord{\text{D.gridDiagEquiv}}\left(0\right), g\left(\left(\mathord{\text{\_}}, 0, 0\right)\right)\right),\; r, \Xi, \varphi, S, \\
\mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, \mathord{\text{zero\_le}}, r, \mathord{\text{legDescents}}\left(\mathord{\text{tupleAction}}\left(g, S\right), \mathord{\text{\_}}, 0, \Xi\right), \mathord{\text{legDescents}}\left(\mathord{\text{tupleAction}}\left(g, S\right), \mathord{\text{\_}}, 0, \varphi\right)\right) = \mathord{\text{edgeCharProd}}\left(g, \mathord{\text{D.path}}\left(0\right)\right) \cdot \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, \mathord{\text{zero\_le}}, r, \mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, 0, \Xi\right), \mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, 0, \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma diagonalPeriodForm_tupleAction (h : ∀ z, g (z, 0, D.m) = 1) (k : g (true, 0, 0) =
  blockInlGL (D.gridDiagEquiv 0) (g (_, 0, 0))) r Ξ φ S : diagonalPeriodForm ϑ zero_le r
  (legDescents (tupleAction g S) _ 0 Ξ) (legDescents (tupleAction g S) _ 0 φ) = edgeCharProd g
  (D.path 0) * diagonalPeriodForm ϑ zero_le r (legDescents S _ 0 Ξ) (legDescents S _ 0 φ)
```

## `gridPeriod_eq_endPeriod`

> At the last stage j = m, for each real point g there is β with period `Data.gridPeriod` equal
> to β·`Data.endPeriod`(Λ(ϑ), Ξ, φ) for all (ϑ, Ξ, φ).

**Lemma**

For any parameter $\Lambda$, $g$, There exists parameter $\beta$ such that For any parameter $x$, $\mathord{\text{D'.gridPeriod}}\left(\Lambda, x, \mathord{\text{le\_rfl}}, g\right)$ equals $\beta \cdot \mathord{\text{endPeriod}}\left(\Lambda\left(\mathord{\text{x.1}}\right), \left(\mathord{\cdot}.\mathord{\text{rec}}\left(\mathord{\text{x.2.1}}, \mathord{\text{x.2.2}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \Lambda, g, \\
\exists\, \beta,\quad \forall\, x,\quad \mathord{\text{D'.gridPeriod}}\left(\Lambda, x, \mathord{\text{le\_rfl}}, g\right) = \beta \cdot \mathord{\text{endPeriod}}\left(\Lambda\left(\mathord{\text{x.1}}\right), \left(\mathord{\cdot}.\mathord{\text{rec}}\left(\mathord{\text{x.2.1}}, \mathord{\text{x.2.2}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma gridPeriod_eq_endPeriod Λ g : ∃ β, ∀ x, D'.gridPeriod Λ x le_rfl g =
  β * endPeriod (Λ x.1) (·.rec x.2.1 x.2.2)
```

## `endPeriod_mem`

> If `S` holds at the start, the kernels preserve it and pairings of `S`-vectors satisfy
> ‖σ(M·a)‖ ≤ R, then `endPeriod` is a sum of N·∏ card `StdClasses` such a, N ≤ `tupleBound ϑ ^ n`.

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 138)**

```lean
lemma endPeriod_mem {n} {Λ : GridDatum ϑ} (hΛ : IsTidy n (D.path D.m) Λ) {y} (hy :
  FixedByEndLevels ϑ y) (S : ∀ _ _, _ → _ → Prop) {F M R} [NormedField F] (σ : ℂ →+* F) (hs : ∀ x z,
  ∀ j < D.m, ∀ g h v, S z j g v → S z _ h ((endKernel ϑ z j).jetMatrix ((endKernel ϑ z j).ω (g,
  h) (@endDatum _ D ϑ x z j)) v)) (hB : ∀ z g, S z 0 g ((D.endToAlgForm z (y z)).1 g)) (hA :
  ∀ {g v' v}, S _ _ g v' → S _ _ (endBlockPoint ϑ g) v → ‖σ
  (M * D.endPairing v' v)‖ ≤ R) : ∃ N ≤ tupleBound ϑ ^ n, endPeriod Λ y ∈ (N * ∏ z,
  ∏ j ∈ range (D.m + (!z).toNat), .card (StdClasses (endLevel ϑ z j))) • {a | ‖σ (M * a)‖ ≤ R} := by
  -- invariance of the integrand, by the definition of tidy data
  have J (a : ∀ z j, endLevel ϑ z j) (e : (a ..).1 = U.block (D.gridDiagEquiv _) ((a ..).1, 1))
    (β β' : _ →ₗ[ℂ] _) : let F Φ := Λ fun x ↦ D.endPairing (β
      (TensorChain.pure (Φ x false) D.m)) (β' (TensorChain.pure (Φ x true) D.m))
    F (fun x z j ↦ (endKernel ϑ z j).ω (a z j, (a z _).1) (endDatum x z j)) = F endDatum := by
    choose u k f using (a · · |>.2)
    simp_rw [← f] at *
    let g (p : Node) := Pi.mulSingle (M := fun b ↦ GL (D.GridIndex p.1 p.2.1 b) _) _
      ((gridModulus ϑ).reductionK₀ (u ..)) p.2.2
    exact mul_left_cancel₀ (by simp [edgeCharProd, prod_eq_zero_iff, MulChar.apply_eq_zero_iff])
      (((hΛ.equivariant g ⟨by simpa [g] using (k · 0), fun j ↦ by
      obtain rfl | h := em (D.m = j) <;> simp [g, *]
      convert! (e ▸ map_block_eq_blockGL _ _ _ 1).2; simp⟩) _).symm.trans (by
      simpa [-prod_mul_distrib, fun z S ↦ TensorChain.pure_smul (g := fun j ↦ (endKernel ϑ z j).ω (u
        z j, (u z _).1) (endDatum (tupleAction g S) z j)) (endDatum S z) _ D.m fun _ _ ↦ Subtype.ext
        ((map_smul ..).trans (.trans (congrArg _ (by
        simp [vacuumDatum, ← modDatum_vacVector]; apply pairWeil_modDatum_single
        simp [tupleAction, g])) (smul_comm ..))),
        ← Pi.smul_def, -smul_eq_mul, edgeCharProd, legEdges, gridPath, g, prod_union, disjoint_left,
        mul_assoc, gridChar_det, edgeChar, division_def] using! mul_left_comm ..))
  choose X W c s hW hc e using hΛ.isShortSum
  have T z j h := D.classAut_eq_bot_of_le_chosenLevel ((endLevel_le_principalLevel ϑ z j).trans
    (D.principalLevel_le_chosenLevel piGBar_dvd_gridLevelGen)) (boxes_endWeightData_le z h).1
  choose B b using fun z ↦ exists_linear_chain_eq_pure (endKernel ϑ z) _ (D.endToAlgForm z (y z))
  erw [endPeriod, e, ← classIntegral_sum _ (.mulLeft <| c ·) 1 ?_ (by tauto)]
  simp [prod_range_succ, mul_nsmul, -Nat.card_eq_fintype_card]
  exact ⟨_, hW, classIntegral_mem_nsmul (T _ _ .refl) (by
    rintro _ ⟨u, k, rfl⟩ g
    cases map_block_eq_blockGL (gridModulus ϑ).reduction (gridDiagEquiv ..) u 1
    convert J (Bool.rec (Pi.mulSingle _ ⟨u, by tauto⟩) (Pi.mulSingle _ ⟨_, ⟨_, ‹_›⟩, by simp_all
      [Modulus.reductionK₀, nodeLevel, m_eq_two_mul_varrho_add_two, Units.ext_iff, ← submatrix_map],
      rfl⟩)) _ (B _ g) (B _ (endBlockPoint ϑ g)) <;> simp [e, ← b, chain_equivariant, hy _,
      endBlockPoint, ← map_mul]) fun g ↦ IsJointlyInvariant.sum_chain_mem_nsmul (endKernel ϑ _)
    (L := (c · • D.endPairing.flip _)) (fun a _ ↦ by simpa [*] using
    (J (Bool.rec a 1) (by simp [*]) · _)) (T _ · ·.le) (hy _) _ (by tauto) (hB _) fun β h ↦
    IsJointlyInvariant.sum_chain_mem_nsmul (endKernel ϑ _) (L := (c · • D.endPairing _))
    (fun a _ ↦ by simpa [e] using J (Bool.rec 1 a) (by simp [*]) β) (T _ · ·.le) (hy _) _ (by tauto)
    (hB _) fun β' h' ↦ (sum_const {a | _}).le (Set.finsetSum_mem_finsetSum _ _ _ fun x a ↦ by
      simpa [mul_left_comm ‖σ M‖] using (mul_le_of_le_one_left (by bound) (by_cases (by
        simp [·]) (hc x · |>.1 |> σ.isOfFinOrder |>.norm_eq_one.le))).trans (hA (h x a) (h' x a)))⟩
  intro x; have η z := (endChain (s x) z D.m (y z)).2
  refine ⟨?_, (_ ⊓ Subgroup.comap ((U.block (gridDiagEquiv ..)).comp (.inl ..)) _).isOpen_mono
    (fun a x g ↦ ?_) (.and (η _).1 (.preimage_of_continuous (f :=
    (G.blockEmb (s := 1) Sum.elim_one_one.symm ⟨⟨1, ·⟩, 1⟩ |>.2)) (η _).1))⟩
  rintro _ ⟨γ, rfl⟩ _
  simpa [endBlockPoint, ← map_mul, ← block_embFin] using! congr($(((η _).2 ..).trans
    (stdSpace_weightRep_apply ..)) ⬝ᵥ _ *ᵥ $(((η _).2 (U.block _ (γ, 1)) (endBlockPoint ..)).trans
    (stdSpace_weightRep_apply ..))).trans (D.endBranching.2.1.choose_spec.1 ..)
  simpa [endBlockPoint, ← map_mul] using congr(D.endPairing $(x.1 g) $(x.2 (endBlockPoint ..)))
```

## `exists_isLevelTidy_iotaPlus_eq`

> For b ≤ m some Φ satisfies `Data.IsLevelTidy` of order 2(m − b) on the edges (0, i) → (0, i+1),
> b ≤ i < m, of both grids, and B(ιΞ, ιφ) = N·Φ(S ↦ B(d_SΞ, d_Sφ)) for bilinear B; ι =
> `Data.iotaPlus` (untwisted on φ), d = `Data.legDescents`, N the product of `Data.triangleOrder` over
> these i and both grids.

**Lemma**

For any parameter $b$, assuming $b$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hb}}$), There exists parameter of type $\mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right)$ $\Phi$ such that $\mathord{\text{IsLevelTidy}}\left(2 \cdot \left(\mathord{\text{D.m}} - b\right), \mathord{\text{D.legEdges}}\left(\mathord{\text{false}}, b\right) \cup \mathord{\text{D.legEdges}}\left(\mathord{\text{true}}, b\right), \Phi\right)$ holds and (For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $B$, parameter $\Xi$, $\varphi$, $B\left(\mathord{\text{iotaPlus}}\left(\mathord{\text{ϑ}}, \mathord{\text{false}}, b, \Xi\right), \mathord{\text{D.iotaPlus}}\left(1, \mathord{\text{true}}, b, \varphi\right)\right)$ equals $\left(\prod_{i \in \mathord{\text{Ico}}\left(b, \mathord{\text{D.m}}\right)} \mathord{\text{triangleOrder}}\left(\mathord{\text{false}}, \mathord{\text{ϑ}}, i\right) \cdot \mathord{\text{triangleOrder}}\left(\mathord{\text{true}}, \mathord{\text{ϑ}}, i\right)\right) \cdot \Phi\left(S \mapsto B\left(\mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, b, \Xi\right), \mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, b, \varphi\right)\right)\right)$).

$$
\begin{gathered}
\forall\, b,\; \mathord{\text{hb}} : b \le \mathord{\text{D.m}}, \\
\exists\, \Phi : \mathord{\text{GridDatum}}\left(\mathord{\text{ϑ}}\right),\quad \mathord{\text{IsLevelTidy}}\left(2 \cdot \left(\mathord{\text{D.m}} - b\right), \mathord{\text{D.legEdges}}\left(\mathord{\text{false}}, b\right) \cup \mathord{\text{D.legEdges}}\left(\mathord{\text{true}}, b\right), \Phi\right) \land \left(\forall\, B : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C},\;\Xi, \varphi,\quad B\left(\mathord{\text{iotaPlus}}\left(\mathord{\text{ϑ}}, \mathord{\text{false}}, b, \Xi\right), \mathord{\text{D.iotaPlus}}\left(1, \mathord{\text{true}}, b, \varphi\right)\right) = \left(\prod_{i \in \mathord{\text{Ico}}\left(b, \mathord{\text{D.m}}\right)} \mathord{\text{triangleOrder}}\left(\mathord{\text{false}}, \mathord{\text{ϑ}}, i\right) \cdot \mathord{\text{triangleOrder}}\left(\mathord{\text{true}}, \mathord{\text{ϑ}}, i\right)\right) \cdot \Phi\left(S \mapsto B\left(\mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, b, \Xi\right), \mathord{\text{legDescents}}\left(S, \mathord{\text{\_}}, b, \varphi\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma exists_isLevelTidy_iotaPlus_eq {b} (hb : b ≤ D.m) : ∃ Φ :
    GridDatum ϑ, IsLevelTidy (2 * (D.m - b)) (D.legEdges false b ∪ D.legEdges true b) Φ ∧
  ∀ (B : _ →ₗ[ℂ] _ →ₗ[ℂ] ℂ) Ξ φ, B (iotaPlus ϑ false b Ξ) (D.iotaPlus 1 true b φ) =
  (∏ i ∈ Ico b D.m, triangleOrder false ϑ i * triangleOrder true ϑ i) * Φ fun S ↦ B
  (legDescents S _ b Ξ) (legDescents S _ b φ)
```

## `exists_isTidy_diagonalPeriodForm_eq`

> For some C, every ϑ has a datum Λ, tidy of order 4m on `Data.path` 0, such that
> `Data.triangleOrder` at node (0, m) of V times the period `Data.diagonalPeriodForm` over U(Y₀) of
> the descents `Data.iotaPlus` of Ξ, φ equals C times `Data.gridPeriod` for Λ.

**Lemma**

There exists parameter $C$, $\Lambda$ such that For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{IsTidy}}\left(4 \cdot \mathord{\text{D.m}}, \mathord{\text{D.path}}\left(0\right), \Lambda\left(\mathord{\text{ϑ}}\right)\right)$ holds and (For any parameter $r$, $\Xi$, $\varphi$, $\mathord{\text{triangleOrder}}\left(\mathord{\text{false}}, \mathord{\text{ϑ}}, \mathord{\text{D.m}}\right) \cdot \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, \mathord{\text{zero\_le}}, r, \mathord{\text{iotaPlus}}\left(\mathord{\text{ϑ}}, \mathord{\text{\_}}, 0, \Xi\right), \mathord{\text{D.iotaPlus}}\left(1, \mathord{\text{\_}}, 0, \varphi\right)\right)$ equals $C \cdot \mathord{\text{gridPeriod}}\left(\Lambda, \left(\mathord{\text{ϑ}}, \Xi, \varphi\right), \mathord{\text{zero\_le}}, r\right)$).

$$
\exists\, C, \Lambda,\quad \forall\, \mathord{\text{ϑ}},\quad \mathord{\text{IsTidy}}\left(4 \cdot \mathord{\text{D.m}}, \mathord{\text{D.path}}\left(0\right), \Lambda\left(\mathord{\text{ϑ}}\right)\right) \land \left(\forall\, r, \Xi, \varphi,\quad \mathord{\text{triangleOrder}}\left(\mathord{\text{false}}, \mathord{\text{ϑ}}, \mathord{\text{D.m}}\right) \cdot \mathord{\text{diagonalPeriodForm}}\left(\mathord{\text{ϑ}}, \mathord{\text{zero\_le}}, r, \mathord{\text{iotaPlus}}\left(\mathord{\text{ϑ}}, \mathord{\text{\_}}, 0, \Xi\right), \mathord{\text{D.iotaPlus}}\left(1, \mathord{\text{\_}}, 0, \varphi\right)\right) = C \cdot \mathord{\text{gridPeriod}}\left(\Lambda, \left(\mathord{\text{ϑ}}, \Xi, \varphi\right), \mathord{\text{zero\_le}}, r\right)\right)
$$

**Lean declaration (line 242)**

```lean
lemma exists_isTidy_diagonalPeriodForm_eq : ∃ C Λ, ∀ ϑ, IsTidy (4 * D.m) (D.path 0) (Λ ϑ) ∧ ∀ r Ξ φ,
  triangleOrder false ϑ D.m * diagonalPeriodForm ϑ zero_le r
  (iotaPlus ϑ _ 0 Ξ) (D.iotaPlus 1 _ 0 φ) = C * gridPeriod Λ (ϑ, Ξ, φ) zero_le r
```

## Lean context

```lean
open Finset Equiv Fintype Function Ideal MatMul Matrix MulAction LevelPlaces Pointwise Space
  Ideal.Quotient

variable {P} (D : Data P) (ϑ : D.MFoldTwist)

namespace Data

variable {D ϑ} {g : ∀ p, GL (D.NodeIndex p) (gridModulus ϑ).ResRing} (h : ∀ z,
  g (z, 0, D.m) = 1) (D' : Data P)

include h in
```
