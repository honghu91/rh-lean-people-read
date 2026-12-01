# Mathematical notes on `ConnectedComponents.lean`

Source file `src/Lib/Cohomology/Etale/ConnectedComponents.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> Part of: Tilting and untilting for products of perfectoid valuation rings over O_C (known result;
> see Lib.Cohomology.ProperBaseChange.ValuativeDensity).
> 
> This file: Locally constant functions on tests are additive for idempotent partitions. Tilts of
> products of valuation rings; kernel of theta is (xi); untilting isomorphism. Cohomological
> equivalence can be checked on connected components, by Zorn's lemma.

## `IsTest.isRadical_span_idempotent`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 16)**

```lean
lemma IsTest.isRadical_span_idempotent {A} [CommRing A] (h : IsTest A) {e : A} (he :
  IsIdempotentElem e) : (span {e}).IsRadical := he.ker_toSpanSingleton_one_sub_eq_span ▸ fun x ⟨n,
  _⟩ ↦ h.3.1 _ ⟨n + 1, by simp_all [mul_pow]; grind⟩
```

## `hasPartitions_locConstCoeff`

> For any abelian group Λ, the coefficient functor on test rings sending A to the locally
> constant functions Spec A → Λ is additive for partitions along idempotents, in the sense of
> `HasPartitions`.

**Lemma**

For any parameter $\Lambda$, $\mathord{\text{HasPartitions}}\left(\mathord{\text{testIncl}}, \mathord{\text{locConstCoeff}}\left(\Lambda\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \Lambda, \\
\mathord{\text{HasPartitions}}\left(\mathord{\text{testIncl}}, \mathord{\text{locConstCoeff}}\left(\Lambda\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma hasPartitions_locConstCoeff {Λ} : HasPartitions testIncl (locConstCoeff Λ)
```

## `Comparison.coeffCompBij_id_iff_restrict`

> For φ: C' → C, α: N' → N∘φ, Ψ: C → D, G from D to S-modules and G∘Ψ ≅ M: restriction
> Ext^n(N, G∘Ψ) → Ext^n(N', G∘Ψ∘φ) is bijective for all n iff Ext^n(N, M) → Ext^n(N', M∘φ) is.

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 34)**

```lean
lemma Comparison.coeffCompBij_id_iff_restrict {C C' D S} [Category C] [Category C'] [Category D]
  [CommRing S] {φ N} {N' : AbFunctor C'} {α : N' ⟶ φ ⋙ N} {Ψ : C ⥤ D} {G M} (θ : Ψ ⋙ G ≅ M) :
  CoeffCompBij (S := S) (𝟙 (φ ⋙ Ψ)) α G ↔ (restrict φ (moduleCoeff M)).IsBijective α :=
  let γ := whiskerRight θ.1
    (moduleCoeff (𝟭 _)); by apply isBijective_iff_of_coeff_iso γ (φ.whiskerLeft γ); aesop
```

## `algBaseChangeAdj`

> Base change from commutative k-algebras to commutative S-algebras is left adjoint to
> restriction of scalars.

This declaration is shown in the original Lean. Unsupported symbol ⊣.

**Lean declaration (line 44)**

```lean
def algBaseChangeAdj : algBaseChange S ⊣ restrictAlg k S := .mkOfHomEquiv (.mk (homEquiv.trans <|
  .symm <| homEquiv.trans <| @AlgHom.liftEquiv k S · · _ _ _ _ _ _ _ (_) (.of_compHom ..)) fun _ _ ↦
  ConcreteCategory.ext tmul_ext)
```

## `baseChangeTranspose`

> For functors F to k-algebras and G to S-algebras, the adjunction bijection from natural
> S-algebra maps S ⊗_k F → G to natural k-algebra maps F → G.

**Abbreviation**

define $\mathord{\text{baseChangeTranspose}}$ as $\mathord{@}\mathord{\text{algBaseChangeAdj}}\left(k, S, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{whiskerRight}}\left(C\right).\mathord{\text{homEquiv}}$.

$$
\mathord{\text{baseChangeTranspose}} = \mathord{@}\mathord{\text{algBaseChangeAdj}}\left(k, S, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{whiskerRight}}\left(C\right).\mathord{\text{homEquiv}}
$$

**Lean declaration (line 50)**

```lean
abbrev baseChangeTranspose := ((@algBaseChangeAdj k S _ _ _).whiskerRight C).homEquiv
```

## `pointMap_algBaseChange_unit_bijective`

**Lemma**

For any parameter $B$, $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(\left(Y := \mathord{\text{restrictAlg}}\left(k, S\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(B\right)\right), \left\langle \mathord{\text{algBaseChangeAdj.unit}}\left(B\right) \right\rangle, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B, \\
\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(\left(Y := \mathord{\text{restrictAlg}}\left(k, S\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(B\right)\right), \left\langle \mathord{\text{algBaseChangeAdj.unit}}\left(B\right) \right\rangle, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma pointMap_algBaseChange_unit_bijective B :
  AllBijective (pointMap (Y := restrictAlg k S ⋙ reprBy B) ⟨algBaseChangeAdj.unit B⟩ ·)
```

## `cellPoint`

> For ring maps y_i from an O_C-algebra B to a non-empty family of cells W_i, the p-adic test
> ∏ W_i, over O_C through B, with the point (y_i): B → ∏ W_i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 61)**

```lean
noncomputable def cellPoint B {I} [n : Nonempty I] {W : I → _} [∀ i, CommRing (W i)]
    [∀ i, IsCell p (W i)] (y : ∀ i, B.1 →+* W i) : Sigma (PadicTest.algFunctor ⋙ reprBy B) :=
  ⟨⟨I, W, .comp (.pi y) _⟩, ⟨ConcreteCategory.ofHom ⟨.pi y, by tauto⟩⟩⟩
```

## `PadicTest.isTest`

> The product ring of a p-adic test c is a test ring: reduced, absolutely integrally closed,
> and any a, b admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.

**Lemma**

$\mathord{\text{IsTest}}\left(\mathord{\text{c.ProdRing}}\right)$ holds.

$$
\mathord{\text{IsTest}}\left(\mathord{\text{c.ProdRing}}\right)
$$

**Lean declaration (line 67)**

```lean
lemma PadicTest.isTest : IsTest c.ProdRing
```

## `PadicTest.instIsAICR`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAIC}}\left(\mathord{\text{c.ProdRing}}\right)$.

$$
\mathord{\text{IsAIC}}\left(\mathord{\text{c.ProdRing}}\right)
$$

**Lean declaration (line 69)**

```lean
instance PadicTest.instIsAICR : IsAIC c.ProdRing
```

## `PadicTest.isLeftRegular_p`

**Lemma**

$\mathord{\text{IsLeftRegular}}\left(\left(p : \mathord{\text{c.ProdRing}}\right)\right)$ holds.

$$
\mathord{\text{IsLeftRegular}}\left(\left(p : \mathord{\text{c.ProdRing}}\right)\right)
$$

**Lean declaration (line 71)**

```lean
lemma PadicTest.isLeftRegular_p :
  IsLeftRegular (p : c.ProdRing)
```

## `PadicTest.tiltPiEquiv`

> For a p-adic test with cells W_i, the ring isomorphism from the tilt of ∏ W_i to the product
> of the tilts W_i^♭ induced by the projections.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 78)**

```lean
noncomputable def PadicTest.tiltPiEquiv := RingEquiv.ofBijective
  (RingHom.pi (tiltMap (p := p) <| Pi.evalRingHom c.Cell ·)) (((quotientMulEquiv ..).bijective_comp
  _).1 ((((Equiv.piComm fun _ ↦ c.Cell).subtypeEquiv (by simp [funext_iff]; tauto)).trans
  .subtypePiEquivPi).trans (.piCongrRight fun _ ↦ (quotientMulEquiv ..).1)).bijective)
```

## `PadicTest.dvd_of_untilt_dvd`

**Lemma**

For any parameter of type $\mathord{\text{c.TiltRing}}$ $x$, $y$, assuming $\mathord{\text{x.untilt}}$ divides $\mathord{\text{y.untilt}}$ (denoted by $h$), $x$ divides $y$.

$$
\begin{gathered}
\forall\, x, y : \mathord{\text{c.TiltRing}},\; h : \mathord{\text{x.untilt}} \mid \mathord{\text{y.untilt}}, \\
x \mid y
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma PadicTest.dvd_of_untilt_dvd {x y : c.TiltRing} (h : x.untilt ∣ y.untilt) : x ∣ y
```

## `PadicTest.isPerfectTorsionFree_tilt`

> The tilt of a p-adic test c is a perfect O^♭-algebra without π-torsion, in the sense of
> `IsPerfectTorsionFree`.

**Lemma**

$\mathord{\text{IsPerfectTorsionFree}}\left(\mathord{\text{tilt}}\left(c\right)\right)$ holds.

$$
\mathord{\text{IsPerfectTorsionFree}}\left(\mathord{\text{tilt}}\left(c\right)\right)
$$

**Lean declaration (line 89)**

```lean
lemma PadicTest.isPerfectTorsionFree_tilt : IsPerfectTorsionFree (tilt c)
```

## `PadicTest.ker_theta`

> For a p-adic test with ring S, the kernel of Fontaine's map θ: W(S^♭) → S is the principal
> ideal generated by the image of ξ ∈ A_inf.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 97)**

```lean
@[simp] lemma PadicTest.ker_theta : ker (fontaineTheta c.ProdRing p) =
  span {xi.map (algebraMap ..)} :=
  have h := mem_ker.2 ((fontaineTheta_map_tiltMap ..).trans (theta_xi ▸ c.structureMap.map_zero))
  le_antisymm (mem_span_singleton.2 <| Witt.dvd_of_mem_of_constantCoeff_dvd h
    (by simp [c.isLeftRegular_p.mul_left_eq_zero_iff]) (fun _ _ ↦
    c.dvd_of_untilt_dvd ((untilt_tiltMap ..).dvd.trans ((map_dvd _ untilt_constantCoeff_xi_dvd_p
    ).trans (by simp_all [← Quotient.eq_zero_iff_dvd, ← mk_fontaineTheta])))) · ·) (by simpa)
```

## `PadicTest.exists_isIdemQuotient`

> For an idempotent e ≠ 1 in the ring of a p-adic test c, there is a map of tests f: c → d,
> universal among maps killing e, that is the quotient by the ideal (e).

**Lemma**

For any parameter of type $\mathord{\text{c.ProdRing}}$ $e$, parameter of type $\mathord{\text{IsIdempotentElem}}\left(e\right)$ $\mathord{\text{he}}$, assuming $e$ does not equal $1$ (denoted by $h$), There exists parameter $d$, $f$ such that $\mathord{\text{IsIdemQuotient}}\left(\left(B := d\right), \mathord{\text{ringFunctor}}, e, f\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{c.ProdRing}},\; \mathord{\text{he}} : \mathord{\text{IsIdempotentElem}}\left(e\right),\; h : e \ne 1, \\
\exists\, d, f,\quad \mathord{\text{IsIdemQuotient}}\left(\left(B := d\right), \mathord{\text{ringFunctor}}, e, f\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma PadicTest.exists_isIdemQuotient (e : c.ProdRing) (he : IsIdempotentElem e) (h : e ≠ 1) :
  ∃ d f, IsIdemQuotient (B := d) ringFunctor e f
```

## `PadicTest.thetaIso`

> The natural isomorphism O_C ⊗_{A_inf} W(S^♭) ≅ S of O_C-algebras on p-adic tests S, induced
> by Fontaine's map θ.
> 
> Known result: Tilting and untilting for products of perfectoid valuation rings over O_C.

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 120)**

```lean
noncomputable def PadicTest.thetaIso : tilt ⋙ wittFunctor ⋙ algBaseChange _ ≅ algFunctor :=
  isoOfAppBijective ((baseChangeTranspose (_ ⋙ wittFunctor) _).2 ⟨(ConcreteCategory.ofHom ⟨_,
  fontaineTheta_map_tiltMap ·.structureMap⟩), fun _ _ f ↦ ext_apply (fontaineTheta_map_tiltMap
  f.1)⟩) fun c ↦ ⟨.of_ker _ ((TensorProduct.mk_surjective _ _ _ theta_surjective).forall.2 fun _ ↦
  (c.ker_theta.trans_le ((ker Algebra.TensorProduct.includeRight).span_singleton_le_iff_mem.2
  ((AlgHom.commutes ..).trans (by simp [algebraMap]))) <| (one_smul OC _).symm.trans ·)), by
    exact fontaineTheta_surjective_of_isAIC (R := c.ProdRing).forall.2 (⟨1 ⊗ₜ ·, one_smul OC _⟩)⟩
```

## `PadicTest.thetaIso_hom_one_tmul`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 128)**

```lean
lemma PadicTest.thetaIso_hom_one_tmul x : thetaIso.1 c (1 ⊗ₜ x) = x.fontaineTheta _ p :=
  one_smul OC _
```

## `IsRelAffine.preimage`

**Lemma**

For any parameter of type $\mathord{\text{IsRelAffine}}\left(\mathord{\text{U.ι}}\right)$ $h$, parameter of type $X \longrightarrow Y$ $f$, $\mathord{\text{IsRelAffine}}\left(\mathord{\text{U.preimage}}\left(f\right).\iota\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsRelAffine}}\left(\mathord{\text{U.ι}}\right),\; f : X \longrightarrow Y, \\
\mathord{\text{IsRelAffine}}\left(\mathord{\text{U.preimage}}\left(f\right).\iota\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma IsRelAffine.preimage (h : IsRelAffine U.ι) (f : X ⟶ Y) : IsRelAffine (U.preimage f).ι
```

## `HV.mayer_vietoris_injective`

> Mayer–Vietoris for Λ-cohomology, with U, V ⊂ W and U ∪ V dense in W. Restriction Hⁿ(W) →
> Hⁿ(U) × Hⁿ(V) is injective if Hᵐ(U) × Hᵐ(V) → Hᵐ(U ∩ V) is onto for all m < n, and bijective
> if U ∩ V has points only in zero rings.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 140)**

```lean
lemma HV.mayer_vietoris_injective (d : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage
  W.ι).whisker testIncl)) n : ∀ {T} (e : T = U ⊓ V), let P := (map Λ (homOfLe l) n).prod (map Λ
    (homOfLe l') n); ((∀ m < n, ∀ z, ∃ x y, map Λ (homOfLe (e ▸ inf_le_left)) m x - map Λ (homOfLe
    (e ▸ inf_le_right)) m y = z) → Injective P) ∧ ((∀ B, T.toFunctor B → (0 : B) = 1) → Bijective P)
  | _, rfl => have r := (isCohomEquiv_iff_range (g := homOfLe (by simp; tauto : U.whisker testIncl ⊔
      V.whisker _ ≤ W.whisker _)) (by aesop (add simp [homOfLe, toFunctor]))).2 d.isCohomEquiv; by
      constructor <;> intro h <;> [convert! ← (biprodAddEquiv.injective.comp (flip .comp (r n).1
        ((contravariant mayer_vietoris_shortExact.2 _).f_injective_of_g_surjective (h · · ·
        |> Prod.exists'.2 |>.imp' biprodAddEquiv.symm ?_)))) <;> (delta contravariant);
        convert! ← (biprodAddEquiv.bijective.comp
        ((isCohomEquiv_quotient_of_acyclic mayer_vietoris_shortExact.2
        (hasPartitions_locConstCoeff.eq_zero_of_zero_ring (h ·.1))).comp_iff.2 r n))] <;> funext
        <;> simp [biprodAddEquiv, H.map, ← Functor.map_comp, sub_eq_add_neg] <;> tauto
```

## `zorn_injective_and_surjective`

**Lemma**

For any parameter $\alpha$, parameter of type $\alpha \mathbin{\text{⥤}} \mathord{\text{Ab}}$ $G$, $K$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}}$ $\pi$, assuming an instance of $\mathord{\text{PartialOrder}}\left(\alpha\right)$ is available and For any parameter $a$, $b$, parameter $h$, $x$, $\mathord{@}\mathord{\text{K.map}}\left(a, b, h, \pi\left(a, x\right)\right)$ equals $\pi\left(b, \mathord{\text{G.map}}\left(h, x\right)\right)$ (denoted by $w$) and For any parameter of type $\mathord{\text{Set}}\left(\alpha\right)$ $c$, assuming an instance of $\mathord{\text{IsDirectedOrder}}\left(c\right)$ is available and an instance of $\mathord{\text{Nonempty}}\left(c\right)$ is available, There exists parameter $m$ such that $\mathord{\text{IsFilteredColimit}}\left(\mathord{\text{G.mapCocone}}\left(m\right)\right)$ holds and $\mathord{\text{IsFilteredColimit}}\left(\left(\mathord{\text{K.mapCocone}}\left(\left(\left(F := \mathord{\text{.mk}}\left(\left(\left(\mathord{\cdot}.1 : c \to \alpha\right)\right), \mathord{\text{\_root\_.id}}\right)\right)\right), m\right)\right)\right)$ holds (denoted by $\mathord{\text{hc}}$), (if (For any parameter $a$, $x$, if $\pi\left(a, x\right)$ equals $0$ and (For any parameter $b$, assuming $a$ is less than $b$ (denoted by $h$), $\mathord{\text{G.map}}\left(\mathord{\text{h.le.hom}}, x\right)$ equals $0$), then $x$ equals $0$), then For any parameter $a$, $\mathord{\text{Injective}}\left(\pi\left(a\right)\right)$ holds) and (if (For any parameter $a$, $y$, if (For any parameter $b$, assuming $a$ is less than $b$ (denoted by $h$), There exists parameter $x$ such that $\pi\left(b, x\right)$ equals $\mathord{\text{K.map}}\left(\mathord{\text{h.le.hom}}, y\right)$), then There exists parameter $x$ such that $\pi\left(a, x\right)$ equals $y$), then For any parameter $a$, $\mathord{\text{Surjective}}\left(\pi\left(a\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \alpha,\; \left[\mathord{\text{PartialOrder}}\left(\alpha\right)\right],\; G, K : \alpha \mathbin{\text{⥤}} \mathord{\text{Ab}},\; \pi : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}},\; w : \forall\, a, b,\;h, x,\quad \mathord{@}\mathord{\text{K.map}}\left(a, b, h, \pi\left(a, x\right)\right) = \pi\left(b, \mathord{\text{G.map}}\left(h, x\right)\right),\; \mathord{\text{hc}} : \forall\, c : \mathord{\text{Set}}\left(\alpha\right),\;\left[\mathord{\text{IsDirectedOrder}}\left(c\right)\right],\;\left[\mathord{\text{Nonempty}}\left(c\right)\right],\quad \exists\, m,\quad \mathord{\text{IsFilteredColimit}}\left(\mathord{\text{G.mapCocone}}\left(m\right)\right) \land \mathord{\text{IsFilteredColimit}}\left(\left(\mathord{\text{K.mapCocone}}\left(\left(\left(F := \mathord{\text{.mk}}\left(\left(\left(\mathord{\cdot}.1 : c \to \alpha\right)\right), \mathord{\text{\_root\_.id}}\right)\right)\right), m\right)\right)\right), \\
\left(\left(\forall\, a, x,\quad \pi\left(a, x\right) = 0 \Longrightarrow \left(\forall\, b,\;h : a < b,\quad \mathord{\text{G.map}}\left(\mathord{\text{h.le.hom}}, x\right) = 0\right) \Longrightarrow x = 0\right) \Longrightarrow \left(\forall\, a,\quad \mathord{\text{Injective}}\left(\pi\left(a\right)\right)\right)\right) \land \left(\left(\forall\, a, y,\quad \left(\forall\, b,\;h : a < b,\quad \exists\, x,\quad \pi\left(b, x\right) = \mathord{\text{K.map}}\left(\mathord{\text{h.le.hom}}, y\right)\right) \Longrightarrow \left(\exists\, x,\quad \pi\left(a, x\right) = y\right)\right) \Longrightarrow \left(\forall\, a,\quad \mathord{\text{Surjective}}\left(\pi\left(a\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma zorn_injective_and_surjective {α} [PartialOrder α] {G K : α ⥤ Ab} {π : ∀ _, _ →+ _} (w :
  ∀ {a b} h x, @K.map a b h (π a x) = π b (G.map h x)) (hc :
  ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c], ∃ m, IsFilteredColimit (G.mapCocone m) ∧
  IsFilteredColimit (K.mapCocone (F := .mk (·.1 : c → α) _root_.id) m)) : ((∀ a x, π a x = 0 →
  (∀ b (h : a < b), G.map h.le.hom x = 0) → x = 0) → ∀ a, Injective (π a)) ∧ ((∀ a y, (∀ b
  (h : a < b), ∃ x, π b x = K.map h.le.hom y) → ∃ x, π a x = y) → ∀ a, Surjective (π a))
```

## `Components.isCohomEquiv_of_connected`

> Let X, Y have continuous Λ-cohomology and U_a ⊂ Y (a ideals of R) be affine, behave like
> zero loci, and split densely along idempotents. If u: X → Y is an equivalence over U_a for
> each proper a containing e or 1 − e for every idempotent e, u is an equivalence.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 173)**

```lean
lemma Components.isCohomEquiv_of_connected (hX : IsCohomContinuous Λ X) (hY : IsCohomContinuous Λ Y)
  (u : X ⟶ Y) {U : Ideal R → Subfunctor Y} (hU : Antitone U) (r : ∀ a, IsRelAffine (U a).ι) (N :
  ∀ {A}, Y A → AddSubmonoid R) (m : ∀ {A x a}, x ∈ U a A ↔ a.toAddSubmonoid ≤ N x) (t : ∀ {A} {x :
  Y A}, 1 ∈ N x → Subsingleton A) (d : ∀ e, IsIdempotentElem e → IsCohomDense (locConstCoeff Λ)
  ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl)) (h : ∀ a ≠ ⊤, (∀ e, IsIdempotentElem e → e ∈
  a ∨ 1 - e ∈ a) → Components Λ (fromPreimage (U a) u)) : Components Λ u := (IsCohomDense.of_top_le
  (U := (U ⊥).whisker _) fun _ _ _ ↦ m.2 bot_le).isCohomEquiv_of_fromPreimage fun n ↦ by
  have g {X} (p : X ⟶ Y) : Antitone (U · |>.preimage p) := by tauto
  have J {X} p {a e} i := let o e := @g X p _ (a ⊔ span {e}) le_sup_left;
      (HV.mayer_vietoris_injective (o e) (o (1 - e)) ((d e i).of_preimage_le (mapOnTests (_ ≫ p))
      fun _ x ↦ by apply Or.imp <;> erw [m, m, a.sup_toAddSubmonoid] <;> use (sup_le (m.1 x.2))) n
      rfl).2 fun _ ⟨_, x, y⟩ ↦ (t (by
    convert add_mem (m.1 x (?_ : e ∈ _)) (m.1 y (?_ : 1 - e ∈ _)) <;> simp [mem_sup_right])).1 ..
  have S {a} := by simpa using or_not.imp_left fun g ↦ by_cases (· ▸ by
    apply @Unique.bijective .. <;> use ⟨0⟩, hasPartitions_locConstCoeff.eq_zero_of_zero_ring (by
    exact fun _ x ↦ (t (m.1 x.2 ⟨⟩)).1 ..) n) (h a · g n)
  refine (zorn_injective_and_surjective ?w ⟨⟨_, .mk (⟨⟨le_sSup ·.2⟩⟩)⟩,
    hY.isFilteredColimit_antitoneFamily hU r ?_,
    hX.isFilteredColimit_antitoneFamily (g u) (r · |>.preimage
    u) ?_⟩).imp (· (fun a x e G ↦ S.elim (·.1 ?_) fun ⟨_, j, _⟩ ↦ (_root_.map_eq_zero_iff _ (J (𝟙 _)
    j).1).1 (Prod.ext (G _ ?_) (G _ ?_))) _) (· (fun a y G ↦ S.elim (·.2 y) fun ⟨_, j, _⟩ ↦ (G _
    ?_).elim fun x _ ↦ (G _ ?_).elim fun z _ ↦ ((J (𝟙 _) j).2 (x, z)).imp fun _ k ↦ (J u j).1 (by
    cases k; ext <;> use (?w le_sup_left.hom _).trans ‹_›)) _) <;> simp [*, ← HV.map_comp]; tauto
```

## Lean context

```lean
open PrimeSpectrum ULift CommRingCat Ideal Quotient CategoryTheory Functor ConcreteCategory

variable {C k S} [Category C] [CommRing k] [CommRing S] [Algebra k S]

open Function Perfection RingHom WittVector Subfunctor Abelian.Ext LongExactSeq

variable {p} [ThePrime p] (c : PadicTest)

variable {Λ R} [CommRing.{0} R] {X Y : PointFunctor} {U V W : Subfunctor Y} (l : U ≤ W) (l' : V ≤ W)
```
