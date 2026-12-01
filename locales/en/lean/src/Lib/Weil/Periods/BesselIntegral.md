# Mathematical notes on `BesselIntegral.lean`

Source file `src/Lib/Weil/Periods/BesselIntegral.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
> (known result; see Lib.Weil.Periods.UnfoldingStep).
> 
> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
> (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: Heisenberg cocycle and translations on Hom in rational coordinates; kernels and
> theta-lift predicate. Eichler maps; integral over the Bessel quotient reduced to the definite
> unitary quotient.

## `Space.homAtPoint`

> The additive map y ↦ x'⁻¹ y x, taking an adelic matrix V → V' in rational coordinates to its
> coordinates in the adelic frame of Hom(V, V').

This declaration is shown in the original Lean. Unsupported term show.

**Lean declaration (line 20)**

```lean
noncomputable def Space.homAtPoint (V : Space E ι ε) (V' : Space E _ ε') := show Matrix ι' ι
  (𝔸 E) →+ _ from .mk' (matToVec <| V'.x⁻¹.1 * · * V.x.1) (by simp)
```

## `Space.homBicharacter`

> The Heisenberg bicharacter β of Hom(V, V') evaluated at two adelic matrices x, y given in
> rational coordinates.

**Abbreviation**

define $\mathord{\text{Space.homBicharacter}}$ as $\mathord{\text{adelicHeis}}\left(E, \mathord{\text{homSigns}}\left(\varepsilon, \mathord{\text{ε'}}\right)\right).\beta\left(\mathord{\text{V.homAtPoint}}\left(V', x\right), \mathord{\text{V.homAtPoint}}\left(V', y\right)\right)$.

$$
\mathord{\text{Space.homBicharacter}} = \mathord{\text{adelicHeis}}\left(E, \mathord{\text{homSigns}}\left(\varepsilon, \mathord{\text{ε'}}\right)\right).\beta\left(\mathord{\text{V.homAtPoint}}\left(V', x\right), \mathord{\text{V.homAtPoint}}\left(V', y\right)\right)
$$

**Lean declaration (line 26)**

```lean
noncomputable abbrev Space.homBicharacter :=
  (adelicHeis E (homSigns ε ε')).β (V.homAtPoint V' x) (V.homAtPoint V' y)
```

## `Space.twistedPairWeil`

> The representation `pairWeil` of U(V) × U(V′) on 𝒮(Hom(V, V′)) with twist (a ι)(det h)·(a
> ι′)(det g)⁻¹, where ι, ι′ index the bases of V, V′.

**Abbreviation**

define $\mathord{\text{Space.twistedPairWeil}}$ as $\mathord{\text{pairWeil}}\left(V, V', a\left(\iota\right), a\left(\mathord{\text{ι'}}\right)\right)$.

$$
\mathord{\text{Space.twistedPairWeil}} = \mathord{\text{pairWeil}}\left(V, V', a\left(\iota\right), a\left(\mathord{\text{ι'}}\right)\right)
$$

**Lean declaration (line 31)**

```lean
noncomputable abbrev Space.twistedPairWeil := pairWeil V V' (a ι) (a ι')
```

## `Space.homBicharacter_eq`

**Lemma**

$\mathord{\text{V.homBicharacter}}\left(V', x, y\right)$ equals $\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(\frac{\mathord{\text{A.j}}}{2}\right) \cdot \left(\mathord{\text{V.formAdjoint}}\left(V', y\right) \cdot x\right).\mathord{\text{trace}}\right)$.

$$
\mathord{\text{V.homBicharacter}}\left(V', x, y\right) = \mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(\frac{\mathord{\text{A.j}}}{2}\right) \cdot \left(\mathord{\text{V.formAdjoint}}\left(V', y\right) \cdot x\right).\mathord{\text{trace}}\right)
$$

**Lean declaration (line 33)**

```lean
lemma Space.homBicharacter_eq : V.homBicharacter V' x y = stdAddChar E
  (toAdele (A.j / 2) * (V.formAdjoint V' y * x).trace)
```

## `Space.finCoord_homAtPoint`

**Lemma**

$\mathord{\text{finCoord}}\left(\mathord{\text{V.homAtPoint}}\left(V', x\right)\right)$ equals $\mathord{\text{matToVec}}\left(\mathord{\text{A.α}}^{-1}.1 \cdot \left(\mathord{\text{V'.xFin}}^{-1}.1 \cdot \mathord{\text{x.map}}\left(\mathord{\text{Prod.snd}}\right) \cdot \mathord{\text{V.xFin.1}}\right)\right)$.

$$
\mathord{\text{finCoord}}\left(\mathord{\text{V.homAtPoint}}\left(V', x\right)\right) = \mathord{\text{matToVec}}\left(\mathord{\text{A.α}}^{-1}.1 \cdot \left(\mathord{\text{V'.xFin}}^{-1}.1 \cdot \mathord{\text{x.map}}\left(\mathord{\text{Prod.snd}}\right) \cdot \mathord{\text{V.xFin.1}}\right)\right)
$$

**Lean declaration (line 37)**

```lean
lemma Space.finCoord_homAtPoint : finCoord (V.homAtPoint V' x) =
  matToVec (A.α⁻¹.1 • (V'.xFin⁻¹.1 * x.map Prod.snd * V.xFin.1))
```

## `Space.homHeisOp`

> The Heisenberg operator ϱ on 𝒮(Hom(V, V′)) at the frame coordinates `Space.homAtPoint` of an
> adelic matrix x : V → V′ given in rational coordinates.

**Abbreviation**

define $\mathord{\text{Space.homHeisOp}}$ as $\mathord{\text{V.hom}}\left(V'\right).\mathord{\text{ϱ}}\left(\mathord{\text{V.homAtPoint}}\left(V', x\right)\right)$.

$$
\mathord{\text{Space.homHeisOp}} = \mathord{\text{V.hom}}\left(V'\right).\mathord{\text{ϱ}}\left(\mathord{\text{V.homAtPoint}}\left(V', x\right)\right)
$$

**Lean declaration (line 43)**

```lean
noncomputable abbrev Space.homHeisOp := (V.hom V').ϱ (V.homAtPoint V' x)
```

## `Space.IsThetaLift`

> The k o are theta lifts for the characters a o: for every polynomial P and functional t, some t′
> satisfies ∫ θ(`twistedPairWeil` (a o) (g, h)(v_P ⊗ Φ))·t(g_∞⁻¹φ(g_f)) dg = t′(h_∞⁻¹(k o Φ φ)(h_f))
> for all o, Φ, φ, h.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 48)**

```lean
def Space.IsThetaLift {O : Type*} κ e e' (a : O → _) (k : O → ((stdSpace E ι).hom
  (stdSpace E ι')).finitePart →ₗ[ℂ] AlgForm (E := E) ι κ e →ₗ[ℂ] AlgForm ι' κ e') := ∀ P t, ∃ t',
  ∀ o Φ φ h, ∫ g, θ _ (twistedPairWeil (a o) (g, h) (integrated _ (polyVector _ P) Φ.1)) *
  algFormCoeff 1 t φ g ∂(stdSpace ..).quotMeasure = algFormCoeff 1 t' (k o Φ φ) h
```

## `isCocompact_ratBessel`

> The rational points are cocompact in the adelic Bessel subgroup B of Y: there is a compact C
> ⊆ B such that every g ∈ B has a rational γ ∈ B with γg ∈ C.

**Lemma**

$\mathord{\text{Y.ratBessel.subgroupOf}}\left(\mathord{\text{Y.besselGroup}}\right).\mathord{\text{Cocpt}}$ holds.

$$
\mathord{\text{Y.ratBessel.subgroupOf}}\left(\mathord{\text{Y.besselGroup}}\right).\mathord{\text{Cocpt}}
$$

**Lean declaration (line 64)**

```lean
lemma isCocompact_ratBessel : (Y.ratBessel.subgroupOf Y.besselGroup).Cocpt
```

## `exists_eichlerMap`

> Let the adelic vector x lie in grades > max(0, k) and y in grade −k. Then the Eichler map of
> x, y and ½h(y,y) is the matrix in rational coordinates of some u in the unipotent group
> `Grading.unipotent`.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 91)**

```lean
lemma exists_eichlerMap x y k (h : ∀ p, Y.gradeOf p ≤ 0 ⊔ k → x p = 0 := by grind) (h' : ∀ q,
  Y.gradeOf q ≠ -k → y q = 0 := by grind) : let J := V.J.map (↑); ∃ u ∈ Y.unipotent,
    V.ratCoordMatrix u = eichlerMap J x y
  (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) := have H := V.isHermitian_J.map _ (star_toAdele · |>.symm)
  by refine ((reindex_equiv V.toRatCoords).2.1.1 (_root_.exists_unitary_eq_eichlerMap
    H ?_ ?_ ?_)).imp fun u f ↦ ⟨?_, f⟩ <;> simp [↓star_mul, ↓star_form H, *,
    dotProduct, ↓dotProduct_mulVec, Y.vecMul_J_apply, vecMulVec] <;> grind [star_zero]
```

## `besselMeasure`

> The measure on the Bessel (Fourier–Jacobi) subgroup B of Y that computes integrals over the
> quotient of B by its rational points: Haar measure times a chosen cutoff.

**Abbreviation**

define $\mathord{\text{besselMeasure}}$ as $\mathord{\text{Y.ratBessel.subgroupOf}}\left(\mathord{\text{Y.besselGroup}}\right).\mathord{\text{qms}}\left(\mathord{\text{haar}}\right)$.

$$
\mathord{\text{besselMeasure}} = \mathord{\text{Y.ratBessel.subgroupOf}}\left(\mathord{\text{Y.besselGroup}}\right).\mathord{\text{qms}}\left(\mathord{\text{haar}}\right)
$$

**Lean declaration (line 101)**

```lean
noncomputable abbrev besselMeasure := (Y.ratBessel.subgroupOf Y.besselGroup).qms haar
```

## `isFiniteMeasure_besselMeasure`

**Typeclass instance**

provide an instance of $\mathord{\text{IsFiniteMeasure}}\left(\mathord{\text{Y.besselMeasure}}\right)$.

$$
\mathord{\text{IsFiniteMeasure}}\left(\mathord{\text{Y.besselMeasure}}\right)
$$

**Lean declaration (line 103)**

```lean
instance isFiniteMeasure_besselMeasure : IsFiniteMeasure Y.besselMeasure
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsMulRightInvariant}}\left(\mathord{\text{Y.besselGroup}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{haar}}\right)$.

$$
\mathord{@}\mathord{\text{IsMulRightInvariant}}\left(\mathord{\text{Y.besselGroup}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{haar}}\right)
$$

**Lean declaration (line 106)**

```lean
instance : @IsMulRightInvariant Y.besselGroup _ _ haar
```

## `integral_besselMeasure_eq_of_mean`

> For distinct grade 1 indices v, one κ gives ∫_{[B]} φ = κ∫_{[U(X)]} M whenever φ is
> continuous on U(V)(𝔸), left invariant under rational points of B, and φ(na) = f_a(c·(n −
> 1)_{v,X}) for unipotent n, f_a continuous periodic of mean M(a), M continuous on [U(X)].

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 112)**

```lean
lemma integral_besselMeasure_eq_of_mean {q} [Fintype q] (v : q ↪ {l // Y.gradeOf l = 1}) :
  let row n (p : q × X) := Y.c * (V.ratCoordMatrix n - 1) (v p.1) (Y.indexEquiv (.inl p.2))
  ∃ κ, ∀ {φ} {f : _ → _ → ℂ} {M}, Y.ratBessel.FixesLeft φ → Continuous φ → (∀ᵉ (n ∈ Y.unipotent)
    (a), φ (n * Y.inclX a) = f a (row n)) → (∀ a, IsContPeriodic (_root_.ratVectors ..) (f a) ∧
    quotMean (_root_.ratVectors ..) (f a) = M a) → Continuous M → (stdSpace ..).Γ.FixesLeft M → ∫ r,
    φ r ∂Y.besselMeasure = κ * ∫ a, M a ∂(stdSpace ..).quotMeasure := by
  intro row
  obtain ⟨⟨p, hp, hu, hX, h1', hΓ⟩, C⟩ := Y.exists_besselGroup_proj, Y.isCocompact_ratBessel
  choose u v' e using fun b : q × X → _ ↦ Y.exists_eichlerMap (Pi.single 1 1 ∘ Y.gradeOf) (fun l ↦
    ∑ k, ite (l = Y.indexEquiv (.inl k.2)) ↑Y.c.1⁻¹ 0 * star (b k)) 0
  have := V.isEmbedding_ratCoordMatrix.continuous_iff.2
    ((continuous_congr e).2 (by fun_prop [eichlerMap]))
  have w (n : Y.unipotent) b : row (n * u b) = b + row n := funext fun k ↦ by
    have := (Y.mem_unipotent.1 n.2).mul (Y.mem_unipotent.1 (v' b)) le_rfl
    suffices row (u b) k = b k by simp [row, mul_sub, sub_mul] at *; grind
    have := @v.2.subsingleton _ _ _ ⟨by simp [reindex_equiv Y.indexEquiv]; omega⟩
    simp [row, e, (v _).2, vecMulVec_apply, Y.vecMul_J_apply, stringReversal, gradedGram,
      ← mul_assoc, Y.c.2, sum_prod_type, sum_subsingleton _ k.1, ← map_mul]
  have o : IsClosed ((stdSpace ..).Γ.comap p).carrier := isClosed_of_discreteTopology.preimage hp
  refine (exists_integral_quotMeasure_push _ _ _ hp (⟨_, hX ·⟩) hΓ).imp' _ fun κ H φ f M hi hc k fp
    l l' ↦ .trans (sub_eq_zero.1 ((integral_sub ?_ ?_).symm.trans
    (integral_quotMeasure_eq_zero_of_mean _ ?_ ?_ (mem_comap.2 ∘ hΓ ·) (_root_.ratVectors ..).qms
    (fun r b ↦ ⟨⟨_, Y.unipotent_le_besselGroup (v' b)⟩ * ⟨_, Y.unipotent_le_besselGroup
    (hu r)⟩⁻¹, ?_⟩) 1 ?_ zero_ne_one (fun g r ↦ ?_) ?_))) (H M l.measurable l')
  repeat' first | apply integrable_of_cocompact C | fun_prop | simp +contextual [*,
    (isMulRightInvariant_of_finite_covolume (isFiniteMeasure_quotMeasure_of_cocompact haar (Γ :=
    (Y.ratBessel.subgroupOf _).subgroupOf _) (C.imp' _
    fun _ ↦ .imp (·.preimage_val o) (· · |>.rec (⟨⟨·, hΓ _ ‹_ ∧ _›.1⟩, ·⟩))))).1, (h1' _).1]
  simp [fun b ↦ by simpa [↓w ⟨_, inv_mem (hu _)⟩] using (hi _
    (Y.inclX_mem_ratBessel g.2) _).trans (k _ (mul_mem (inv_mem (hu g⁻¹)) (v' b)) (p r)), l' _ g.2]
  rw [← (fp _).2, ← quotMean_translate (fp _).1, ← average_quotMeasure_eq_quotMean _ volume,
    integral_sub_average]
  exact (fp _).1.imp (by fun_prop) (by simp +contextual [add_assoc])
```

## Lean context

```lean
open MatMul Space Matrix MeasureTheory Measure Subgroup Fintype

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {ε ε'} {V : Space E ι ε}
  {V' : Space E ι' ε'} [A : WeilData E] (x y) (a : ∀ n [Fintype n], AutChar E)

variable (V V') in

namespace Grading

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [Fintype X] {s} {ε : _} {N} {V : Space E ι
  ε} (Y : Grading V N X s)

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

attribute [local simp] HasDegreeGe mul_assoc eichlerMap

attribute [local grind] gradeOf_stringReversal gradeOf_inl Finset.sum_eq_zero
```
