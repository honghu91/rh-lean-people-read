# Mathematical notes on `ThetaCoords.lean`

Source file `src/Lib/Shimura/Uniformisation/ThetaCoords.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Rigid objects: theta coordinates span sections; theta law over local rings.
> Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
> coordinates: pull-back, product, translation, uniqueness in Appell-Humbert.

## `ThetaObject.IsRigid`

> On every pull-back of x to a noetherian local ring B, global functions on the abelian scheme
> are constant and the coordinates span H⁰(N) over B.

**Definition of the proposition**

For any parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{AlgebraicGeometry.Spec}}\left(\left\langle R \right\rangle\right)\right)$ $x$, For any parameter $B$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{AlgebraicGeometry.Spec}}\left(\left\langle B \right\rangle\right)\right)$ $y$, parameter $b$, assuming $B$ is a commutative ring and an instance of $\mathord{\text{IsLocalRing}}\left(B\right)$ is available and an instance of $\mathord{\text{IsNoetherianRing}}\left(B\right)$ is available, if $\mathord{\text{y.IsPullbackAlong}}\left(b, x\right)$ holds, then $\mathord{\text{HasConstFunctions}}\left(\mathord{\text{y.groupScheme.hom}}\right)$ holds and $\mathord{\text{Submodule.span}}\left(B, \mathord{\text{.range}}\left(\mathord{\text{coordSection}}\left(\mathord{\text{y.isProjEmbedding.1}}\right)\right)\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{AlgebraicGeometry.Spec}}\left(\left\langle R \right\rangle\right)\right), \\
\forall\, B,\; \left[\mathord{\text{CommRing}}\left(B\right)\right],\; \left[\mathord{\text{IsLocalRing}}\left(B\right)\right],\; \left[\mathord{\text{IsNoetherianRing}}\left(B\right)\right],\; y : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{AlgebraicGeometry.Spec}}\left(\left\langle B \right\rangle\right)\right),\; b, \\
\mathord{\text{y.IsPullbackAlong}}\left(b, x\right)\;\Longrightarrow \\
\mathord{\text{HasConstFunctions}}\left(\mathord{\text{y.groupScheme.hom}}\right) \land \mathord{\text{Submodule.span}}\left(B, \mathord{\text{.range}}\left(\mathord{\text{coordSection}}\left(\mathord{\text{y.isProjEmbedding.1}}\right)\right)\right) = \top
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
def ThetaObject.IsRigid (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩)) := ∀ ⦃B⦄ [CommRing B]
  [IsLocalRing B] [IsNoetherianRing B] ⦃y : ThetaObject X (AlgebraicGeometry.Spec ⟨B⟩)⦄ ⦃b⦄,
  y.IsPullbackAlong b x → HasConstFunctions y.groupScheme.hom ∧
  Submodule.span B (.range (coordSection y.isProjEmbedding.1)) = ⊤
```

## `ThetaObject.obj_isThetaStructure`

**Lemma**

For any parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{AlgebraicGeometry.Spec}}\left(\left\langle R \right\rangle\right)\right)$ $x$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(R\right)$ is available, $\mathord{\text{IsThetaStructure}}\left(\mathord{\text{D.lagrangian.addSubgroupOf}}\left(\mathord{\text{\_}}\right), \mathord{\text{.comp}}\left(\mathord{\text{x.levelPoints}}, \mathord{\text{AddSubgroup.inclusion}}\left(\mathord{\text{D.T\_le\_levelTorsion}}\right)\right), \mathord{\text{x.isProjEmbedding.1}}, \mathord{\text{X.theta\_law}}\left(\mathord{\text{\_}}, \mathord{\text{x.isGroupBaseChange}}\right).\mathord{\text{choose}}\right)$ holds.

$$
\begin{gathered}
\forall\, x : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{AlgebraicGeometry.Spec}}\left(\left\langle R \right\rangle\right)\right),\; \left[\mathord{\text{IsLocalRing}}\left(R\right)\right], \\
\mathord{\text{IsThetaStructure}}\left(\mathord{\text{D.lagrangian.addSubgroupOf}}\left(\mathord{\text{\_}}\right), \mathord{\text{.comp}}\left(\mathord{\text{x.levelPoints}}, \mathord{\text{AddSubgroup.inclusion}}\left(\mathord{\text{D.T\_le\_levelTorsion}}\right)\right), \mathord{\text{x.isProjEmbedding.1}}, \mathord{\text{X.theta\_law}}\left(\mathord{\text{\_}}, \mathord{\text{x.isGroupBaseChange}}\right).\mathord{\text{choose}}\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma ThetaObject.obj_isThetaStructure (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩))
  [IsLocalRing R] : IsThetaStructure (D.lagrangian.addSubgroupOf _)
  (.comp x.levelPoints (AddSubgroup.inclusion D.T_le_levelTorsion)) x.isProjEmbedding.1
  (X.theta_law _ x.isGroupBaseChange).choose
```

## `card_torsionBySet_adelicTorsion`

> For a non-zero ideal I of O_E, the submodule of (𝔸_f / Ô)ⁿ killed by I has N(I)^|n|
> elements, where N(I) is the absolute norm and |n| the size of the index set.

**Lemma**

For any parameter of type $\mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(E\right)\right)$ $I$, assuming $I$ does not equal $\bot$ (denoted by $\mathord{\text{hI}}$), $\mathord{\text{.card}}\left(\mathord{\text{torsionBySet}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_root\_.AdelicTorsion}}\left(E, n\right), I\right)\right)$ equals $\mathord{\text{I.absNorm}}^{\mathord{\text{Fintype.card}}\left(n\right)}$.

$$
\begin{gathered}
\forall\, I : \mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(E\right)\right),\; \mathord{\text{hI}} : I \ne \bot, \\
\mathord{\text{.card}}\left(\mathord{\text{torsionBySet}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_root\_.AdelicTorsion}}\left(E, n\right), I\right)\right) = \mathord{\text{I.absNorm}}^{\mathord{\text{Fintype.card}}\left(n\right)}
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    .card (torsionBySet (𝓞 E) (_root_.AdelicTorsion E n) I) = I.absNorm ^ Fintype.card n
```

## `ThetaObject.finite_flat_surjective_smul`

> On the abelian scheme of an object y over a local ring, multiplication by a non-zero element
> a of O_E is finite, flat and surjective.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 57)**

```lean
lemma ThetaObject.finite_flat_surjective_smul {a : 𝓞 E} (ha : a ≠ 0) :
  IsIsogeny (a • 𝟙 y.groupScheme) := by
  choose c e using Ideal.mem_span_singleton'.1 (Ideal.span {a}).absNorm_mem
  refine finite_flat_of_quasiFinite _ (@.of_comp _ _ _ _ (c • 𝟙 y.groupScheme).1 ?_) (@.of_comp _ _
    _ (c • 𝟙 y.groupScheme).1 _ ?_) <;> simp_all [← Over.comp_left, smul_smul, mul_comm,
    cast_smul_eq_nsmul,
    -cast_natAbs, IsAbelianScheme.nsmul_surjective, locallyQuasiFinite_of_pull_picClass
    y.isProjEmbedding _ (pull_nsmul_eq_sq_smul y.hasClassLaws.1 _)]
```

## `ThetaObject.exists_apply_eq_of_torsion`

> Let A be the abelian variety of an object of the family over ℂ. Every injective O_E-linear
> map (𝔸_f / Ô)ⁿ → A(ℂ) has all torsion points of A(ℂ) in its image.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 68)**

```lean
lemma ThetaObject.exists_apply_eq_of_torsion (x : ThetaObject X (Spec ⟨ℂ⟩)) {f :
  _root_.AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ _ ⟶ x.groupScheme} (i : (⇑f).Injective) y : (∃ m ≠ 0,
  m • y = 0) → ∃ l, f l = y | ⟨m, hm, h⟩ => have c :=
    (x.isProjEmbedding.nonempty_uniformisation x.smoothOfRelativeDimension).some.card_torsion hm
  have := finite_of_card_ne_zero (c.trans_ne (by aesop))
  (((Subtype.map_injective (by simp_all [← map_nsmul, cast_smul_eq_nsmul])
    i).bijective_of_nat_card_le
    ((card_torsionBySet_adelicTorsion (I := Ideal.span {↑m}) (by simpa)).trans_ge (c.trans (by
    simp [↓Ideal.absNorm_span_natCast, finrank_eq_two_mul_card_infinitePlace, RingOfIntegers.rank,
      abelianDim, ↓Module.finrank_fin_fun]; ring)).le)).2 ⟨y, h⟩).rec (⟨·, congr($(·))⟩)
```

## `Uniformisation.atGeneric_add`

**Lemma**

For any parameter $a$, $z$, $\mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, z + a\right)$ equals $\mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, z\right) \gg \mathord{\text{translation}}\left(\mathord{\text{u.expMap}}\left(a\right)\right).1$.

$$
\begin{gathered}
\forall\, a, z, \\
\mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, z + a\right) = \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, z\right) \gg \mathord{\text{translation}}\left(\mathord{\text{u.expMap}}\left(a\right)\right).1
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma Uniformisation.atGeneric_add a z : atGeneric u.expMap (z + a) =
  atGeneric u.expMap z ≫ (translation (u.expMap a)).1
```

## `pull`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 96)**

```lean
lemma pull {S' L' e' f} F (he : ∀ z, e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L := by aesop) :
    @HasThetaCoords S' _ V' _ L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) :=
  ⟨h.1.pull f, h.rec (by simp_all [isAppellHumbert_iff, riemannForm]),
  (h.3 · |>.imp (by fun_prop) (by aesop)), (he · ▸ h.4 _ :)⟩
```

## `pow`

> If θ gives theta coordinates of type (B, χ) for N along e, then the monomials of degree m in
> θ give theta coordinates of type (mB, χ^m) for the m-th power of N.

**Lemma**

For any parameter $m$, $\mathord{\text{HasThetaCoords}}\left(L, e, \mathord{\text{N.pow}}\left(m\right), m \cdot B, \chi^{m}, z, i \mapsto \prod_{a} \theta\left(z, i\left(a\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{HasThetaCoords}}\left(L, e, \mathord{\text{N.pow}}\left(m\right), m \cdot B, \chi^{m}, z, i \mapsto \prod_{a} \theta\left(z, i\left(a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma pow m : HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun z i ↦ ∏ a, θ z (i a)
```

## `pull_translate`

**Lemma**

For any parameter $f$, $a$, assuming For any parameter $z$, $e\left(z + a\right)$ equals $e\left(z\right) \gg f$ (denoted by $\mathord{\text{he}}$), $\mathord{\text{HasThetaCoords}}\left(L, e, \mathord{\text{N.pull}}\left(f\right), B, l \mapsto \chi\left(l\right) \cdot \mathord{\text{B.riemannPhase}}\left(l, a\right), z, i \mapsto \mathord{\text{B.thetaShift}}\left(a, \left(\theta\left(\mathord{\cdot}, i\right)\right), z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f, a,\; \mathord{\text{he}} : \forall\, z,\quad e\left(z + a\right) = e\left(z\right) \gg f, \\
\mathord{\text{HasThetaCoords}}\left(L, e, \mathord{\text{N.pull}}\left(f\right), B, l \mapsto \chi\left(l\right) \cdot \mathord{\text{B.riemannPhase}}\left(l, a\right), z, i \mapsto \mathord{\text{B.thetaShift}}\left(a, \left(\theta\left(\mathord{\cdot}, i\right)\right), z\right)\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma pull_translate {f a} (he : ∀ z, e (z + a) = e z ≫ f) : HasThetaCoords L e (N.pull f) B
  (fun l ↦ χ l * B.riemannPhase l a) fun z i ↦ B.thetaShift a (θ · i) z
```

## `mul`

**Lemma**

$\mathord{\text{HasThetaCoords}}\left(L, e, \mathord{\text{N.mul}}\left(M\right), B + B', \chi \cdot \mathord{\text{χ'}}, z, p \mapsto \theta\left(z, \mathord{\text{p.1}}\right) \cdot \mathord{\text{θ'}}\left(z, \mathord{\text{p.2}}\right)\right)$ holds.

$$
\mathord{\text{HasThetaCoords}}\left(L, e, \mathord{\text{N.mul}}\left(M\right), B + B', \chi \cdot \mathord{\text{χ'}}, z, p \mapsto \theta\left(z, \mathord{\text{p.1}}\right) \cdot \mathord{\text{θ'}}\left(z, \mathord{\text{p.2}}\right)\right)
$$

**Lean declaration (line 114)**

```lean
lemma mul : HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun z p ↦ θ z p.1 * θ' z p.2
```

## `exists_theta_of_isSection`

> Let e be holomorphic, and let θ, θ' be theta coordinates along e of N, M, of types (B, χ),
> (B', χ') for L. A section w of N ⊗ M⁻¹, L-periodic along e, pulls back to Gθ'_a/θ_i where
> θ_iθ'_a ≠ 0, for a theta function G of type (B − B', χ/χ').

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 120)**

```lean
lemma exists_theta_of_isSection {w} (hw : (N.mul M.inv).IsSection w) (he : ∀ z,
  HolomorphicAt e z) (hL : ∀ᵉ (l ∈ L) (z) (i), w i
  _ (e (z + l)) = w i _ (e z) := by grind [atGeneric]) : ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ i
  a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = G z * θ' z a / θ z i := by
  choose p hp using (exists_landsIn _ <| e ·)
  use! fun z ↦ w (p z) _ (e z) * θ z (p z).1 / θ' z (p z).2, fun z ↦ (he z (hw.1 _)
    (hp z)).elim fun a b ↦ ((b.differentiableAt.mul ((h.3 (p z).1).1 z)).mul (((h'.3 (p z).2).1
    z).inv ?_)).congr_of_eventuallyEq (a.mono ?_) <;> cases_type* HasThetaCoords <;>
    simp [thetaSpace, add_div, exp_add, exp_neg, neg_div, field] at * <;> grind
```

## `riemannForm_eq_of_isFrame`

> Let N, M have theta coordinates θ, θ' of types (B, χ), (B', χ') for a full lattice L along a
> holomorphic L-periodic e, and w trivialise N ⊗ M⁻¹. Then Riemann forms agree, χ = χ' on L,
> and w_{ia}(e z) = c·exp((B(z,z) − B'(z,z))/2)·θ'_a(z)/θ_i(z) where both are non-zero, c
> constant.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 134)**

```lean
lemma riemannForm_eq_of_isFrame [IsFullRankLattice L] {w} (r : (N.mul M.inv).IsFrame w) (o : ∀ z,
  HolomorphicAt e z := by intro; apply (Uniformisation.immersive ..).1) (k : ∀ l ∈ L, ∀ z,
  e (z + l) = e z := by grind [atGeneric]) : B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l =
  χ' l) ∧ ∃ c, ∀ i a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = c * exp ((B z z - B' z z) / 2) *
  θ' z a / θ z i := (h.exists_theta_of_isSection h' r.1 o).elim fun G H ↦ .imp_right
  (.imp_right (⟨G 0, ·⟩)) (by grind [by simpa using ((h.2.add h'.2.neg).eq_exp_of_ne_zero H.1 fun z
  ↦ by grind [(N.mul M.inv).exists_landsIn (e z), HasThetaCoords, landsIn_inf, mul_opens, inv_opens,
  isUnit_iff_ne_zero])])
```

## Lean context

```lean
variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R]

open Nat AddSubgroup AlgebraicGeometry CategoryTheory FractionalIdeal LinearMap NumberField
  Submodule MonoidalCategory Complex Finset LineBundle

section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

end

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} (y : ThetaObject X (Spec R)) [IsLocalRing R]

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V} {B : LatticeForm L}
  {B' : LatticeForm L} {χ : V → ℂ} {χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)
  (h : @HasThetaCoords S ι V _ L e N B χ θ) (h' : HasThetaCoords (ι := κ) L e M B' χ' θ')

attribute [local simp, local grind] ofLinearComb IsHomogCoords atGeneric IsSection IsFrame

namespace HasThetaCoords

include h

include h'
```
