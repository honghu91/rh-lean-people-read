# Mathematical notes on `PerfectLine.lean`

Source file `src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p coefficients)
> (known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).
> 
> This file: Perfected projective line from two perfect discs: tilted cohomology relative to infinity
> vanishes.

## `Instance 1`

**Typeclass instance**

Given parameter $C$, an instance of $\mathord{\text{Category}}\left(C\right)$ is available, parameter of type $\mathord{\text{AbFunctor}}\left(C\right)$ $F$, $A$, an instance of $\mathord{\text{HasFlatValues}}\left(F\right)$ is available, an instance of $\mathord{\text{HasFlatValues}}\left(A\right)$ is available, provide an instance of $\mathord{\text{HasFlatValues}}\left(\mathord{\text{abTensor}}\left(F, A\right)\right)$.

$$
\mathord{\text{HasFlatValues}}\left(\mathord{\text{abTensor}}\left(F, A\right)\right)
$$

**Lean declaration (line 17)**

```lean
instance {C} [Category C] {F A : AbFunctor C} [HasFlatValues F] [HasFlatValues A] :
  HasFlatValues (abTensor F A)
```

## `monoidAlg`

> For an additive commutative monoid S, the monoid algebra O^♭[S], as a commutative
> O^♭-algebra.

**Abbreviation**

define $\mathord{\text{monoidAlg}}$ as $\mathord{\text{CommAlgCat.of}}\left(\mathord{\text{OFlat}}, \mathord{\text{OFlat}}\left[S\right]\right)$.

$$
\mathord{\text{monoidAlg}} = \mathord{\text{CommAlgCat.of}}\left(\mathord{\text{OFlat}}, \mathord{\text{OFlat}}\left[S\right]\right)
$$

**Lean declaration (line 26)**

```lean
abbrev monoidAlg := CommAlgCat.of OFlat OFlat[S]
```

## `charTwist`

> For a character χ of ℚ with values in O^♭ and an additive map f: S → ℚ, the O^♭-algebra
> endomorphism T^s ↦ χ(f(s)) T^s of O^♭[S].

**Definition**

Given parameter $S$, $S$ is an additive commutative monoid, parameter of type $S \mathbin{\text{→+}} \mathbb{Q}$ $f$, define $\mathord{\text{charTwist}}\left(S, f\right)$ as $\mathord{\text{ofHom}}\left(\mathord{\text{AddMonoidAlgebra.lift}}\,\ldots\left(\mathord{\text{algebraMap}}\,\ldots.1.\mathord{\text{comp}}\left(\mathord{\text{χ.comp}}\left(\mathord{\text{f.toMultiplicative}}\right)\right) \cdot \mathord{\text{AddMonoidAlgebra.of}}\,\ldots\right)\right)$ with values of type $\mathord{\text{monoidAlg}}\left(S\right) \longrightarrow \mathord{\text{monoidAlg}}\left(S\right)$.

$$
\mathord{\text{charTwist}}\left(S, f\right) = \mathord{\text{ofHom}}\left(\mathord{\text{AddMonoidAlgebra.lift}}\,\ldots\left(\mathord{\text{algebraMap}}\,\ldots.1.\mathord{\text{comp}}\left(\mathord{\text{χ.comp}}\left(\mathord{\text{f.toMultiplicative}}\right)\right) \cdot \mathord{\text{AddMonoidAlgebra.of}}\,\ldots\right)\right)
$$

**Lean declaration (line 30)**

```lean
def charTwist {S} [AddCommMonoid S] (f : S →+ ℚ) : monoidAlg S ⟶ monoidAlg S :=
  ofHom ((AddMonoidAlgebra.lift ..)
  ((algebraMap ..).1.comp (χ.comp f.toMultiplicative) * AddMonoidAlgebra.of ..))
```

## `discToTorus`

> For an additive map g: ℚ≥0 → ℚ, the map of monoid algebras O^♭[ℚ≥0] → O^♭[ℚ] over O^♭
> sending T^a to T^{g(a)}.

**Abbreviation**

define $\mathord{\text{discToTorus}}$ as $\mathord{\text{ofHom}}\left(\mathord{\text{mapDomainAlgHom}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, g\right)\right)$ with values of type $\mathord{\text{monoidAlg}}\left(\mathbb{Q}\right) \ge 0 \longrightarrow \mathord{\text{monoidAlg}}\left(\mathbb{Q}\right)$.

$$
\mathord{\text{discToTorus}} = \mathord{\text{ofHom}}\left(\mathord{\text{mapDomainAlgHom}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, g\right)\right)
$$

**Lean declaration (line 36)**

```lean
abbrev discToTorus : monoidAlg ℚ≥0 ⟶ monoidAlg ℚ := ofHom (mapDomainAlgHom _ _ g)
```

## `evalZero`

> Evaluation at T = 0: the O^♭-algebra map from O^♭[ℚ_{≥0}] to b sending T^0 to 1 and T^a to 0
> for a > 0.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 40)**

```lean
abbrev evalZero b : monoidAlg ℚ≥0 ⟶ b := ofHom
    ((AddMonoidAlgebra.lift ..) ⟨⟨(if · = 1 then 1 else 0), ite_eq_left rfl⟩, by aesop⟩)
```

## `pointOrTorus`

> The O^♭-algebra O^♭[ℚ] (the torus with all roots of its coordinate) if the lifted Boolean a
> is true, and O^♭ itself (a point) if it is false.

**Definition**

define $\mathord{\text{pointOrTorus}}$ as $\mathord{\text{cond}}\left(\mathord{\text{a.1}}, \mathord{\text{monoidAlg}}\left(\mathbb{Q}\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{OFlat}}\right)\right)$.

$$
\mathord{\text{pointOrTorus}} = \mathord{\text{cond}}\left(\mathord{\text{a.1}}, \mathord{\text{monoidAlg}}\left(\mathbb{Q}\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{OFlat}}\right)\right)
$$

**Lean declaration (line 45)**

```lean
def pointOrTorus := cond a.1 (monoidAlg ℚ) (.of _ OFlat)
```

## `tiltPointsSum`

> For O^♭-algebras B_i indexed by Bool and an endofunctor ψ of O^♭-algebras (default the
> identity), the functor S ↦ ⊔_i Hom(ψ(B_i), S^♭) on p-adic tests.

**Abbreviation**

define $\mathord{\text{tiltPointsSum}}$ as $\mathord{\text{sigma}}\left(a \mapsto \mathord{\text{tilt}} \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(\psi\left(B\left(a\right)\right)\right)\right)$.

$$
\mathord{\text{tiltPointsSum}} = \mathord{\text{sigma}}\left(a \mapsto \mathord{\text{tilt}} \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(\psi\left(B\left(a\right)\right)\right)\right)
$$

**Lean declaration (line 49)**

```lean
abbrev tiltPointsSum := sigma fun a ↦ tilt ⋙ reprBy (ψ (B a))
```

## `twoDiscs`

> The functor S ↦ Hom(ψ(O^♭[ℚ≥0]), S^♭) ⊔ Hom(ψ(O^♭[ℚ≥0]), S^♭) on p-adic tests, ψ an
> endofunctor of O^♭-algebras; for ψ the identity (default), two perfect discs.

**Abbreviation**

define $\mathord{\text{twoDiscs}}$ as $\mathord{\text{tiltPointsSum}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{monoidAlg}}\left(\mathbb{Q}\right) \ge 0, \psi\right)$.

$$
\mathord{\text{twoDiscs}} = \mathord{\text{tiltPointsSum}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{monoidAlg}}\left(\mathbb{Q}\right) \ge 0, \psi\right)
$$

**Lean declaration (line 53)**

```lean
abbrev twoDiscs := tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) ψ
```

## `gluing`

> The map ℤ[torus ⊔ pt] → ℤ[`twoDiscs`] sending t to its inverse on line false minus t on line
> true, and pt to the origin of the line false.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 57)**

```lean
abbrev gluing : freeAb (tiltPointsSum pointOrTorus ψ) ⟶ freeAb (twoDiscs ψ) :=
  freeAb.desc (fun | _, ⟨⟨true⟩, t⟩ => .of ⟨⟨false⟩, ⟨ψ.map (discToTorus (-coeHom)) ≫ t.1⟩⟩ - .of ⟨⟨true⟩,
       ⟨ψ.map (discToTorus coeHom) ≫ t.1⟩⟩ | _, ⟨⟨false⟩, t⟩ => .of ⟨⟨false⟩, ⟨ψ.map (evalZero _) ≫ t.1⟩⟩) (by bound)
```

## `evalZero_comp`

**Lemma**

For any parameter $g$, $\mathord{\text{evalZero}}\left(b\right) \gg g$ equals $\mathord{\text{evalZero}}\left(b'\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{evalZero}}\left(b\right) \gg g = \mathord{\text{evalZero}}\left(b'\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma evalZero_comp g : evalZero b ≫ g = evalZero b'
```

## `origin`

> For a set-valued functor X on p-adic tests, the morphism ℤ[X] → ℤ[V], V =
> `twoDiscs`, sending every point to the origin T = 0 of the disc with index a.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 68)**

```lean
abbrev origin : freeAb X ⟶ freeAb twoDiscs :=
  freeAb.desc (fun _ _ ↦ .of ⟨a, ⟨evalZero _⟩⟩) (by intros; congr; simp)
```

## `projFirst`

> The map ℤ[Hom(B_true, S^♭) ⊔ Hom(B_false, S^♭)] → ℤ[Hom(B_true, S^♭)] that keeps the points
> of the first part and sends those of the second to 0.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 73)**

```lean
abbrev projFirst : freeAb (tiltPointsSum B) ⟶ freeAb (tilt ⋙ reprBy (B ⟨true⟩)) := freeAb.desc
    (fun | _, ⟨⟨true⟩, t⟩ => .of t | _, ⟨⟨false⟩, _⟩ => 0) (by bound)
```

## `oneSub`

> For endomorphisms Δ_b of the O^♭-algebras B_b, the endomorphism 1 − Δ of the functor S ↦
> ℤ[⊔_b Hom(B_b, S^♭)], sending [x] to [x] − [x∘Δ_b].

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 78)**

```lean
abbrev oneSub : freeAb (tiltPointsSum B) ⟶ freeAb (tiltPointsSum B) :=
  freeAb.desc (fun _ x ↦ .of x - .of ⟨_, ⟨Δ _ ≫ x.2.1⟩⟩) (by bound)
```

## `charTwist_comp_evalZero`

**Lemma**

$\mathord{\text{charTwist}}\left(\chi, g\right) \gg \mathord{\text{evalZero}}\left(b\right)$ equals $\mathord{\text{evalZero}}\left(b\right)$.

$$
\mathord{\text{charTwist}}\left(\chi, g\right) \gg \mathord{\text{evalZero}}\left(b\right) = \mathord{\text{evalZero}}\left(b\right)
$$

**Lean declaration (line 81)**

```lean
@[simp] lemma charTwist_comp_evalZero : charTwist χ g ≫ evalZero b =
  evalZero b
```

## `charTwist_comp_discToTorus`

**Lemma**

$\mathord{\text{charTwist}}\left(\chi, g\right) \gg \mathord{\text{discToTorus}}\left(g\right)$ equals $\mathord{\text{discToTorus}}\left(g\right) \gg \mathord{\text{charTwist}}\left(\chi, \mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{charTwist}}\left(\chi, g\right) \gg \mathord{\text{discToTorus}}\left(g\right) = \mathord{\text{discToTorus}}\left(g\right) \gg \mathord{\text{charTwist}}\left(\chi, \mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 84)**

```lean
@[reassoc] lemma charTwist_comp_discToTorus : charTwist χ g ≫ discToTorus g =
  discToTorus g ≫ charTwist χ (.id _)
```

## `oneSub_comp_gluing`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 87)**

```lean
lemma oneSub_comp_gluing : oneSub (fun ⟨b⟩ ↦ b.rec (𝟙 _) (charTwist χ (.id _))) ≫ gluing =
  gluing ≫ oneSub (charTwist χ <| cond ·.1 coeHom (-coeHom)) :=
  freeAb.hom_ext (by rintro _ ⟨⟨⟨⟩⟩⟩ <;> simp [charTwist_comp_discToTorus_assoc]; abel)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Mono}}\left(\mathord{\text{gluing}}\right)$.

$$
\mathord{\text{Mono}}\left(\mathord{\text{gluing}}\right)
$$

**Lean declaration (line 91)**

```lean
instance : Mono gluing
```

## `isCohomEquiv_gluing_tilt`

> Let N be an O^♭-module with B ↦ B ⊗ N satisfying `IsAcyclicOnPerfect`, and c a p-adic test. Then
> source and target of `gluing`, base-changed to c^♭, satisfy `FP`, and
> the map is bijective on all Ext^n(−, S ↦ S^♭ ⊗ N).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 103)**

```lean
lemma isCohomEquiv_gluing_tilt {N} c : let G := moduleCoeff (tensorCoeff
    N); let ψ := tensorLeft (tilt c); IsAcyclicOnPerfect G → FP (freeAb (twoDiscs ψ)) ∧
      FP (freeAb (tiltPointsSum pointOrTorus ψ)) ∧ IsCohomEquiv (tilt ⋙ G) (gluing ψ) := by
  intro G ψ ac
  let L := asModules (𝟭 (CommAlg OFlat))
  let U := tensorWith (S := OFlat) _ (tilt c) ⋙ moduleCoeff (tensorRight N)
  let D {X} B (f : ∀ b, X ⟶ L (B b)) x : freeAb (tiltPointsSum B ψ) ⟶ _ ⋙ G :=
    freeAb.desc (fun _ t ↦ G.map t.2.1 (U.map (f _) x)) (by solve_by_elim [G.map_comp_apply])
  have κ {X} B (h : ∀ b, _) f (e : Bijective fun x ↦ (f ⟨false⟩ x, f ⟨true⟩ x)) :
      Bijective (Abelian.Ext.mk₀ ∘ @D X B f) ∧ _ ∧ FP (freeAb (tiltPointsSum B ψ)) :=
    have u b : PerfectRing (ψ (B b)) p :=
      perfectRing_tensor p_eq_zero_of_algebra_oFlat ⟨_, c.isPerfectTorsionFree_tilt.1⟩ ⟨_, h b⟩
    have ⟨a, _⟩ := forall_and.1 (isBijective_reprBy_iff.1 <| @ac _ <| u ·)
    have := e.map_prod (U ⋙ forget _)
    ⟨(bijective_iff_of_comm_sq (fun _ ↦ by ext; simpa [H.map] using congrArg _ freeAb.hom_ext)
      (.comp (f := fun x b ↦ U.map (f b) x) (.piMap a) (by simp_all [bijective_iff_existsUnique,
      funext_iff])) (sigma_bijective ..)).2 (.piMap fun _ ↦ Abelian.Ext.mk₀_bijective ..), (· + 1 |>
      sigma_bijective (fun a ↦ tilt ⋙ reprBy (ψ (B a))) (tilt ⋙ G) |>.1.subsingleton), by
    (repeat intro); exact (bijective_iff_of_comm_sq (by induction · <;> simp_all [mapₗ, map_push,
      funext_iff]) ((ofBijective (.pi fun _ ↦ mapₗ ..) (sigma_bijective ..)).lTensor _ ≪≫ₗ piRight
      ..).bijective (sigma_bijective ..)).2 (.piMap fun x ↦
      hasFlatBaseChange_of_iso_reprBy homTiltIso.symm ..)⟩
  let π b := ModuleCat.ofHom (cond b (.snd ..) (.fst ..) : _ →ₗ[OFlat] monoidAlg ℚ≥0)
  obtain ⟨⟨k, _, f⟩, l, _, f'⟩ := κ (fun _ ↦ monoidAlg ℚ≥0) (by simp [perfectRing_monoidAlgebra])
    (π ·.1) bijective_id, κ pointOrTorus (by simp [pointOrTorus, Bool.cond_true, Bool.cond_false,
    perfectRing_monoidAlgebra, instPerfectRingOFlat])
      (fun ⟨b⟩ ↦ b.rec (π false ≫ L.map (evalZero _))
    (π false ≫ L.map (discToTorus (-coeHom)) - π true ≫ L.map (discToTorus coeHom))) (by
    refine (ofLinearMap (.prod _ _) (.coprod (Algebra.linearMap ..) (Finsupp.linearCombination _
    (fun t ↦ if 0 ≤ t then (0, -single t.toNNRat 1) else (single (-t).toNNRat 1, 0)) ∘ₗ
    (coeffLinearEquiv _).1)) ?_ ?_ :
      _ ≃ₗ[_] _).bijective <;> dsimp +zetaDelta [pointOrTorus, Bool.cond_true, Bool.cond_false] <;>
          ext : 3 <;>
    simp <;> split <;> simp_all [le_of_lt, Rat.coe_toNNRat, ← one_def, ← single_neg, Prod.ext_iff])
  use f, f', Nat.rec ((k.of_comp_iff _).1 ?_) (by simp [bijective_iff_existsUnique, nontriviality])
  convert l; ext; simp [H.map]; congr; exact freeAb.hom_ext
    (by rintro _ ⟨⟨⟨⟩⟩⟩ <;> simp [D, -comp_obj] <;> rfl)
```

## `isCohomEquiv_gluing_generic`

> For every p-adic test c, the map ℤ[h_c]⊗ℤ[V'] → ℤ[h_c]⊗ℤ[V] induced by `gluing`
> induces bijections on all Ext^n with coefficients `genericCoeff`, the functor R ↦ ℂ_p
> ⊗_{O_C} R^.

**Lemma**

For any parameter $c$, $\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{genericCoeff}}, \mathord{\text{gluing}}\left(\mathord{\text{tensorLeft}}\left(\mathord{\text{tilt}}\left(c\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{genericCoeff}}, \mathord{\text{gluing}}\left(\mathord{\text{tensorLeft}}\left(\mathord{\text{tilt}}\left(c\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma isCohomEquiv_gluing_generic c : IsCohomEquiv genericCoeff (gluing (tensorLeft (tilt c)))
```

## `subsingleton_coker_gluing`

> If ℤ[h_c]⊗i induces bijections on all Ext^n(−, F) for every p-adic test c (i =
> `gluing`), then Ext^n(S⊗coker i, F) = 0 for every flat S and every n.

**Lemma**

For any parameter $F$, parameter of type $\forall\, c,\quad \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{gluing}}\left(\mathord{\text{tensorLeft}}\left(\mathord{\text{tilt}}\left(c\right)\right)\right)\right)$ $h$, parameter $S$, assuming an instance of $\mathord{\text{HasFlatValues}}\left(S\right)$ is available, For any parameter $n$, $\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{abTensor}}\left(S, \mathord{\text{Limits.cokernel}}\left(\mathord{\text{gluing}}\right)\right), F, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; h : \forall\, c,\quad \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{gluing}}\left(\mathord{\text{tensorLeft}}\left(\mathord{\text{tilt}}\left(c\right)\right)\right)\right),\; S,\; \left[\mathord{\text{HasFlatValues}}\left(S\right)\right], \\
\forall\, n, \\
\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{abTensor}}\left(S, \mathord{\text{Limits.cokernel}}\left(\mathord{\text{gluing}}\right)\right), F, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma subsingleton_coker_gluing {F} (h : ∀ c, IsCohomEquiv F (gluing (tensorLeft (tilt c)))) S
  [HasFlatValues S] : ∀ n, Subsingleton (H (abTensor S (Limits.cokernel gluing)) F n)
```

## Lean context

```lean
noncomputable section

open AddMonoidAlgebra CategoryTheory Comparison CommAlgCat Function H LinearEquiv NNRat
  TensorProduct PadicTest CategoryTheory.Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {p} [ThePrime p] (S : Type) [AddCommMonoid S] (χ : Multiplicative ℚ →* OFlat) (g : ℚ≥0 →+
  ℚ) (a : ULift.{1} Bool) (B : ULift.{1} Bool → CommAlg OFlat) (ψ :
  _ ⥤ CommAlg OFlat := 𝟭 _) {b b' : CommAlg OFlat}

variable (X : PadicTest ⥤ _ := pointFunctor _) {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b,
  B b ⟶ B b)
```
