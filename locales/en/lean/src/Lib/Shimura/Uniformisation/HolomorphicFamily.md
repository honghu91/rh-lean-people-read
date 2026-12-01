# Mathematical notes on `HolomorphicFamily.lean`

Source file `src/Lib/Shimura/Uniformisation/HolomorphicFamily.lean`

Declarations identified: 36.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Valuation rings of ℂ, holomorphic families of points, jets, uniformisations, theta
> coordinates. Holomorphic maps into complex points of schemes: criteria, jets, tangent vectors.

## `ValuativeArc`

> A valuation ring O with fraction field ℂ, together with the generic point `genericPt`, Spec
> ℂ → Spec O, induced by O → ℂ.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 17)**

```lean
class ValuativeArc O [CommRing.{0} O] extends Algebra O ℂ, IsDomain O, ValuationRing O,
    IsFractionRing O ℂ where
  genericPt : _ ⟶ Spec ⟨O⟩
  genericPt_eq : genericPt = specMap algebraMap := by rfl
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{ValuativeArc}}\left(\mathbb{C}\right)$.

$$
\mathord{\text{ValuativeArc}}\left(\mathbb{C}\right)
$$

**Lean declaration (line 24)**

```lean
instance : ValuativeArc ℂ
```

## `Instance 2`

**Typeclass instance**

Given parameter of type $\mathord{\text{ValuationSubring}}\left(\mathbb{C}\right)$ $V$, provide an instance of $\mathord{\text{ValuativeArc}}\left(V\right)$.

$$
\mathord{\text{ValuativeArc}}\left(V\right)
$$

**Lean declaration (line 26)**

```lean
instance (V : ValuationSubring ℂ) : ValuativeArc V
```

## `ComplexPoint`

> The set of complex points of a scheme A over ℂ, that is sections of its structure morphism.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 29)**

```lean
abbrev ComplexPoint (A : Over (Spec ⟨ℂ⟩)) := 𝟙_ _ ⟶ A
```

## `Instance 3`

This declaration is shown in the original Lean. Unsupported symbol ‹.

**Lean declaration (line 34)**

```lean
instance : IsSchemeTheoreticallyDominant ‹ValuativeArc O›.genericPt := genericPt_eq.substr
  (@.of_isDominant _ _ _ ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by simp)⟩ _)
```

## `bijective_restrict_genericPt`

> Valuative criterion of properness: for A proper over a valuation ring O with fraction field
> ℂ, every ℂ-point of A above the generic point of Spec O extends uniquely to a section of A
> over O.

**Lemma**

assuming an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{A.hom}}\right)$ is available, $\left(\left(\mathord{\text{toUnit}}\left(\mathord{\text{Over.mk}}\left(\mathord{\text{genericPt}}\right)\right) \gg \mathord{\cdot} : \mathord{\text{\_}} \to \left(\mathord{\text{\_}} \longrightarrow A\right)\right)\right).\mathord{\text{Bijective}}$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsProper}}\left(\mathord{\text{A.hom}}\right)\right], \\
\left(\left(\mathord{\text{toUnit}}\left(\mathord{\text{Over.mk}}\left(\mathord{\text{genericPt}}\right)\right) \gg \mathord{\cdot} : \mathord{\text{\_}} \to \left(\mathord{\text{\_}} \longrightarrow A\right)\right)\right).\mathord{\text{Bijective}}
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma bijective_restrict_genericPt [IsProper A.hom] : (toUnit (Over.mk genericPt) ≫ · : _ →
  (_ ⟶ A)).Bijective
```

## `atGeneric`

> For a family s of sections of A over Spec O, O a valuation ring of ℂ, the complex point of A
> given by s(z) at the generic point.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 48)**

```lean
def atGeneric {Z} (s : Z → (𝟙_ _ ⟶ A)) (z : Z) : Spec ⟨ℂ⟩ ⟶ A.left :=
  (toUnit (.mk genericPt) ≫ s z).left
```

## `atGeneric_eq`

**Lemma**

For any parameter $A$, $Z$, parameter of type $Z \to \mathord{\text{ComplexPoint}}\left(A\right)$ $s$, $\mathord{\text{atGeneric}}\left(s\right)$ equals $\left(s\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right)$.

$$
\begin{gathered}
\forall\, A, Z,\; s : Z \to \mathord{\text{ComplexPoint}}\left(A\right), \\
\mathord{\text{atGeneric}}\left(s\right) = \left(s\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
@[simp] lemma atGeneric_eq {A Z} (s : Z → ComplexPoint A) : atGeneric s = (s · |>.left)
```

## `HasGermAt`

> For each open U of X containing φ(w₀) and each f regular on U: φ(w) lies in U for w near w₀,
> and the function f∘φ satisfies Q.

**Definition of the proposition**

For any parameter of type $\left(T \to \mathbb{C}\right) \to \mathord{\text{\_}}$ $Q$, parameter of type $T \to \mathord{\text{\_}}$ $\varphi$, parameter $\mathord{\text{w₀}}$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(T\right)$ is available, For any parameter $U$, $f$, if $\mathord{@}\mathord{\text{IsRegularOn}}\left(X, f, U\right)$ holds and $\mathord{\text{LandsIn}}\left(\varphi\left(\mathord{\text{w₀}}\right), U\right)$ holds, then (For any parameter $\mathord{\text{ᶠ}}$, $w$, $\mathord{\text{in}}$, $\mathord{\text{nhds}}$, $\mathord{\text{w₀}}$, $\mathord{\text{LandsIn}}\left(\varphi\left(w\right), U\right)$ holds) and $Q\left(\left(f\left(\left\langle \mathbb{C} \right\rangle\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(T\right)\right],\; Q : \left(T \to \mathbb{C}\right) \to \mathord{\text{\_}},\; \varphi : T \to \mathord{\text{\_}},\; \mathord{\text{w₀}}, \\
\forall\, U, f, \\
\mathord{@}\mathord{\text{IsRegularOn}}\left(X, f, U\right)\;\Longrightarrow \\
\mathord{\text{LandsIn}}\left(\varphi\left(\mathord{\text{w₀}}\right), U\right)\;\Longrightarrow \\
\left(\forall\, \mathord{\text{ᶠ}}, w, \mathord{\text{in}}, \mathord{\text{nhds}}, \mathord{\text{w₀}},\quad \mathord{\text{LandsIn}}\left(\varphi\left(w\right), U\right)\right) \land Q\left(\left(f\left(\left\langle \mathbb{C} \right\rangle\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
def HasGermAt [TopologicalSpace T] (Q : (T → ℂ) → _) (φ : T → _) w₀ := ∀ ⦃U f⦄, @IsRegularOn X f U →
  LandsIn (φ w₀) U → (∀ᶠ w in nhds w₀, LandsIn (φ w) U) ∧ Q (f ⟨ℂ⟩ <| φ ·)
```

## `HolomorphicAt`

> The family φ of complex points of X is holomorphic at w₀: functions regular near φ(w₀) pull
> back to functions analytic at w₀.

**Abbreviation**

define $\mathord{\text{HolomorphicAt}}$ as $\mathord{\text{HasGermAt}}\left(\left(\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\cdot}, \mathord{\text{w₀}}\right)\right), \varphi, \mathord{\text{w₀}}\right)$.

$$
\mathord{\text{HolomorphicAt}} = \mathord{\text{HasGermAt}}\left(\left(\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\cdot}, \mathord{\text{w₀}}\right)\right), \varphi, \mathord{\text{w₀}}\right)
$$

**Lean declaration (line 64)**

```lean
abbrev HolomorphicAt := HasGermAt (AnalyticAt ℂ · w₀) φ w₀
```

## `IsJet`

> τ, a point of X with values in ℂ ⊕ M (M of square zero), satisfies f(τ) = f(φ w₀) + ℓ(d(f∘φ)
> at w₀) for every f regular near φ(w₀).

**Definition of the proposition**

For any parameter of type $\left(P \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} M$ $\mathord{\text{ℓ}}$, parameter $\tau$, For any parameter $U$, $s$, if $\mathord{\text{LandsIn}}\left(\varphi\left(\mathord{\text{w₀}}\right), U\right)$ holds, then $\mathord{\text{LandsIn}}\left(\tau, U\right)$ holds and $\mathord{@}\mathord{\text{PointFn.ofSection}}\left(X, U, s, \left\langle \mathord{\text{TrivSqZeroExt}}\left(\mathbb{C}, M\right) \right\rangle, \tau\right)$ equals $\mathord{\text{.inl}}\left(\mathord{\text{PointFn.ofSection}}\left(s, \mathord{\text{\_}}, \varphi\left(\mathord{\text{w₀}}\right)\right)\right) + \mathord{\text{.inr}}\left(\left(\mathord{\text{ℓ}}\left(\left(\mathord{\text{fderiv}}\left(\mathbb{C}, \left(\mathord{\text{PointFn.ofSection}}\left(s, \mathord{\text{\_}}\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right), \mathord{\text{w₀}}\right)\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}} : \left(P \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} M,\; \tau, \\
\forall\, U, s, \\
\mathord{\text{LandsIn}}\left(\varphi\left(\mathord{\text{w₀}}\right), U\right)\;\Longrightarrow \\
\mathord{\text{LandsIn}}\left(\tau, U\right) \land \mathord{@}\mathord{\text{PointFn.ofSection}}\left(X, U, s, \left\langle \mathord{\text{TrivSqZeroExt}}\left(\mathbb{C}, M\right) \right\rangle, \tau\right) = \mathord{\text{.inl}}\left(\mathord{\text{PointFn.ofSection}}\left(s, \mathord{\text{\_}}, \varphi\left(\mathord{\text{w₀}}\right)\right)\right) + \mathord{\text{.inr}}\left(\left(\mathord{\text{ℓ}}\left(\left(\mathord{\text{fderiv}}\left(\mathbb{C}, \left(\mathord{\text{PointFn.ofSection}}\left(s, \mathord{\text{\_}}\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right), \mathord{\text{w₀}}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
def IsJet (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) τ := ∀ U s, LandsIn (φ w₀) U → LandsIn τ U ∧
  @PointFn.ofSection X U s ⟨TrivSqZeroExt ℂ M⟩ τ =
  .inl (PointFn.ofSection s _ (φ w₀)) + .inr (ℓ (fderiv ℂ (PointFn.ofSection s _ <| φ ·) w₀))
```

## `IsFirstOrderConst`

> φ is constant to first order at w₀ in the direction v: its derivative there is the zero
> tangent vector at φ(w₀).

**Abbreviation**

Given parameter $v$, define $\mathord{\text{IsFirstOrderConst}}\left(v\right)$ as $\mathord{\text{IsJet}}\left(\varphi, \mathord{\text{w₀}}, \mathord{\text{.applyₗ}}\left(v\right), \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \gg \varphi\left(\mathord{\text{w₀}}\right)\right)$.

$$
\mathord{\text{IsFirstOrderConst}}\left(v\right) = \mathord{\text{IsJet}}\left(\varphi, \mathord{\text{w₀}}, \mathord{\text{.applyₗ}}\left(v\right), \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \gg \varphi\left(\mathord{\text{w₀}}\right)\right)
$$

**Lean declaration (line 74)**

```lean
abbrev IsFirstOrderConst v := IsJet φ w₀ (.applyₗ v) (specMap (algebraMap ..) ≫ φ w₀)
```

## `IsHolImmersionAt`

> φ is a holomorphic immersion at w₀: it is holomorphic there, and constant to first order
> only in the direction 0.

**Definition of the proposition**

$\mathord{\text{HolomorphicAt}}\left(\varphi, \mathord{\text{w₀}}\right)$ holds and (For any parameter $v$, if $\mathord{\text{IsFirstOrderConst}}\left(\varphi, \mathord{\text{w₀}}, v\right)$ holds, then $v$ equals $0$).

$$
\mathord{\text{HolomorphicAt}}\left(\varphi, \mathord{\text{w₀}}\right) \land \left(\forall\, v,\quad \mathord{\text{IsFirstOrderConst}}\left(\varphi, \mathord{\text{w₀}}, v\right) \Longrightarrow v = 0\right)
$$

**Lean declaration (line 78)**

```lean
def IsHolImmersionAt := HolomorphicAt φ w₀ ∧ ∀ v, IsFirstOrderConst φ w₀ v → v = 0
```

## `Uniformisation`

> A surjective homomorphism from V to the sections of A over O with kernel a lattice,
> holomorphic and immersive on complex points, through which homomorphisms holomorphic at 0
> factor ℂ-linearly.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 83)**

```lean
structure Uniformisation where
  expMap : V →+ (_ ⟶ A)
  L : Submodule ℤ V
  [isZLattice : IsFullRankLattice L]
  surjective : (⇑expMap).Surjective
  eq_zero_iff z : z ∈ L ↔ expMap z = 0
  immersive z : IsHolImmersionAt (atGeneric expMap) z
  universal {W} [FinComplexSpace W] (γ : W →+ _) : HolomorphicAt (atGeneric γ) 0 → ∃ F : W →L[ℂ] V,
    ∀ z, expMap (F z) = γ z
```

## `HasThetaCoords`

> N is a linear system, (L, B, χ) are Appell–Humbert data on P, and theta functions θ_i of
> type (B, χ) give homogeneous coordinates θ(z) of each complex point φ(z).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 99)**

```lean
structure HasThetaCoords (N : LineBundle X ι) B χ (θ : P → ι → ℂ) where
  isLinearSystem : N.IsLinearSystem
  isAppellHumbert : @IsAppellHumbert P _ L B χ
  mem_thetaSpace i : (θ · i) ∈ B.thetaSpace χ
  hasFieldCoords z : N.IsHomogCoords (φ z) (θ z)
```

## `GermClass`

> The class Q of functions consists of functions continuous at w₀ and contains every function
> that near w₀ is an analytic function of finitely many members.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 115)**

```lean
class GermClass (Q : _ → _) w₀ where
  comp {ι : Type} [Fintype ι] {p : T → ι → ℂ} : (∀ i, Q (p · i)) → ContinuousAt p w₀ ∧
    ∀ {g f}, AnalyticAt ℂ g (p w₀) → g ∘ p =ᶠ[𝓝 w₀] f → Q f
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{GermClass}}\left(\left(\mathord{\text{ContinuousAt}}\left(\mathord{\cdot}, \mathord{\text{w₀}}\right)\right), \mathord{\text{w₀}}\right)$.

$$
\mathord{\text{GermClass}}\left(\left(\mathord{\text{ContinuousAt}}\left(\mathord{\cdot}, \mathord{\text{w₀}}\right)\right), \mathord{\text{w₀}}\right)
$$

**Lean declaration (line 119)**

```lean
instance : GermClass (ContinuousAt · w₀) w₀
```

## `comp_hom`

**Lemma**

For any parameter of type $\mathord{\text{HasGermAt}}\left(Q, \varphi, \mathord{\text{w₀}}\right)$ $h$, parameter of type $X \longrightarrow Y$ $f$, $\mathord{\text{HasGermAt}}\left(Q, \left(\varphi\left(\mathord{\cdot}\right) \gg f\right), \mathord{\text{w₀}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HasGermAt}}\left(Q, \varphi, \mathord{\text{w₀}}\right),\; f : X \longrightarrow Y, \\
\mathord{\text{HasGermAt}}\left(Q, \left(\varphi\left(\mathord{\cdot}\right) \gg f\right), \mathord{\text{w₀}}\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma comp_hom (h : HasGermAt Q φ w₀) (f : X ⟶ Y) : HasGermAt Q (φ · ≫ f) w₀
```

## `exists_isHomogCoords`

**Lemma**

For any parameter of type $\mathord{\text{HasGermAt}}\left(Q, \varphi, \mathord{\text{w₀}}\right)$ $h$, parameter of type $\mathord{\text{N.IsLinearSystem}}$ $\mathord{\text{hN}}$, There exists parameter of type $T \to \iota \to \mathbb{C}$ $p$ such that $\left(\forall\, i,\quad Q\left(\left(p\left(\mathord{\cdot}, i\right)\right)\right)\right)$ holds and (For any parameter $\mathord{\text{ᶠ}}$, $w$, $\mathord{\text{in}}$, $\mathord{\text{𝓝}}$, $\mathord{\text{w₀}}$, $\mathord{\text{N.IsHomogCoords}}\left(\varphi\left(w\right), p\left(w\right)\right)$ holds).

$$
\begin{gathered}
\forall\, h : \mathord{\text{HasGermAt}}\left(Q, \varphi, \mathord{\text{w₀}}\right),\; \mathord{\text{hN}} : \mathord{\text{N.IsLinearSystem}}, \\
\exists\, p : T \to \iota \to \mathbb{C},\quad \left(\forall\, i,\quad Q\left(\left(p\left(\mathord{\cdot}, i\right)\right)\right)\right) \land \left(\forall\, \mathord{\text{ᶠ}}, w, \mathord{\text{in}}, \mathord{\text{𝓝}}, \mathord{\text{w₀}},\quad \mathord{\text{N.IsHomogCoords}}\left(\varphi\left(w\right), p\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 126)**

```lean
lemma exists_isHomogCoords (h : HasGermAt Q φ w₀) (hN : N.IsLinearSystem) : ∃ p : T → ι → ℂ,
  (∀ i, Q (p · i)) ∧ ∀ᶠ w in 𝓝 w₀, N.IsHomogCoords (φ w) (p w)
```

## `of_affine`

> Let Q be a class of germs at w₀ and U an affine open containing φ(w) for w near w₀. If s∘φ
> has Q for every section s over U, then `HasGermAt` holds for Q, φ, w₀.

**Lemma**

For any parameter of type $\mathord{\text{IsAffineOpen}}\left(U\right)$ $\mathord{\text{hU}}$, parameter of type $\forall\, \mathord{\text{ᶠ}}, w, \mathord{\text{in}}, \mathord{\text{𝓝}}, \mathord{\text{w₀}},\quad \mathord{\text{LandsIn}}\left(\varphi\left(w\right), U\right)$ $h$, parameter of type $\forall\, s,\quad Q\left(\left(\mathord{@}\mathord{\text{PointFn.ofSection}}\left(X, U, s, \mathord{\text{\_}}\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right)\right)$ $k$, $\mathord{\text{HasGermAt}}\left(Q, \varphi, \mathord{\text{w₀}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hU}} : \mathord{\text{IsAffineOpen}}\left(U\right),\; h : \forall\, \mathord{\text{ᶠ}}, w, \mathord{\text{in}}, \mathord{\text{𝓝}}, \mathord{\text{w₀}},\quad \mathord{\text{LandsIn}}\left(\varphi\left(w\right), U\right),\; k : \forall\, s,\quad Q\left(\left(\mathord{@}\mathord{\text{PointFn.ofSection}}\left(X, U, s, \mathord{\text{\_}}\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right)\right), \\
\mathord{\text{HasGermAt}}\left(Q, \varphi, \mathord{\text{w₀}}\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma of_affine (hU : IsAffineOpen U) (h : ∀ᶠ w in 𝓝 w₀, LandsIn (φ w) U)
    (k : ∀ s, Q (@PointFn.ofSection X U s _ <| φ ·)) : HasGermAt Q φ w₀
```

## `of_isHomogCoords`

> Let N embed X in projective space over Spec R, all φ(w) lie over one point b, and p(w) be
> homogeneous coordinates of φ(w) near w₀, each coordinate function in the germ class Q. Then
> regular functions near φ(w₀) pull back into Q.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 150)**

```lean
lemma of_isHomogCoords {s b} (hN : @IsProjEmbedding X (Spec R) ι N s) (hp : ∀ i,
  Q (p · i)) (h : ∀ᶠ w in 𝓝 w₀, N.IsHomogCoords
  (φ w) (p w)) (hb : ∀ w, φ w ≫ s = b := by intro; apply Over.w) : HasGermAt Q φ w₀ :=
  h.self_of_nhds.ne_zero.elim fun i a ↦ have ⟨u, _, s, V⟩ := hN.exists_affine_chart i
  have E := (((hQ.1 hp).1.apply_nhds i).eventually_ne a).and h
  of_affine u (E.mono (by aesop)) (s.forall.2 fun F ↦ (hQ.1 hp).2 (.aeval_mvPolynomial (proj ·
  |>.analyticAt _ |>.div ((proj i).analyticAt _) a) (F.map (preimage b).1)) (E.mono (by aesop)))
```

## `of_jointly_mono`

> Let W be proper over R with finitely many jointly monomorphic maps π_l to projective
> R-schemes, and φ a family of complex points over one point b. If each π_l∘φ pulls regular
> functions into the germ class Q at w₀, so does φ.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 161)**

```lean
lemma of_jointly_mono {W : Over (Spec R)} [p : IsProper W.hom] {Z : ι → _} (π : ∀ l, W ⟶ Z l) [e :
  ∀ l, HasProjEmbedding (Z l).hom] (H : ∀ {T} {x y : T ⟶ W}, (∀ l, x ≫ π l = y ≫ π l) → x =
  y) {φ b} (h : ∀ l, HasGermAt Q (φ · ≫ (π l).left) w₀) (o : ∀ w, φ w ≫ W.hom =
  b := by intro; apply Over.w) : HasGermAt Q φ w₀ := by
  choose ν N _ hN using ((hasProjEmbedding_iff _).1 <| e ·)
  choose p hp k using (h · |>.exists_isHomogCoords (hN _).1)
  exact of_isHomogCoords (isProjEmbedding_pi π hN H) (fun i ↦ (hQ.1 (hp · (i _))).2
    (g := (∏ l, · l)) (ContDiffAt.analyticAt (by fun_prop)) .rfl) (.mono (.all k) (by
    simp_all [landsIn_iInf, Finset.prod_eq_zero_iff])) o
```

## `lift`

**Lemma**

For any parameter $A$, $N$, parameter of type $\mathord{@}\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \iota, N, \mathord{\text{A.hom}}\right)$ $e$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{ComplexPoint}}\left(A\right)$ $\varphi$, $\psi$, parameter of type $\mathord{\text{HasGermAt}}\left(Q, \left(\varphi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right), \mathord{\text{w₀}}\right)$ $h$, parameter of type $\mathord{\text{HasGermAt}}\left(Q, \left(\psi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right), \mathord{\text{w₀}}\right)$ $h'$, $\mathord{\text{HasGermAt}}\left(Q, w \mapsto \mathord{\text{CartesianMonoidalCategory.lift}}\left(\varphi\left(w\right), \psi\left(w\right)\right).\mathord{\text{left}}, \mathord{\text{w₀}}\right)$ holds.

$$
\begin{gathered}
\forall\, A, N,\; e : \mathord{@}\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \iota, N, \mathord{\text{A.hom}}\right),\; \varphi, \psi : \mathord{\text{\_}} \to \mathord{\text{ComplexPoint}}\left(A\right),\; h : \mathord{\text{HasGermAt}}\left(Q, \left(\varphi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right), \mathord{\text{w₀}}\right),\; h' : \mathord{\text{HasGermAt}}\left(Q, \left(\psi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.left}}\right), \mathord{\text{w₀}}\right), \\
\mathord{\text{HasGermAt}}\left(Q, w \mapsto \mathord{\text{CartesianMonoidalCategory.lift}}\left(\varphi\left(w\right), \psi\left(w\right)\right).\mathord{\text{left}}, \mathord{\text{w₀}}\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma lift {A N} (e : @IsProjEmbedding _ _ ι N A.hom) {φ ψ : _ → ComplexPoint A} (h :
  HasGermAt Q (φ · |>.left) w₀) (h' : HasGermAt Q (ψ · |>.left) w₀) : HasGermAt Q
  (fun w ↦ (CartesianMonoidalCategory.lift (φ w) (ψ w)).left) w₀
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{GermClass}}\left(\left(\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\cdot}, \mathord{\text{w₀}}\right)\right), \mathord{\text{w₀}}\right)$.

$$
\mathord{\text{GermClass}}\left(\left(\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\cdot}, \mathord{\text{w₀}}\right)\right), \mathord{\text{w₀}}\right)
$$

**Lean declaration (line 181)**

```lean
instance : GermClass (AnalyticAt ℂ · w₀) w₀
```

## `unique`

**Lemma**

if $\mathord{\text{IsJet}}\left(\varphi, \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \mathord{\text{τ'}}\right)$ holds, then $\tau$ equals $\mathord{\text{τ'}}$.

$$
\begin{gathered}
\mathord{\text{IsJet}}\left(\varphi, \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \mathord{\text{τ'}}\right)\;\Longrightarrow \\
\tau = \mathord{\text{τ'}}
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma unique : IsJet φ w₀ ℓ τ' → τ = τ'
```

## `comp_hom`

**Lemma**

For any parameter of type $X \longrightarrow Y$ $p$, $\mathord{\text{IsJet}}\left(\left(\varphi\left(\mathord{\cdot}\right) \gg p\right), \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \tau \gg p\right)$ holds.

$$
\begin{gathered}
\forall\, p : X \longrightarrow Y, \\
\mathord{\text{IsJet}}\left(\left(\varphi\left(\mathord{\cdot}\right) \gg p\right), \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \tau \gg p\right)
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma comp_hom (p : X ⟶ Y) : IsJet (φ · ≫ p) w₀ ℓ (τ ≫ p)
```

## `congr`

**Lemma**

assuming $\varphi$ equals $\mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(\mathord{\text{w₀}}\right)\right]\left(\psi\right)$ (denoted by $e$), $\mathord{\text{IsJet}}\left(\psi, \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \tau\right)$ holds.

$$
\begin{gathered}
\forall\, e : \varphi = \mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(\mathord{\text{w₀}}\right)\right]\left(\psi\right), \\
\mathord{\text{IsJet}}\left(\psi, \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \tau\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma congr (e : φ =ᶠ[𝓝 w₀] ψ) : IsJet ψ w₀ ℓ τ
```

## `fst_comp`

**Lemma**

$\mathord{\text{specMap}}\left(\mathord{\text{fstHom}}\left(\mathbb{C}, \mathbb{C}, M\right).1\right) \gg \tau$ equals $\varphi\left(\mathord{\text{w₀}}\right)$.

$$
\mathord{\text{specMap}}\left(\mathord{\text{fstHom}}\left(\mathbb{C}, \mathbb{C}, M\right).1\right) \gg \tau = \varphi\left(\mathord{\text{w₀}}\right)
$$

**Lean declaration (line 197)**

```lean
lemma fst_comp : specMap (fstHom ℂ ℂ M).1 ≫ τ =
  φ w₀
```

## `comp_base_eq`

**Lemma**

assuming For any parameter $w$, $\varphi\left(w\right) \gg s$ equals $b$ (denoted by $e$), $\tau \gg s$ equals $\mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \gg b$.

$$
\begin{gathered}
\forall\, e : \forall\, w,\quad \varphi\left(w\right) \gg s = b, \\
\tau \gg s = \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \gg b
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma comp_base_eq (e : ∀ w, φ w ≫ s = b) : τ ≫ s = specMap (algebraMap ..) ≫ b
```

## `HolomorphicAt.comp`

**Lemma**

For any parameter of type $\mathord{\text{HolomorphicAt}}\left(\varphi, g\left(\mathord{\text{v₀}}\right)\right)$ $h$, parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, \mathord{\text{v₀}}\right)$ $\mathord{\text{hg}}$, $\mathord{\text{HolomorphicAt}}\left(\left(\varphi \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right), \mathord{\text{v₀}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HolomorphicAt}}\left(\varphi, g\left(\mathord{\text{v₀}}\right)\right),\; \mathord{\text{hg}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, \mathord{\text{v₀}}\right), \\
\mathord{\text{HolomorphicAt}}\left(\left(\varphi \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right), \mathord{\text{v₀}}\right)
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma HolomorphicAt.comp (h : HolomorphicAt φ (g v₀)) (hg : AnalyticAt ℂ g v₀) :
  HolomorphicAt (φ <| g ·) v₀
```

## `HolomorphicAt.exists_isJet`

> A family φ of complex points holomorphic at w₀ has a first-order jet τ at w₀ read through ℓ,
> for every ℂ-linear map ℓ from the continuous dual of the parameter space P to M.

**Lemma**

For any parameter of type $\mathord{\text{HolomorphicAt}}\left(\varphi, \mathord{\text{w₀}}\right)$ $h$, parameter $\mathord{\text{ℓ}}$, There exists parameter $\tau$ such that $\mathord{\text{IsJet}}\left(\left(M := M\right), \varphi, \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \tau\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HolomorphicAt}}\left(\varphi, \mathord{\text{w₀}}\right),\; \mathord{\text{ℓ}}, \\
\exists\, \tau,\quad \mathord{\text{IsJet}}\left(\left(M := M\right), \varphi, \mathord{\text{w₀}}, \mathord{\text{ℓ}}, \tau\right)
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma HolomorphicAt.exists_isJet (h : HolomorphicAt φ w₀) ℓ : ∃ τ, IsJet (M := M) φ w₀ ℓ τ
```

## `isJet_comp_iff`

**Lemma**

For any parameter of type $\mathord{\text{HasFDerivAt}}\left(\left(\mathord{\text{𝕜}} := \mathbb{C}\right), g, g', \mathord{\text{v₀}}\right)$ $\mathord{\text{hg}}$, parameter of type $\mathord{\text{HolomorphicAt}}\left(\varphi, g\left(\mathord{\text{v₀}}\right)\right)$ $h$, $\mathord{\text{IsJet}}\left(\left(\varphi \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right), \mathord{\text{v₀}}, \mathord{\text{.applyₗ}}\left(v\right), \tau\right)$ holds if and only if $\mathord{\text{IsJet}}\left(\varphi, g\left(\mathord{\text{v₀}}\right), \mathord{\text{.applyₗ}}\left(g'\left(v\right)\right), \tau\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \mathord{\text{HasFDerivAt}}\left(\left(\mathord{\text{𝕜}} := \mathbb{C}\right), g, g', \mathord{\text{v₀}}\right),\; h : \mathord{\text{HolomorphicAt}}\left(\varphi, g\left(\mathord{\text{v₀}}\right)\right), \\
\mathord{\text{IsJet}}\left(\left(\varphi \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right), \mathord{\text{v₀}}, \mathord{\text{.applyₗ}}\left(v\right), \tau\right) \iff \mathord{\text{IsJet}}\left(\varphi, g\left(\mathord{\text{v₀}}\right), \mathord{\text{.applyₗ}}\left(g'\left(v\right)\right), \tau\right)
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
lemma isJet_comp_iff (hg : HasFDerivAt (𝕜 := ℂ) g g' v₀) (h : HolomorphicAt φ (g v₀)) :
  IsJet (φ <| g ·) v₀ (.applyₗ v) τ ↔ IsJet φ (g v₀) (.applyₗ (g' v)) τ
```

## `isFirstOrderConst_iff`

**Lemma**

$\mathord{\text{IsFirstOrderConst}}\left(\varphi, \mathord{\text{w₀}}, v\right)$ holds if and only if (For any parameter $U$, $s$, if $\mathord{\text{LandsIn}}\left(\varphi\left(\mathord{\text{w₀}}\right), U\right)$ holds, then $\mathord{\text{fderiv}}\left(\mathbb{C}, \left(\mathord{@}\mathord{\text{PointFn.ofSection}}\left(X, U, s, \mathord{\text{\_}}\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right), \mathord{\text{w₀}}, v\right)$ equals $0$).

$$
\mathord{\text{IsFirstOrderConst}}\left(\varphi, \mathord{\text{w₀}}, v\right) \iff \left(\forall\, U, s,\quad \mathord{\text{LandsIn}}\left(\varphi\left(\mathord{\text{w₀}}\right), U\right) \Longrightarrow \mathord{\text{fderiv}}\left(\mathbb{C}, \left(\mathord{@}\mathord{\text{PointFn.ofSection}}\left(X, U, s, \mathord{\text{\_}}\right) \mathbin{<\!|} \varphi\left(\mathord{\cdot}\right)\right), \mathord{\text{w₀}}, v\right) = 0\right)
$$

**Lean declaration (line 227)**

```lean
lemma isFirstOrderConst_iff : IsFirstOrderConst φ w₀ v ↔ ∀ U s, LandsIn (φ w₀) U →
  fderiv ℂ (@PointFn.ofSection X U s _ <| φ ·) w₀ v = 0
```

## `Uniformisation.immersive_of_isPullback`

**Lemma**

For any parameter $p$, $c$, parameter of type $\mathord{\text{IsPullback}}\left(p, \mathord{\text{A.hom}}, s, c\right)$ $H$, parameter $z$, $\mathord{\text{IsHolImmersionAt}}\left(\left(\mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, \mathord{\cdot}\right) \gg p\right), z\right)$ holds.

$$
\begin{gathered}
\forall\, p, c,\; H : \mathord{\text{IsPullback}}\left(p, \mathord{\text{A.hom}}, s, c\right),\; z, \\
\mathord{\text{IsHolImmersionAt}}\left(\left(\mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, \mathord{\cdot}\right) \gg p\right), z\right)
\end{gathered}
$$

**Lean declaration (line 232)**

```lean
lemma Uniformisation.immersive_of_isPullback {p c} (H : IsPullback p A.hom s c) z :
  IsHolImmersionAt (atGeneric u.expMap · ≫ p) z
```

## `HolomorphicAt.isFirstOrderConst_of_nsmul`

> Let 𝒜 be a commutative group scheme over X, smooth of relative dimension d, φ a family of
> complex points of 𝒜 holomorphic at w₀, and n ≠ 0. If nφ is constant to first order in the
> direction v, so is φ.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 240)**

```lean
lemma HolomorphicAt.isFirstOrderConst_of_nsmul {𝒜 : Over X} [AddObj 𝒜] {φ d n} (h :
  HolomorphicAt φ w₀) (hd : SmoothOfRelativeDimension d 𝒜.hom) (hn : n ≠ 0) (k : IsFirstOrderConst
  (φ · ≫ (n • 𝟙 𝒜).left) w₀ v) : IsFirstOrderConst φ w₀ v := (h.exists_isJet _).elim fun τ t ↦
  (by simpa using! (congr($(sub_eq_zero.1 ((IsInfinitesimal.nsmul_injective_and_eq_zero (y :=
  homMk _ ((t.comp_hom _).unique (by simpa using k.comp_hom 𝒜.hom)) ≫ 𝟙 _ - homMk _ ≫ 𝟙 _)
  (by erw [IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]; ext; exact t.fst_comp.trans (by simp))
  hd (𝟙 _) n).1 (by simpa [isUnit_iff_isUnit_fst]) (by
            simp_rw [smul_sub, sub_eq_zero, ← comp_nsmul]
            ext; exact (t.comp_hom _).unique k))).1)) : τ = _).subst t
```

## `Uniformisation.hasSignature_iff`

> Let O act on A = V/L by linear F_a on V and by matrices m_a in dim V coordinates at 0. Some
> ρ-eigenline of m contains the image of m_b − ρ(c) iff some ρ-eigenline of F contains that of
> F_b − ρ(c).

**Lemma**

For any parameter $O$, $g$, parameter of type $O \to V \mathbin{\text{→L}_{\mathbb{C}}} V$ $F$, parameter $\mathord{\text{𝒜}}$, parameter $s$, $U$, $z$, $m$, $p$, parameter of type $\mathord{\text{IsLieChart}}\left(\left(\iota := \mathord{\text{Fin}}\left(g\right)\right), \mathord{\text{𝒜}}, s, U, z, m\right)$ $J$, parameter of type $\mathord{@}\mathord{\text{IsGroupBaseChange}}\left(S, \mathord{\text{\_}}, s, \mathord{\text{𝒜}}, \mathord{\text{\_}}, O, \mathord{\text{\_}}, \mathord{\text{\_}}, A, \mathord{\text{\_}}, \mathord{\text{\_}}, p\right)$ $h$, parameter $\rho$, $b$, $c$, assuming $O$ is a commutative ring and an instance of $\mathord{\text{ModuleObj}}\left(O, A\right)$ is available and For any parameter $a$, $w$, $\mathord{\text{u.expMap}}\left(F\left(a, w\right)\right)$ equals $a \cdot \mathord{\text{u.expMap}}\left(w\right)$ (denoted by $\mathord{\text{hF}}$) and an instance of $\mathord{\text{AddObj}}\left(\mathord{\text{𝒜}}\right)$ is available and an instance of $\mathord{\text{ModuleObj}}\left(O, \mathord{\text{𝒜}}\right)$ is available and $\mathord{\text{Module.finrank}}\left(\mathbb{C}, V\right)$ equals $g$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{HasSignature}}\left(\rho, b, c, m\right)$ holds if and only if (There exists parameter $Y$ such that $Y$ does not equal $0$ and ((For any parameter $a$, $F\left(a, Y\right)$ equals $\rho\left(a\right) \cdot Y$) and (There exists parameter of type $V \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $\xi$ such that For any parameter $w$, $F\left(b, w\right) - \rho\left(c\right) \cdot w$ equals $\xi\left(w\right) \cdot Y$))).

$$
\begin{gathered}
\forall\, O, g,\; \left[\mathord{\text{CommRing}}\left(O\right)\right],\; \left[\mathord{\text{ModuleObj}}\left(O, A\right)\right],\; F : O \to V \mathbin{\text{→L}_{\mathbb{C}}} V,\; \mathord{\text{hF}} : \forall\, a, w,\quad \mathord{\text{u.expMap}}\left(F\left(a, w\right)\right) = a \cdot \mathord{\text{u.expMap}}\left(w\right),\; \mathord{\text{𝒜}},\; \left[\mathord{\text{AddObj}}\left(\mathord{\text{𝒜}}\right)\right],\; \left[\mathord{\text{ModuleObj}}\left(O, \mathord{\text{𝒜}}\right)\right],\; s, U, z, m, p,\; J : \mathord{\text{IsLieChart}}\left(\left(\iota := \mathord{\text{Fin}}\left(g\right)\right), \mathord{\text{𝒜}}, s, U, z, m\right),\; h : \mathord{@}\mathord{\text{IsGroupBaseChange}}\left(S, \mathord{\text{\_}}, s, \mathord{\text{𝒜}}, \mathord{\text{\_}}, O, \mathord{\text{\_}}, \mathord{\text{\_}}, A, \mathord{\text{\_}}, \mathord{\text{\_}}, p\right),\; \mathord{\text{hd}} : \mathord{\text{Module.finrank}}\left(\mathbb{C}, V\right) = g,\; \rho, b, c, \\
\mathord{\text{HasSignature}}\left(\rho, b, c, m\right) \iff \left(\exists\, Y,\quad Y \ne 0 \land \left(\forall\, a,\quad F\left(a, Y\right) = \rho\left(a\right) \cdot Y\right) \land \left(\exists\, \xi : V \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C},\quad \forall\, w,\quad F\left(b, w\right) - \rho\left(c\right) \cdot w = \xi\left(w\right) \cdot Y\right)\right)
\end{gathered}
$$

**Lean declaration (line 253)**

```lean
lemma Uniformisation.hasSignature_iff {O g} [CommRing O] [ModuleObj O A] {F : O → V →L[ℂ] V} (hF :
  ∀ a w, u.expMap (F a w) = a • u.expMap w) {𝒜} [AddObj 𝒜] [ModuleObj O 𝒜] {s U z m p} (J :
  IsLieChart (ι := Fin g) 𝒜 s U z m) (h : @IsGroupBaseChange S
  _ s 𝒜 _ O _ _ A _ _ p) (hd : Module.finrank ℂ V = g) {ρ b c} : HasSignature ρ b c m ↔ ∃ Y ≠ 0,
  (∀ a, F a Y = ρ a • Y) ∧ ∃ ξ : V →ₗ[ℂ] ℂ, ∀ w, F b w - ρ c • w = ξ w • Y
```

## Lean context

```lean
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory PointFn

attribute [instance 100] ValuativeArc.toAlgebra

open ValuativeArc Over OverMorphism UniversallyClosed CartesianMonoidalCategory

variable {O} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

variable (A) [AddObj A] {X ι P T M} [FinComplexSpace.{0} P] (V) [FinComplexSpace.{0} V]
  [AddCommGroup M] [Module ℂ M]
  [Module ℂᵐᵒᵖ M] [IsCentralScalar ℂ M] (L) (φ : P → (Spec ⟨ℂ⟩ ⟶ X)) (w₀)

attribute [instance] Uniformisation.isZLattice

attribute [simp, grind =] Uniformisation.eq_zero_iff

open Limits Filter Topology CommRingCat TrivSqZeroExt Spec LineBundle ContinuousLinearMap Fint
  Matrix

variable {X : _} {Y S} {ι P T : _} {U Q} [FinComplexSpace P] {N :
  LineBundle X ι} [TopologicalSpace T] {s : X ⟶ S} {φ ψ : _ → (_ ⟶ X)} {w₀ : T}

attribute [local simp] IsHomogCoords landsIn_basicOpen algebraMap_eq_inl TrivSqZeroExt.ext_iff
  fderiv_fun_mul Hom.zero_def LandsIn.comp funext_iff IsJet

namespace HasGermAt

variable [hQ : GermClass Q w₀] [Finite ι] {R} {p : T → ι → _}

end HasGermAt

variable {w₀ : P} {V M A : _} [FinComplexSpace V] [AddObj A] (u : Uniformisation (O := ℂ) A V)
  [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M] [IsCentralScalar ℂ M] {ℓ τ τ' v₀ b v g'} {g : V → P}

namespace IsJet

variable (h : IsJet (M := M) φ w₀ ℓ τ)

include h

end IsJet

attribute [local simp ←] map_comp_assoc ofHom_comp
```
