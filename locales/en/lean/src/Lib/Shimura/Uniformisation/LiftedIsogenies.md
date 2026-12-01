# Mathematical notes on `LiftedIsogenies.lean`

Source file `src/Lib/Shimura/Uniformisation/LiftedIsogenies.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> Part of: Deformations of the PEL object have at most n-1 parameters (known result; see
> Lib.Shimura.Deformation.TangentBound).
> 
> This file: Every full complex PEL abelian variety is uniformised by a frame and reflection.
> Polarisation kernel has no p-part; maps respecting level and pairing are identity. Lifts of
> multiplications are isogenies that keep the pairing; division of lifts.

## `exists_torusModel`

> Complex uniformisation: a complex object x with structure map Φ_{v₀} and full structure e is
> modelled by a polarised period map to some ℂ^d, on some (g, ℓ) with ℓ a reflection, so that
> the full structure of the model has the torsion points of e.
> 
> Known result: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class
> number.

**Lemma**

For any parameter $\tau$, parameter of type $\mathord{\text{ThetaFamily}}\left(D, Z, \tau\right)$ $X$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right)$ $x$, parameter of type $\mathord{\text{x.FullStructure}}$ $e$, assuming For any parameter $c$, $\mathord{\text{x.baseHom}}\left(c\right)$ equals $\Phi\left(\mathord{\text{v₀}}, \mathord{\text{c.val}}\right)$ (denoted by $b$), There exists parameter $g$, $\mathord{\text{ℓ}}$, $d$ such that There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, \mathord{\text{Fin}}\left(d\right) \to \mathbb{C}\right)$ $Y$, parameter of type $\mathord{\text{x.TorusModel}}\left(Y\right)$ $m$ such that $\mathord{\text{m.fullStructure.torsionPoint}}$ equals $\mathord{\text{e.torsionPoint}}$ and $\mathord{\text{IsReflection}}\left(\mathord{\text{ℓ}}\right)$ holds.

$$
\begin{gathered}
\forall\, \tau,\; X : \mathord{\text{ThetaFamily}}\left(D, Z, \tau\right),\; x : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right),\; e : \mathord{\text{x.FullStructure}},\; b : \forall\, c,\quad \mathord{\text{x.baseHom}}\left(c\right) = \Phi\left(\mathord{\text{v₀}}, \mathord{\text{c.val}}\right), \\
\exists\, g, \mathord{\text{ℓ}}, d,\quad \exists\, \mathord{\text{ᵉ}},\;Y : \mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, \mathord{\text{Fin}}\left(d\right) \to \mathbb{C}\right),\;m : \mathord{\text{x.TorusModel}}\left(Y\right),\quad \mathord{\text{m.fullStructure.torsionPoint}} = \mathord{\text{e.torsionPoint}} \land \mathord{\text{IsReflection}}\left(\mathord{\text{ℓ}}\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma exists_torusModel {τ} {X : ThetaFamily D Z τ} {x : ThetaObject X _} (e : x.FullStructure) (b :
  ∀ c, x.baseHom c = Φ v₀ c.val) : ∃ g ℓ d, ∃ᵉ (Y : PeriodMap D g ℓ (Fin d → ℂ)) (m :
  x.TorusModel Y), m.fullStructure.torsionPoint = e.torsionPoint ∧ IsReflection ℓ
```

## `ThetaObject.IsRigid.eq_zero_of_pairing_eq_zero`

> Rigidity: let x be rigid over a field of characteristic l, w a pull-back of x, y a point of
> w over a noetherian local ring. If ⟨y, ·⟩ = 0 over all bases and l^m kills y on some
> non-zero ring, then y = 0.

**Lemma**

For any parameter of type $\mathord{\text{x.IsRigid}}$ $\mathord{\text{hx}}$, parameter $l$, parameter $S$, $b$, parameter of type $\mathord{\text{ThetaObject}}\left(X, S\right)$ $w$, parameter of type $\mathord{\text{w.IsPullbackAlong}}\left(b, x\right)$ $\mathord{\text{hb}}$, parameter of type $\mathord{\text{Spec}}\left(\left\langle B \right\rangle\right) \longrightarrow \mathord{\text{\_}}$ $t$, parameter of type $\mathord{\text{.mk}}\left(t\right) \longrightarrow \mathord{\text{w.groupScheme}}$ $y$, parameter $m$, parameter $C$, parameter of type $\mathord{\text{Spec}}\left(C\right) \longrightarrow \mathord{\text{\_}}$ $a$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and an instance of $\mathord{\text{CharP}}\left(k, l\right)$ is available and an instance of $\mathord{\text{Nontrivial}}\left(C\right)$ is available and $l^{m} \cdot \left(\mathord{\text{homMk}}\left(a\right) : \mathord{\text{.mk}}\left(a \gg t\right) \longrightarrow \mathord{\text{\_}}\right) \gg y$ equals $0$ (denoted by $\mathord{\text{hm}}$) and For any parameter $T$, parameter $a$, $z$, $\mathord{\text{w.lineBundle.picClass.pairing}}\left(\left(T := T\right), a \gg y, z\right)$ equals $0$ (denoted by $h$), $y$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : \mathord{\text{x.IsRigid}},\; l,\; \left[\mathord{\text{hl}} : \mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \left[\mathord{\text{CharP}}\left(k, l\right)\right],\; S, b,\; w : \mathord{\text{ThetaObject}}\left(X, S\right),\; \mathord{\text{hb}} : \mathord{\text{w.IsPullbackAlong}}\left(b, x\right),\; t : \mathord{\text{Spec}}\left(\left\langle B \right\rangle\right) \longrightarrow \mathord{\text{\_}},\; y : \mathord{\text{.mk}}\left(t\right) \longrightarrow \mathord{\text{w.groupScheme}},\; m,\; C,\; a : \mathord{\text{Spec}}\left(C\right) \longrightarrow \mathord{\text{\_}},\; \left[\mathord{\text{Nontrivial}}\left(C\right)\right],\; \mathord{\text{hm}} : l^{m} \cdot \left(\mathord{\text{homMk}}\left(a\right) : \mathord{\text{.mk}}\left(a \gg t\right) \longrightarrow \mathord{\text{\_}}\right) \gg y = 0,\; h : \forall\, T,\;a, z,\quad \mathord{\text{w.lineBundle.picClass.pairing}}\left(\left(T := T\right), a \gg y, z\right) = 0, \\
y = 0
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma ThetaObject.IsRigid.eq_zero_of_pairing_eq_zero (hx : x.IsRigid) {l} [hl : Fact l.Prime] [CharP
  k l] {S b} {w : ThetaObject X S} (hb : w.IsPullbackAlong b x) {t : Spec ⟨B⟩ ⟶ _} (y : .mk t ⟶
  w.groupScheme) m {C} (a : Spec C ⟶ _) [Nontrivial C] (hm : l ^ m • (homMk a : .mk (a ≫ t) ⟶ _) ≫
  y = 0) (h : ∀ ⦃T⦄ a z, w.lineBundle.picClass.pairing (T := T) (a ≫ y) z = 0) : y = 0
```

## `ThetaObject.IsRigid.eq_of_hom`

> Rigidity: over a local noetherian ring, let x₁ be a pull-back of a rigid object and j: x₁ →
> x₂ an O_E-linear homomorphism respecting structure maps from O_E, pairing and level points.
> Then x₁ and x₂ have the same point of the base, and j commutes with the projections to the
> family.

**Lemma**

For any parameter of type $\mathord{\text{x.IsRigid}}$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{Spec}}\left(\left\langle B \right\rangle\right)\right)$ $\mathord{\text{x₁}}$, $\mathord{\text{x₂}}$, parameter $b$, parameter of type $\mathord{\text{x₁.IsPullbackAlong}}\left(b, x\right)$ $\mathord{\text{hb}}$, parameter $j$, assuming $\mathord{\text{x₁.baseHom}}$ equals $\mathord{\text{x₂.baseHom}}$ (denoted by $\mathord{\text{hρ}}$) and an instance of $\mathord{\text{IsLinear}}\left(j\right)$ is available and For any parameter $T$, parameter $y$, $z$, $\mathord{\text{x₁.lineBundle.picClass.pairing}}\left(\left(T := T\right), y, z\right)$ equals $\mathord{\text{x₂.lineBundle.picClass.pairing}}\left(y \gg j, z \gg j\right)$ (denoted by $\mathord{\text{hN}}$) and For any parameter $l$, $\mathord{\text{x₁.levelPoints}}\left(l\right) \gg j$ equals $\mathord{\text{x₂.levelPoints}}\left(l\right)$ (denoted by $\mathord{\text{hη}}$), $\mathord{\text{x₁}}$ equals $\mathord{\text{x₂}}$ and $\mathord{\text{j.left}} \gg \mathord{\text{x₂.toFamily.left}}$ equals $\mathord{\text{x₁.toFamily.left}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : \mathord{\text{x.IsRigid}},\; \mathord{\text{x₁}}, \mathord{\text{x₂}} : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{Spec}}\left(\left\langle B \right\rangle\right)\right),\; b,\; \mathord{\text{hb}} : \mathord{\text{x₁.IsPullbackAlong}}\left(b, x\right),\; \mathord{\text{hρ}} : \mathord{\text{x₁.baseHom}} = \mathord{\text{x₂.baseHom}},\; j,\; \left[\mathord{\text{hl}} : \mathord{\text{IsLinear}}\left(j\right)\right],\; \mathord{\text{hN}} : \forall\, T,\;y, z,\quad \mathord{\text{x₁.lineBundle.picClass.pairing}}\left(\left(T := T\right), y, z\right) = \mathord{\text{x₂.lineBundle.picClass.pairing}}\left(y \gg j, z \gg j\right),\; \mathord{\text{hη}} : \forall\, l,\quad \mathord{\text{x₁.levelPoints}}\left(l\right) \gg j = \mathord{\text{x₂.levelPoints}}\left(l\right), \\
\mathord{\text{x₁}} = \mathord{\text{x₂}} \land \mathord{\text{j.left}} \gg \mathord{\text{x₂.toFamily.left}} = \mathord{\text{x₁.toFamily.left}}
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma ThetaObject.IsRigid.eq_of_hom (hx : x.IsRigid) {x₁ x₂ : ThetaObject X (Spec ⟨B⟩)} {b} (hb :
  x₁.IsPullbackAlong b x) (hρ : x₁.baseHom = x₂.baseHom) j [hl : IsLinear j] (hN : ∀ ⦃T⦄ y z,
  x₁.lineBundle.picClass.pairing (T := T) y z = x₂.lineBundle.picClass.pairing (y ≫ j)
  (z ≫ j)) (hη : ∀ l, x₁.levelPoints l ≫ j = x₂.levelPoints l) : x₁ = x₂ ∧
  j.left ≫ x₂.toFamily.left = x₁.toFamily.left
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(k, k\left[\varepsilon\right]\right)$.

$$
\mathord{\text{Module.Finite}}\left(k, k\left[\varepsilon\right]\right)
$$

**Lean declaration (line 157)**

```lean
instance : Module.Finite k k[ε]
```

## `isLinear_and_pairing_eq_of_reduction`

> Let x, x' deform x₀ over k[ε], char k prime, and let the homomorphism f: A_x → A_x' reduce
> to a ∈ O_E. Then f is O_E-linear; fy = 0 implies ay ≡ 0 mod ε; and ⟨fy, fz⟩' = ⟨ay, az⟩ if
> A_x is a base change of A_x₀.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 164)**

```lean
lemma isLinear_and_pairing_eq_of_reduction : IsLinear f ∧ (∀ {T} y, y ≫ f = 0 → AgreeModEps hq hq T
  (a • y) 0) ∧ ∀ {s}, x.IsPullbackAlong s x₀ → ∀ ⦃T⦄ (y z : T ⟶ _), x'.lineBundle.picClass.pairing
  (y ≫ f) (z ≫ f) = x.lineBundle.picClass.pairing (y ≫ (a • 𝟙 _)) (z ≫ (a • 𝟙 _)) := by
  have F {T} : ∀ v, v ≫ f = hq'.isGroupBaseChange.pointEquiv (T :=
    T) (hq.isGroupBaseChange.pointEquiv.symm (a • v)) ∧ x'.lineBundle.picClass.atPoint (v ≫ f) =
    x.lineBundle.picClass.atPoint (a • v) := (reindex_equiv hq.isGroupBaseChange.pointEquiv).1.2
    (by simp; simp [IsGroupBaseChange.pointEquiv_apply, ← (IsPullbackAlong.isGroupBaseChange
    _).2.2, Pic.atPoint, ← IsPullbackAlong.lineBundle_eq_pull, *])
  cases by exact_mod_cast x.finite_flat_surjective_smul (a := ringChar k) NeZero.out
  use ⟨fun c ↦ (epi_of_epi_left (ringChar k • 𝟙 _)).1 _ _ (sub_eq_zero.1 (by simpa
    [← smul_sub] using (AgreeModEps.ringChar_smul_and_smul_eq_zero hq' (by simp [AgreeModEps,
    ← assoc, F, smul_comm c])).1))⟩, fun _ h _ _ t ↦ by simpa [← assoc, F, -map_smul] using t ≫= h,
    (pairing_eq_of_fpqc_cover ·.isGroupBaseChange.1 (ringChar k • 𝟙 _) f f _ _ fun T y z ↦ ?_)
  let X := CategoryTheory.Over.mk (T.hom ≫ (specOver k _).hom)
  have U {x : ThetaObject Y _} y : _ • x.lineBundle.picClass.atPoint y =
    x.lineBundle.picClass.atPoint ((homMk _ (by
    rw [absFrobenius_comm 1 X (specOver ..), ← Category.id_comp (absFrobenius ..),
      comp_absFrobenius]
    simpa [X] using _ ≫= Spec.homEquiv.injective (by aesop (add simp CharP.cast_eq_zero))) :
    CategoryTheory.Over.map (sqZeroReduction k k) (CategoryTheory.Over.mk
    (X.hom ≫ specMap (frobPow (natCast_eq_zero_of_over_charP (𝟙 _)) 1))) ⟶ T) ≫ y) :=
    picClass_pull_absFrobenius 1 X (x.isProjEmbedding.1.pull _)
  simp_all [(ThetaObject.hasClassLaws _).1.pairing_nsmul_left]
  simp [Pic.pairing, smul_sub, U, ← AddMonObj.add_comp, ← assoc, (F _).2]
```

## `exists_lift_of_kills_ker`

> Division of lifts. Let f: A_x → A_x' and F: A_x → A_x₁ be homomorphisms of deformations over
> k[ε] reducing to a ≠ 0 and ca. If F kills all points over finite local k[ε]-algebras killed
> by f and a², some homomorphism A_x' → A_x₁ reduces to c.

**Lemma**

For any parameter $\mathord{\text{x₁}}$, parameter of type $\mathord{\text{IsPullbackAlong}}\left(\mathord{\text{\_}}, \mathord{\text{x₀}}, \mathord{\text{x₁}}\right)$ $\mathord{\text{hq₁}}$, parameter $F$, parameter $c$, assuming $a$ does not equal $0$ (denoted by $\mathord{\text{ha}}$) and an instance of $\mathord{\text{IsAdditive}}\left(F\right)$ is available and $\mathord{\text{hq.schemeMap}} \gg F$ equals $\left(c \cdot a\right) \cdot \mathord{\text{hq₁.schemeMap}}$ (denoted by $\mathord{\text{hF}}$) and For any parameter $S$, parameter of type $\mathord{\text{specOver}}\left(\mathord{\text{\_}}, S\right) \longrightarrow \mathord{\text{\_}}$ $y$, assuming $S$ is a commutative ring and an instance of $\mathord{\text{IsLocalRing}}\left(S\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(k\left[\varepsilon\right], S\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(k\left[\varepsilon\right], S\right)$ is available and an instance of $\mathord{\text{IsNoetherianRing}}\left(S\right)$ is available, if $y \gg f$ equals $0$ and $a \cdot a \cdot y$ equals $0$, then $y \gg F$ equals $0$ (denoted by $h$), There exists parameter $\mu$ such that $\mathord{\text{IsAdditive}}\left(\mu\right)$ holds and $\mathord{\text{hq'.schemeMap}} \gg \mu$ equals $c \cdot \mathord{\text{hq₁.schemeMap}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{ha}} : a \ne 0,\; \mathord{\text{x₁}},\; \mathord{\text{hq₁}} : \mathord{\text{IsPullbackAlong}}\left(\mathord{\text{\_}}, \mathord{\text{x₀}}, \mathord{\text{x₁}}\right),\; F,\; \left[\mathord{\text{IsAdditive}}\left(F\right)\right],\; c,\; \mathord{\text{hF}} : \mathord{\text{hq.schemeMap}} \gg F = \left(c \cdot a\right) \cdot \mathord{\text{hq₁.schemeMap}},\; h : \forall\, S,\;\left[\mathord{\text{CommRing}}\left(S\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(S\right)\right],\;\left[\mathord{\text{Algebra}}\left(k\left[\varepsilon\right], S\right)\right],\;\left[\mathord{\text{Module.Finite}}\left(k\left[\varepsilon\right], S\right)\right],\;\left[\mathord{\text{IsNoetherianRing}}\left(S\right)\right],\;y : \mathord{\text{specOver}}\left(\mathord{\text{\_}}, S\right) \longrightarrow \mathord{\text{\_}},\quad y \gg f = 0 \Longrightarrow a \cdot a \cdot y = 0 \Longrightarrow y \gg F = 0, \\
\exists\, \mu,\quad \mathord{\text{IsAdditive}}\left(\mu\right) \land \mathord{\text{hq'.schemeMap}} \gg \mu = c \cdot \mathord{\text{hq₁.schemeMap}}
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma exists_lift_of_kills_ker (ha : a ≠ 0) {x₁} (hq₁ : IsPullbackAlong _ x₀ x₁) F [IsAdditive F] c
  (hF : hq.schemeMap ≫ F = (c * a) • hq₁.schemeMap) (h : ∀ S [CommRing S] [IsLocalRing S]
  [Algebra k[ε] S] [Module.Finite k[ε] S] [IsNoetherianRing S] (y : specOver _ S ⟶ _), y ≫ f = 0 →
  a • a • y = 0 → y ≫ F = 0) : ∃ μ, IsAdditive μ ∧ hq'.schemeMap ≫ μ = c • hq₁.schemeMap
```

## Lean context

```lean
open Algebra ThetaObject AlgebraicGeometry CategoryTheory Complex Finset FourierTransform
  IsArtinianRing LinearMap Matrix NumberField OrzechProperty Category MorphismProperty
  CategoryTheory.Over NumberField.RingOfIntegers

variable {E k B : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z σ} {X : ThetaFamily D Z σ}
  {x : ThetaObject X (Spec ⟨k⟩)} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

attribute [-simp] map_smul in

open DualNumber

variable [IsAlgClosed k] {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x₀ : ThetaObject Y _} {x :
  ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))} {x'}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x} {hq' : IsPullbackAlong _ x₀ x'} (f)
  [IsAdditive f] {a : 𝓞 E} (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

include hf
```
