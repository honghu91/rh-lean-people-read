# Mathematical notes on `LocalCharacters.lean`

Source file `src/Lib/PadicHodge/Characters/LocalCharacters.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Known result: Characters with finite image on inertia are potentially crystalline of weight 0.
> This file treats only the potentially unramified case of the theorem on locally algebraic
> characters, with the jumps and the action of Weil elements. The period is a solution of Lang's
> equation for GL_1 in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad,
> Lifting global representations with local properties (preprint 2011), Appendix B; J.-P. Serre,
> Abelian l-adic representations (1968), III, Appendix.
> 
> This file: Local behaviour of l-adic avatars and of characters with finite inertia image.

## `JumpsRelAt.congr`

**Lemma**

For any parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, m\right)$ $r$, parameter $R$, $J$, $J'$, parameter of type $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ $\mathord{\text{hA}}$, parameter of type $\mathord{\text{JumpsRelAt}}\left(r, A, R, J\right)$ $h$, assuming For any parameter $\tau$, if $\mathord{\text{inducedPrime}}\left(\tau\right)$ equals $w$, then $J\left(\tau\right)$ equals $J'\left(\tau\right)$ (denoted by $h'$), $\mathord{\text{JumpsRelAt}}\left(r, A, R, J'\right)$ holds.

$$
\begin{gathered}
\forall\, r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, m\right),\; R, J, J',\; \mathord{\text{hA}} : \mathord{\text{IsPlaceOver}}\left(A, w\right),\; h : \mathord{\text{JumpsRelAt}}\left(r, A, R, J\right),\; h' : \forall\, \tau,\quad \mathord{\text{inducedPrime}}\left(\tau\right) = w \Longrightarrow J\left(\tau\right) = J'\left(\tau\right), \\
\mathord{\text{JumpsRelAt}}\left(r, A, R, J'\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma JumpsRelAt.congr {r : GalRep ℓ E m} {R J J'} (hA : IsPlaceOver A w) (h : JumpsRelAt r A R J)
    (h' : ∀ τ, inducedPrime τ = w → J τ = J' τ) : JumpsRelAt r A R J'
```

## `isFiniteTypeAt_char`

> A continuous ℓ-adic character μ with finite image on inertia at A is of finite type at A
> (potentially crystalline above ℓ), has the single jump 0, and X − μ(s) kills every s.
> 
> Known result: Characters with finite image on inertia are potentially crystalline of weight 0.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 29)**

```lean
lemma isFiniteTypeAt_char [Unique m] (c : Continuous μ) (H :
  (μ '' inertiaGroup Gal(Ω/E) A).Finite) : let r := (scalar m).comp μ
  IsFiniteTypeAt r A ∧ HasJumpsAt r A (fun _ ↦ {0}) ∧ ∀ s, PolyKillsAt r A s (X - C (μ s).1) :=
  have I := ((H.sep (· ≠ 1)).isClosed.preimage c).compl_mem_nhds (by simp)
  have K [l : PadicPlaceEmbedding ..] := isPotCrys_of_unramified_char l.inducesPlace.2.1 (ν :=
    μ.domRestrict (decompGroup ..)) (c.comp continuous_subtype_val)
    (.mono (continuousAt_subtype_val I) (by aesop (add simp l.isWeilPair_zero_iff))) (by simp)
  ⟨⟨fun _ ↦ .mono I (by aesop), K.1⟩, by simp [JumpsRelAt, K, hasJumps_of_cyclotomicGp_zpow 0 _ _],
  fun _ ↦ ⟨by aesop, K.2.2 _ _⟩⟩
```

## `AvatarCompatAt`

> At each A over w the avatar of θ has finite type, jumps −n(ι⁻¹τ); each s of degree m ≤ 1 is
> Art(x), ord x = m, with X − ιθ_w(x) killing s.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 44)**

```lean
def AvatarCompatAt := ∀ ⦃A⦄, IsPlaceOver A w → let r := (scalar (Fin 1)).comp θ.avatar
  IsFiniteTypeAt r A ∧ HasJumpsAt r A ({-θ.1.2.toAdd ·}) ∧ ∀ s, ∀ m ≤ (1 : ℕ), ∀ h :
    IsFrob A (w.q ^ m) s⁻¹, ∃ x, Valued.v x.1 = .exp (-m) ∧ localArtin Gal(Ω/E) A w x =
    (⟨s, inv_mem h.1⟩ : decompGroup ..) ∧ PolyKillsAt r A s (X - C (ιℓ (θ.1.1 (locIdele w x))))
```

## `AlgHeckeChar.avatar_frob`

> If w ∤ ℓ and θ is unramified at w, the ℓ-adic avatar of θ at a geometric Frobenius at A over
> w equals ι of the value of θ at the local idele of the chosen uniformiser at w.

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 51)**

```lean
lemma AlgHeckeChar.avatar_frob (hA : IsPlaceOver A w) (l : ↑ℓ ∉ w.1) (u :
  CharUnramifiedAt θ.1.1 w) {s} (hs : IsFrob A w.q s⁻¹) : (avatar θ s).1 =
  ιℓ (heckeCoeff θ.1.1 ∅ w) := (hA.exists_localArtin_eq hs 1).elim fun z e ↦ by simp [e,
  u.apply_locIdele_eq_zpow z, heckeCoeff, θ.avatar_localArtin hA (.inl l) e.2]
```

## `AlgHeckeChar.eventually_avatar_frob`

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 56)**

```lean
lemma AlgHeckeChar.eventually_avatar_frob : ∀ᶠ y in mostFrobenii E, (avatar θ y.frob).1 =
  ιℓ (heckeCoeff θ.1.1 ∅ y.w) := eventually_mostFrobenii ((eventually_unramified _ θ.2.1).and
  (finite_natCast_mem ℓ).compl_mem_cofinite) fun y ⟨a, b⟩ ↦ θ.avatar_frob y.isPlaceOver b a y.isFrob
```

## `avatarCompatAt_of_type_eq_zero`

> Local-global compatibility `AvatarCompatAt` holds at A over w for the ℓ-adic avatar of an
> algebraic Hecke character θ of a totally complex E whose exponent n_σ vanishes for every σ
> with ισ inducing w.

**Lemma**

assuming For any parameter $\sigma$, if $\mathord{\text{inducedPrime}}\left(\sigma\right)$ equals $w$, then $\mathord{\text{θ.1.2.toAdd}}\left(\sigma\right)$ equals $0$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{AvatarCompatAt}}\left(w, \theta\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : \forall\, \sigma,\quad \mathord{\text{inducedPrime}}\left(\sigma\right) = w \Longrightarrow \mathord{\text{θ.1.2.toAdd}}\left(\sigma\right) = 0, \\
\mathord{\text{AvatarCompatAt}}\left(w, \theta\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma avatarCompatAt_of_type_eq_zero (hk : ∀ σ, inducedPrime σ = w → θ.1.2.toAdd σ = 0) :
  AvatarCompatAt w θ
```

## `AvatarCompatAt.sphericalClause_of_unramified`

> If `AvatarCompatAt` holds at w and θ is unramified at w, then at every A over w its ℓ-adic
> avatar is unramified (crystalline above ℓ), has jump −n(ι⁻¹τ) at τ, and X − ιθ_w(ϖ) kills
> every geometric Frobenius.

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 74)**

```lean
lemma AvatarCompatAt.sphericalClause_of_unramified {θ} (H : AvatarCompatAt w θ) (h :
  CharUnramifiedAt θ.1.1 w) : SphericalClause ((scalar (Fin 1)).comp (avatar θ)) Eq
  ({-θ.1.2.toAdd ·}) w (X - C (ιℓ (heckeCoeff θ.1.1 ∅ w))) := by
  peel 2 H
  choose a b x e _ p using this
  simpa [isGoodAt_iff, *, heckeCoeff, h.apply_locIdele_eq_zpow (x ..)] using
    And.intro (p · 0 bot_le <| inv_mem ·) (p · 1)
```

## Lean context

```lean
open NumberField Matrix.GeneralLinearGroup Polynomial QuotientGroup AlgHeckeChar

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [EmbeddedNumberField E] {A : ClosurePlace} {w :
  FinPlace E} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} {m} [Fintype m]

variable [IsTotallyComplex E] (θ : AlgHeckeChar E)

variable (w) in
```
