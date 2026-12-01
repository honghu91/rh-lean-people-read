# Mathematical notes on `SylowReduction.lean`

Source file `src/Lib/ClassField/GaloisCohomology/SylowReduction.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
> quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> This file: Shapiro's lemma in degrees 0–2, corestriction, cor∘res = index, projection formula for
> symbols. Hilbert 90 for continuous cocycles, Kummer cocycles, cup product as cyclic symbol. Sylow
> reduction of H² statements to cyclic steps of prime degree.

## `QZChar.comap`

> For a continuous homomorphism φ: H → Γ, the additive map from continuous ℚ/ℤ-valued
> characters of Γ to those of H, χ ↦ χ∘φ.

**Definition**

define $\mathord{\text{QZChar.comap}}$ as $\mathord{\text{pairMapZ1}}\left(\varphi, \mathord{\text{.id}}\right)$ with values of type $\mathord{\text{QZChar}}\left(\Gamma\right) \mathbin{\text{→+}} \mathord{\text{QZChar}}\left(H\right)$.

$$
\mathord{\text{QZChar.comap}} = \mathord{\text{pairMapZ1}}\left(\varphi, \mathord{\text{.id}}\right)
$$

**Lean declaration (line 21)**

```lean
noncomputable def QZChar.comap : QZChar Γ →+ QZChar H := pairMapZ1 φ .id
```

## `QZChar.exists_ker_eq_of_isCyclic`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 23)**

```lean
lemma QZChar.exists_ker_eq_of_isCyclic [U.Normal] (h : IsCyclic (Γ ⧸ U.1)) : ∃ χ, ker χ = U.1 :=
  ⟨ofZModCocycle _ ⟨((zmodCyclicMulEquiv h).symm · |>.toAdd), by fun_prop, by simp⟩, by
  ext; exact (map_eq_zero_iff _ ofZMod_injective).trans (by simp [MulEquiv.symm_apply_eq])⟩
```

## `funModule_apply_one`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 29)**

```lean
lemma funModule_apply_one (u : U.1) F : (M.funModule U).ρ u F ⟦1⟧ = (M.restrictTo U).ρ u (F ⟦1⟧) :=
  congrArg (_ ∘ F) (by simp [QuotientGroup.eq])
```

## `shapiroZ1`

> The Shapiro map on continuous 1-cocycles, Z¹(Γ, Fun(Γ/U, M)) → Z¹(U, M): restrict to U and
> evaluate at the trivial coset.

**Abbreviation**

define $\mathord{\text{shapiroZ1}}$ as $\mathord{\text{pairMapZ1}}\left(\left(\rho := \mathord{\text{M.funModule}}\left(U\right).\rho\right), \mathord{\text{subgroupIncl}}\left(\mathord{\text{\_}}\right), \mathord{\text{.proj}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.funModule\_apply\_one}}\left(U\right)\right)$.

$$
\mathord{\text{shapiroZ1}} = \mathord{\text{pairMapZ1}}\left(\left(\rho := \mathord{\text{M.funModule}}\left(U\right).\rho\right), \mathord{\text{subgroupIncl}}\left(\mathord{\text{\_}}\right), \mathord{\text{.proj}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.funModule\_apply\_one}}\left(U\right)\right)
$$

**Lean declaration (line 34)**

```lean
abbrev shapiroZ1 :=
  pairMapZ1 (ρ := (M.funModule U).ρ) (subgroupIncl _) (.proj _) (M.funModule_apply_one U)
```

## `shapiroH2`

> The linear map H²(Γ, Fun(Γ/U,M)) → H²(U,M) given by restriction to U followed by evaluation
> at the identity coset.

**Abbreviation**

define $\mathord{\text{shapiroH2}}$ as $\mathord{\text{pairMapH2}}\left(\left(\rho := \mathord{\text{M.funModule}}\left(U\right).\rho\right), \mathord{\text{subgroupIncl}}\left(\mathord{\text{\_}}\right), \mathord{\text{.proj}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.funModule\_apply\_one}}\left(U\right)\right)$.

$$
\mathord{\text{shapiroH2}} = \mathord{\text{pairMapH2}}\left(\left(\rho := \mathord{\text{M.funModule}}\left(U\right).\rho\right), \mathord{\text{subgroupIncl}}\left(\mathord{\text{\_}}\right), \mathord{\text{.proj}}\left(\mathord{\text{\_}}\right), \mathord{\text{M.funModule\_apply\_one}}\left(U\right)\right)
$$

**Lean declaration (line 39)**

```lean
abbrev shapiroH2 :=
  pairMapH2 (ρ := (M.funModule U).ρ) (subgroupIncl _) (.proj _) (M.funModule_apply_one U)
```

## `corestrictH0`

> The norm from the open subgroup U to Γ: for a U-invariant y in M, the sum of g·y over chosen
> representatives g of the cosets Γ/U.

**Abbreviation**

Given parameter of type $\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{H0}}$ $y$, define $\mathord{\text{corestrictH0}}\left(y\right)$ as $\mathord{\text{M.sum}}\left(U, \left(\mathord{\text{M.ρ}}\left(\mathord{\cdot}.\mathord{\text{out}}, y\right)\right)\right)$.

$$
\mathord{\text{corestrictH0}}\left(y\right) = \mathord{\text{M.sum}}\left(U, \left(\mathord{\text{M.ρ}}\left(\mathord{\cdot}.\mathord{\text{out}}, y\right)\right)\right)
$$

**Lean declaration (line 44)**

```lean
noncomputable abbrev corestrictH0 (y : (M.restrictTo U).H0) := M.sum U (M.ρ ·.out y)
```

## `exists_coset_section`

> For U open in Γ there is s : Γ/U → Γ with s = 1 at the trivial coset, s(x) in the coset x,
> and s(x)⁻¹ g s(g⁻¹x) ∈ U for all x and g.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 49)**

```lean
lemma exists_coset_section : ∃ s : Γ ⧸ U.1 → Γ, (∀ g ∈ U.1, s g = 1) ∧ (∀ x, (s x)⁻¹ • x = ⟦1⟧) ∧
  ∀ x g,
  (s x)⁻¹ * g * s (g⁻¹ • x) ∈ U.1 := ⟨(·.out * (@QuotientGroup.mk _ _ U 1).out⁻¹), by simp_all [←
  eq_inv_smul_iff, ← SetLike.ext_iff.1 (stabilizer_quotient U.1), mul_smul, -stabilizer_quotient]⟩
```

## `shapiro_H0`

> Shapiro's lemma in degree zero: for U open in Γ, every Γ-equivariant function Γ ⧸ U → M has
> the form gU ↦ g·y for some U-invariant y in M.

**Lemma**

For any parameter of type $\mathord{\text{M.funModule}}\left(U\right).\mathord{\text{H0}}$ $F$, There exists parameter of type $\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{H0}}$ $y$ such that $\left(\mathord{\text{M.ρ}}\left(\mathord{\cdot}.\mathord{\text{out}}, y\right)\right)$ equals $\mathord{\text{F.1}}$.

$$
\begin{gathered}
\forall\, F : \mathord{\text{M.funModule}}\left(U\right).\mathord{\text{H0}}, \\
\exists\, y : \mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{H0}},\quad \left(\mathord{\text{M.ρ}}\left(\mathord{\cdot}.\mathord{\text{out}}, y\right)\right) = \mathord{\text{F.1}}
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma shapiro_H0 (F : (M.funModule U).H0) : ∃ y : (M.restrictTo U).H0, (M.ρ ·.out y) = F.1
```

## `shapiro_H1`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 60)**

```lean
lemma shapiro_H1 (F : Z1 (M.funModule U).ρ) m (h : ∀ u : U.1, F.1 u ⟦1⟧ = M.ρ u m - m) :
    ∃ n, ∀ g, F.1 g = ρ _ g n - n := ⟨Quotient.lift (fun g ↦ M.ρ g m - F.1 g g) (by
  rintro _ g ⟨⟨u, e⟩, ⟨⟩⟩; simp [F.2.2, mk_mul_of_mem g e, h ⟨_, e⟩]; abel),
  (funext <| forall_mk.2 <| mul_left_surjective · |>.forall.2 (by simp [F.2.2]))⟩
```

## `shapiroH2_injective`

> Shapiro's lemma in degree two, injectivity: for U open in the compact group Γ, the map H²(Γ,
> Fun(Γ/U, M)) → H²(U, M), restriction followed by evaluation at the trivial coset, is
> injective.
> 
> Known result: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
> quotient.

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{\text{M.shapiroH2}}\left(U\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{\text{M.shapiroH2}}\left(U\right)\right)
$$

**Lean declaration (line 71)**

```lean
lemma shapiroH2_injective : Injective (M.shapiroH2 U)
```

## `index_smul_eq_sum_const`

**Lemma**

For any parameter $m$, $\mathord{\text{U.index}} \cdot m$ equals $\mathord{\text{M.sum}}\left(U, \mathord{\text{\_}} \mapsto m\right)$.

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{U.index}} \cdot m = \mathord{\text{M.sum}}\left(U, \mathord{\text{\_}} \mapsto m\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma index_smul_eq_sum_const m : U.index • m = M.sum U fun _ ↦
  m
```

## `mapH2_sum_eq_index_smul`

> Let U be open in the compact group Γ, β ∈ H²(Γ, Fun(Γ/U, M)), α ∈ H²(Γ, M). If the Shapiro
> image of β in H²(U, M) is the restriction of α, then summing values over Γ/U sends β to
> [Γ:U]·α.

**Lemma**

For any parameter $\beta$, $\alpha$, if $\mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right)$ equals $\mathord{\text{M.shapiroH2}}\left(U, \beta\right)$, then $\mathord{\text{M.sum}}\left(\mathord{\text{\_}}\right).\mathord{\text{mapH2}}\left(\beta\right)$ equals $\mathord{\text{U.index}} \cdot \alpha$.

$$
\begin{gathered}
\forall\, \beta, \alpha, \\
\mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right) = \mathord{\text{M.shapiroH2}}\left(U, \beta\right)\;\Longrightarrow \\
\mathord{\text{M.sum}}\left(\mathord{\text{\_}}\right).\mathord{\text{mapH2}}\left(\beta\right) = \mathord{\text{U.index}} \cdot \alpha
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma mapH2_sum_eq_index_smul β α : M.resH2 _ α = M.shapiroH2 U β → (M.sum _).mapH2 β =
  U.index • α
```

## `cyclicClass_corestrictH0`

**Lemma**

For any parameter $\chi$, $w$, parameter of type $\mathord{\text{M.H0}}$ $v$, parameter $\alpha$, assuming $\mathord{\text{M.corestrictH0}}\left(U, w\right)$ equals $v$ (denoted by $e$) and $\mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right)$ equals $\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \mathord{\text{QZChar.comap}}\left(\mathord{\text{subgroupIncl}}\left(U\right), \chi\right), w\right)$ (denoted by $a$), $\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, v\right)$ equals $\mathord{\text{U.index}} \cdot \alpha$.

$$
\begin{gathered}
\forall\, \chi, w,\; v : \mathord{\text{M.H0}},\; e : \mathord{\text{M.corestrictH0}}\left(U, w\right) = v,\; \alpha,\; a : \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right) = \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \mathord{\text{QZChar.comap}}\left(\mathord{\text{subgroupIncl}}\left(U\right), \chi\right), w\right), \\
\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, v\right) = \mathord{\text{U.index}} \cdot \alpha
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma cyclicClass_corestrictH0 χ w {v : M.H0} (e : M.corestrictH0 U w = v) α (a : M.resH2 _ α =
  cyclicClass _ (QZChar.comap (subgroupIncl U) χ) w) : cyclicClass _ χ v =
  U.index • α
```

## `index_smul_eq_zero_of_resH2`

**Lemma**

For any parameter $x$, if $\mathord{\text{M.resH2}}\left(U, x\right)$ equals $0$, then $\mathord{\text{U.index}} \cdot x$ equals $0$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{M.resH2}}\left(U, x\right) = 0\;\Longrightarrow \\
\mathord{\text{U.index}} \cdot x = 0
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma index_smul_eq_zero_of_resH2 {x} : M.resH2 U x = 0 → U.index • x = 0
```

## `resH2_cyclicClass_eq_zero`

> Let w = k·r be a Γ-invariant element of M. The class δχ ∪ w in H²(Γ,M) restricts to zero on
> every subgroup U that fixes r and on which kχ vanishes.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 102)**

```lean
lemma resH2_cyclicClass_eq_zero {χ k r} : ∀ {w : M.H0}, (k : ℕ) • r = ↑w → (∀ g : U', M.ρ g r = r ∧
  k • χ.1 g = 0) → M.resH2 U' (cyclicClass _ χ w) = 0 | ⟨_, _⟩, rfl, h => (by erw [map_nsmul
  (cyclicClass _ (QZChar.comap _ χ)) k ⟨r, (h · |>.1)⟩, ← AddMonoidHom.flip_apply, ← map_nsmul,
  bot_le (a := AddMonoidHom.ker _) (by ext; exact (h _).2)])
```

## `_root_.isGalois_fixedFieldOf`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 107)**

```lean
instance _root_.isGalois_fixedFieldOf (U : Subgroup Γ') [U.Normal] : IsGalois K (fixedFieldOf
  U) where to_normal := IntermediateField.normal_iff_forall_map_le'.2 ((toAlgAut_surjective
  Γ').forall.2 (image_subset_iff.2 fun _ ↦ smul_mem_fixedPoints_of_normal ·))
```

## `_root_.kummer_cup_eq_neg_cyclicClass`

> Let w ∈ Ω^× be Γ-invariant, a^n = w, and ξ: Γ → ℤ/n a continuous homomorphism. The 2-cocycle
> (g,h) ↦ (ga/a)^{ξ(h)} has class −δ(ξ/n) ∪ w.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 113)**

```lean
lemma _root_.kummer_cup_eq_neg_cyclicClass {n} [NeZero n] {w a} (ha : n • a = ↑w) ξ z (hz : ∀ g h,
  z.1 (g, h) = (ξ.1 h).val • (unitsRep g a - a)) : ⟦z⟧ = -cyclicClass (@unitsRep Γ' Ω _ _ _)
  (QZChar.ofZModCocycle n ξ) w :=
  (Submodule.Quotient.eq _).2 ⟨(·.val • a) ∘ _, continuous_bot.comp ξ.2.1, by
  simp_all [ξ.2.2, ← ha]; intros
  match_scalars <;> qify [← map_add]; grind [ofZMod_apply, QZ.fracRep_mk,
    natCast_ne, Int.fract_div_natCast_eq_div_natCast_mod, Nat.mod_eq_of_lt]⟩
```

## `_root_.hilbert90_unitsRep`

> Hilbert's Theorem 90: for Γ = Gal(Ω/K), every continuous 1-cocycle f of Γ with values in Ω^×
> is a coboundary, f(g) = gm/m for some m.

**Lemma**

For any parameter of type $\mathord{\text{SubmoduleElem}}\left(\left(M := \mathord{\text{Γ'}} \to \mathord{\text{DiscreteUnits}}\left(\Omega\right)\right), \mathord{\text{Z1}}\left(\mathord{\text{unitsRep}}\right)\right)$ $f$, There exists parameter $m$ such that For any parameter $g$, $\mathord{\text{f.1}}\left(g\right)$ equals $\mathord{\text{unitsRep}}\left(g, m\right) - m$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{SubmoduleElem}}\left(\left(M := \mathord{\text{Γ'}} \to \mathord{\text{DiscreteUnits}}\left(\Omega\right)\right), \mathord{\text{Z1}}\left(\mathord{\text{unitsRep}}\right)\right), \\
\exists\, m,\quad \forall\, g,\quad \mathord{\text{f.1}}\left(g\right) = \mathord{\text{unitsRep}}\left(g, m\right) - m
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma _root_.hilbert90_unitsRep (f : SubmoduleElem (M := Γ' → DiscreteUnits Ω) (Z1 unitsRep))
    : ∃ m, ∀ g, f.1 g = unitsRep g m - m
```

## `_root_.exists_kummer_cocycle`

> Kummer cocycle: for Ω algebraically closed of characteristic 0, Γ = Gal(Ω/K) fixing the n-th
> roots of unity, ζ a primitive one and x in Ω^× fixed by Γ, there are a with a^n = x and a
> continuous homomorphism f : Γ → ℤ/n with ga/a = ζ^{f(g)}.

**Lemma**

For any parameter $n$, parameter of type $\mathord{\text{unitsModule}}\left(\mathord{\text{Γ₁}}\right).\mathord{\text{H0}}$ $x$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(\Omega\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(\Omega\right)$ is available and $n$ is nonzero and For any parameter of type $\mathord{\text{Γ₁}}$ $g$, $\mathord{\text{cycCharMod}}\left(\Omega, n, g\right)$ equals $1$ (denoted by $e$), There exists parameter $\mathord{\text{ᵉ}}$, parameter $a$, parameter of type $\mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, \mathord{\text{Γ₁}}, \mathord{\text{\_}}\right)\right)$ $f$ such that $n \cdot a$ equals $\mathord{\text{x.1}}$ and (For any parameter $b$, if $n \cdot b$ equals $\mathord{\text{x.1}}$, then For any parameter $g$, $\mathord{\text{rootPowHom}}\left(\Omega, n\right).1\left(\mathord{\text{f.1}}\left(g\right)\right)$ equals $\mathord{\text{unitsRep}}\left(g, b\right) - b$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(\Omega\right)\right],\; \left[\mathord{\text{CharZero}}\left(\Omega\right)\right],\; n,\; \left[n\ne 0\right],\; e : \forall\, g : \mathord{\text{Γ₁}},\quad \mathord{\text{cycCharMod}}\left(\Omega, n, g\right) = 1,\; x : \mathord{\text{unitsModule}}\left(\mathord{\text{Γ₁}}\right).\mathord{\text{H0}}, \\
\exists\, \mathord{\text{ᵉ}},\;a,\;f : \mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, \mathord{\text{Γ₁}}, \mathord{\text{\_}}\right)\right),\quad n \cdot a = \mathord{\text{x.1}} \land \left(\forall\, b,\quad n \cdot b = \mathord{\text{x.1}} \Longrightarrow \left(\forall\, g,\quad \mathord{\text{rootPowHom}}\left(\Omega, n\right).1\left(\mathord{\text{f.1}}\left(g\right)\right) = \mathord{\text{unitsRep}}\left(g, b\right) - b\right)\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma _root_.exists_kummer_cocycle [IsAlgClosed Ω] [CharZero Ω] {n} [NeZero n] (e : ∀ g : Γ₁,
  cycCharMod Ω n g = 1) (x : (unitsModule Γ₁).H0) : ∃ᵉ (a) (f : Z1 (.trivial ℤ Γ₁ _)), n • a = x.1 ∧
  ∀ b, n • b = x.1 → ∀ g,
  (rootPowHom Ω n).1 (f.1 g) = unitsRep g b - b
```

## `HoldsCorestrictions`

> Y contains the coboundaries of Γ in M and, for each cocycle y ∈ Y' of U, a corestriction of
> y: the sum over Γ/U of a Shapiro lift.

**Definition of the proposition**

For any parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{Z1}}\left(\mathord{\text{M.restrictTo}}\left(U\right).\rho\right)\right)$ $Y'$, parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{Z1}}\left(\mathord{\text{M.ρ}}\right)\right)$ $Y$, (For any parameter $m$, $\mathord{\text{M.coboundary}}\left(m\right)$ belongs to $Y$) and (For any parameter $y$, if $y$ belongs to $Y'$, then There exists parameter $F$ such that $\mathord{\text{M.shapiroZ1}}\left(U, F\right)$ equals $y$ and $\mathord{\text{M.sum}}\left(\mathord{\text{\_}}\right).\mathord{\text{mapZ1}}\left(F\right)$ belongs to $Y$).

$$
\begin{gathered}
\forall\, Y' : \mathord{\text{AddSubgroup}}\left(\mathord{\text{Z1}}\left(\mathord{\text{M.restrictTo}}\left(U\right).\rho\right)\right),\; Y : \mathord{\text{AddSubgroup}}\left(\mathord{\text{Z1}}\left(\mathord{\text{M.ρ}}\right)\right), \\
\left(\forall\, m,\quad \mathord{\text{M.coboundary}}\left(m\right) \in Y\right) \land \left(\forall\, y,\quad y \in Y' \Longrightarrow \left(\exists\, F,\quad \mathord{\text{M.shapiroZ1}}\left(U, F\right) = y \land \mathord{\text{M.sum}}\left(\mathord{\text{\_}}\right).\mathord{\text{mapZ1}}\left(F\right) \in Y\right)\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
def HoldsCorestrictions (Y' : AddSubgroup (Z1 (M.restrictTo U).ρ)) (Y : AddSubgroup (Z1 M.ρ)) :=
  (∀ m, M.coboundary m ∈ Y) ∧ ∀ y ∈ Y', ∃ F, M.shapiroZ1 U F = y ∧ (M.sum _).mapZ1 F ∈ Y
```

## `resH2_swap`

**Lemma**

For any parameter $U$, $V$, $\alpha$, if $\mathord{\text{M.restrictTo}}\left(V\right).\mathord{\text{resH2}}\left(\mathord{\text{subgroupOf}}\left(U, V\right), \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right)\right)$ equals $0$, then $\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{resH2}}\left(\mathord{\text{V.subgroupOf}}\left(U\right), \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, U, V, \alpha, \\
\mathord{\text{M.restrictTo}}\left(V\right).\mathord{\text{resH2}}\left(\mathord{\text{subgroupOf}}\left(U, V\right), \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right)\right) = 0\;\Longrightarrow \\
\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{resH2}}\left(\mathord{\text{V.subgroupOf}}\left(U\right), \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma resH2_swap {U V α} : (M.restrictTo V).resH2 (subgroupOf U V) (M.resH2 _ α) = 0 →
  (M.restrictTo U).resH2 (V.subgroupOf U) (M.resH2 _ α) = 0
```

## `mem_of_prime_step`

> Let α in H²(Γ, M) die on open normal W. Suppose that for open U ⊇ W and open normal V ⊇ W of
> prime index in U, if α − s (s in S) dies on V, some α − s' dies on U. Then α ∈ S.

**Lemma**

For any parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{\_}}\right)$ $S$, parameter $\alpha$, parameter of type $\mathord{\text{OpenSubgroup}}\left(\Gamma\right)$ $W$, assuming an instance of $\mathord{\text{W.Normal}}$ is available and $\mathord{\text{M.resH2}}\left(W, \alpha\right)$ equals $0$ (denoted by $w$) and For any parameter $U$, parameter of type $\mathord{\text{OpenSubgroup}}\left(\mathord{\text{U.1}}\right)$ $V$, assuming an instance of $\mathord{\text{V.Normal}}$ is available, if $W$ is less than or equal to $U$ and $\mathord{\text{W.1.subgroupOf}}\left(U\right)$ is less than or equal to $V$ and $\mathord{\text{V.index.Prime}}$ holds, then For any parameter $s$, if $s$ belongs to $S$ and $\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{resH2}}\left(V, \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha - s\right)\right)$ equals $0$, then There exists parameter $s$ such that $s$ belongs to $S$ and $\mathord{\text{M.resH2}}\left(U, \alpha - s\right)$ equals $0$ (denoted by $h$), $\alpha$ belongs to $S$.

$$
\begin{gathered}
\forall\, S : \mathord{\text{AddSubgroup}}\left(\mathord{\text{\_}}\right),\; \alpha,\; W : \mathord{\text{OpenSubgroup}}\left(\Gamma\right),\; \left[\mathord{\text{W.Normal}}\right],\; w : \mathord{\text{M.resH2}}\left(W, \alpha\right) = 0,\; h : \forall\, U,\;V : \mathord{\text{OpenSubgroup}}\left(\mathord{\text{U.1}}\right),\;\left[\mathord{\text{V.Normal}}\right],\quad W \le U \Longrightarrow \mathord{\text{W.1.subgroupOf}}\left(U\right) \le V \Longrightarrow \mathord{\text{V.index.Prime}} \Longrightarrow \left(\forall\, s,\quad s \in S \Longrightarrow \mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{resH2}}\left(V, \mathord{\text{M.resH2}}\left(\mathord{\text{\_}}, \alpha - s\right)\right) = 0 \Longrightarrow \left(\exists\, s,\quad s \in S \land \mathord{\text{M.resH2}}\left(U, \alpha - s\right) = 0\right)\right), \\
\alpha \in S
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma mem_of_prime_step (S : AddSubgroup _) {α} {W : OpenSubgroup Γ} [W.Normal] (w :
  M.resH2 W α = 0) (h : ∀ U (V : OpenSubgroup U.1) [V.Normal], W ≤ U → W.1.subgroupOf U ≤ V →
  V.index.Prime → ∀ s ∈ S, (M.restrictTo U).resH2 V (M.resH2 _ (α - s)) = 0 → ∃ s ∈ S,
  M.resH2 U (α - s) = 0) : α ∈ S
```

## Lean context

```lean
open DFunLike DiscreteModule DistribSMul Fintype Function MulAction NeZero QZ QuotientGroup Set
  Subgroup DiscreteUnits

variable {R Γ H} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H]
  {M : DiscreteModule R Γ} [CompactSpace Γ] (U : OpenSubgroup Γ) [TopologicalSpace H] (φ : H →ₜ* Γ)
  {U' : Subgroup Γ} {Γ' K Ω} [Group Γ'] [TopologicalSpace Γ'] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ' Ω] [IsProGalois Γ' K Ω] {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁]

namespace DiscreteModule

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

include K in

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ₁ Ω]
  [IsProGalois Γ₁ K Ω]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
```
