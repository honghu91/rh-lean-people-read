# Mathematical notes on `PointClass.lean`

Source file `src/Lib/Cohomology/Hodge/PointClass.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
> symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).
> 
> This file: Class of a rational point in Hodge cohomology; independence of choices, excision,
> sums.

## `EtaleChart.isCohomEquiv_univPoint`

> For a chart with ring R and e coordinates, and f ∈ R^d, the universal point gives an
> equivalence for Hodge coefficients from (h_{(R,R^e)}, locus where some f_i is a unit) to
> (Spec R, locus where f generates the unit ideal).

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 22)**

```lean
lemma EtaleChart.isCohomEquiv_univPoint : ∃ μ : a.R ⟶ HodgeTest.sqZeroExt ⟨_, Fin e⟩,
  LeftInverse fst μ ∧ ∀ {d f S}, S = (@unimodular k _ d).preimage (pointMap ⟨f⟩) →
  ∃ h, IsCohomEquiv hodgeCoeff (map (U' := someUnitLocus (c := ⟨_, _⟩) f) (𝟙 _) h ≫ map (U :=
  S.whisker _) (pointMap ⟨μ⟩) le_rfl) := a.exists_univPoint.imp fun _ ⟨s, j⟩ ↦
  (forall_and.1 j).elim fun j _ ↦ ⟨s, @fun _ f _ e ↦ funext (s ∘' f) ▸ e ▸ ⟨fun _ _ ⟨i, h⟩ ↦
  projSpace.span_eq_top_of_isUnit i (isUnit_iff_isUnit_fst.2 h), Iff.mpr (IsCohomEquiv.comp_iff
  (isCohomEquiv_of_le _ (isCohomEquiv_someUnitLocus <| by apply unimodular.2 ·.baseProj ·.2)))
  (relFreeAb.excision _ .of_top_le (m := mono_of_app_injective j) rfl)⟩⟩
```

## `EtaleChart.symbolClass_eq_of_cutsOutLocus`

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(d\right) \to \mathord{\text{a.R}}$ $f$, $g$, parameter $P$, $x$, parameter of type $\mathord{\text{CutsOutLocus}}\left(\mathord{\text{\_}}, P, x, f\right)$ $D$, parameter of type $\mathord{\text{CutsOutLocus}}\left(X', P, x, g\right)$ $F$, $\mathord{\text{symbolClass.map}}\left(\mathord{\text{relFreeAb.map}}\left(\mathord{\text{\_}}, \mathord{\text{D.preimage\_fieldLocus\_not.le}}\right)\right)$ equals $\mathord{\text{symbolClass.map}}\left(\mathord{\text{relFreeAb.map}}\left(\mathord{\text{\_}}, \mathord{\text{F.preimage\_fieldLocus\_not.le}}\right)\right)$.

$$
\begin{gathered}
\forall\, f, g : \mathord{\text{Fin}}\left(d\right) \to \mathord{\text{a.R}},\; P, x,\; D : \mathord{\text{CutsOutLocus}}\left(\mathord{\text{\_}}, P, x, f\right),\; F : \mathord{\text{CutsOutLocus}}\left(X', P, x, g\right), \\
\mathord{\text{symbolClass.map}}\left(\mathord{\text{relFreeAb.map}}\left(\mathord{\text{\_}}, \mathord{\text{D.preimage\_fieldLocus\_not.le}}\right)\right) = \mathord{\text{symbolClass.map}}\left(\mathord{\text{relFreeAb.map}}\left(\mathord{\text{\_}}, \mathord{\text{F.preimage\_fieldLocus\_not.le}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma EtaleChart.symbolClass_eq_of_cutsOutLocus {f g : Fin d → a.R} {P x} (D : CutsOutLocus _ P x f)
  (F : CutsOutLocus X' P x g) : symbolClass.map (relFreeAb.map _ D.preimage_fieldLocus_not.le) =
  symbolClass.map (relFreeAb.map _ F.preimage_fieldLocus_not.le)
```

## `hodge_excision`

> Excision for Hodge cohomology: let u: X' → X be injective on points with open image, and let
> every field-valued point outside the image lie in an open subfunctor contained in U. Then u
> induces bijections Hdg^n(X, U) → Hdg^n(X', u⁻¹U) for all n.

**Lemma**

For any parameter of type $X' \longrightarrow X$ $u$, parameter of type $\mathord{\text{IsOpenSub}}\left(\mathord{\text{.range}}\left(u\right)\right)$ $\mathord{\text{ho}}$, parameter $U'$, assuming an instance of $\mathord{\text{Mono}}\left(u\right)$ is available and For any parameter $K$, if $\mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right)$ holds, then For any parameter $x$, if $x$ does not belong to $\mathord{\text{Subfunctor.range}}\left(u, K\right)$, then There exists parameter $O$ such that $\mathord{\text{IsOpenSub}}\left(O\right)$ holds and ($x$ belongs to $O\left(K\right)$ and $O$ is less than or equal to $U$) (denoted by $H$) and $U'$ equals $\mathord{\text{U.preimage}}\left(u\right)$ (denoted by $e$), $\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{hodgeCoeff}}, \mathord{\text{HodgeTest.sqZeroExt.whiskerLeft}}\left(\mathord{\text{map}}\left(\mathord{\text{\_}}, \mathord{\text{e.le}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, u : X' \longrightarrow X,\; \left[\mathord{\text{Mono}}\left(u\right)\right],\; \mathord{\text{ho}} : \mathord{\text{IsOpenSub}}\left(\mathord{\text{.range}}\left(u\right)\right),\; H : \forall\, K,\quad \mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right) \Longrightarrow \left(\forall\, x,\quad x \notin \mathord{\text{Subfunctor.range}}\left(u, K\right) \Longrightarrow \left(\exists\, O,\quad \mathord{\text{IsOpenSub}}\left(O\right) \land x \in O\left(K\right) \land O \le U\right)\right),\; U',\; e : U' = \mathord{\text{U.preimage}}\left(u\right), \\
\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{hodgeCoeff}}, \mathord{\text{HodgeTest.sqZeroExt.whiskerLeft}}\left(\mathord{\text{map}}\left(\mathord{\text{\_}}, \mathord{\text{e.le}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma hodge_excision {u : X' ⟶ X} [Mono u] (ho : IsOpenSub (.range u)) (H : ∀ K, IsField K.1 →
  ∀ x ∉ Subfunctor.range u K, ∃ O, IsOpenSub O ∧ x ∈ O K ∧ O ≤ U) {U'} (e : U' = U.preimage u) :
  IsCohomEquiv hodgeCoeff (HodgeTest.sqZeroExt.whiskerLeft (map _ e.le))
```

## `HodgeH.map_comp`

**Lemma**

For any parameter $N$, $N'$, $M$, parameter of type $M \longrightarrow N'$ $\alpha$, parameter $\beta$, parameter of type $\mathord{@}\mathord{\text{HodgeH}}\left(k, \mathord{\text{\_}}, N, d\right)$ $x$, $\mathord{\text{x.map}}\left(\alpha \gg \beta\right)$ equals $\mathord{\text{x.map}}\left(\beta\right).\mathord{\text{map}}\left(\alpha\right)$.

$$
\begin{gathered}
\forall\, N, N', M,\; \alpha : M \longrightarrow N',\; \beta,\; x : \mathord{@}\mathord{\text{HodgeH}}\left(k, \mathord{\text{\_}}, N, d\right), \\
\mathord{\text{x.map}}\left(\alpha \gg \beta\right) = \mathord{\text{x.map}}\left(\beta\right).\mathord{\text{map}}\left(\alpha\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
@[local simp ←] lemma HodgeH.map_comp {N N' M} (α : M ⟶ N') β (x : @HodgeH k _ N d) :
    x.map (α ≫ β) = (x.map β).map α
```

## `HodgeH.map_zero`

**Lemma**

For any parameter $N$, $\mathord{\text{ξ.map}}\left(\left(N' := N\right), 0\right)$ equals $0$.

$$
\begin{gathered}
\forall\, N, \\
\mathord{\text{ξ.map}}\left(\left(N' := N\right), 0\right) = 0
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
@[simp] lemma HodgeH.map_zero {N} : ξ.map (N' := N) 0 = 0
```

## `IsLocalSymbol`

> g ∈ R^d cuts out P at y ∈ X(R), y maps the complement V of that locus into U, and y^*ξ =
> m·[dg/g] in Hdg^d(Spec R, V).

**Definition of the proposition**

For any parameter $\xi$, $y$, $P$, $g$, parameter of type $k$ $m$, There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{CutsOutLocus}}\left(X, P, y, g\right)$ $D$, parameter $h$ such that $\mathord{\text{HodgeH.map}}\left(\mathord{\text{map}}\left(\mathord{\text{pointMap}}\left(\left(A := R\right), y\right), \left(U := U\right), h\right), \xi\right)$ equals $m \cdot \mathord{\text{.map}}\left(\mathord{\text{map}}\left(\mathord{\text{\_}}, \mathord{\text{D.preimage\_fieldLocus\_not.le}}\right), \mathord{@}\mathord{\text{symbolClass}}\left(k, \mathord{\text{\_}}, d\right)\right)$.

$$
\begin{gathered}
\forall\, \xi, y, P, g,\; m : k, \\
\exists\, \mathord{\text{ᵉ}},\;D : \mathord{\text{CutsOutLocus}}\left(X, P, y, g\right),\;h,\quad \mathord{\text{HodgeH.map}}\left(\mathord{\text{map}}\left(\mathord{\text{pointMap}}\left(\left(A := R\right), y\right), \left(U := U\right), h\right), \xi\right) = m \cdot \mathord{\text{.map}}\left(\mathord{\text{map}}\left(\mathord{\text{\_}}, \mathord{\text{D.preimage\_fieldLocus\_not.le}}\right), \mathord{@}\mathord{\text{symbolClass}}\left(k, \mathord{\text{\_}}, d\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
def IsLocalSymbol ξ y P g (m : k) := ∃ᵉ (D : CutsOutLocus X P y g) (h), HodgeH.map (map (pointMap
  (A := R) y) (U := U) h) ξ = m • .map (map _ D.preimage_fieldLocus_not.le) (@symbolClass k _ d)
```

## `IsLocalSymbol.map`

**Lemma**

For any parameter $y$, $P$, parameter of type $\mathord{\text{IsLocalSymbol}}\left(\xi, y, P, g, m\right)$ $h$, parameter $\varphi$, $\mathord{\text{IsLocalSymbol}}\left(\xi, \mathord{@}\mathord{\text{X.map}}\left(R, R', \varphi, y\right), P, \varphi \circ g, m\right)$ holds.

$$
\begin{gathered}
\forall\, y, P,\; h : \mathord{\text{IsLocalSymbol}}\left(\xi, y, P, g, m\right),\; \varphi, \\
\mathord{\text{IsLocalSymbol}}\left(\xi, \mathord{@}\mathord{\text{X.map}}\left(R, R', \varphi, y\right), P, \varphi \circ g, m\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma IsLocalSymbol.map {y P} (h : IsLocalSymbol ξ y P g m) φ :
    IsLocalSymbol ξ (@X.map R R' φ y) P (φ ∘ g) m
```

## `IsPointSum`

> Every z ∈ s lies in some chart on which d functions g generate the ideal of z and ξ ∈
> Hdg^d(X, U) restricts to n(z)·[dg/g].

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 71)**

```lean
def IsPointSum (s : Set _) (n : _ → k) (ξ : HodgeH (relFreeAb U) d) := ∀ z ∈ s, ∃ᵉ (a :
  EtaleChart d X) (g), z ∈ a.locus _ ∧ IsLocalSymbol ξ a.point (ComesFromPoints {z}) g (n z)
```

## `pointClass`

> The class of a k-point z: the image in Hdg^d(X) of a chosen class in Hdg^d(X, X∖z) with
> local multiplicity 1 at z (`IsPointSum`), arbitrary if none exists.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 76)**

```lean
noncomputable def pointClass d (z : X _) :=
  HodgeH.map (q := d) (π (offPoints {z})) (epsilon (IsPointSum {z} 1))
```

## `exists_isOpenSub_le_offPoints`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 79)**

```lean
lemma exists_isOpenSub_le_offPoints [IsSepFunctor X] (h : z ∈ U _) ⦃K⦄ (hK : IsField K.1) ⦃x⦄ (n :
  x ∉ U K) :
  ∃ O, IsOpenSub O ∧ x ∈ O K ∧ O ≤ offPoints {z} := by have := U.map (V := K) structureMap h; aesop
```

## `EtaleChart.exists_isLocalSymbol`

> Let X be separated over a field k, a an e-dimensional chart containing z ∈ X(k), g functions
> cutting out z on a. Some ξ ∈ Hdg^e(X, X∖z) restricts to [dg/g] on a and satisfies `IsPointSum` for
> {z} with multiplicity 1.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 86)**

```lean
lemma EtaleChart.exists_isLocalSymbol [IsSepFunctor X] {g} (h : CutsOutLocus X (ComesFromPoints {z})
  a.point g) (w : z ∈ a.locus _) : ∃ ξ : HodgeH (relFreeAb (offPoints {z})) e, IsLocalSymbol ξ
  a.point (ComesFromPoints {z}) g 1 ∧ IsPointSum {z} 1 ξ := ((hodge_excision a.isOpenSub
  (exists_isOpenSub_le_offPoints w) rfl e).2 _).imp fun _ l ↦ (⟨·, by rintro _ ⟨⟩; tauto⟩) ⟨h, _, l⟩
```

## `IsPointSum.map_eq_smul_pointClass`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 91)**

```lean
lemma IsPointSum.map_eq_smul_pointClass [IsSepFunctor X] {n ξ} (h : IsPointSum {z} n ξ) :
  .map (π (offPoints {z})) ξ = n z • pointClass d z := by
  have ⟨a, g, hz, h⟩ := h z rfl
  have ⟨b, g₀, e, h'⟩ := epsilon_spec ⟨_, (a.exists_isLocalSymbol h.1 hz).choose_spec.2⟩ _ rfl
  have ⟨c, E⟩ := a.exists_locus_eq_inf b; have ⟨⟨_, e₁⟩, _, e₂⟩ := E ▸ c.point_mem_locus
  obtain ⟨⟨D, _, h⟩, F, _, u⟩ := e₁ ▸ h.map _, e₂ ▸ h'.map _
  rw [c.symbolClass_eq_of_cutsOutLocus D F, ← u.trans (one_smul ..), ← map_smul] at h
  simp [(hodge_excision c.isOpenSub (exists_isOpenSub_le_offPoints (by aesop)) rfl _).1 h,
    pointClass]
```

## `IsPointSum.map_eq_sum_pointClass`

> Let X be separated, s a finite set of k-points, U = X∖s. If ξ ∈ Hdg^d(X, U) has local
> multiplicity n(z) ∈ k at each z ∈ s (`IsPointSum`), its image in Hdg^d(X) is Σ_{z∈s} n(z)·cl(z).

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $s$, parameter $n$, parameter of type $\mathord{\text{IsPointSum}}\left(s, n, \xi\right)$ $h$, assuming an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available and $U$ equals $\mathord{\text{offPoints}}\left(s\right)$ (denoted by $e$), $\mathord{\text{.map}}\left(\pi\left(\mathord{\text{\_}}\right), \xi\right)$ equals $\sum_{z \in s} n\left(z\right) \cdot \mathord{\text{pointClass}}\left(d, z\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSepFunctor}}\left(X\right)\right],\; s : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right),\; n,\; h : \mathord{\text{IsPointSum}}\left(s, n, \xi\right),\; e : U = \mathord{\text{offPoints}}\left(s\right), \\
\mathord{\text{.map}}\left(\pi\left(\mathord{\text{\_}}\right), \xi\right) = \sum_{z \in s} n\left(z\right) \cdot \mathord{\text{pointClass}}\left(d, z\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma IsPointSum.map_eq_sum_pointClass [IsSepFunctor X] {s : Finset _} {n} (h :
  IsPointSum s n ξ) (e : U = offPoints s) : .map (π _) ξ = ∑ z ∈ s, n z • pointClass d z
```

## Lean context

```lean
open CategoryTheory Classical Function Ideal TrivSqZeroExt relFreeAb

seal H.map

attribute [local simp] Field.toIsField mem_offPoints_iff isOpenSub_offPoints ComesFromPoints

variable {k} [Field k] {X X' d e R R'} {U : Subfunctor X} {g m} {ξ :
  HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (.of k k)}
```
