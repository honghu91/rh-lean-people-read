# Mathematical notes on `HodgeFrame.lean`

Source file `src/Lib/PadicHodge/WachKisin/HodgeFrame.lean`

Declarations identified: 58.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
> result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> This file: Hodge–Tate maps of distinct weights are independent; jumps read from a basis of them.
> Breuil–Kisin ring W[[z]] inside A_inf: definition, Frobenius, coordinates, Weierstrass division.
> Hodge frame: invariant B_dR basis adapted to filtration, giving de Rham implies Hodge–Tate.

## `evalOnBasis`

> For an R-basis b of T indexed by ι, the C_p-linear isomorphism from γ-semilinear maps f: T →
> C_p to C_p^ι sending f to its values f(b_i).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 24)**

```lean
def evalOnBasis (b : Basis ι R T) : (T →ₛₗ[toRingHom γ] ℂ_[p]) ≃ₗ[ℂ_[p]] ι → ℂ_[p] :=
  .ofBijective (pi (id.flip <| b ·)) ⟨fun _ _ ↦ b.ext ∘ congrFun, let := γ.toAlgebra
  fun c ↦ ⟨⟨_, (b.constr ℕ c).2⟩, funext (b.constr_basis ℕ c)⟩⟩
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra.IsAlgebraic}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{PadicAlgCl}}\left(p\right)\right)$.

$$
\mathord{\text{Algebra.IsAlgebraic}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{PadicAlgCl}}\left(p\right)\right)
$$

**Lean declaration (line 28)**

```lean
instance : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p)
```

## `mem_hodgeTateMaps_of_span`

> Let R be algebraic over Z_p and let the s_i span T over R. If a γ-semilinear f: T → C_p
> satisfies f(g s_i) = χ(g)^(−u)·g f(s_i) for g near 1, for each i, then f lies in
> `hodgeTateMaps` for u.

**Lemma**

For any parameter of type $\iota \to T$ $s$, parameter $f$, $u$, assuming $\mathord{\text{span}}\left(R, \mathord{\text{range}}\left(s\right)\right)$ equals $\top$ (denoted by $\mathord{\text{hs}}$) and For any parameter $i$, For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, $f\left(\rho\left(g, s\left(i\right)\right)\right)$ equals $\left(\chi\left(g\right)^{-u}\right).1 \cdot \mathord{\text{toGp}}\left(g\right) \cdot f\left(s\left(i\right)\right)$ (denoted by $h$), $f$ belongs to $\mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)$.

$$
\begin{gathered}
\forall\, s : \iota \to T,\; \mathord{\text{hs}} : \mathord{\text{span}}\left(R, \mathord{\text{range}}\left(s\right)\right) = \top,\; f, u,\; h : \forall\, i,\quad \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma,\quad f\left(\rho\left(g, s\left(i\right)\right)\right) = \left(\chi\left(g\right)^{-u}\right).1 \cdot \mathord{\text{toGp}}\left(g\right) \cdot f\left(s\left(i\right)\right), \\
f \in \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma mem_hodgeTateMaps_of_span {s : ι → T} (hs : span R (range s) = ⊤) {f u} (h : ∀ i, ∀ᶠ g in
    nearOne Γ, f (ρ g (s i)) = (χ g ^ (-u)).1 • toGp g • f (s i)) : f ∈ hodgeTateMaps ρ γ u
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℂ\_}}\left[p\right], T \mathbin{\text{→ₛₗ}_{\mathord{\text{toRingHom}}\left(\gamma\right)}} \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathord{\text{ℂ\_}}\left[p\right], T \mathbin{\text{→ₛₗ}_{\mathord{\text{toRingHom}}\left(\gamma\right)}} \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 48)**

```lean
instance : Module.Finite ℂ_[p] (T →ₛₗ[toRingHom γ] ℂ_[p])
```

## `hodgeTateMaps.mem_span_same_weight`

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 51)**

```lean
lemma hodgeTateMaps.mem_span_same_weight {k : ι → ℤ} {f} (hf : ∀ i,
  f i ∈ hodgeTateMaps ρ γ (k i)) {u φ} (hφ : φ ∈ hodgeTateMaps ρ γ u) (h
  : φ ∈ span ℂ_[p] (range f)) : φ ∈ span (PadicAlgCl p) (f '' {i | k i = u}) := by
  obtain ⟨⟨_, x, hx⟩, _, a, _, e, hi⟩ := F.exists_fin, exists_linearIndependent' ℂ_[p] f
  have := hi.finite; obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 (e.ge h)
  have H : ∀ i, ∀ᶠ g in _, (cyclotomicGp g ^ (-u + k (a i))).1 • g • c i = _ := eventually_all.1
   (nhds_one_le_map_nearOne Γ ((Eventually.all fun l ↦ (hφ (x l)).and (.all (a · |> hf
   <| x l))).mono fun g H ↦ linearIndependent_iffₛ.1 hi _ _ ((cancel_right (ρ.apply_bijective
   g).2).1 (ext_on_range hx (by simpa [H, smul_sum, smul_smul, zpow_add] using (H · |>.1.symm))))))
  exact sum_mem fun i _ ↦ if e : u = k (a i) then (exists_algebraic_of_fixed_near_one
   (by simpa [e] using H i)).rec (by aesop (add simp PadicComplex.coe_eq))
   else by simp [tate_eq_zero_of_chi_twist (neg_add_eq_zero.1.mt e) (by simpa using H i)]
```

## `finite_hodgeTateMaps`

**Typeclass instance**

Given parameter $u$, provide an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)\right)
$$

**Lean declaration (line 64)**

```lean
instance finite_hodgeTateMaps u : Module.Finite (PadicAlgCl p) (hodgeTateMaps ρ γ u)
```

## `hasJumps_of_basis`

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{Basis}}\left(\iota, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}}\right)$ $b$, assuming $\iota$ is a finite type and For any parameter $i$, $b\left(i\right)$ belongs to $\mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\left(i\right)\right)$ (denoted by $h$), $\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{univ.1.map}}\left(u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; u,\; b : \mathord{\text{Basis}}\left(\iota, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}}\right),\; h : \forall\, i,\quad b\left(i\right) \in \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\left(i\right)\right), \\
\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{univ.1.map}}\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma hasJumps_of_basis [Fintype ι] {u} {b : Basis ι ℂ_[p] _} (h : ∀ i, b i ∈ hodgeTateMaps ρ γ
  (u i)) : HasJumps ρ γ (univ.1.map u)
```

## `flatFq`

> The subring of O^♭ of the x with x^{p^f} = x, a field with p^f elements.

**Definition**

define $\mathord{\text{flatFq}}$ as $\mathord{\text{iterateFrobenius}}\left(\mathord{\text{OFlat}}, p, f\right).\mathord{\text{eqLocus}}\left(\mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{flatFq}} = \mathord{\text{iterateFrobenius}}\left(\mathord{\text{OFlat}}, p, f\right).\mathord{\text{eqLocus}}\left(\mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 87)**

```lean
def flatFq := (iterateFrobenius OFlat p f).eqLocus (.id _)
```

## `card_flatFq`

> The field of elements x of O^♭ with x^{p^f} = x has exactly p^f elements.

**Lemma**

$\mathord{\text{.card}}\left(\mathord{\text{flatFq}}\left(f\right)\right)$ equals $p^{\mathord{\text{f.val}}}$.

$$
\mathord{\text{.card}}\left(\mathord{\text{flatFq}}\left(f\right)\right) = p^{\mathord{\text{f.val}}}
$$

**Lean declaration (line 90)**

```lean
@[simp] lemma card_flatFq : .card (flatFq f) = p ^ f.val
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{flatFq}}\left(f\right)\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{flatFq}}\left(f\right)\right)
$$

**Lean declaration (line 97)**

```lean
instance : Finite (flatFq f)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{Field}}\left(\mathord{\text{flatFq}}\left(f\right)\right)$.

$$
\mathord{\text{Field}}\left(\mathord{\text{flatFq}}\left(f\right)\right)
$$

**Lean declaration (line 99)**

```lean
instance : Field (flatFq f)
```

## `WittFq`

> The ring Λ = W(k) of p-typical Witt vectors over the field k of elements x of O^♭ with
> x^{p^f} = x.

**Definition**

define $\mathord{\text{WittFq}}$ as $\mathord{\text{WittVector}}\left(p, \mathord{\text{flatFq}}\left(f\right), \mathord{\text{deriving}}, \mathord{\text{CommRing}}\right)$.

$$
\mathord{\text{WittFq}} = \mathord{\text{WittVector}}\left(p, \mathord{\text{flatFq}}\left(f\right), \mathord{\text{deriving}}, \mathord{\text{CommRing}}\right)
$$

**Lean declaration (line 103)**

```lean
@[reducible] def WittFq := WittVector p (flatFq f) deriving CommRing
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{Ainf}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{Ainf}}\right)
$$

**Lean declaration (line 105)**

```lean
instance : Algebra (WittFq f) Ainf
```

## `Chart`

> A chart: a Λ-algebra map Λ[[X]] → A_inf, Λ = W(F_{p^f}), sending X to a non-unit Teichmüller
> lift z = [u] and a series X^e A + p, A a unit, to ξ times a unit.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 111)**

```lean
structure Chart where
  (f) (seriesMap : (WittFq f)⟦X⟧ →ₐ[WittFq f] Ainf) (unitSeries) not_isUnit_z :
    ¬IsUnit (seriesMap X)
  (varpiFlat e) associated_xi : Associated (seriesMap (X ^ e * Units.val unitSeries + p.cast)) xi
  seriesMap_X : seriesMap X = teichmuller p varpiFlat
```

## `exists_algHom_X_eq`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 119)**

```lean
lemma exists_algHom_X_eq Λ {R} [CommRing Λ] [CommRing R] [Algebra Λ R] {I} [h : IsAdicComplete I R]
    {z} (hz : z ∈ I) : ∃ e : Λ⟦X⟧ →ₐ[Λ] R, e X = z := let := mk I
  let : UniformSpace Λ := ⊥
  by obtain ⟨⟨⟩⟩ := (IsAdic.isAdicComplete_iff (by rfl)).1 h, DiscreteTopology.instContinuousSMul
     use aeval (isTopologicallyNilpotent_of_mem hz), by simp [coe_aeval]
```

## `exists_chart_of_pow_mul_eq_neg`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 125)**

```lean
lemma exists_chart_of_pow_mul_eq_neg f {x : OC} {e} (v : OCˣ) (h : x ^ e * v = -p) : ∃ ev :
  (WittFq f)⟦X⟧ →ₐ[WittFq f] _, theta (ev X) = x ∧ ∀ A : _ˣ, theta (ev A.1) = v → ∃ c : Chart, c.f =
  f ∧ c.seriesMap ≍ ev ∧ c.varpiFlat.untilt = x ∧ c.e = e ∧ c.unitSeries ≍ A :=
  (untilt_surjective_of_isAIC x).rec fun (u : OFlat) _ ↦ by
  refine (exists_algHom_X_eq _ (h := isAdicComplete_span_singleton ?_) (by bound)).imp fun _ hu ↦
    ⟨?_, fun A _ ↦ ⟨⟨_, _, A, ?_, u, e, associated_of_dvd_dvd ((theta_eq_zero_iff_dvd_of_untilt_dvd
    ?h ?_).1 ?_) (theta_eq_zero_iff_xi_dvd.1 ?h), hu⟩, ?_⟩⟩ <;>
    simp (maxDischargeDepth := 4) [*, -constantCoeff_apply, p_dvd_iff.1, @out ¬IsUnit _,
    mt ((IsUnit.mul · v.isUnit) ∘ .pow e ∘ .map theta)]; use -v, by aesop
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittFq}}\left(f\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittFq}}\left(f\right)\right)
$$

**Lean declaration (line 135)**

```lean
instance : Module.Finite ℤ_[p] (WittFq f)
```

## `WittFq.exists_smul_algebraMap_eq`

**Lemma**

For any parameter of type $\mathord{\text{FrobGal}}$ $m$, parameter $c$, There exists parameter $b$ such that $m \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{Ainf}}, c\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{\_}}, b\right)$.

$$
\begin{gathered}
\forall\, m : \mathord{\text{FrobGal}},\; c, \\
\exists\, b,\quad m \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{Ainf}}, c\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{\_}}, b\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma WittFq.exists_smul_algebraMap_eq (m : FrobGal) c : ∃ b, m • algebraMap (WittFq f) Ainf c =
  algebraMap (WittFq f) _ b
```

## `wittFq_map_residue_injective`

**Lemma**

$\left(\mathord{\text{map}}\left(\mathord{\text{residue}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{flatFq}}\left(f\right).\mathord{\text{subtype}}\right)\right) : \mathord{\text{WittFq}}\left(f\right) \to \mathord{\text{\_}}\right).\mathord{\text{Injective}}$ holds.

$$
\left(\mathord{\text{map}}\left(\mathord{\text{residue}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{flatFq}}\left(f\right).\mathord{\text{subtype}}\right)\right) : \mathord{\text{WittFq}}\left(f\right) \to \mathord{\text{\_}}\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 144)**

```lean
lemma wittFq_map_residue_injective : (map ((residue _).comp (flatFq f).subtype) : WittFq f →
  _).Injective
```

## `FixesLambda`

> The element g of G_p fixes the image of Λ = W(F_{p^𝔣}) in A_inf pointwise.

**Definition of the proposition**

For any parameter $f$, parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, For any parameter $a$, $g \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{Ainf}}, a\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\right)$.

$$
\begin{gathered}
\forall\, f,\; g : \mathord{\text{Gp}}\left(p\right), \\
\forall\, a, \\
g \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(f\right), \mathord{\text{Ainf}}, a\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
abbrev FixesLambda f (g : Gp p) := ∀ a, g • algebraMap (WittFq f) Ainf a = algebraMap _ _ a
```

## `S`

> For a chart, the Λ-subalgebra S of A_inf that is the image of the chart's map Λ[[X]] →
> A_inf.

**Definition**

define $S$ as $\mathord{\text{c.seriesMap.range}}$.

$$
S = \mathord{\text{c.seriesMap.range}}
$$

**Lean declaration (line 154)**

```lean
def S := c.seriesMap.range
```

## `z`

> For a chart, the image z of the variable X, as an element of S.

**Definition**

define $z$ as $\left\langle \mathord{\text{c.seriesMap}}\left(X\right), \mathord{\text{\_}}, \mathord{\text{rfl}} \right\rangle$ with values of type $\mathord{\text{c.S}}$.

$$
z = \left\langle \mathord{\text{c.seriesMap}}\left(X\right), \mathord{\text{\_}}, \mathord{\text{rfl}} \right\rangle
$$

**Lean declaration (line 157)**

```lean
def z : c.S := ⟨c.seriesMap X, _, rfl⟩
```

## `maxIdeal`

> For a chart, the ideal (p, z) of S, which is its maximal ideal.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 160)**

```lean
abbrev maxIdeal := span {↑p, c.z}
```

## `FixesThetaZ`

> The element g of G_p fixes the image of Λ in A_inf pointwise and fixes θ(z), z the
> coordinate of the chart c.

**Definition of the proposition**

For any parameter $g$, $\mathord{\text{FixesLambda}}\left(\mathord{\text{c.f}}, g\right)$ holds and $g \cdot \mathord{\text{theta}}\left(\mathord{\text{c.z}}\right)$ equals $\mathord{\text{theta}}\left(\mathord{\text{c.z}}\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{FixesLambda}}\left(\mathord{\text{c.f}}, g\right) \land g \cdot \mathord{\text{theta}}\left(\mathord{\text{c.z}}\right) = \mathord{\text{theta}}\left(\mathord{\text{c.z}}\right)
\end{gathered}
$$

**Lean declaration (line 164)**

```lean
abbrev FixesThetaZ g := FixesLambda c.f g ∧ g • theta c.z = theta c.z
```

## `IsChartOf`

> The chart is a chart of the field fixed by j(Γ): every g in G_p fixing Λ and θ(z) lies
> in the image of j.

**Definition of the proposition**

For any parameter of type $\Gamma \mathbin{\text{→*}} \mathord{\text{Gp}}\left(p\right)$ $j$, For any parameter $g$, if $\mathord{\text{c.FixesThetaZ}}\left(g\right)$ holds, then $g$ belongs to $\mathord{\text{j.range}}$.

$$
\begin{gathered}
\forall\, j : \Gamma \mathbin{\text{→*}} \mathord{\text{Gp}}\left(p\right), \\
\forall\, g, \\
\mathord{\text{c.FixesThetaZ}}\left(g\right)\;\Longrightarrow \\
g \in \mathord{\text{j.range}}
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
def IsChartOf (j : Γ →* Gp p) := ∀ g, c.FixesThetaZ g → g ∈ j.range
```

## `z_eq_teichmuller`

**Lemma**

$\mathord{\text{c.z}}$ equals $\mathord{\text{teichmuller}}\left(p, \mathord{\text{c.varpiFlat}}\right)$.

$$
\mathord{\text{c.z}} = \mathord{\text{teichmuller}}\left(p, \mathord{\text{c.varpiFlat}}\right)
$$

**Lean declaration (line 170)**

```lean
lemma z_eq_teichmuller : c.z = teichmuller p c.varpiFlat
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{c.e}}\ne 0$.

$$
\mathord{\text{c.e}}\ne 0
$$

**Lean declaration (line 172)**

```lean
instance : NeZero c.e
```

## `xi_mem_span_p_z`

> For a chart, ξ lies in the ideal of A_inf generated by p and z.

**Lemma**

There exists parameter $b$ such that $\uparrow \mathord{\text{c.z}}$ divides $\mathord{\text{xi}} - p \cdot b$.

$$
\exists\, b,\quad \uparrow \mathord{\text{c.z}} \mid \mathord{\text{xi}} - p \cdot b
$$

**Lean declaration (line 176)**

```lean
lemma xi_mem_span_p_z : ∃ b, ↑c.z ∣ xi - p * b
```

## `not_p_dvd_z`

**Lemma**

it is not the case that $\uparrow p$ divides $\mathord{\text{c.z.1}}$.

$$
\neg \uparrow p \mid \mathord{\text{c.z.1}}
$$

**Lean declaration (line 178)**

```lean
lemma not_p_dvd_z : ¬↑p ∣ c.z.1
```

## `seriesEquiv`

> For a chart, the Λ-algebra isomorphism from Λ[[X]] onto S given by the chart's map, which is
> injective.

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 183)**

```lean
def seriesEquiv : (WittFq c.f)⟦X⟧ ≃ₐ[WittFq c.f] c.S := .ofInjective _ (.of_ker _
  fun f h ↦ constantCoeff_divXPowOrder_eq_zero_iff.1 (wittFq_map_residue_injective (by
  obtain _ := c.4, c.not_p_dvd_z, f.X_pow_order_mul_divXPowOrder ▸ h,
    congr(toWittResidue (c.seriesMap $f.divXPowOrder.eq_X_mul_shift_add_const))
  aesop (add simp [seriesMap_X, toWittResidue, z, C_eq_algebraMap, ((residue_eq_zero_iff _).2)]))))
```

## `E`

> For a chart, the image E in S of the series X^e A + p; it equals ξ times a unit of A_inf.

**Definition**

define $E$ as $\mathord{\text{c.z}}^{\mathord{\text{c.e}}} \cdot \mathord{\text{c.seriesEquiv}}\left(\mathord{\text{c.unitSeries}}\right) + p$.

$$
E = \mathord{\text{c.z}}^{\mathord{\text{c.e}}} \cdot \mathord{\text{c.seriesEquiv}}\left(\mathord{\text{c.unitSeries}}\right) + p
$$

**Lean declaration (line 190)**

```lean
@[irreducible, local simp] def E := c.z ^ c.e * c.seriesEquiv c.unitSeries + p
```

## `associated_E_xi`

**Lemma**

$\mathord{\text{Associated}}\left(\uparrow \mathord{\text{c.E}}, \mathord{\text{xi}}\right)$ holds.

$$
\mathord{\text{Associated}}\left(\uparrow \mathord{\text{c.E}}, \mathord{\text{xi}}\right)
$$

**Lean declaration (line 192)**

```lean
lemma associated_E_xi : Associated ↑c.E xi
```

## `theta_E`

**Lemma**

$\mathord{\text{theta}}\left(\mathord{\text{c.E}}\right)$ equals $0$.

$$
\mathord{\text{theta}}\left(\mathord{\text{c.E}}\right) = 0
$$

**Lean declaration (line 194)**

```lean
lemma theta_E : theta c.E = 0
```

## `z_dvd_E_sub_p`

**Lemma**

$\mathord{\text{c.z}}$ divides $\mathord{\text{c.E}} - p$.

$$
\mathord{\text{c.z}} \mid \mathord{\text{c.E}} - p
$$

**Lean declaration (line 196)**

```lean
lemma z_dvd_E_sub_p : c.z ∣ c.E - p
```

## `seriesEquiv_symm_z`

**Lemma**

$\mathord{\text{c.seriesEquiv.symm}}\left(\mathord{\text{c.z}}\right)$ equals $X$.

$$
\mathord{\text{c.seriesEquiv.symm}}\left(\mathord{\text{c.z}}\right) = X
$$

**Lean declaration (line 198)**

```lean
@[simp] lemma seriesEquiv_symm_z : c.seriesEquiv.symm c.z = X
```

## `z_pow_mem_span`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 200)**

```lean
lemma z_pow_mem_span : c.z ^ c.e ∈ span {c.E, ↑p} := by simp [span_insert (_ * _), mem_sup_left]
```

## `exists_z_dvd_sub_const`

**Lemma**

For any parameter $s$, There exists parameter $a$, $t$ such that $s$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right), \mathord{\text{\_}}, a\right) + \mathord{\text{c.z}} \cdot t$.

$$
\begin{gathered}
\forall\, s, \\
\exists\, a, t,\quad s = \mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right), \mathord{\text{\_}}, a\right) + \mathord{\text{c.z}} \cdot t
\end{gathered}
$$

**Lean declaration (line 202)**

```lean
lemma exists_z_dvd_sub_const s : ∃ a t, s = algebraMap (WittFq c.f) _ a + c.z * t
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{c.maxIdeal.IsMaximal}}$.

$$
\mathord{\text{c.maxIdeal.IsMaximal}}
$$

**Lean declaration (line 205)**

```lean
instance : c.maxIdeal.IsMaximal
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAdicComplete}}\left(\mathord{\text{c.maxIdeal}}, \mathord{\text{c.S}}\right)$.

$$
\mathord{\text{IsAdicComplete}}\left(\mathord{\text{c.maxIdeal}}, \mathord{\text{c.S}}\right)
$$

**Lean declaration (line 210)**

```lean
instance : IsAdicComplete c.maxIdeal c.S
```

## `exists_maxIdeal_pow_le`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 217)**

```lean
lemma exists_maxIdeal_pow_le n : ∃ N, c.maxIdeal ^ N • ⊤ ≤ (span {↑p, xi} ^ n).restrictScalars
  c.S := ⟨_, by simpa [← pow_mul] using!
  pow_right_mono (exists_pow_le_of_le_radical_of_fg (span_le.2 (pair_subset ⟨1, by aesop⟩
  (mem_radical_of_not_isUnit c.4 (by simp)))) ⟨{_, _}, by aesop⟩).choose_spec n⟩
```

## `Instance 10`

**Typeclass instance**

provide an instance of $\mathord{\text{IsHausdorff}}\left(\mathord{\text{c.maxIdeal}}, \mathord{\text{Ainf}}\right)$.

$$
\mathord{\text{IsHausdorff}}\left(\mathord{\text{c.maxIdeal}}, \mathord{\text{Ainf}}\right)
$$

**Lean declaration (line 222)**

```lean
instance : IsHausdorff c.maxIdeal Ainf
```

## `exists_adicBasis_coord_eq_self`

> For a chart, A_inf has a topological basis over S, for the maximal ideal 𝔪 of S, one of
> whose coordinates λ_i: A_inf → S is the identity on S.

**Lemma**

There exists parameter of type $\mathord{\text{AdicBasis}}\left(\mathord{\text{c.maxIdeal}}, \mathord{\text{Ainf}}\right)$ $d$ such that There exists parameter $i$ such that For any parameter of type $\mathord{\text{c.S}}$ $s$, $\mathord{\text{d.coord}}\left(i, s\right)$ equals $s$.

$$
\exists\, d : \mathord{\text{AdicBasis}}\left(\mathord{\text{c.maxIdeal}}, \mathord{\text{Ainf}}\right),\quad \exists\, i,\quad \forall\, s : \mathord{\text{c.S}},\quad \mathord{\text{d.coord}}\left(i, s\right) = s
$$

**Lean declaration (line 227)**

```lean
lemma exists_adicBasis_coord_eq_self : ∃ d : AdicBasis c.maxIdeal Ainf, ∃ i, ∀ s : c.S,
  d.coord i s = s
```

## `adicBasis`

> For a chart, a chosen (p, z)-adic topological basis (b_i) of A_inf over S with its S-linear
> coordinates λ_i.

**Definition**

define $\mathord{\text{adicBasis}}$ as $\mathord{\text{c.exists\_adicBasis\_coord\_eq\_self.choose}}$.

$$
\mathord{\text{adicBasis}} = \mathord{\text{c.exists\_adicBasis\_coord\_eq\_self.choose}}
$$

**Lean declaration (line 235)**

```lean
def adicBasis := c.exists_adicBasis_coord_eq_self.choose
```

## `oneIndex`

> For a chart, a chosen index i₀ of the chosen topological basis of A_inf over S whose
> coordinate function A_inf → S is the identity on S.

**Definition**

define $\mathord{\text{oneIndex}}$ as $\mathord{\text{c.exists\_adicBasis\_coord\_eq\_self.choose\_spec.choose}}$.

$$
\mathord{\text{oneIndex}} = \mathord{\text{c.exists\_adicBasis\_coord\_eq\_self.choose\_spec.choose}}
$$

**Lean declaration (line 239)**

```lean
def oneIndex := c.exists_adicBasis_coord_eq_self.choose_spec.choose
```

## `coord₀`

> The chosen coordinate λ₀ of A_inf over S: an S-linear map A_inf → S that is the identity on
> S.

**Abbreviation**

define $\mathord{\text{coord₀}}$ as $\mathord{\text{c.adicBasis.coord}}\left(\mathord{\text{c.oneIndex}}\right)$.

$$
\mathord{\text{coord₀}} = \mathord{\text{c.adicBasis.coord}}\left(\mathord{\text{c.oneIndex}}\right)
$$

**Lean declaration (line 243)**

```lean
abbrev coord₀ := c.adicBasis.coord c.oneIndex
```

## `coord₀_coe`

**Lemma**

For any parameter $s$, $\mathord{\text{c.coord₀}}\left(\mathord{\text{s.1}}\right)$ equals $s$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{c.coord₀}}\left(\mathord{\text{s.1}}\right) = s
\end{gathered}
$$

**Lean declaration (line 245)**

```lean
lemma coord₀_coe : ∀ s, c.coord₀ s.1 = s
```

## `dvd_iff_coe_dvd`

**Lemma**

For any parameter of type $\mathord{\text{c.S}}$ $a$, $b$, $a$ divides $b$ if and only if $\mathord{\text{a.1}}$ divides $b$.

$$
\begin{gathered}
\forall\, a, b : \mathord{\text{c.S}}, \\
a \mid b \iff \mathord{\text{a.1}} \mid b
\end{gathered}
$$

**Lean declaration (line 247)**

```lean
lemma dvd_iff_coe_dvd {a b : c.S} : a ∣ b ↔ a.1 ∣ b
```

## `φ`

> For a chart, the ring endomorphism of S obtained by restricting the Frobenius φ of A_inf.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 251)**

```lean
def φ : c.S →+* c.S :=
  (frobEnd.comp c.S.val.1).codRestrict _ (let F := c.seriesMap.comp (expand p out)
  have := isAdicComplete_span_singleton (a := F X) (by simp [F, c.4])
  (⟨_, mem_range_of_approx F.toAddMonoidHom (F.toSemilinearMap.2 X) _ (c.exists_z_dvd_sub_const ·
  |>.rec fun a ⟨t, e⟩ ↦ (a.exists_smul_algebraMap_eq _).imp' C fun _ _ ↦ ⟨t, by
  simpa [F, e, C_eq_algebraMap, z, seriesMap_X]⟩) · |>.choose_spec⟩))
```

## `frobE`

> The element φ^n(E) of S, the image of E under the n-th power of the Frobenius φ of S.

**Definition**

Given parameter $n$, define $\mathord{\text{frobE}}\left(n\right)$ as $\left(\mathord{\text{c.φ}}^{n}\right)\left(\mathord{\text{c.E}}\right)$.

$$
\mathord{\text{frobE}}\left(n\right) = \left(\mathord{\text{c.φ}}^{n}\right)\left(\mathord{\text{c.E}}\right)
$$

**Lean declaration (line 259)**

```lean
def frobE n := (c.φ ^ n) c.E
```

## `coe_φ_pow`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 261)**

```lean
lemma coe_φ_pow n : ∀ r, ((c.φ ^ n) r).1 = frobEnd^[n] ↑r := by induction n <;> aesop
```

## `dvd_smul_sub_of_fixesLambda`

> If g in G_p fixes Λ = W(F_{p^𝔣}) pointwise and d in A_inf divides gz − z, then d divides gs
> − s for every s in the ring S of the chart.

**Lemma**

For any parameter $d$, parameter of type $\mathord{\text{FixesLambda}}\left(\mathord{\text{c.f}}, g\right)$ $k$, parameter of type $\mathord{\text{c.S}}$ $s$, assuming $d$ divides $g \cdot \mathord{\text{c.z.1}} - \mathord{\text{c.z}}$ (denoted by $h$), $d$ divides $g \cdot s - s$.

$$
\begin{gathered}
\forall\, d,\; h : d \mid g \cdot \mathord{\text{c.z.1}} - \mathord{\text{c.z}},\; k : \mathord{\text{FixesLambda}}\left(\mathord{\text{c.f}}, g\right),\; s : \mathord{\text{c.S}}, \\
d \mid g \cdot s - s
\end{gathered}
$$

**Lean declaration (line 265)**

```lean
lemma dvd_smul_sub_of_fixesLambda {d} (h : d ∣ g • c.z.1 - c.z) (k : FixesLambda c.f g) (s : c.S) :
  d ∣ g • s - s
```

## `smul_theta_of_fixesThetaZ`

> If g in G_p fixes the image of Λ in A_inf pointwise and fixes θ(z), then g fixes θ(s) for
> every s in S.

**Lemma**

For any parameter of type $\mathord{\text{c.FixesThetaZ}}\left(g\right)$ $h$, parameter of type $\mathord{\text{c.S}}$ $s$, $g \cdot \mathord{\text{theta}}\left(s\right)$ equals $\mathord{\text{theta}}\left(s\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{c.FixesThetaZ}}\left(g\right),\; s : \mathord{\text{c.S}}, \\
g \cdot \mathord{\text{theta}}\left(s\right) = \mathord{\text{theta}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 273)**

```lean
lemma smul_theta_of_fixesThetaZ (h : c.FixesThetaZ g) (s : c.S) : g • theta s = theta s
```

## `weierstrass_division`

> Weierstrass division by φ^n E: for s in S and N = p^n e there is a unique polynomial r over
> Λ of degree < N with φ^n E dividing s − r(z) in S.

**Lemma**

For any parameter $n$, parameter $N$, parameter $s$, assuming $p^{n} \cdot \mathord{\text{c.e}}$ equals $N$ (denoted by $e$), There is a unique parameter of type $\mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right)\left[X\right]\left(\mathord{\text{\_N}}\right)$ $r$ such that $\mathord{\text{c.frobE}}\left(n\right)$ divides $s - \mathord{\text{r.1.aeval}}\left(\mathord{\text{c.z}}\right)$.

$$
\begin{gathered}
\forall\, n,\; N,\; e : p^{n} \cdot \mathord{\text{c.e}} = N,\; s, \\
\exists!\, r : \mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right)\left[X\right]\left(\mathord{\text{\_N}}\right),\quad \mathord{\text{c.frobE}}\left(n\right) \mid s - \mathord{\text{r.1.aeval}}\left(\mathord{\text{c.z}}\right)
\end{gathered}
$$

**Lean declaration (line 280)**

```lean
lemma weierstrass_division n {N} (e : p ^ n * c.e = N) s : ∃! r : (WittFq c.f)[X]_N,
  c.frobE n ∣ s - r.1.aeval c.z
```

## `exists_dvd_sub_sum_z_pow`

**Lemma**

For any parameter $n$, parameter $N$, parameter $s$, assuming $p^{n} \cdot \mathord{\text{c.e}}$ equals $N$ (denoted by $e$), There exists parameter of type $\mathord{\text{Fin}}\left(N\right) \to \mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right)$ $w$ such that $\mathord{\text{c.frobE}}\left(n\right)$ divides $s - \sum_{i} w\left(i\right) \cdot \mathord{\text{c.z}}^{\mathord{\text{i.1}}}$.

$$
\begin{gathered}
\forall\, n,\; N,\; e : p^{n} \cdot \mathord{\text{c.e}} = N,\; s, \\
\exists\, w : \mathord{\text{Fin}}\left(N\right) \to \mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right),\quad \mathord{\text{c.frobE}}\left(n\right) \mid s - \sum_{i} w\left(i\right) \cdot \mathord{\text{c.z}}^{\mathord{\text{i.1}}}
\end{gathered}
$$

**Lean declaration (line 292)**

```lean
lemma exists_dvd_sub_sum_z_pow n {N} (e : p ^ n * c.e = N) s : ∃ w : Fin N → WittFq c.f, c.frobE n ∣
  s - ∑ i, w i • c.z ^ i.1
```

## `hodgeMatrix`

> For a square matrix W over B_dR^+ and integers k_i, the matrix W·diag(t^k_i) over B_dR.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 306)**

```lean
def hodgeMatrix (W : Matrix ι ι BdRPlus) (k : ι → ℤ) := W.map (↑) * diagonal (tUnit ^ k · |>.1)
```

## `IsHodgeTateFrame`

> For square matrices N, P over C_p, integers k_i and g in G_p, the relation
> N·gP·diag(χ(g)^k_i) = P.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Matrix}}\left(\iota, \iota, \mathord{\text{ℂ\_}}\left[p\right]\right)$ $N$, $P$, parameter of type $\iota \to \mathbb{Z}$ $k$, parameter $g$, For any parameter $w$, $P \cdot \mathord{\text{ᵥ}}\left(i \mapsto \left(\mathord{\text{cyclotomicGp}}\left(g\right)^{-k\left(i\right)}\right).1 \cdot g \cdot w\left(i\right)\right)$ equals $N \cdot \mathord{\text{ᵥ}}\left(g\right) \cdot P \cdot \mathord{\text{ᵥ}}\left(w\right)$.

$$
\begin{gathered}
\forall\, N, P : \mathord{\text{Matrix}}\left(\iota, \iota, \mathord{\text{ℂ\_}}\left[p\right]\right),\; k : \iota \to \mathbb{Z},\; g, \\
\forall\, w, \\
P \cdot \mathord{\text{ᵥ}}\left(i \mapsto \left(\mathord{\text{cyclotomicGp}}\left(g\right)^{-k\left(i\right)}\right).1 \cdot g \cdot w\left(i\right)\right) = N \cdot \mathord{\text{ᵥ}}\left(g\right) \cdot P \cdot \mathord{\text{ᵥ}}\left(w\right)
\end{gathered}
$$

**Lean declaration (line 310)**

```lean
abbrev IsHodgeTateFrame (N P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) g :=
  ∀ w, P *ᵥ (fun i ↦ (cyclotomicGp g ^ (-k i)).1 • g • w i) = N *ᵥ g • P *ᵥ w
```

## `isHodgeTateFrame_of_hodgeMatrix`

> Let W be a matrix over B_dR^+, k_i integers, N a matrix over Q̄_p and g in G_p. If H =
> W·diag(t^k_i) satisfies N·gH = H, then N·gθ(W)·diag(χ(g)^k_i) = θ(W) over C_p.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 318)**

```lean
lemma isHodgeTateFrame_of_hodgeMatrix {W k} {N : Matrix ι ι A} {g} (h : N.map (↑) * g • hodgeMatrix
  W k = hodgeMatrix W k) : IsHodgeTateFrame (N.map ((↑) : A → PadicAlgCl p)) (W.map thetaBdR) k g :=
  fun _ ↦ by ext i; simpa [← (by simpa [algebraMap_apply A (PadicAlgCl p) BdR, smul_tUnit_zpow,
  ← mul_assoc, ← sum_mul, ← map_mul, ← map_sum, algebraMap_apply _ BdRPlus
                                   BdR, -val_zpow_eq_zpow_val] using congrFun₂ h i)] using! sum_comm
```

## `exists_hodge_frame`

> Hodge frame: let j have open image, F be coarser than the near-1 filter, U in GL(B_dR) with
> N(g)·gU = U for F-almost all g, N(g) over Q̄_p. Then UY = W·diag(t^k_i), again invariant,
> with W in GL(B_dR^+) and Y in SL(Z̄_p) fixed for F-almost all g.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 327)**

```lean
lemma exists_hodge_frame Γ [Group Γ] [OverGp Γ p] {F} (hF : nearOne Γ ≤ F) {U} {N : Γ → Matrix ι ι
  A} (hU : IsUnit U) (h : ∀ᶠ g in F, (N g).map ((↑) : A → BdR) * U.map (toGp g • ·) = U) : ∃ Y :
  SpecialLinearGroup ι _, ∃ W k, IsUnit W ∧ (∀ᶠ g in F, Y.1.map (toGp g) = Y) ∧ U * Y.1.map (↑) =
  hodgeMatrix W k ∧ (∀ᶠ g in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k) ∧
  ∀ i l, ‖Y i l‖ ≤ 1 := by
  choose b W hW using IsLocalization.exist_integer_multiples_of_finite BdRPlus⁰ U.uncurry
  have t := prime_tPeriod
  let ⟨d, u, hu⟩ := eq_unit_mul_pow_irreducible (ne_zero b.2) t.irreducible
  refine ((InvImage.wf det wellFounded_dvdNotUnit).has_min {W | ∃ Y k, Y.1 ∈ (intQpBar p).matrix ∧
    _ ∧ _} ⟨of (u.2 • W.curry), 1, -↑d, by
    have := t.1; simp [← ext_iff, *, tUnit, uncurry, field]⟩).elim
    fun W ⟨⟨Y, k, hY, hg, e⟩, hm⟩ ↦ ⟨Y, W, k, (fun H ↦ ⟨?_, hg, e, H, hY⟩) (h.mp (hg.mono
    fun g y h ↦ e ▸ .trans (by simp [← ext_iff]) congr($h * $(y).map _)))⟩
  simp [isUnit_iff_isUnit_det, thetaBdR.map_det, ← exists_mulVec_eq_zero_iff]
  refine fun _ ↦ mt (le_of_hodgeTate_stable ((nhds_one_le_map_nearOne Γ).trans (map_mono hF)) _
    (toLin' _).ker ⊥ (fun v y ↦ H.mono fun _ h ↦
    (isHodgeTateFrame_of_hodgeMatrix h v).trans (by aesop)) (fun a i z n _ _ f ↦ ?_) ·)
  choose V w using fun m ↦ associated_xi_tPeriod.dvd'.trans ((thetaBdR_eq_zero_iff (x :=
    (↑) ∘ a ⬝ᵥ W m)).1 (by simpa [mul_comm] using congr($z m)))
  have hd := (funext w ▸ det_updateCol_sum W i _).symm.trans (det_updateCol_smul ..)
  simp [*, mul_comm] at hd
  cases hm _ ⟨⟨Y * updateCol 1 i a, by simpa [← cramer_apply]⟩, k + Pi.single i 1,
    mul_mem hY (by simpa [updateCol_apply, ite_mem, one_apply] using! n ·),
    (hg.and (.all f)).mono (by simp_all [map_updateCol]), by
    simp [← mul_assoc]; ext _ l; by_cases l = i <;> simp [one_apply, zpow_add₀, *]
    erw [mul_rotate', ← map_mul, ← w]; simp [← IsScalarTower.algebraMap_apply]; grind⟩ ⟨((hU.map
    detMonoidHom).ne_zero <| by simpa [← map_det, ← mapMatrix_apply, ·, *] using congr(det $e)), _,
    t.2.1, mul_comm tPeriod _ ▸ hd⟩
```

## Lean context

```lean
noncomputable section

section

open Filter Module Submodule LinearMap Fintype Finset Set RingHomClass FaithfulSMul Fint

variable {p} [ThePrime p] {Γ R T ι} [Group Γ] [CommRing R] [AddCommGroup T] [Module
  R T] [Algebra ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}
  [A : Algebra.IsAlgebraic ℤ_[p] R]

variable (γ) in lemma exists_algHom_lift : ∃ δ : R →ₐ[ℤ_[p]] PadicAlgCl p, ∀ r, γ r = δ r :=
  ((AlgEquiv.arrowCongr .refl (.ofInjectiveField (Algebra.algHom _ (PadicAlgCl p) _))).surjective
  (γ.codRestrict _ fun r ↦ IsAIC.mem_range_of_isIntegralElem (((A.1 r).algHom γ).extendScalars
  (algebraMap_injective ..)).isIntegral)).imp fun _ h _ ↦ congr(($h _).1).symm

omit A

variable [F : Module.Finite R T]

end

attribute [-simp] IsUnit.dvd Algebra.mul_smul_comm Algebra.smul_mul_assoc

namespace Lift

open Ainf Set Ideal Fact NeZero IsLocalRing PowerSeries Witt WittVector WithIdeal

variable {p} [ThePrime p] (f : ℕ+)

attribute [local simp] image_pair Ideal.map_pow mem_span_singleton mul_sub
  PadicInt.maximalIdeal_eq_span_p IsUnit.map Ainf.isUnit_iff_isUnit_constantCoeff ne

variable {f} (c : Chart) {Γ : Type} [Group Γ] {g : Gp p}

namespace Chart

open Polynomial hiding C X

end Chart

end Lift

open Matrix nonZeroDivisors BdRPlus IsDiscreteValuationRing IsScalarTower Finset RingHom Function
  Units Filter algebraMap

variable {p} [ThePrime p] {ι} [Fintype ι] {A} [CommRing A] [Algebra A (PadicAlgCl p)]
  [Algebra A BdR] [IsScalarTower A (PadicAlgCl p) BdR]

attribute [local simp] hodgeMatrix smul_sum comp_def Matrix.mul_apply diagonal dotProduct mul_sum
  mulVec sum_mul mul_assoc Algebra.smul_def
```
