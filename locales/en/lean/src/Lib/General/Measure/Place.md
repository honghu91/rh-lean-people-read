# Mathematical notes on `Place.lean`

Source file `src/Lib/General/Measure/Place.lean`

Declarations identified: 36.
Declarations shown in the original Lean: 16.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> This file: Leray measures on hermitian quadrics disintegrate volume, uniquely, over an axiomatised
> place (`Place`).

## `TraceOne`

> A choice of an element τ with τ + τ̄ = 1 in a commutative ring with involution.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 11)**

```lean
class TraceOne A [CommRing A] [StarRing A] where (τ : A) (tau_add_star : τ + star τ = 1)
```

## `Instance 1`

**Typeclass instance**

Given parameter $A$, $A$ is a field, an instance of $\mathord{\text{CharZero}}\left(A\right)$ is available, an instance of $\mathord{\text{StarRing}}\left(A\right)$ is available, provide an instance of $\mathord{\text{TraceOne}}\left(A\right)$.

$$
\mathord{\text{TraceOne}}\left(A\right)
$$

**Lean declaration (line 13)**

```lean
instance {A} [Field A] [CharZero A] [StarRing A] : TraceOne A
```

## `Place`

> A place: a locally compact Polish commutative ring with involution and Haar measure, with τ
> + τ̄ = 1, a skew unit δ, a Haar measure ν on skew elements, a modulus md, a unitary
> character ψ and a Plancherel constant c.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 21)**

```lean
class Place extends IsTopologicalRing A, ContinuousStar A, LocallyCompactSpace A, PolishSpace A,
    BorelSpace A, (@volume A _).IsAddHaarMeasure, TraceOne A where
  (skewUnit : Aˣ) (skewMeasure : Measure (skewAdjoint A)) (md : A →* ℝ≥0∞) (ψ : AddChar A ℂ) (c)
  [haar : IsAddHaarMeasure skewMeasure] (continuous_psi : Continuous ψ) (measurable_md :
    Measurable md) star_skewUnit : star skewUnit.1 = -skewUnit
  measurePreserving_split :
    MeasurePreserving (fun p ↦ τ * skewUnit⁻¹ * p.1 + p.2) (skewMeasure.prod skewMeasure)
  md_star_and_neg x : md (star x) = md x ∧ md (-x) = md x
  map_mulVec_volume (n : Type) [Fintype n] (M : Matrix n n A) : IsUnit M.det →
    volume.map (M *ᵥ ·) = (md M.det)⁻¹ • volume
  ae_isUnit : ∀ᵐ t : A, IsUnit t
  exists_locallyIntegrable_bound : ∃ g : A → ℝ, LocallyIntegrable g ∧ ∀ u : Aˣ,
    (md u)⁻¹ ≤ ‖g u‖ₑ ^ 2
  norm_psi x : ‖ψ x‖ = 1
  exists_plancherel_kernel : ∃ G : A → ℝ, Continuous G ∧ Integrable G ∧ 0 ≤ G ∧ G 0 = 1 ∧
    ∫⁻ z, ‖∫ v, G v * ψ (star v * z)‖ₑ ≤ c
```

## `skewPart`

> The skew element x − x̄ attached to x.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 43)**

```lean
abbrev skewPart (x : A) : skewAdjoint A := ⟨x - star x, by simp [skewAdjoint]⟩
```

## `isClosed_skewAdjoint`

**Typeclass instance**

provide an instance of $\mathord{\text{IsClosed}}\left(\left(\mathord{\text{skewAdjoint}}\left(A\right) : \mathord{\text{Set}}\left(A\right)\right)\right)$.

$$
\mathord{\text{IsClosed}}\left(\left(\mathord{\text{skewAdjoint}}\left(A\right) : \mathord{\text{Set}}\left(A\right)\right)\right)
$$

**Lean declaration (line 45)**

```lean
instance isClosed_skewAdjoint : IsClosed (skewAdjoint A : Set A)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{PolishSpace}}\left(\mathord{\text{skewAdjoint}}\left(A\right)\right)$.

$$
\mathord{\text{PolishSpace}}\left(\mathord{\text{skewAdjoint}}\left(A\right)\right)
$$

**Lean declaration (line 48)**

```lean
instance : PolishSpace (skewAdjoint A)
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{LocallyCompactSpace}}\left(A\right)$ is available, provide an instance of $\mathord{\text{LocallyCompactSpace}}\left(\mathord{\text{skewAdjoint}}\left(A\right)\right)$.

$$
\mathord{\text{LocallyCompactSpace}}\left(\mathord{\text{skewAdjoint}}\left(A\right)\right)
$$

**Lean declaration (line 50)**

```lean
instance [LocallyCompactSpace A] : LocallyCompactSpace (skewAdjoint A)
```

## `measurableEmbedding_units_val`

**Lemma**

$\mathord{\text{MeasurableEmbedding}}\left(\mathord{@}\mathord{\text{val}}\left(A, \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{MeasurableEmbedding}}\left(\mathord{@}\mathord{\text{val}}\left(A, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 58)**

```lean
lemma measurableEmbedding_units_val : MeasurableEmbedding (@val A _)
```

## `measurable_inverse`

**Lemma**

$\mathord{\text{Measurable}}\left(\mathord{@}\mathord{\text{inverse}}\left(A, \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Measurable}}\left(\mathord{@}\mathord{\text{inverse}}\left(A, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 61)**

```lean
@[fun_prop] lemma measurable_inverse : Measurable (@inverse A _)
```

## `lintegral_eq_mul_lintegral_map`

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 64)**

```lean
lemma lintegral_eq_mul_lintegral_map {f c g} (h : ζ.map f = c⁻¹ • ζ) (n : c ≠ 0 ∧ c ≠ ∞) :
    lintegral ζ g = c * lintegral (ζ.map f) g := by simp [*, ENNReal.mul_inv_cancel_left]
```

## `lintegral_congr_of_ae_imp`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 67)**

```lean
lemma lintegral_congr_of_ae_imp {p : Z → _} {f g} (h : ∀ᵐ x ∂ζ, p x) (k : ∀ x, p x → f x = g x) :
    lintegral ζ f = lintegral ζ g := lintegral_congr_ae (h.mono k)
```

## `lintegral_le_of_ae_imp`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 70)**

```lean
lemma lintegral_le_of_ae_imp {p : Z → _} {f g} (h : ∀ᵐ x ∂ζ, p x) (k : ∀ x, p x → f x ≤ g x) :
    lintegral ζ f ≤ lintegral ζ g := lintegral_mono_ae (h.mono k)
```

## `continuous_lintegral_and_lt_top`

> Let F ≥ 0 be jointly continuous in a skew element x of A and y in Z, vanishing for y outside
> a compact set k, and ζ finite on compact sets. Then x ↦ ∫ F(x, y) dζ(y) is finite and
> continuous.

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 77)**

```lean
lemma continuous_lintegral_and_lt_top [TopologicalSpace Z] [T2Space Z] [BorelSpace Z]
  [IsFiniteMeasureOnCompacts ζ] {k} {F : skewAdjoint A → Z → NNReal} (h : IsCompact k) (c :
  Continuous ↿F) (s : ∀ x y, F x y ≠ 0 → y ∈ k) : Continuous (∫⁻ y, F · y ∂ζ) ∧ ∀ x, ∫⁻ y, F x y ∂ζ
  < ∞ := by simpa [fun x ↦ lintegral_coe_eq_integral (μ := ζ) (F x) (HasCompactSupport.integrable
  (.intro h (mod_cast by grind)))] using! continuous_ofReal.comp (continuousOn_univ.1
  (continuousOn_integral_of_compact_support h (by fun_prop) (mod_cast by grind)))
```

## `measurePreserving_sumElim`

> For a place A and finite index sets ι, κ, joining two vectors is a volume-preserving map
> from A^ι × A^κ to A^(ι ⊔ κ).

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 86)**

```lean
lemma measurePreserving_sumElim : MeasurePreserving fun p : (ι → A) × (κ → A) ↦ p.1 ⊕ᵥ p.2 :=
  volume_measurePreserving_sumPiEquivProdPi_symm fun _ ↦ A
```

## `measurable_sumElim_pair`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 89)**

```lean
@[fun_prop] lemma measurable_sumElim_pair : Measurable fun p : (ι → A) × (κ → A) ↦ p.1 ⊕ᵥ p.2 :=
  measurePreserving_sumElim.1
```

## `measurePreserving_pair_sumElim`

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 92)**

```lean
lemma measurePreserving_pair_sumElim : MeasurePreserving fun r :
  A × A × (ι → A) ↦ ![r.1, r.2.1] ⊕ᵥ r.2.2 := (measurePreserving_sumElim.comp
  ((volume_preserving_finTwoArrow A).symm.prod (.id _))).comp volume_preserving_prodAssoc.symm
```

## `planeSumGram`

> The Gram matrix of a hyperbolic plane plus the form T: block diagonal with blocks (0 1; 1 0)
> and T.

This declaration is shown in the original Lean. Unsupported symbol !.

**Lean declaration (line 98)**

```lean
abbrev planeSumGram := fromBlocks !![0, 1; 1, 0] 0 0 T
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{BorelSpace}}\left(U\left(T\right)\right)$.

$$
\mathord{\text{BorelSpace}}\left(U\left(T\right)\right)
$$

**Lean declaration (line 100)**

```lean
instance : BorelSpace (U T)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{SigmaFinite}}\left(\mathord{\text{P.skewMeasure}}\right)$.

$$
\mathord{\text{SigmaFinite}}\left(\mathord{\text{P.skewMeasure}}\right)
$$

**Lean declaration (line 106)**

```lean
instance : SigmaFinite P.skewMeasure
```

## `flatChart`

> Flat chart of the quadric h(v, v) = Γ := δ⁻¹b in a hyperbolic plane e, e' plus T: (t, w,
> a) ↦ (t̄⁻¹τ(Γ − h(w, w)) + ta)e + te' + w, a skew.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 118)**

```lean
noncomputable def flatChart : (A × (ι → A)) × skewAdjoint A → Fin 2 ⊕ ι → A
  | ((t, w), a) => ![(star t)⁻¹ʳ * τ * (skewUnit⁻¹.1 * b - star w ⬝ᵥ T *ᵥ w) + t * a, t] ⊕ᵥ w
```

## `quadricMeasure`

> The measure δ_Γ on the quadric h(v, v) = Γ: the image of dt dw dν(a) under the flat chart
> `Place.flatChart`.

**Abbreviation**

define $\mathord{\text{quadricMeasure}}$ as $\mathord{\text{volume.prod}}\left(\mathord{\text{skewMeasure}}\right).\mathord{\text{map}}\left(\mathord{\text{flatChart}}\left(T, b\right)\right)$.

$$
\mathord{\text{quadricMeasure}} = \mathord{\text{volume.prod}}\left(\mathord{\text{skewMeasure}}\right).\mathord{\text{map}}\left(\mathord{\text{flatChart}}\left(T, b\right)\right)
$$

**Lean declaration (line 123)**

```lean
noncomputable abbrev quadricMeasure := (volume.prod skewMeasure).map (flatChart T b)
```

## `IsDisintegration`

> The measures l_β (β skew) disintegrate μ along h(x, x) = x*Jx: finite on compact sets,
> weakly continuous in β, ∫ f(h(x, x), x) dμ = ∬ f(δ⁻¹β, x) dl_β dν(β) for measurable f ≥ 0.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 127)**

```lean
structure IsDisintegration J (l : skewAdjoint A → Measure (ι → A)) where
  continuousOn_lintegral {f : _ → NNReal} : Continuous f → HasCompactSupport f →
    Continuous (∫⁻ x, f x ∂l ·) ∧ ∀ b, ∫⁻ x, f x ∂l b < ∞
  lintegral_eq f : Measurable f → ∫⁻ x, f (star x ⬝ᵥ J *ᵥ x, x) ∂μ = ∫⁻ b, ∫⁻ x,
    f (skewUnit⁻¹.1 * b, x) ∂l b ∂skewMeasure
```

## `measurePreserving_mulVec`

**Lemma**

assuming $\mathord{\text{star}}\left(\mathord{\text{T.det}}\right) \cdot \mathord{\text{T.det}}$ equals $1$ (denoted by $h$), $\mathord{\text{MeasurePreserving}}\left(\left(T \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{star}}\left(\mathord{\text{T.det}}\right) \cdot \mathord{\text{T.det}} = 1, \\
\mathord{\text{MeasurePreserving}}\left(\left(T \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma measurePreserving_mulVec (h : star T.det * T.det = 1) : MeasurePreserving (T *ᵥ ·)
```

## `md_inv`

**Lemma**

$\mathord{\text{P.md}}\left(\uparrow u^{-1}\right)$ equals $\mathord{\text{P.md}}\left(u\right)^{-1}$.

$$
\mathord{\text{P.md}}\left(\uparrow u^{-1}\right) = \mathord{\text{P.md}}\left(u\right)^{-1}
$$

**Lean declaration (line 139)**

```lean
@[simp] lemma md_inv : P.md ↑u⁻¹ = (P.md u)⁻¹
```

## `md_ne_zero_and_ne_top`

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 141)**

```lean
@[simp] lemma md_ne_zero_and_ne_top : P.md u ≠ 0 ∧ P.md u ≠ ∞ := isUnit_iff.1 ⟨u.map _, rfl⟩
```

## `map_mul_volume`

**Lemma**

$\mathord{\text{volume.map}}\left(\left(\mathord{\text{u.1}} \cdot \mathord{\cdot}\right)\right)$ equals $\mathord{\text{P.md}}\left(u\right)^{-1} \cdot \mathord{\text{volume}}$.

$$
\mathord{\text{volume.map}}\left(\left(\mathord{\text{u.1}} \cdot \mathord{\cdot}\right)\right) = \mathord{\text{P.md}}\left(u\right)^{-1} \cdot \mathord{\text{volume}}
$$

**Lean declaration (line 143)**

```lean
lemma map_mul_volume : volume.map (u.1 * ·) = (P.md u)⁻¹ • volume
```

## `star_skewUnit_inv`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{skewUnit}}^{-1}.1\right)$ equals $-\mathord{\text{P.skewUnit}}^{-1}.1$.

$$
\mathord{\text{star}}\left(\mathord{\text{skewUnit}}^{-1}.1\right) = -\mathord{\text{P.skewUnit}}^{-1}.1
$$

**Lean declaration (line 148)**

```lean
@[simp] lemma star_skewUnit_inv : star skewUnit⁻¹.1 = -P.skewUnit⁻¹.1
```

## `map_skewMeasure_mul_unit`

> For a unit u with ū = u, the image of the Haar measure ν on the skew elements under
> multiplication by u (written as the skew projection of τuβ) is md(u)^{−1/2} ν.

**Lemma**

assuming $\mathord{\text{star}}\left(\mathord{\text{u.1}}\right)$ equals $u$ (denoted by $h$), $\mathord{\text{skewMeasure.map}}\left(\left(\mathord{\text{skewPart}} \mathbin{<\!|} \mathord{\text{P.τ}} \cdot u \cdot \mathord{\cdot}.1\right)\right)$ equals $\left(\mathord{\text{P.md}}\left(u\right)^{\left(2^{-1} : \mathbb{R}\right)}\right)^{-1} \cdot \mathord{\text{skewMeasure}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{star}}\left(\mathord{\text{u.1}}\right) = u, \\
\mathord{\text{skewMeasure.map}}\left(\left(\mathord{\text{skewPart}} \mathbin{<\!|} \mathord{\text{P.τ}} \cdot u \cdot \mathord{\cdot}.1\right)\right) = \left(\mathord{\text{P.md}}\left(u\right)^{\left(2^{-1} : \mathbb{R}\right)}\right)^{-1} \cdot \mathord{\text{skewMeasure}}
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma map_skewMeasure_mul_unit (h : star u.1 = u) : skewMeasure.map (skewPart <| P.τ * u * ·.1) =
  (P.md u ^ (2⁻¹ : ℝ))⁻¹ • skewMeasure
```

## `measurable_flatChart`

**Lemma**

$\mathord{\text{Measurable}}\left(p : \mathord{\text{\_}} \times \mathord{\text{\_}} \mapsto \mathord{\text{flatChart}}\left(T, \mathord{\text{p.1}}, \mathord{\text{p.2}}\right)\right)$ holds.

$$
\mathord{\text{Measurable}}\left(p : \mathord{\text{\_}} \times \mathord{\text{\_}} \mapsto \mathord{\text{flatChart}}\left(T, \mathord{\text{p.1}}, \mathord{\text{p.2}}\right)\right)
$$

**Lean declaration (line 162)**

```lean
@[fun_prop] lemma measurable_flatChart : Measurable fun p : _ × _ ↦ flatChart T p.1 p.2
```

## `skewUnitMul`

> For Γ in A with Γ̄ = Γ, the skew element δΓ, where δ is the skew unit of the place.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 166)**

```lean
@[simps] def skewUnitMul (Γ : A) (e : star Γ =
  Γ := by apply IsHermitian.apply IsHermUnit.conjTranspose_eq) : skewAdjoint A :=
  ⟨P.skewUnit * Γ, by simp [skewAdjoint, star_skewUnit, e]⟩
```

## `form_flatChart`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 170)**

```lean
lemma form_flatChart (hT : Tᴴ = T) {p} (h : IsUnit p.1.1) :
  star (flatChart T b p) ⬝ᵥ planeSumGram T *ᵥ flatChart T b p =
  skewUnit⁻¹.1 * b := by simp [flatChart, fromBlocks_mulVec, star_sumElim, inverse_star]; grind
```

## `skewMeasure_le_of_sub_mem`

> Let S be a set of skew elements and u a unit with u(τδ⁻¹β + β') in C for all β, β' in S − S.
> If vol(C)/md(u) ≤ x², then ν(S) ≤ x.

**Lemma**

For any parameter $S$, $C$, $x$, assuming For any parameter $p$, if $p$ belongs to $S \times \mathord{\text{ˢ}}\left(S\right)$, then For any parameter $q$, if $q$ belongs to $S \times \mathord{\text{ˢ}}\left(S\right)$, then $u \cdot \left(\mathord{\text{P.τ}} \cdot \mathord{\text{skewUnit}}^{-1}.1 \cdot \left(p - q\right).1.1 + \left(p - q\right).2.1\right)$ belongs to $C$ (denoted by $h$) and $\mathord{\text{P.md}}\left(u\right)^{-1} \cdot \mathord{\text{volume}}\left(C\right)$ is less than or equal to $x^{2}$ (denoted by $e$), $\mathord{\text{skewMeasure}}\left(S\right)$ is less than or equal to $x$.

$$
\begin{gathered}
\forall\, S, C, x,\; h : \forall\, p,\quad p \in \left(S \times \mathord{\text{ˢ}}\left(S\right)\right) \Longrightarrow \left(\forall\, q,\quad q \in \left(S \times \mathord{\text{ˢ}}\left(S\right)\right) \Longrightarrow u \cdot \left(\mathord{\text{P.τ}} \cdot \mathord{\text{skewUnit}}^{-1}.1 \cdot \left(p - q\right).1.1 + \left(p - q\right).2.1\right) \in C\right),\; e : \mathord{\text{P.md}}\left(u\right)^{-1} \cdot \mathord{\text{volume}}\left(C\right) \le x^{2}, \\
\mathord{\text{skewMeasure}}\left(S\right) \le x
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma skewMeasure_le_of_sub_mem {S C x} (h : ∀ p ∈ S ×ˢ S, ∀ q ∈ S ×ˢ S, u * (P.τ * skewUnit⁻¹.1 *
  (p - q).1.1 + (p - q).2.1) ∈ C) (e : (P.md u)⁻¹ * volume C ≤ x ^ 2) : skewMeasure S ≤ x
```

## `IsDisintegration.finite_on_compacts`

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{IsDisintegration}}\left(\mu, T, l\right)$ $h$, parameter $b$, $\mathord{\text{IsFiniteMeasureOnCompacts}}\left(l\left(b\right)\right)$ holds.

$$
\begin{gathered}
\forall\, l,\; h : \mathord{\text{IsDisintegration}}\left(\mu, T, l\right),\; b, \\
\mathord{\text{IsFiniteMeasureOnCompacts}}\left(l\left(b\right)\right)
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma IsDisintegration.finite_on_compacts {l} (h : IsDisintegration μ T l) b :
  IsFiniteMeasureOnCompacts (l b)
```

## `IsDisintegration.unique`

> Two disintegrations l, l' of the same measure μ along the form with matrix T agree at every
> skew element b.

**Lemma**

For any parameter $l$, $l'$, parameter of type $\mathord{\text{IsDisintegration}}\left(\mu, T, l\right)$ $h$, parameter of type $\mathord{\text{IsDisintegration}}\left(\mu, T, l'\right)$ $k$, $l\left(b\right)$ equals $l'\left(b\right)$.

$$
\begin{gathered}
\forall\, l, l',\; h : \mathord{\text{IsDisintegration}}\left(\mu, T, l\right),\; k : \mathord{\text{IsDisintegration}}\left(\mu, T, l'\right), \\
l\left(b\right) = l'\left(b\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma IsDisintegration.unique {l l'} (h : IsDisintegration μ T l) (k : IsDisintegration μ T l') :
  l b = l' b
```

## `IsDisintegration.map`

**Lemma**

For any parameter $l$, $M$, parameter of type $\mathord{\text{Matrix}}\left(\kappa, \kappa, A\right)$ $J$, parameter of type $\mathord{\text{Matrix}}\left(\iota, \kappa, A\right)$ $L$, parameter of type $\mathord{\text{IsDisintegration}}\left(\mu, T, l\right)$ $h$, assuming $\mathord{\text{Mᴴ}} \cdot J \cdot M$ equals $T$ (denoted by $\mathord{\text{hJ}}$) and $L \cdot M$ equals $1$ (denoted by $\mathord{\text{hL}}$), $\mathord{\text{IsDisintegration}}\left(\left(\mathord{\text{μ.map}}\left(\left(M \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)\right), J, \Gamma \mapsto l\left(\Gamma\right).\mathord{\text{map}}\left(\left(M \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, l, M,\; J : \mathord{\text{Matrix}}\left(\kappa, \kappa, A\right),\; L : \mathord{\text{Matrix}}\left(\iota, \kappa, A\right),\; h : \mathord{\text{IsDisintegration}}\left(\mu, T, l\right),\; \mathord{\text{hJ}} : \mathord{\text{Mᴴ}} \cdot J \cdot M = T,\; \mathord{\text{hL}} : L \cdot M = 1, \\
\mathord{\text{IsDisintegration}}\left(\left(\mathord{\text{μ.map}}\left(\left(M \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)\right), J, \Gamma \mapsto l\left(\Gamma\right).\mathord{\text{map}}\left(\left(M \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma IsDisintegration.map {l M} {J : Matrix κ κ A} {L : Matrix ι κ A} (h :
  IsDisintegration μ T l) (hJ : Mᴴ * J * M = T)
  (hL : L * M = 1) : IsDisintegration (μ.map (M *ᵥ ·)) J fun Γ ↦ (l Γ).map (M *ᵥ ·)
```

## `isDisintegration_quadricMeasure`

> For T hermitian, the flat chart measures δ_Γ form a disintegration of the volume along h(v,
> v), for the form made of a hyperbolic pair and T.

**Lemma**

assuming $\mathord{\text{Tᴴ}}$ equals $T$ (denoted by $\mathord{\text{hT}}$), $\mathord{\text{IsDisintegration}}\left(\mathord{\text{volume}}, \mathord{\text{planeSumGram}}\left(T\right), \mathord{\text{quadricMeasure}}\left(T\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hT}} : \mathord{\text{Tᴴ}} = T, \\
\mathord{\text{IsDisintegration}}\left(\mathord{\text{volume}}, \mathord{\text{planeSumGram}}\left(T\right), \mathord{\text{quadricMeasure}}\left(T\right)\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma isDisintegration_quadricMeasure (hT : Tᴴ = T) :
  IsDisintegration volume (planeSumGram T) (quadricMeasure T)
```

## Lean context

```lean
open Matrix MeasureTheory Measure ENNReal Sum Ring Units Function Set TraceOne

variable (A : Type) [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]

section

variable {A} [IsTopologicalRing A] [ContinuousStar A] [PolishSpace A]

end

variable {A} [P : Place A] {ι : Type} [Fintype ι] (u : Aˣ) (T : Matrix ι ι A) (b : skewAdjoint A)
  (μ : Measure (ι → A)) {Z κ} [MeasurableSpace Z] {ζ : Measure Z} [Fintype κ]

omit [MeasureSpace A] [Place A] in

namespace Place

attribute [instance] haar

attribute [simp] norm_psi md_star_and_neg

attribute [fun_prop] continuous_psi measurable_md

attribute [simp, grind! .] tau_add_star

attribute [local grind! .] inverse_mul_cancel star_form inv_mul

variable {T b μ}
```
