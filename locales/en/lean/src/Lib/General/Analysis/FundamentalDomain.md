# Mathematical notes on `FundamentalDomain.lean`

Source file `src/Lib/General/Analysis/FundamentalDomain.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of real and complex analysis (textbook or folklore).
> 
> This file: Fourier inversion and uniqueness on a compact abelian quotient, via Stone-Weierstrass.
> Mean over compact quotient equals fundamental-domain average; unfolding of sums over a lattice.
> Bounded fundamental domain for a number field in adeles, with its volume.

## `IsDualFamily`

> The property that i ↦ χ_i is an injective homomorphism from I to continuous unitary
> characters of B trivial on B₀, whose common kernel lies in B₀.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 19)**

```lean
class IsDualFamily (B₀ : AddSubgroup B) (χ : outParam (I → B → ℂ)) where
  periodic i : IsContPeriodic B₀ (χ i)
  add_left i j x : χ (i + j) x = χ i x * χ j x
  add_right i x y : χ i (x + y) = χ i x * χ i y
  norm_eq_one i x : ‖χ i x‖ = 1
  mem_of_forall_eq_one x : (∀ i, χ i x = 1) → x ∈ B₀
  eq_zero_of_forall_eq_one i : (∀ x, χ i x = 1) → i = 0
```

## `stone_weierstrass_span`

> Stone–Weierstrass for monoids: a conjugation-closed submonoid of `C(K, ℂ)` that separates
> the points of the compact space `K` spans a dense subspace.

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{Submonoid}}\left(C, \left(K, \mathbb{C}\right)\right)$ $M$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(K\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(K\right)$ is available and For any parameter $f$, if $f$ belongs to $M$, then $\mathord{\text{star}}\left(f\right)$ belongs to $M$ (denoted by $\mathord{\text{hs}}$) and For any parameter $x$, $y$, if (For any parameter $f$, if $f$ belongs to $M$, then $f\left(x\right)$ equals $f\left(y\right)$), then $x$ equals $y$ (denoted by $h$), $\mathord{\text{Dense}}\left(\left(\mathord{\text{span}}\left(\mathbb{C}, \left(M : \mathord{\text{Set}}\left(C, \left(K, \mathbb{C}\right)\right)\right)\right) : \mathord{\text{Set}}\left(C, \left(K, \mathbb{C}\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{TopologicalSpace}}\left(K\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(K\right)\right],\; M : \mathord{\text{Submonoid}}\left(C, \left(K, \mathbb{C}\right)\right),\; \mathord{\text{hs}} : \forall\, f,\quad f \in M \Longrightarrow \mathord{\text{star}}\left(f\right) \in M,\; h : \forall\, x, y,\quad \left(\forall\, f,\quad f \in M \Longrightarrow f\left(x\right) = f\left(y\right)\right) \Longrightarrow x = y, \\
\mathord{\text{Dense}}\left(\left(\mathord{\text{span}}\left(\mathbb{C}, \left(M : \mathord{\text{Set}}\left(C, \left(K, \mathbb{C}\right)\right)\right)\right) : \mathord{\text{Set}}\left(C, \left(K, \mathbb{C}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma stone_weierstrass_span {K} [TopologicalSpace K] [CompactSpace K] (M : Submonoid C(K, ℂ))
    (hs : ∀ f ∈ M, star f ∈ M) (h : ∀ x y, (∀ f ∈ M, f x = f y) → x = y) :
    Dense (span ℂ (M : Set C(K, ℂ)) : Set C(K, ℂ))
```

## `IsDualFamily.zero_apply`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{IsDualFamily}}\left(\mathord{\text{B₀}}, \chi\right)$ is available, $\chi\left(0, x\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{hχ}} : \mathord{\text{IsDualFamily}}\left(\mathord{\text{B₀}}, \chi\right)\right],\; x, \\
\chi\left(0, x\right) = 1
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma IsDualFamily.zero_apply [hχ : IsDualFamily B₀ χ] x :
    χ 0 x = 1
```

## `IsDualFamily.conj_apply`

**Lemma**

For any parameter $i$, $x$, assuming an instance of $\mathord{\text{IsDualFamily}}\left(\mathord{\text{B₀}}, \chi\right)$ is available, $\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}, \chi\left(i, x\right)\right)$ equals $\chi\left(-i, x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{hχ}} : \mathord{\text{IsDualFamily}}\left(\mathord{\text{B₀}}, \chi\right)\right],\; i, x, \\
\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}, \chi\left(i, x\right)\right) = \chi\left(-i, x\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma IsDualFamily.conj_apply [hχ : IsDualFamily B₀ χ] i x : starRingEnd _ (χ i x) = χ (-i) x
```

## `IsDualFamily.quotMean_eq_ite`

**Lemma**

For any parameter $i$, $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \chi\left(i\right)\right)$ equals $\mathord{\text{ite}}\left(i = 0, 1, 0\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, \chi\left(i\right)\right) = \mathord{\text{ite}}\left(i = 0, 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma IsDualFamily.quotMean_eq_ite i : quotMean B₀ (χ i) = ite (i = 0) 1 0
```

## `IsDualFamily.tsum_coeff_eq_quotMean`

> Let χ satisfy `IsDualFamily` for B₀, with B/B₀ compact. For countable ι, ξ : ι → I with zero
> set S, and c : ι → ℂ summable, the mean over B/B₀ of x ↦ ∑_i χ_{ξ(i)}(x) c_i is ∑_{i∈S} c_i.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 50)**

```lean
lemma IsDualFamily.tsum_coeff_eq_quotMean {ι c} [Countable ι] (ξ : ι → I) {S : Set ι} (h : ∀ i,
  ξ i = 0 ↔ i ∈ S) (s : Summable c) : ∑' i : S, c i = quotMean B₀ (∑' i, χ (ξ i) · * c i) := by
  rw [tsum_subtype, quotMean, ← integral_tsum_of_summable_integral_norm] <;> simp [*,
    ← quotMean.eq_1, quotMean_eq_ite, indicator, hχ.4, s.norm, (hχ.1 _).integrable_out.mul_const]
```

## `IsDualFamily.isContPeriodic_mul`

**Lemma**

For any parameter of type $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right)$ $\mathord{\text{hF}}$, parameter $i$, $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right),\; i, \\
\mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsDualFamily.isContPeriodic_mul (hF : IsContPeriodic B₀ F) i : IsContPeriodic B₀ fun x ↦
  χ i x * F x
```

## `IsDualFamily.mul_quotMean_translate`

**Lemma**

For any parameter of type $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right)$ $\mathord{\text{hF}}$, parameter $i$, $a$, $\chi\left(i, a\right) \cdot \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x + a\right)\right)$ equals $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right),\; i, a, \\
\chi\left(i, a\right) \cdot \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x + a\right)\right) = \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma IsDualFamily.mul_quotMean_translate (hF : IsContPeriodic B₀ F) i a :
  χ i a * quotMean B₀ (fun x ↦ χ i x * F (x + a)) = quotMean B₀ fun x ↦ χ i x * F x
```

## `IsDualFamily.fourier_inversion`

> Fourier inversion for a dual family χ of characters of B modulo B₀: if F is continuous and
> B₀-periodic and its coefficients a_i = mean(χ_i F) are summable, then F(x) = Σ_i χ_{−i}(x)
> a_i for every x.

**Lemma**

For any parameter of type $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right)$ $\mathord{\text{hF}}$, parameter $a$, parameter of type $\mathord{\text{Summable}}\left(a\right)$ $h$, parameter $x$, assuming For any parameter $i$, $a\left(i\right)$ equals $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, y \mapsto \chi\left(i, y\right) \cdot F\left(y\right)\right)$ (denoted by $e$), $\mathord{\text{HasSum}}\left(i \mapsto \chi\left(-i, x\right) \cdot a\left(i\right), F\left(x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right),\; a,\; h : \mathord{\text{Summable}}\left(a\right),\; e : \forall\, i,\quad a\left(i\right) = \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, y \mapsto \chi\left(i, y\right) \cdot F\left(y\right)\right),\; x, \\
\mathord{\text{HasSum}}\left(i \mapsto \chi\left(-i, x\right) \cdot a\left(i\right), F\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma IsDualFamily.fourier_inversion (hF : IsContPeriodic B₀ F) {a} (h : Summable a)
    (e : ∀ i, a i = quotMean B₀ fun y ↦ χ i y * F y) x : HasSum (fun i ↦ χ (-i) x * a i) (F x)
```

## `IsDualFamily.eq_zero_of_coeff`

> Let the χ_i form a dual family of characters of B modulo B₀, and F be continuous and
> B₀-periodic. If χ_iF has mean zero for every i such that χ_i(a) = c whenever cF(x+a) = F(x)
> for all x, then F = 0.

**Lemma**

For any parameter of type $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right)$ $\mathord{\text{hF}}$, parameter $x$, assuming For any parameter $i$, if (For any parameter $a$, $c$, if (For any parameter $x$, $c \cdot F\left(x + a\right)$ equals $F\left(x\right)$), then $\chi\left(i, a\right)$ equals $c$), then $\mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x\right)\right)$ equals $0$ (denoted by $h$), $F\left(x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{IsContPeriodic}}\left(\mathord{\text{B₀}}, F\right),\; h : \forall\, i,\quad \left(\forall\, a, c,\quad \left(\forall\, x,\quad c \cdot F\left(x + a\right) = F\left(x\right)\right) \Longrightarrow \chi\left(i, a\right) = c\right) \Longrightarrow \mathord{\text{quotMean}}\left(\mathord{\text{B₀}}, x \mapsto \chi\left(i, x\right) \cdot F\left(x\right)\right) = 0,\; x, \\
F\left(x\right) = 0
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma IsDualFamily.eq_zero_of_coeff (hF : IsContPeriodic B₀ F) (h : ∀ i,
  (∀ a c, (∀ x, c * F (x + a) = F x) → χ i a = c) → quotMean B₀ (fun x ↦ χ i x * F x) = 0) x :
  F x = 0
```

## `average_quotMeasure_eq_quotMean`

> For B₀ discrete and cocompact in B, μ a Haar measure with `qms` B₀ μ finite, and F
> continuous and B₀-periodic, the average of F against `qms` B₀ μ is the mean of F over B
> modulo B₀.

This declaration is shown in the original Lean. Unsupported term ⨍.

**Lean declaration (line 98)**

```lean
lemma average_quotMeasure_eq_quotMean (hF : IsContPeriodic B₀ F) : ⨍ x, F x ∂B₀.qms μ =
  quotMean B₀ F := by
  have m := continuous_mk (N := B₀).measurable
  have := IsAddLeftInvariant.mk (forall_mk.2 fun a ↦ .trans (map_map (by fun_prop) m)
    (identDistrib_addOrbitMeasure_comp (.id (@count B₀ _)) (measurePreserving_add_left μ a)
    (add_left_comm a ·) (by simp) m).map_eq)
  rw [average_eq, ← funext hF.apply_out_mk, ← integral_map (by fun_prop)
    hF.continuous_out.aestronglyMeasurable, addHaarMeasure_unique (Measure.map ..) ⊤]
  simp [quotMean, ← real_def, m, measureReal_univ_ne_zero, -withDensity_apply]
```

## `quotMean_tsum_eq_integral`

> Unfolding: if F is integrable on B and G(x) = ∑_{γ∈B₀} F(γ + x) converges everywhere and is
> continuous, then the mean of G over B modulo B₀ is ∫_B F dμ divided by the covolume of B₀
> (the mass of `qms`).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 111)**

```lean
lemma quotMean_tsum_eq_integral {G} (i : Integrable F μ) (h : IsContPeriodic B₀ G) (e : ∀ x,
  HasSum (F <| · +ᵥ x : B₀ → ℂ) (G x)) : quotMean B₀ G = ((B₀.qms μ).real .univ)⁻¹ • ∫ x,
  F x ∂μ := by simp [← average_quotMeasure_eq_quotMean _ μ h,
  measurePreserving_addOrbitMeasure.fubini i, average_eq, ← integral_count_eq_tsum, ← (e _).tsum_eq]
```

## `exists_fundDomain_prod`

> Let j = (j₁, j₂): I → V×W be additive on the number field I, j₁ the Minkowski embedding up
> to a measure-preserving isomorphism, j₂⁻¹(O) = J, W = j₂(I) + O. Then F×O is a strict
> fundamental domain for some bounded measurable F of volume N(J)2^(−r₂)√|disc I|.

This declaration is shown in the original Lean. Expected ), found ⁰.

**Lean declaration (line 119)**

```lean
lemma exists_fundDomain_prod {I V W} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
    [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I] (j : I →+ V × W) (O : AddSubgroup W)
    (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ) (hO : ∀ a, (j a).2 ∈ O ↔ a ∈ J.1) (hs : ∀ w, ∃ a, w - (j a).2
    ∈ O) : (∃ e : _ ≃ₗ[ℝ] V, MeasurePreserving e ∧ ∀ a, e (mixedEmbedding I a) = (j a).1) → ∃ F,
    MeasurableSet F ∧ Bornology.IsBounded F ∧ volume F = .ofReal J.1.absNorm *
    (2⁻¹ ^ InfinitePlace.nrComplexPlaces I * ‖discr I‖₊.sqrt) ∧ ∀ x, ∃! a, j a + x ∈ F ×ˢ O
  | ⟨e, he, hT⟩ => let b := (fractionalIdealLatticeBasis I J).map e
  ⟨_, by measurability, fundamentalDomain_isBounded b, by
    erw [← he.measure_preimage (by measurability), ← map_fundamentalDomain, e.preimage_image,
      volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis],
    fun x ↦ (hs x.2).rec fun a ha ↦ (Equiv.subRight a).existsUnique_congr_right.1 (by
    simpa [ExistsUnique, add_comm_sub, add_mem_cancel_right ha, b, ← ZSpan.map, hO, ← hT, and_assoc,
      @imp.swap (∀ _, _), mem_span_fractionalIdealLatticeBasis, (mixedEmbedding_injective I).eq_iff,
      vadd_def] using exist_unique_vadd_mem_fundamentalDomain b (x - j a).1)⟩
```

## Lean context

```lean
open ContinuousMap Set Complex IsDualFamily MeasureTheory NumberField QuotientAddGroup Submodule
  ZSpan nonZeroDivisors MeasureTheory.ContinuousMap MeasureTheory.Measure mixedEmbedding

variable {B} {I : outParam _} [AddCommGroup B] [TopologicalSpace B]
  [AddCommGroup I] {B₀ : AddSubgroup B} {F : B → ℂ}
  {χ : outParam (I → B → ℂ)}

variable [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] [hχ : IsDualFamily B₀ χ]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in

variable (B₀) [MeasurableSpace B] [BorelSpace B] [PolishSpace B] [LocallyCompactSpace B]
  (μ : Measure B) [DiscreteTopology B₀] [μ.IsAddHaarMeasure] [IsFiniteMeasure (B₀.qms μ)]
```
