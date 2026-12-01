# Mathematical notes on `HaarModulus.lean`

Source file `src/Lib/General/Measure/HaarModulus.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Haar measure push-forwards, modulus versus index, modulus of GL_n equals modulus of
> determinant.

## `measure_le_of_div_mem`

**Lemma**

For any parameter $\zeta$, parameter of type $\mathord{\text{Set}}\left(Z\right)$ $E$, $K$, assuming an instance of $\mathord{\text{IsMulRightInvariant}}\left(\zeta\right)$ is available and For any parameter $y$, if $y$ belongs to $E$, then There exists parameter $g$ such that For any parameter $z$, if $z$ belongs to $E$, then $\frac{z}{g}$ belongs to $K$ (denoted by $h$), $\zeta\left(E\right)$ is less than or equal to $\zeta\left(K\right)$.

$$
\begin{gathered}
\forall\, \zeta,\; \left[\mathord{\text{IsMulRightInvariant}}\left(\zeta\right)\right],\; E, K : \mathord{\text{Set}}\left(Z\right),\; h : \forall\, y,\quad y \in E \Longrightarrow \left(\exists\, g,\quad \forall\, z,\quad z \in E \Longrightarrow \frac{z}{g} \in K\right), \\
\zeta\left(E\right) \le \zeta\left(K\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
@[to_additive] lemma measure_le_of_div_mem {ζ} [IsMulRightInvariant ζ] {E K :
  Set Z} (h : ∀ y ∈ E, ∃ g,
  ∀ z ∈ E, z / g ∈ K) : ζ E ≤ ζ K
```

## `map_restrict_haar_eq`

> For μ bi-invariant on Z, η left invariant on G, π: Z → G a measurable homomorphism, O ⊂ Z
> measurable, each h having a preimage that preserves O on both sides: η(K)·π_*(μ|O) = μ(π⁻¹K ∩ O)·η⁻,
> η⁻ the inverted measure, and this measure is left invariant.

This declaration is shown in the original Lean. Unsupported symbol '.

**Lean declaration (line 27)**

```lean
@[to_additive] lemma map_restrict_haar_eq [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] μ [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] η [SFinite η] (π : Z →* G) {O K C}
  [η.IsMulLeftInvariant] (c : Measurable π) (o : MeasurableSet O) (s : ∀ h, ∃ g, (∀ x, (g * x ∈ O
  ↔ x ∈ O) ∧ (x * g ∈ O ↔ x ∈ O)) ∧ π g = h) (k : MeasurableSet K) (e : π ⁻¹' K ∩ O = C) :
  η K • (μ.restrict O).map π = μ C • η.inv ∧ (μ C • η.inv).IsMulLeftInvariant := by
  choose g s using s
  have := (forall_measure_preimage_mul_iff ((μ.restrict O).map π)).1 fun a A m ↦ by
    simpa [measurable_const_mul a m, inter_def, *] using measure_preimage_mul μ (g a) (π ⁻¹' A ∩ O)
  exact (fun E ↦ ⟨E, E ▸ inferInstance⟩) (ext_of_lintegral _ (by simp +contextual (disch :=
    measurability) [↓smul_eq_mul, ↓measure_mul_lintegral_eq, inv_def, lintegral_map, ← e, inter_def,
    fun b ↦ by simpa [inter_def, ← e, s] using measure_preimage_mul_right μ (g b) C]))
```

## `inv_distribHaarChar_eq_relIndex_div`

> Let G act by continuous automorphisms on a locally compact Polish abelian group A, L a
> compact open subgroup, K = gL. Then [L : K ∩ L] / [K : K ∩ L] = 1/c, where g multiplies Haar
> measure on A by c.

**Lemma**

For any parameter of type $\mathord{\text{AddSubgroup}}\left(A\right)$ $L$, parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(A, \mathord{\text{\_}}, L\right)$ $\mathord{\text{ho}}$, parameter of type $\mathord{@}\mathord{\text{IsCompact}}\left(A, \mathord{\text{\_}}, L\right)$ $\mathord{\text{hc}}$, parameter of type $G$ $g$, $\mathord{\text{distribHaarChar}}\left(A, g\right).\mathord{\text{toReal}}^{-1}$ equals $\frac{\left(g \cdot L\right).\mathord{\text{relIndex}}\left(L\right)}{\mathord{\text{L.relIndex}}\left(g \cdot L\right)}$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{AddSubgroup}}\left(A\right),\; \mathord{\text{ho}} : \mathord{@}\mathord{\text{IsOpen}}\left(A, \mathord{\text{\_}}, L\right),\; \mathord{\text{hc}} : \mathord{@}\mathord{\text{IsCompact}}\left(A, \mathord{\text{\_}}, L\right),\; g : G, \\
\mathord{\text{distribHaarChar}}\left(A, g\right).\mathord{\text{toReal}}^{-1} = \frac{\left(g \cdot L\right).\mathord{\text{relIndex}}\left(L\right)}{\mathord{\text{L.relIndex}}\left(g \cdot L\right)}
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma inv_distribHaarChar_eq_relIndex_div (L : AddSubgroup A) (ho : @IsOpen A _ L) (hc : @IsCompact
  A _ L) (g : G) : (distribHaarChar A g).toReal⁻¹ = (g • L).relIndex L / L.relIndex (g • L)
```

## `map_haar_eq_smul_of_semiconj`

> Let e : B → A be a topological group isomorphism, A Polish locally compact abelian, ψ
> measurable, e∘φ = ψ∘e. If ψ pushes a Haar measure ν of A to c·ν, then φ pushes every Haar
> measure μ of B to c·μ.

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 57)**

```lean
lemma map_haar_eq_smul_of_semiconj (e : B ≃ₜ+ A) {ψ φ} (h : ∀ x, e (φ x) = ψ (e x)) {c : ℝ≥0∞}
    (hc : ν.map ψ = c • ν) (hψ : Measurable ψ := by fun_prop) : μ.map φ = c • μ := by
  simpa (disch := fun_prop) [map_map, ← h, smul_comm, ← Measure.map_smul, comp_def,
    ← isAddLeftInvariant_eq_smul] using congr((μ.map e).addHaarScalarFactor ν • map e.symm $hc)
```

## `map_smul_eq_inv_distribHaarChar_smul`

**Lemma**

For any parameter of type $G$ $a$, $\mathord{\text{ν.map}}\left(\left(a \cdot \mathord{\cdot}\right)\right)$ equals $\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{distribHaarChar}}\left(A, a\right)^{-1}\right) \cdot \nu$.

$$
\begin{gathered}
\forall\, a : G, \\
\mathord{\text{ν.map}}\left(\left(a \cdot \mathord{\cdot}\right)\right) = \mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{distribHaarChar}}\left(A, a\right)^{-1}\right) \cdot \nu
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma map_smul_eq_inv_distribHaarChar_smul (a : G) : ν.map (a • ·) =
  ENNReal.ofReal (distribHaarChar A a)⁻¹ • ν
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{GL}}\left(n, R\right), n \to R\right)$.

$$
\mathord{\text{ContinuousSMul}}\left(\mathord{\text{GL}}\left(n, R\right), n \to R\right)
$$

**Lean declaration (line 66)**

```lean
instance : ContinuousSMul (GL n R) (n → R)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousConstSMul}}\left(\mathord{\text{GL}}\left(n, R\right), n \to R\right)$.

$$
\mathord{\text{ContinuousConstSMul}}\left(\mathord{\text{GL}}\left(n, R\right), n \to R\right)
$$

**Lean declaration (line 68)**

```lean
instance : ContinuousConstSMul (GL n R) (n → R)
```

## `genIndex`

> The multiplicative character of R sending a unit a to the inverse of its module, the factor
> by which a scales additive Haar measure, and non-units to 0.

**Definition**

define $\mathord{\text{genIndex}}$ as $\mathord{\text{.ofUnitHom}}\left(\mathord{\text{NNReal.toRealHom.1.comp}}\left(\mathord{\text{distribHaarChar}}\left(R\right)\right).\mathord{\text{toHomUnits}}^{-1}\right)$ with values of type $\mathord{\text{MulChar}}\left(R, \mathbb{R}\right)$.

$$
\mathord{\text{genIndex}} = \mathord{\text{.ofUnitHom}}\left(\mathord{\text{NNReal.toRealHom.1.comp}}\left(\mathord{\text{distribHaarChar}}\left(R\right)\right).\mathord{\text{toHomUnits}}^{-1}\right)
$$

**Lean declaration (line 72)**

```lean
noncomputable def genIndex : MulChar R ℝ :=
  .ofUnitHom (NNReal.toRealHom.1.comp (distribHaarChar R)).toHomUnits⁻¹
```

## `genIndex_eq_inv_distribHaarChar`

**Lemma**

For any parameter of type $\mathord{\text{Rˣ}}$ $a$, $\left(\uparrow \mathord{\text{distribHaarChar}}\left(R, a\right)\right)^{-1}$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right)$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{Rˣ}}, \\
\left(\uparrow \mathord{\text{distribHaarChar}}\left(R, a\right)\right)^{-1} = \mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma genIndex_eq_inv_distribHaarChar (a : Rˣ) : (↑(distribHaarChar R a))⁻¹ =
  genIndex a.1
```

## `genIndex_pos`

**Lemma**

For any parameter of type $\mathord{\text{Rˣ}}$ $a$, $0$ is less than $\mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right)$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{Rˣ}}, \\
0 < \mathord{\text{genIndex}}\left(\mathord{\text{a.1}}\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma genIndex_pos (a : Rˣ) : 0 < genIndex a.1
```

## `genIndex_eq_card`

> Let O be a compact open subring of R and let a in O be a unit of R. Then `genIndex` of a, the
> inverse module of a, equals the number of elements of the quotient ring O/aO.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 85)**

```lean
lemma genIndex_eq_card {a} ha (u : IsUnit a) : genIndex a =
  Nat.card (O ⧸ Ideal.span {(⟨a, ha⟩ : O)}) := by
  erw [← genIndex_eq_inv_distribHaarChar u.unit,
    inv_distribHaarChar_eq_relIndex_div O.toAddSubgroup ho hc, O.relIndex_eq_one.2]
  simpa using! (congrArg index (by aesop (add simp [Ideal.mem_span_singleton', mul_comm]))).symm
  rintro _ ⟨⟩; aesop
```

## `genIndex_det_eq_one`

**Lemma**

For any parameter $V$, if $V$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$, then $\mathord{\text{genIndex}}\left(\mathord{\text{V.1.det}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, V, \\
V \in \mathord{\text{intGL}}\left(n, O\right)\;\Longrightarrow \\
\mathord{\text{genIndex}}\left(\mathord{\text{V.1.det}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma genIndex_det_eq_one {V} : V ∈ intGL n O → genIndex V.1.det = 1
```

## `distribHaarChar_GL_eq_det`

> Let R be a locally compact Polish commutative ring with a compact open subring O satisfying
> `IsValuationPair`. Then g in GL_n(R) scales Haar measure on R^n by the same factor as det g
> scales Haar measure on R.

**Lemma**

For any parameter of type $\mathord{\text{IsValuationPair}}\left(O\right)$ $\mathord{\text{val}}$, parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $g$, $\left(\uparrow \mathord{\text{distribHaarChar}}\left(n \to R, g\right)\right)^{-1}$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{g.1.det}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{val}} : \mathord{\text{IsValuationPair}}\left(O\right),\; g : \mathord{\text{GL}}\left(n, R\right), \\
\left(\uparrow \mathord{\text{distribHaarChar}}\left(n \to R, g\right)\right)^{-1} = \mathord{\text{genIndex}}\left(\mathord{\text{g.1.det}}\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma distribHaarChar_GL_eq_det (val : IsValuationPair O) (g : GL n R) :
    (↑(distribHaarChar (n → R) g))⁻¹ = genIndex g.1.det
```

## Lean context

```lean
open MeasureTheory Measure Set Pointwise ENNReal Function AddSubgroup

variable {n R A B Z G} [Fintype n] [Group Z] [MeasurableSpace Z] [MeasurableMul Z] [Group G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction G A]
  [ContinuousConstSMul G A] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [PolishSpace A]

variable [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsAddHaarMeasure] [MeasurableSpace A]
  [BorelSpace A] {ν : Measure A} [ν.IsAddHaarMeasure] {O : Subring R}

variable [PolishSpace R] (ho : @IsOpen R _ O) (hc : @IsCompact R _ O)

include ho hc
```
