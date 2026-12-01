# Mathematical notes on `LocalDefs.lean`

Source file `src/Lib/General/Topology/LocalDefs.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of topology (textbook or folklore).
> 
> Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
> Lib.Weil.GaussSum.ShearInvariance).
> 
> Set-up used by: Gauss sums of a character of the determinant over matrix rings.
> 
> This file: Schwartz-Bruhat functions, products of local fields, tame and additive characters.

## `schwartzBruhat`

> The space of locally constant, compactly supported complex functions on X that vanish
> outside s.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 18)**

```lean
def schwartzBruhat s := Submodule.ofLinearComb {f : X → ℂ | IsLocallyConstant f ∧
  HasCompactSupport f ∧ f.support ⊆ s} ⟨0, .zero, .zero, nofun⟩ fun _ ⟨f, p, _⟩ _ ⟨g, q, _⟩ a b ↦
  ⟨f.comp₂ g (a * · + b * ·), p.mul_left.add q.mul_left, by simp_all; grind⟩
```

## `schwartzBruhat.comp`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 22)**

```lean
lemma schwartzBruhat.comp [T2Space X] {t : Set Y} (h : φ ∈ schwartzBruhat s) {f} g (hs :
  s.MapsTo g t) (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop)
  (hi : g.LeftInverse f := by intro; aesop) : φ ∘ f ∈ schwartzBruhat t := ⟨h.1.comp_continuous hf,
  h.2.1.comp_isClosedEmbedding (hi.isClosedEmbedding hg hf), (hi · ▸ h.2.2.trans hs ·)⟩
```

## `schwartzBruhat.isLocallyConstant_curry`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 27)**

```lean
lemma schwartzBruhat.isLocallyConstant_curry (h : φ ∈ schwartzBruhat s) (f : Γ → Y → X) (g : Γ → X →
  Y) (hi : ∀ γ y, g γ (f γ y) = y := by
  simp) (hf : Continuous ↿f := by fun_prop) (hg : Continuous ↿g := by fun_prop) : IsLocallyConstant
  fun γ y ↦ φ (f γ y) := (IsLocallyConstant.iff_exists_open _).2 fun k ↦ let : UniformSpace ℂ := ⊥
  (exists_nhds_square (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
  ((ContinuousMap.comp ⟨_, h.1.continuous⟩ (.mk fun ((a, b), x) ↦ f a (g b x))).curry.2.tendsto (k,
  k)) _ h.2.1 _ .rfl)).imp (by simp [Set.subset_def]; grind [subset_tsupport φ, Function.support])
```

## `integral_mem_of_isLocallyConstant`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 37)**

```lean
lemma integral_mem_of_isLocallyConstant [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (μ :
  Measure Y) [IsFiniteMeasure μ] {f : Y → Z → ℂ} (l : IsLocallyConstant f) {P : Submodule ℂ _}
  (h : ∀ g, f g ∈ P) : (∫ g, f g · ∂μ) ∈ P := by
  convert P.sum_smul_mem (μ.real <| f ⁻¹' {·}) (t := l.range_finite.toFinset) (f := id) (by simpa)
  simp [← integral_indicator_const, (l _).measurableSet]
  rw [← integral_finsetSum] <;> simp [Set.indicator, Integrable.indicator, (l _).measurableSet]
```

## `SemilocalField`

> Axioms met by a finite product of non-archimedean local fields: a locally compact ring with
> Haar measure, compact open subring O of volume one, and a topologically nilpotent invertible
> ϖ in O.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 47)**

```lean
class SemilocalField F extends CommRing F, TopologicalSpace F, MeasureSpace F, IsTopologicalRing F,
    PolishSpace F, LocallyCompactSpace F, BorelSpace F, volume.IsAddHaarMeasure where
  O : Subring F
  ϖ : Fˣ
  ϖ_mem : ↑ϖ ∈ O
  isCompact_O : @IsCompact F _ O
  volume_O : volume O = 1
  isOpen_O : _root_.IsOpen O.carrier
  unif_nilpotent : IsTopologicallyNilpotent ϖ.1
  valPair : IsValuationPair O
```

## `IsIntegralUnit`

> x is a unit of the subring O.

**Definition of the proposition**

For any parameter of type $F$ $x$, $x$ belongs to $\mathord{\text{SemilocalField.O}}$ and (There exists parameter $s$ such that $s$ belongs to $\mathord{\text{SemilocalField.O}}$ and $s \cdot x$ equals $1$).

$$
\begin{gathered}
\forall\, x : F, \\
x \in \mathord{\text{SemilocalField.O}} \land \left(\exists\, s,\quad s \in \mathord{\text{SemilocalField.O}} \land s \cdot x = 1\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
@[simp] abbrev IsIntegralUnit (x : F) := x ∈ SemilocalField.O ∧ ∃ s ∈ SemilocalField.O, s * x = 1
```

## `invOnUnits`

> `χ⁻¹` on the units of `O`, zero elsewhere.

**Definition**

Given parameter $x$, define $\mathord{\text{invOnUnits}}\left(x\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{IsIntegralUnit}}\left(x\right), \chi\left(x\right)^{-1}, 0\right)$.

$$
\mathord{\text{invOnUnits}}\left(x\right) = \mathord{\text{ite}}\left(\mathord{\text{IsIntegralUnit}}\left(x\right), \chi\left(x\right)^{-1}, 0\right)
$$

**Lean declaration (line 64)**

```lean
noncomputable def invOnUnits x := ite (IsIntegralUnit x) (χ x)⁻¹ 0
```

## `TameLocalChar`

> A finite ring R, a surjection π: O → R with kernel ϖO, and a primitive character η
> (`IsPrimitiveMulChar`) with η∘π equal to χ⁻¹ on units, 0 on non-units.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 68)**

```lean
class TameLocalChar where
  (ResidueRing) [commRing : CommRing ResidueRing] [finite : Finite ResidueRing] (reduction :
    V.O →+* ResidueRing) (resChar) reduction_spec : (⇑reduction).Surjective ∧ ∀ x, reduction x = 0 ↔
    SemilocalField.ϖ⁻¹.1 * x.1 ∈ SemilocalField.O
  resChar_spec : IsPrimitiveMulChar resChar ∧ ∀ x, invOnUnits χ x.1 = resChar (reduction x)
```

## `isIntegralUnit_iff_isUnit`

**Lemma**

For any parameter of type $\mathord{\text{V.O}}$ $u$, $\mathord{\text{IsIntegralUnit}}\left(\mathord{\text{u.1}}\right)$ holds if and only if $\mathord{\text{IsUnit}}\left(u\right)$ holds.

$$
\begin{gathered}
\forall\, u : \mathord{\text{V.O}}, \\
\mathord{\text{IsIntegralUnit}}\left(\mathord{\text{u.1}}\right) \iff \mathord{\text{IsUnit}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma isIntegralUnit_iff_isUnit {u : V.O} : IsIntegralUnit u.1 ↔
  IsUnit u
```

## `HasIntegralConductor`

> The additive character ψ has conductor O: ψ is trivial on tO exactly when t lies in O.

**Definition of the proposition**

For any parameter of type $\mathord{\text{AddChar}}\left(F, \mathbb{C}\right)$ $\psi$, $\mathord{\text{Continuous}}\left(\psi\right)$ holds and (For any parameter $t$, (For any parameter $s$, if $s$ belongs to $\mathord{\text{SemilocalField.O}}$, then $\psi\left(t \cdot s\right)$ equals $1$) if and only if $t$ belongs to $\mathord{\text{SemilocalField.O}}$).

$$
\begin{gathered}
\forall\, \psi : \mathord{\text{AddChar}}\left(F, \mathbb{C}\right), \\
\mathord{\text{Continuous}}\left(\psi\right) \land \left(\forall\, t,\quad \left(\forall\, s,\quad s \in \mathord{\text{SemilocalField.O}} \Longrightarrow \psi\left(t \cdot s\right) = 1\right) \iff t \in \mathord{\text{SemilocalField.O}}\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
def HasIntegralConductor (ψ : AddChar F ℂ) := Continuous ψ ∧ ∀ t,
  (∀ s ∈ SemilocalField.O, ψ (t * s) = 1) ↔ t ∈ SemilocalField.O
```

## Lean context

```lean
variable {X} [TopologicalSpace X] {s : Set X} {φ Γ Y Z} {F : Type} [TopologicalSpace Γ]
  [TopologicalSpace Y]

open MeasureTheory

variable [V : SemilocalField F] (χ : MulChar F ℂ)

attribute [instance_reducible, instance] TameLocalChar.commRing

attribute [instance] TameLocalChar.finite
```
