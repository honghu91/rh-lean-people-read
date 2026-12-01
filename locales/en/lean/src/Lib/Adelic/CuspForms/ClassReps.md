# Mathematical notes on `ClassReps.lean`

Source file `src/Lib/Adelic/CuspForms/ClassReps.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: p-adic gauge on algebraic forms: invariance, ultrametric, integral module, weak
> approximation. Norm bounded by dual functionals; triangle inequality for finite sums. Class sets,
> p-integral representatives, integrality of forms supported on one class.

## `adeleExtension_mem_intGL`

**Lemma**

assuming $k$ belongs to $\mathord{\text{integralAbove}}\left(n, p\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\sigma\right), \mathord{\text{k.1}}\right)$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{valuation.integer}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : k \in \mathord{\text{integralAbove}}\left(n, p\right), \\
\mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\sigma\right), \mathord{\text{k.1}}\right) \in \mathord{\text{intGL}}\left(n, \mathord{\text{valuation.integer}}\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma adeleExtension_mem_intGL (hk : k ∈ integralAbove n p) : .map (adeleExtension σ) k.1 ∈ intGL n
  valuation.integer
```

## `exists_mul_mem_integralAbove`

> Weak approximation above `p`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 21)**

```lean
lemma exists_mul_mem_integralAbove (V := stdSpace E n) : ∃ γ, V.embFin γ * g ∈ integralAbove n p ∧
  d * (V.embFin γ * g) *
  d⁻¹ ∈ integralAbove n p := ((V.weak_approximation (finite_natCast_mem p)).exists_mem_open
  ((isOpen_Kf.inter (isOpen_Kf.preimage_of_continuous (f := (d * · * d⁻¹)))).preimage_of_continuous
  (f := (·.2 * g))) ⟨g⁻¹, by simp⟩).rec (by simp [localLevel, mem_Kf_iff, embFin, Γ]; grind)
```

## `weylGauge_embFin`

**Lemma**

$\mathord{\text{weylGauge}}\left(\kappa, e, \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{embFin}}\left(\gamma\right) \cdot g, \mathord{\text{weightRep}}\left(\kappa, e, \mathord{\text{\_}}, \gamma, \xi\right)\right)$ equals $\mathord{\text{weylGauge}}\left(\kappa, e, g, \xi\right)$.

$$
\mathord{\text{weylGauge}}\left(\kappa, e, \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{embFin}}\left(\gamma\right) \cdot g, \mathord{\text{weightRep}}\left(\kappa, e, \mathord{\text{\_}}, \gamma, \xi\right)\right) = \mathord{\text{weylGauge}}\left(\kappa, e, g, \xi\right)
$$

**Lean declaration (line 29)**

```lean
lemma weylGauge_embFin : weylGauge κ e ((stdSpace ..).embFin γ * g) (weightRep κ e _ γ ξ) =
  weylGauge κ e g ξ
```

## `weylGauge_mul`

> The gauge of ξ at g is unchanged when g is multiplied on the right by an element k integral
> above p.

**Lemma**

assuming $k$ belongs to $\mathord{\text{integralAbove}}\left(n, p\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{weylGauge}}\left(\kappa, e, g \cdot k, \xi\right)$ equals $\mathord{\text{weylGauge}}\left(\kappa, e, g, \xi\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : k \in \mathord{\text{integralAbove}}\left(n, p\right), \\
\mathord{\text{weylGauge}}\left(\kappa, e, g \cdot k, \xi\right) = \mathord{\text{weylGauge}}\left(\kappa, e, g, \xi\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma weylGauge_mul (hk : k ∈ integralAbove n p) : weylGauge κ e (g * k) ξ = weylGauge κ e g ξ
```

## `weylGauge_smul`

**Lemma**

$\mathord{\text{weylGauge}}\left(\kappa, e, g, c \cdot \xi\right)$ equals $\left\lVert \mathord{\text{ιₚ}}\left(c\right) \right\rVert \cdot \mathord{\text{weylGauge}}\left(\kappa, e, g, \xi\right)$.

$$
\mathord{\text{weylGauge}}\left(\kappa, e, g, c \cdot \xi\right) = \left\lVert \mathord{\text{ιₚ}}\left(c\right) \right\rVert \cdot \mathord{\text{weylGauge}}\left(\kappa, e, g, \xi\right)
$$

**Lean declaration (line 41)**

```lean
lemma weylGauge_smul : weylGauge κ e g (c • ξ) = ‖ιₚ c‖ * weylGauge κ e g ξ
```

## `weylGauge_le_one_iff`

**Lemma**

For any parameter $\xi$, assuming $k$ belongs to $\mathord{\text{integralAbove}}\left(n, p\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{weylGauge}}\left(\kappa, e, k, \xi\right)$ is less than or equal to $1$ if and only if (For any parameter $i$, $\left\lVert \mathord{\text{ιₚ}}\left(\xi\left(i\right)\right) \right\rVert$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, \xi,\; \mathord{\text{hk}} : k \in \mathord{\text{integralAbove}}\left(n, p\right), \\
\mathord{\text{weylGauge}}\left(\kappa, e, k, \xi\right) \le 1 \iff \left(\forall\, i,\quad \left\lVert \mathord{\text{ιₚ}}\left(\xi\left(i\right)\right) \right\rVert \le 1\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma weylGauge_le_one_iff ξ (hk : k ∈ integralAbove n p) : weylGauge κ e k ξ ≤ 1 ↔
  ∀ i, ‖ιₚ (ξ i)‖ ≤ 1
```

## `weylGauge_sum_le`

**Lemma**

if $0$ is less than or equal to $C$ and (For any parameter $a$, if $a$ belongs to $s$, then $\mathord{\text{weylGauge}}\left(\kappa, e, g, f\left(a\right)\right)$ is less than or equal to $C$), then $\mathord{\text{weylGauge}}\left(\kappa, e, g, \sum_{a \in s} f\left(a\right)\right)$ is less than or equal to $C$.

$$
\begin{gathered}
0 \le C\;\Longrightarrow \\
\left(\forall\, a,\quad a \in s \Longrightarrow \mathord{\text{weylGauge}}\left(\kappa, e, g, f\left(a\right)\right) \le C\right)\;\Longrightarrow \\
\mathord{\text{weylGauge}}\left(\kappa, e, g, \sum_{a \in s} f\left(a\right)\right) \le C
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma weylGauge_sum_le : 0 ≤ C → (∀ a ∈ s, weylGauge κ e g (f a) ≤ C) →
  weylGauge κ e g (∑ a ∈ s, f a) ≤ C
```

## `GaugeLe`

> The bound c for the form φ read at d: the gauge of φ(g) at gd and ι is at most c for every
> g.

**Definition of the proposition**

For any parameter $g$, $\mathord{\text{weylGauge}}\left(\kappa, e, g \cdot d, \mathord{\text{φ.1}}\left(g\right)\right)$ is less than or equal to $c$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{weylGauge}}\left(\kappa, e, g \cdot d, \mathord{\text{φ.1}}\left(g\right)\right) \le c
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
def GaugeLe := ∀ g, weylGauge κ e (g * d) (φ.1 g) ≤ c
```

## `embValRing`

> The valuation ring O_ι ⊂ ℂ of complex numbers whose image under ι : ℂ → ℂ_p has absolute
> value at most 1.

**Abbreviation**

define $\mathord{\text{embValRing}}$ as $\mathord{\text{valuation.comap}}\left(\mathord{\text{ιₚ}}\right).\mathord{\text{valuationSubring}}$.

$$
\mathord{\text{embValRing}} = \mathord{\text{valuation.comap}}\left(\mathord{\text{ιₚ}}\right).\mathord{\text{valuationSubring}}
$$

**Lean declaration (line 58)**

```lean
noncomputable abbrev embValRing := (valuation.comap ιₚ).valuationSubring
```

## `integralFormsAt`

> The O_ι-module of forms φ in S that are integral at d: the value φ(g) has gauge at most 1 at
> gd for every g.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 62)**

```lean
noncomputable def integralFormsAt (S : Submodule ℂ (AlgForm n κ e)) d := S.restrictScalars
  embValRing ⊓ by use! .ofPred (GaugeLe d 1), ?_, ?_, fun a ↦ (weylGauge_smul .. |>.trans_le <|
  mul_le_one₀ a.2 ?_ <| · ·) <;> simp_all [GaugeLe, weylGauge, (norm_add_le_max ..).trans]
```

## `Kf_le_localLevel`

**Lemma**

For any parameter $S$, $\mathord{\text{Kf}}\left(E, n\right)$ is less than or equal to $\mathord{\text{localLevel}}\left(n, S\right)$.

$$
\begin{gathered}
\forall\, S, \\
\mathord{\text{Kf}}\left(E, n\right) \le \mathord{\text{localLevel}}\left(n, S\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma Kf_le_localLevel {S} : Kf E n ≤ localLevel n S
```

## `weylGauge_le_one_of_integralAbove`

**Lemma**

For any parameter $g$, assuming For any parameter $g$, if $g$ belongs to $\mathord{\text{integralAbove}}\left(n, p\right)$, then For any parameter $i$, $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{φ.1}}\left(g, i\right)\right) \right\rVert$ is less than or equal to $1$ (denoted by $h$), $\mathord{\text{weylGauge}}\left(\kappa, e, g, \mathord{\text{φ.1}}\left(g\right)\right)$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, h : \forall\, g,\quad g \in \mathord{\text{integralAbove}}\left(n, p\right) \Longrightarrow \left(\forall\, i,\quad \left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{φ.1}}\left(g, i\right)\right) \right\rVert \le 1\right),\; g, \\
\mathord{\text{weylGauge}}\left(\kappa, e, g, \mathord{\text{φ.1}}\left(g\right)\right) \le 1
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma weylGauge_le_one_of_integralAbove (h : ∀ g ∈ integralAbove n p, ∀ i, ‖ιₚ (φ.1 g i)‖ ≤ 1) g :
  weylGauge κ e g (φ.1 g) ≤ 1
```

## `sqrt_weylNormSq_le_of_dual`

> Duality for the Gram norm, σ an automorphism of ℂ: if |σ(c·v)| ≤ C for every c with |σ(c·w)|
> ≤ ‖σ(w)‖ for all w, then ‖σ(v)‖ ≤ C.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 77)**

```lean
lemma sqrt_weylNormSq_le_of_dual {v : WeylIndex n κ → _} {C} (h : ∀ c,
  (∀ w, ‖σ (c ⬝ᵥ w)‖ ≤ √(weylNormSq (σ ∘ w))) → ‖σ (c ⬝ᵥ v)‖ ≤ C) : √(weylNormSq (σ ∘ v)) ≤ C := by
  cases σ.surjective.comp_left ((√(weylNormSq (σ ∘ v)))⁻¹ • star (σ ∘ v) ᵥ* weylGramOver)
  rcases (Real.abs_le_sqrt <| posDef_cauchy_schwarz weylGram_posDef (σ ∘ v) ·),
    σ.toRingHom.map_dotProduct ‹_›, h ‹_›
  simp_all [← dotProduct_mulVec, ← coe_weylNormSq, abs_of_nonneg, inv_mul_eq_div, div_le_of_le_mul₀]
```

## `sqrt_weylNormSq_sum_le`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 84)**

```lean
lemma sqrt_weylNormSq_sum_le {α} s (f : α → WeylIndex n κ → ℂ) : √(weylNormSq (σ ∘ ∑ a ∈ s, f a)) ≤
    ∑ a ∈ s, √(weylNormSq (σ ∘ f a)) :=
  sqrt_weylNormSq_le_of_dual σ (by simp_all [dotProduct_sum, norm_sum_le_of_le])
```

## `StdClasses`

> The set of classes of I_n at level K: double cosets of the finite adelic unitary group by
> its rational points on the left and K on the right.

**Abbreviation**

Given parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)$ $K$, define $\mathord{\text{StdClasses}}\left(K\right)$ as $\mathord{\text{DoubleCosets}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{Γf}}, K\right)$.

$$
\mathord{\text{StdClasses}}\left(K\right) = \mathord{\text{DoubleCosets}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{Γf}}, K\right)
$$

**Lean declaration (line 93)**

```lean
abbrev StdClasses (K : Subgroup (Gf E n)) := DoubleCosets (stdSpace ..).Γf K
```

## `exists_reps_integralAbove`

**Lemma**

For any natural number $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, There exists parameter of type $\mathord{\text{StdClasses}}\left(K\right) \to \mathord{\text{\_}}$ $r$ such that (For any parameter $c$, $\mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, r\left(c\right)\right)$ equals $c$) and (For any parameter $c$, $r\left(c\right)$ belongs to $\mathord{\text{integralAbove}}\left(n, p\right)$).

$$
\begin{gathered}
\forall\, p\in \mathbb{N},\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right], \\
\exists\, r : \mathord{\text{StdClasses}}\left(K\right) \to \mathord{\text{\_}},\quad \left(\forall\, c,\quad \mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, r\left(c\right)\right) = c\right) \land \left(\forall\, c,\quad r\left(c\right) \in \mathord{\text{integralAbove}}\left(n, p\right)\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma exists_reps_integralAbove (p : ℕ) [Fact p.Prime] : ∃ r : StdClasses K → _,
    (∀ c, DoubleCoset.mk _ _
  (r c) = c) ∧ ∀ c, r c ∈ integralAbove n p
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{StdClasses}}\left(K\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{StdClasses}}\left(K\right)\right)
$$

**Lean declaration (line 102)**

```lean
noncomputable instance : Fintype (StdClasses K)
```

## `weylGauge_deltaForm_le`

> For K inside the stabiliser of the standard lattice and χ with values of finite order, the
> delta form attached to χ, x, v has, at every point g, gauge at ι at most the gauge of v at
> x.

**Lemma**

For any parameter of type $\forall\, k,\quad \mathord{\text{IsOfFinOrder}}\left(\chi\left(k\right)\right)$ $\mathord{\text{hχ}}$, parameter $p$, parameter $x$, $v$, $g$, assuming an instance of $\mathord{\text{IsLevel}}\left(K\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, $\mathord{\text{weylGauge}}\left(\kappa, e, g, \mathord{\text{deltaForm}}\left(\mathord{\text{stdEmbFin}}, \mathord{\text{Space.weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right), \chi, x, v\right).1.1\left(g\right)\right)$ is less than or equal to $\mathord{\text{weylGauge}}\left(\kappa, e, x, v\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{hK}} : \mathord{\text{IsLevel}}\left(K\right)\right],\; \mathord{\text{hχ}} : \forall\, k,\quad \mathord{\text{IsOfFinOrder}}\left(\chi\left(k\right)\right),\; p,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \left[\mathord{\text{PadicPlace}}\left(p\right)\right],\; x, v, g, \\
\mathord{\text{weylGauge}}\left(\kappa, e, g, \mathord{\text{deltaForm}}\left(\mathord{\text{stdEmbFin}}, \mathord{\text{Space.weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right), \chi, x, v\right).1.1\left(g\right)\right) \le \mathord{\text{weylGauge}}\left(\kappa, e, x, v\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma weylGauge_deltaForm_le [hK : IsLevel K] (hχ : ∀ k,
  IsOfFinOrder (χ k)) {p} [Fact p.Prime] [PadicPlace p] {x v g} : weylGauge κ e g
  ((deltaForm stdEmbFin (Space.weightRep κ e _) χ x v).1.1 g) ≤ weylGauge κ e x v
```

## `weylNormSq_deltaForm_le`

> For a level K with a character χ whose values have finite order and σ ∈ Aut ℂ, the value at
> any g of the delta form δ_x(v) on U(I_n) satisfies ‖σ δ_x(v)(g)‖² ≤ |Aut(x)|²·‖σ v‖² in the
> Gram norm.

**Lemma**

For any parameter of type $\forall\, k,\quad \mathord{\text{IsOfFinOrder}}\left(\chi\left(k\right)\right)$ $\mathord{\text{hχ}}$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter $x$, $v$, $g$, $\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{deltaForm}}\left(\mathord{\text{stdEmbFin}}, \mathord{\text{Space.weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right), \chi, x, v\right).1.1\left(g\right)\right)$ is less than or equal to $\mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\mathord{\text{stdEmbFin.range}}, K, x\right)\right)^{2} \cdot \mathord{\text{weylNormSq}}\left(\sigma \circ v\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hχ}} : \forall\, k,\quad \mathord{\text{IsOfFinOrder}}\left(\chi\left(k\right)\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\; x, v, g, \\
\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{deltaForm}}\left(\mathord{\text{stdEmbFin}}, \mathord{\text{Space.weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right), \chi, x, v\right).1.1\left(g\right)\right) \le \mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\mathord{\text{stdEmbFin.range}}, K, x\right)\right)^{2} \cdot \mathord{\text{weylNormSq}}\left(\sigma \circ v\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma weylNormSq_deltaForm_le (hχ : ∀ k, IsOfFinOrder (χ k)) (σ : ℂ ≃+* ℂ) x v g :
  weylNormSq (σ ∘ (deltaForm stdEmbFin (Space.weightRep κ e _) χ x v).1.1 g) ≤
  Nat.card (classAut stdEmbFin.range K x) ^ 2 * weylNormSq (σ ∘ v)
```

## Lean context

```lean
open NormedField Space IsUltrametricDist Matrix Function PolyRep

variable {E n} [Field E] [CMType E] [Fintype n] {κ e p} [Fact p.Prime] (g d : Gf E n)
  (σ : E →+* ℂ_[p]) {k}

variable (p) in

variable [ι : PadicPlace p] {ξ} (c γ) (φ : AlgForm (E := E) n κ e) {α s C} {f : α → _}

variable {T} {n : _} [Fintype T] [Fintype n] {κ : T → _} (σ : ℂ ≃+* ℂ)

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {K : Subgroup (Gf E n)}

variable [HasFiniteType stdRatPoints K] {κ e : _} {χ : K →* ℂ} [Fact (χ =ᶠ[nhds 1] 1)]
```
