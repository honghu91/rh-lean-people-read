# Mathematical notes on `TriangleLevelExponent.lean`

Source file `src/New/Exchange/TriangleLevelExponent.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
> squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).
> 
> Also holds known results stated on this proof's data: Integral group-ring elements interpolating
> twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).
> 
> This file: Integrality of the lift; integral group-ring element interpolating tame twists of
> L-values. Normalised squared norm of a character's theta lift is constant times Hecke L-value.
> Exchange constant for a twist rewritten through L-value ratios and conductor norms. Spaces and
> characters of the triangle of lifts.

## `Data.TameChar.IsIntegralMeasure`

> F(ϑ′) = Σ c_a ϑ′(u_a) for all tame ϑ′ with the modulus Q of ϑ, for finitely many points u_a
> of U(1)(𝔸) and c_a integral at all l prime to Q.

**Definition of the proposition**

For any parameter of type $\mathord{\text{D.TameChar}} \to \mathbb{C}$ $F$, There exists type $\alpha$, parameter of type $\mathord{\text{Fintype}}\left(\alpha\right)$ $\mathord{\text{\_}}$, parameter of type $\alpha \to \mathord{\text{\_}}$ $u$, $c$ such that (For any parameter $a$, $c\left(a\right)$ belongs to $\mathord{\text{integralAway}}\left(\mathord{\text{ϑ.levelNorm}}\right)$) and (For any parameter $\mathord{\text{ϑ'}}$, if $\mathord{\text{ϑ'.Q}}$ equals $\mathord{\text{ϑ.Q}}$, then $F\left(\mathord{\text{ϑ'}}\right)$ equals $\sum_{a} c\left(a\right) \cdot \mathord{\text{ϑ'.toAutChar.1}}\left(u\left(a\right)\right)$).

$$
\begin{gathered}
\forall\, F : \mathord{\text{D.TameChar}} \to \mathbb{C}, \\
\exists\, \alpha : \mathord{\text{Type}},\;\mathord{\text{\_}} : \mathord{\text{Fintype}}\left(\alpha\right),\;u, c : \alpha \to \mathord{\text{\_}},\quad \left(\forall\, a,\quad c\left(a\right) \in \mathord{\text{integralAway}}\left(\mathord{\text{ϑ.levelNorm}}\right)\right) \land \left(\forall\, \mathord{\text{ϑ'}},\quad \mathord{\text{ϑ'.Q}} = \mathord{\text{ϑ.Q}} \Longrightarrow F\left(\mathord{\text{ϑ'}}\right) = \sum_{a} c\left(a\right) \cdot \mathord{\text{ϑ'.toAutChar.1}}\left(u\left(a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
def Data.TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) :=
  ∃ (α : Type) (_ : Fintype α) (u c : α → _),
  (∀ a, c a ∈ integralAway ϑ.levelNorm) ∧ ∀ ϑ', ϑ'.Q = ϑ.Q → F ϑ' = ∑ a, c a * ϑ'.toAutChar.1 (u a)
```

## `Data.TameChar.IsIntegralMeasure.norm_sq`

> If the function F of tame characters is an integral measure for ϑ
> (`Data.TameChar.IsIntegralMeasure`), then so is ψ ↦ |F(ψ)|².

**Lemma**

For any parameter $F$, if $\mathord{\text{ϑ.IsIntegralMeasure}}\left(F\right)$ holds, then $\mathord{\text{ϑ.IsIntegralMeasure}}\left(\left(\left\lVert F\left(\mathord{\cdot}\right) \right\rVert^{2}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F, \\
\mathord{\text{ϑ.IsIntegralMeasure}}\left(F\right)\;\Longrightarrow \\
\mathord{\text{ϑ.IsIntegralMeasure}}\left(\left(\left\lVert F\left(\mathord{\cdot}\right) \right\rVert^{2}\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma Data.TameChar.IsIntegralMeasure.norm_sq {F} : ϑ.IsIntegralMeasure F →
  ϑ.IsIntegralMeasure (‖F ·‖ ^ 2)
```

## `Data.TameChar.IsIntegralMeasure.norm_apply_one_le`

> If F is an integral measure (`Data.TameChar.IsIntegralMeasure`) at the trivial tame character 1,
> then
> |ι F(1)| ≤ 1 for every prime l and every isomorphism ι from ℂ to the algebraic closure of
> ℚ_l.

**Lemma**

For any parameter $F$, $l$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathord{\text{PadicAlgCl}}\left(l\right)$ $\iota$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available, if $\mathord{@}\mathord{\text{one}}\left(P, D\right).\mathord{\text{IsIntegralMeasure}}\left(F\right)$ holds, then $\left\lVert \iota\left(F\left(\mathord{\text{one}}\right)\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, F, l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \iota : \mathbb{C} \mathbin{\text{≃+*}} \mathord{\text{PadicAlgCl}}\left(l\right), \\
\mathord{@}\mathord{\text{one}}\left(P, D\right).\mathord{\text{IsIntegralMeasure}}\left(F\right)\;\Longrightarrow \\
\left\lVert \iota\left(F\left(\mathord{\text{one}}\right)\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma Data.TameChar.IsIntegralMeasure.norm_apply_one_le {F l} [Fact l.Prime]
  (ι : ℂ ≃+* PadicAlgCl l) : (@one P D).IsIntegralMeasure F → ‖ι (F one)‖ ≤ 1
```

## `Instance 1`

**Typeclass instance**

Given parameter $l$, an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.t}}, l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{p.z}}, l\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{p.z}}, l\right)
$$

**Lean declaration (line 48)**

```lean
instance {l} [D.HasLogUpper D.t l] : D.HasLogUpper p.z l
```

## `pointDatum`

> κ₀^|n| times the indicator modulo MQ (`AuxPair.levelIndicator`) of integral vectors congruent to
> the chosen basis vector e_ι at M and with ι-th coordinate 1 at Q, on the vacuum; κ₀ =
> `Parameters.vacuumScale`.

**Definition**

define $\mathord{\text{pointDatum}}$ as $\mathord{\text{P.vacuumScale}}\left(\mathord{\text{D.s}}\right)^{\mathord{\text{card}}\left(n \times \mathord{\text{Unit}}\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{\_}}, \mathord{\text{lValueData}}\left(H, \mathord{\text{ϑ}}\right).\mathord{\text{auxPair.levelIndicator}}\right)$.

$$
\mathord{\text{pointDatum}} = \mathord{\text{P.vacuumScale}}\left(\mathord{\text{D.s}}\right)^{\mathord{\text{card}}\left(n \times \mathord{\text{Unit}}\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{\_}}, \mathord{\text{lValueData}}\left(H, \mathord{\text{ϑ}}\right).\mathord{\text{auxPair.levelIndicator}}\right)
$$

**Lean declaration (line 55)**

```lean
noncomputable def pointDatum := P.vacuumScale D.s ^ card (n × Unit) • vacuumDatum (stdSpace ..)
  (stdSpace ..) _ (lValueData H ϑ).auxPair.levelIndicator
```

## `pointKernel`

> The jets `LValueData.kernelValue` of the pair p twisted by ϑ, at scale π̄·per, on the point
> datum `Data.Pair.pointDatum`: a function on U(1) × U(2z) at finite points. Here π =
> `Data.piG` and per = `Parameters.jetScale`.

**Abbreviation**

define $\mathord{\text{pointKernel}}$ as $\mathord{\text{lValueData}}\left(H, \mathord{\text{ϑ}}\right).\mathord{\text{kernelValue}}\left(\mathord{\text{star}}\left(\uparrow \mathord{\text{D.piG}}\right) \cdot \mathord{\text{P.jetScale}}\left(\mathord{\text{D.s}}\right), \mathord{\text{pointDatum}}\left(H, \mathord{\text{ϑ}}\right)\right)$.

$$
\mathord{\text{pointKernel}} = \mathord{\text{lValueData}}\left(H, \mathord{\text{ϑ}}\right).\mathord{\text{kernelValue}}\left(\mathord{\text{star}}\left(\uparrow \mathord{\text{D.piG}}\right) \cdot \mathord{\text{P.jetScale}}\left(\mathord{\text{D.s}}\right), \mathord{\text{pointDatum}}\left(H, \mathord{\text{ϑ}}\right)\right)
$$

**Lean declaration (line 61)**

```lean
noncomputable abbrev pointKernel :=
  (lValueData H ϑ).kernelValue (star ↑D.piG * P.jetScale D.s) (pointDatum H ϑ)
```

## `trivialLift_apply`

> For |n| = 2z ≥ 4, Ξ_ϑ(h) is the sum of the jets `Data.Pair.pointKernel` at (u·k_A, h), over
> representatives u of the classes of U(1) at principal level at the chosen places above g and
> A in ∏_{w∈Q} k_w^×, with k_A = `LevelPlaces.twistLift` A.

**Lemma**

For any parameter $h$, $\mathord{\text{trivialLift}}\left(H, \mathord{\text{ϑ}}, h\right)$ equals $\sum_{c : \mathord{\text{StdClasses}}\left(\left(n := \mathord{\text{Unit}}\right), \mathord{\text{D.chosenLevel}}\right) \times \mathord{\text{TwistGL}}\left(\mathord{\text{\_}}, \mathord{\text{Unit}}\right)} \mathord{\text{pointKernel}}\left(H, \mathord{\text{ϑ}}, \mathord{\text{c.1.out}} \cdot \mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{twistLift}}\left(\mathord{\text{c.2}}\right), h\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{trivialLift}}\left(H, \mathord{\text{ϑ}}, h\right) = \sum_{c : \mathord{\text{StdClasses}}\left(\left(n := \mathord{\text{Unit}}\right), \mathord{\text{D.chosenLevel}}\right) \times \mathord{\text{TwistGL}}\left(\mathord{\text{\_}}, \mathord{\text{Unit}}\right)} \mathord{\text{pointKernel}}\left(H, \mathord{\text{ϑ}}, \mathord{\text{c.1.out}} \cdot \mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{twistLift}}\left(\mathord{\text{c.2}}\right), h\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma trivialLift_apply h : trivialLift H ϑ h = ∑ c : StdClasses (n :=
  Unit) D.chosenLevel × TwistGL _ Unit, pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistLift c.2)
  h
```

## `weylGauge_pointKernel_le_one`

> If the prime l is coprime to the norm of every place in Q(ϑ), then
> `Data.Pair.denomBound` times the jet
> `Data.Pair.pointKernel` at (g, h) is integral at h: its gauge `weylGauge` for any embedding j of ℂ
> in ℂ_l is at most 1.

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{PadicPlace}}\left(l\right)$ $j$, parameter $g$, $h$, parameter of type $\mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ $\mathord{\text{hl}}$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available, $\mathord{\text{weylGauge}}\left(\mathord{\text{\_}}, 0, h, \left(\mathord{\text{p.denomBound}} : \mathbb{C}\right) \cdot \mathord{\text{pointKernel}}\left(H, \mathord{\text{ϑ}}, g, h\right)\right)$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; j : \mathord{\text{PadicPlace}}\left(l\right),\; g, h,\; \mathord{\text{hl}} : \mathord{\text{l.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right), \\
\mathord{\text{weylGauge}}\left(\mathord{\text{\_}}, 0, h, \left(\mathord{\text{p.denomBound}} : \mathbb{C}\right) \cdot \mathord{\text{pointKernel}}\left(H, \mathord{\text{ϑ}}, g, h\right)\right) \le 1
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma weylGauge_pointKernel_le_one {l} [Fact l.Prime] {j : PadicPlace l} g h (hl :
  l.Coprime ϑ.levelNorm) : weylGauge _ 0 h ((p.denomBound : ℂ)
  • pointKernel H ϑ g h) ≤ 1
```

## `isIntegralMeasure_intAlgPart`

> One group ring element gives all twists of a modulus: the normalised values
> `Data.Pair.intAlgPart` at the tame characters ϑ′ of modulus Q(ϑ) are Σ c_a ϑ′(u_a), with u_a,
> c_a free of ϑ′ and c_a integral at primes prime to Q.
> 
> Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
> relations.

**Lemma**

$\mathord{\text{ϑ.IsIntegralMeasure}}\left(\mathord{\text{intAlgPart}}\left(H\right)\right)$ holds.

$$
\mathord{\text{ϑ.IsIntegralMeasure}}\left(\mathord{\text{intAlgPart}}\left(H\right)\right)
$$

**Lean declaration (line 94)**

```lean
lemma isIntegralMeasure_intAlgPart : ϑ.IsIntegralMeasure (intAlgPart H)
```

## `intAlgPart_eq_mul_L`

> For a pair p = (ν, z) with z ≥ 2 there is A ≠ 0 such that `Data.Pair.intAlgPart` at every tame
> character ϑ equals A·L(z, (νϑ)⁻¹), without Euler factors at the chosen places, the places of
> Q(ϑ) and their conjugates.

**Lemma**

There exists parameter $A$ such that $A$ does not equal $0$ and (For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{intAlgPart}}\left(H, \mathord{\text{ϑ}}\right)$ equals $A \cdot \left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}\right)^{-1}.L\left(\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\} \cup \mathord{\text{ϑ.Q}}, \mathord{\text{p.z}}\right)$).

$$
\exists\, A,\quad A \ne 0 \land \left(\forall\, \mathord{\text{ϑ}},\quad \mathord{\text{intAlgPart}}\left(H, \mathord{\text{ϑ}}\right) = A \cdot \left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}\right)^{-1}.L\left(\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\} \cup \mathord{\text{ϑ.Q}}, \mathord{\text{p.z}}\right)\right)
$$

**Lean declaration (line 115)**

```lean
lemma intAlgPart_eq_mul_L : ∃ A ≠ 0, ∀ ϑ, intAlgPart H ϑ =
  A * (p.ν * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z
```

## `ratio_ne_zero_and_real`

> For a pair p, a tame character ϑ of modulus Q and a sign s = ±1, the ratio `Data.Pair.ratio` of
> twisted to untwisted L-values at ϑ^s and Q is non-zero and real.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 125)**

```lean
lemma ratio_ne_zero_and_real : let r := p.ratio ϑ s; r ≠ 0 ∧ star r =
    r := by simp (disch := simp [funext_iff] <;> grind [p.8 1, Pair]) [ratio,
  ((ϑ.4.zpow s).inv.mul p.hasWeight.inv).L_ne_zero, p.hasWeight.inv.L_ne_zero]
```

## `ratio_eq_intAlgPart_div`

> The ratio ρ(ϑ) of the twisted to the untwisted L-value of the pair p = (ν, z) equals
> `Data.Pair.intAlgPart` at ϑ divided by its value at the trivial twist.

**Lemma**

$\mathord{\text{p.ratio}}\left(\mathord{\text{ϑ}}\right)$ equals $\frac{\mathord{\text{intAlgPart}}\left(H, \mathord{\text{ϑ}}\right)}{\mathord{\text{intAlgPart}}\left(H, \mathord{\text{.one}}\right)}$.

$$
\mathord{\text{p.ratio}}\left(\mathord{\text{ϑ}}\right) = \frac{\mathord{\text{intAlgPart}}\left(H, \mathord{\text{ϑ}}\right)}{\mathord{\text{intAlgPart}}\left(H, \mathord{\text{.one}}\right)}
$$

**Lean declaration (line 131)**

```lean
lemma ratio_eq_intAlgPart_div : p.ratio ϑ = intAlgPart H ϑ / intAlgPart H .one
```

## `intAlgPart_ne_zero`

> For a pair p, an index set n fitting p and a tame character ϑ, the normalised value
> `Data.Pair.intAlgPart` at ϑ is a non-zero complex number.

**Lemma**

$\mathord{\text{intAlgPart}}\left(H, \mathord{\text{ϑ}}\right)$ does not equal $0$.

$$
\mathord{\text{intAlgPart}}\left(H, \mathord{\text{ϑ}}\right) \ne 0
$$

**Lean declaration (line 137)**

```lean
@[simp] lemma intAlgPart_ne_zero : intAlgPart H ϑ ≠ 0
```

## `trivialLift_ne_zero`

> For a pair (ν, z) with z ≥ 2 and every tame character ϑ, the form Ξ (`Data.Pair.trivialLift`)
> lifted from the definite U(1) to the definite U(2z) with the character νϑ is non-zero.

**Lemma**

$\mathord{\text{trivialLift}}\left(H, \mathord{\text{ϑ}}\right)$ does not equal $0$.

$$
\mathord{\text{trivialLift}}\left(H, \mathord{\text{ϑ}}\right) \ne 0
$$

**Lean declaration (line 142)**

```lean
@[simp] lemma trivialLift_ne_zero : trivialLift H ϑ ≠ 0
```

## `IsFitFamily.heightLe_of_eq_zpow_mul`

> Let the twists θ(ι) satisfy `Data.IsFitFamily`. If y has height at most c ≤ c' (`HeightLe`) and
> each non-zero y'(ι) is y(ι) times an integer power of the norm of the modulus of θ(ι), then y' has
> height at most c'.

**Lemma**

For any parameter $c$, $c'$, $y$, $y'$, $\theta$, parameter of type $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ $o$, parameter of type $\mathord{\text{HeightLe}}\left(c, y\right)$ $h$, assuming $c$ is less than or equal to $c'$ (denoted by $\mathord{\text{hc}}$) and For any parameter $\iota$, if $y'\left(\iota\right)$ does not equal $0$, then There exists integer $k$ such that $y'\left(\iota\right)$ equals $\theta\left(\iota\right).\mathord{\text{levelNorm}}^{k} \cdot y\left(\iota\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{HeightLe}}\left(c', y'\right)$ holds.

$$
\begin{gathered}
\forall\, c, c', y, y', \theta,\; o : \mathord{\text{D.IsFitFamily}}\left(\theta\right),\; h : \mathord{\text{HeightLe}}\left(c, y\right),\; \mathord{\text{hc}} : c \le c',\; \mathord{\text{hy}} : \forall\, \iota,\quad y'\left(\iota\right) \ne 0 \Longrightarrow \left(\exists\, k\in \mathbb{Z},\quad y'\left(\iota\right) = \theta\left(\iota\right).\mathord{\text{levelNorm}}^{k} \cdot y\left(\iota\right)\right), \\
\mathord{\text{HeightLe}}\left(c', y'\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma IsFitFamily.heightLe_of_eq_zpow_mul {c c' y y' θ} (o : D.IsFitFamily θ) (h :
  HeightLe c y) (hc : c ≤ c') (hy : ∀ ι, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).levelNorm ^ k * y ι) :
  HeightLe c' y'
```

## `Pair.lowerPoint`

> The pair with the same character as p whose point is z clamped to the interval from 1 to the
> point of p.

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 160)**

```lean
def Pair.lowerPoint z :=
  {p with z := 1 ⊔ z ⊓ p.z, z_mem := by grind [Pair], le_c := by grind [Pair, le_c]}
```

## `Pair.lValueProd_eq`

> Let Π be `lValueProd`, (ν, z) a pair, ϑ tame of modulus Q, s = ±1. Then Π(z) for (νϑ^s)⁻¹
> away from the chosen places and Q is N(Q)^{z²} times Π(z) for ν⁻¹ away from the chosen
> places times ∏_{1≤z'≤z} ρ_{z'}², ρ_{z'} the L-value ratio `Data.Pair.ratio`.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 166)**

```lean
lemma Pair.lValueProd_eq (s : ℤˣ) (ϑ : D.TameChar) :
  lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.ν * ϑ.toAutChar ^ s.1)⁻¹ p.z = ϑ.levelNorm ^ p.z ^ 2 *
  (lValueProd {w | D.IsChosen w} p.ν⁻¹ p.z * ∏ z ∈ .Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) :=
  by rw [lValueProd, lValueProd, finprod_mem_union, finprod_mem_coe_finset, Nat.mul_comm]
     push_cast [mul_pow, mul_assoc, ← prod_mul_distrib]; congr!
     cases (p.lowerPoint ‹_›).ratio_ne_zero_and_real ϑ s
     repeat simp_all [ratio, lowerPoint, field, Set.disjoint_right, IsChosen,
       levelNorm_mem_and_notMem_of_mem_Q _ ϑ, ↓finite_isChosen]
```

## `Instance 2`

**Typeclass instance**

Given parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $z$, provide an instance of $\mathord{\text{cond}}\left(z, \mathord{\text{D.b₁}}, 1\right)\ne 0$.

$$
\mathord{\text{cond}}\left(z, \mathord{\text{D.b₁}}, 1\right)\ne 0
$$

**Lean declaration (line 175)**

```lean
instance (D : Data P) (z) : NeZero (cond z D.b₁ 1)
```

## Lean context

```lean
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces

variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}

namespace Data.Pair

variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)

attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left

end Data.Pair

namespace Data

variable (p)
```
