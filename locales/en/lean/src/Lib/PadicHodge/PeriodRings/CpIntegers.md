# Mathematical notes on `CpIntegers.lean`

Source file `src/Lib/PadicHodge/PeriodRings/CpIntegers.lean`

Declarations identified: 35.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: C_p, its integers, isometric Galois action; functoriality of tilt, untilt and Fontaine's
> θ.

## `tiltMap`

> For a ring homomorphism f: R → R', the induced ring homomorphism between the inverse limits
> of R/p and R'/p along x ↦ x^p.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 20)**

```lean
def tiltMap : PreTilt R p →+* PreTilt R' p := Perfection.map p (quotientMap _ f (by simp))
```

## `coeff_tiltMap`

**Lemma**

For any parameter of type $\mathord{\text{PreTilt}}\left(R, p\right)$ $x$, parameter $n$, parameter of type $R$ $y$, assuming $y$ equals $\mathord{\text{coeff}}\left(\mathord{\text{\_}}, p, n, x\right)$ (denoted by $h$), $f\left(y\right)$ equals $\mathord{\text{coeff}}\left(\mathord{\text{\_}}, p, n, \mathord{\text{tiltMap}}\left(f, x\right)\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{PreTilt}}\left(R, p\right),\; n,\; y : R,\; h : y = \mathord{\text{coeff}}\left(\mathord{\text{\_}}, p, n, x\right), \\
f\left(y\right) = \mathord{\text{coeff}}\left(\mathord{\text{\_}}, p, n, \mathord{\text{tiltMap}}\left(f, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma coeff_tiltMap {x : PreTilt R p} {n} {y : R} (h : y = coeff _ p n x) :
    f y = coeff _ p n (tiltMap f x)
```

## `tiltMap_id`

**Lemma**

$\mathord{\text{tiltMap}}\left(\mathord{\text{.id}}\left(R\right), x\right)$ equals $x$.

$$
\mathord{\text{tiltMap}}\left(\mathord{\text{.id}}\left(R\right), x\right) = x
$$

**Lean declaration (line 25)**

```lean
lemma tiltMap_id : tiltMap (.id R) x = x
```

## `tiltMap_comp`

This declaration is shown in the original Lean. Unsupported symbol ¬.

**Lean declaration (line 27)**

```lean
lemma tiltMap_comp {R''} [CommRing R''] [Fact ¬IsUnit (p : R'')] f
    (g : R' →+* R'') (x : PreTilt R p) : tiltMap (g.comp f) x = tiltMap g (tiltMap f x) :=
    Perfection.ext (by (repeat erw [coeff_map]); rcases coeff _ _ · x; rfl)
```

## `witt_hom_ext`

> Let b be a perfect ring of characteristic p and R a p-adically separated commutative ring.
> Two ring homomorphisms W(b) → R that agree on all Teichmüller lifts are equal.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 33)**

```lean
lemma witt_hom_ext {b R} [CommRing b] [CharP b p] [PerfectRing b p] [CommRing R]
    [IsHausdorff (span {(p : R)}) R] {f g : _ →+* R} (h : ∀ x : b, f (WittVector.teichmuller p x) =
    g (.teichmuller p x)) : f = g := ringHom_ext_of_approx (⟨_, by simp [h], .trans
    ⟨_, pow_succ ..⟩ <| WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff · ·⟩)
```

## `untilt_tiltMap`

**Lemma**

$\mathord{\text{tiltMap}}\left(f, x\right).\mathord{\text{untilt}}$ equals $f\left(\mathord{\text{x.untilt}}\right)$.

$$
\mathord{\text{tiltMap}}\left(f, x\right).\mathord{\text{untilt}} = f\left(\mathord{\text{x.untilt}}\right)
$$

**Lean declaration (line 40)**

```lean
@[simp] lemma untilt_tiltMap : (tiltMap f x).untilt = f x.untilt
```

## `fontaineTheta_map_tiltMap`

**Lemma**

For any parameter $x$, $\mathord{\text{WittVector.fontaineTheta}}\left(\mathord{\text{\_}}, p, \mathord{\text{.map}}\left(\mathord{\text{tiltMap}}\left(f\right), x\right)\right)$ equals $f\left(\mathord{\text{WittVector.fontaineTheta}}\left(R, p, x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{WittVector.fontaineTheta}}\left(\mathord{\text{\_}}, p, \mathord{\text{.map}}\left(\mathord{\text{tiltMap}}\left(f\right), x\right)\right) = f\left(\mathord{\text{WittVector.fontaineTheta}}\left(R, p, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma fontaineTheta_map_tiltMap x : WittVector.fontaineTheta _ p (.map (tiltMap f) x) =
  f (WittVector.fontaineTheta
  R p x)
```

## `untilt_dvd_iff`

> Let R be a p-adically complete, integrally closed domain in which p is not a unit. For x, y
> in the tilt of R, x^♯ divides y^♯ in R if and only if x divides y.

**Lemma**

assuming an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and an instance of $\mathord{\text{IsIntegrallyClosed}}\left(R\right)$ is available, For any parameter of type $\mathord{\text{PreTilt}}\left(R, p\right)$ $x$, $y$, $\mathord{\text{x.untilt}}$ divides $\mathord{\text{y.untilt}}$ if and only if $x$ divides $y$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; \left[\mathord{\text{IsIntegrallyClosed}}\left(R\right)\right], \\
\forall\, x, y : \mathord{\text{PreTilt}}\left(R, p\right), \\
\mathord{\text{x.untilt}} \mid \mathord{\text{y.untilt}} \iff x \mid y
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma untilt_dvd_iff [IsDomain R] [IsIntegrallyClosed R] : ∀ {x y : PreTilt R p}, x.untilt ∣
  y.untilt ↔ x ∣ y
```

## `untilt_surjective_of_isAIC`

**Lemma**

assuming an instance of $\mathord{\text{IsAIC}}\left(R\right)$ is available, $\left(\mathord{\text{PreTilt.untilt}} : \mathord{\text{PreTilt}}\left(R, p\right) \to R\right).\mathord{\text{Surjective}}$ holds.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsAIC}}\left(R\right)\right], \\
\left(\mathord{\text{PreTilt.untilt}} : \mathord{\text{PreTilt}}\left(R, p\right) \to R\right).\mathord{\text{Surjective}}
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma untilt_surjective_of_isAIC [h : IsAIC R] :
    (PreTilt.untilt : PreTilt R p → R).Surjective
```

## `fontaineTheta_surjective_of_isAIC`

**Lemma**

assuming an instance of $\mathord{\text{IsAIC}}\left(R\right)$ is available, $\Uparrow \mathord{\text{WittVector.fontaineTheta}}\left(R, p\right).\mathord{\text{Surjective}}$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAIC}}\left(R\right)\right], \\
\Uparrow \mathord{\text{WittVector.fontaineTheta}}\left(R, p\right).\mathord{\text{Surjective}}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma fontaineTheta_surjective_of_isAIC [IsAIC R] : (⇑(WittVector.fontaineTheta R p)).Surjective
```

## `Instance 1`

> the tilt of a complete valuation ring is a domain

**Typeclass instance**

provide an instance of $\mathord{\text{IsDomain}}\left(\mathord{\text{PreTilt}}\left(R, p\right)\right)$.

$$
\mathord{\text{IsDomain}}\left(\mathord{\text{PreTilt}}\left(R, p\right)\right)
$$

**Lean declaration (line 68)**

```lean
instance : IsDomain (PreTilt R p)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{ValuationRing}}\left(\mathord{\text{PreTilt}}\left(R, p\right)\right)$.

$$
\mathord{\text{ValuationRing}}\left(\mathord{\text{PreTilt}}\left(R, p\right)\right)
$$

**Lean declaration (line 71)**

```lean
instance : ValuationRing (PreTilt R p)
```

## `Gp`

> The absolute Galois group G_p = Gal(Q̄_p over Q_p).

**Abbreviation**

Given natural number $p$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, define $\mathord{\text{Gp}}\left(p\right)$ as $\mathord{\text{Gal}}\left(\frac{\mathord{\text{PadicAlgCl}}\left(p\right)}{\mathord{\text{ℚ\_}}\left[p\right]}\right)$.

$$
\mathord{\text{Gp}}\left(p\right) = \mathord{\text{Gal}}\left(\frac{\mathord{\text{PadicAlgCl}}\left(p\right)}{\mathord{\text{ℚ\_}}\left[p\right]}\right)
$$

**Lean declaration (line 74)**

```lean
abbrev Gp (p : ℕ) [Fact p.Prime] := Gal(PadicAlgCl p/ℚ_[p])
```

## `OC`

> The ring of integers O_C of the field C_p of p-adic complex numbers.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 77)**

```lean
abbrev OC {p} [ThePrime p] := ↥𝓞_ℂ_[p]
```

## `intQpBar`

> The valuation ring of ℚ̄_p.

**Abbreviation**

Given natural number $p$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, define $\mathord{\text{intQpBar}}\left(p\right)$ as $\mathord{\text{PadicAlgCl.valued}}\left(p\right).\mathord{\text{v.valuationSubring}}$.

$$
\mathord{\text{intQpBar}}\left(p\right) = \mathord{\text{PadicAlgCl.valued}}\left(p\right).\mathord{\text{v.valuationSubring}}
$$

**Lean declaration (line 80)**

```lean
noncomputable abbrev intQpBar (p : ℕ) [Fact p.Prime] := (PadicAlgCl.valued p).v.valuationSubring
```

## `mem_OC`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{𝓞\_ℂ\_}}\left[p\right]$ if and only if $\left\lVert x \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{𝓞\_ℂ\_}}\left[p\right] \iff \left\lVert x \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
@[simp] lemma mem_OC {x} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1
```

## `valuation_intQpBar_le_iff`

**Lemma**

For any parameter $x$, $y$, $\mathord{\text{intQpBar}}\left(p, x\right)$ is less than or equal to $\mathord{\text{intQpBar}}\left(p, y\right)$ if and only if $\left\lVert x \right\rVert$ is less than or equal to $\left\lVert y \right\rVert$.

$$
\begin{gathered}
\forall\, x, y, \\
\mathord{\text{intQpBar}}\left(p, x\right) \le \mathord{\text{intQpBar}}\left(p, y\right) \iff \left\lVert x \right\rVert \le \left\lVert y \right\rVert
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma valuation_intQpBar_le_iff x y : intQpBar p x ≤ intQpBar p y ↔ ‖x‖ ≤ ‖y‖
```

## `valuation_intQpBar_lt_one_iff`

**Lemma**

For any parameter $z$, $\mathord{\text{intQpBar}}\left(p, z\right)$ is less than $1$ if and only if $\left\lVert z \right\rVert$ is less than $1$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{intQpBar}}\left(p, z\right) < 1 \iff \left\lVert z \right\rVert < 1
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
@[simp] lemma valuation_intQpBar_lt_one_iff {z} : intQpBar p z < 1 ↔ ‖z‖ < 1
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsIsometricSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{PadicAlgCl}}\left(p\right)\right)$.

$$
\mathord{\text{IsIsometricSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{PadicAlgCl}}\left(p\right)\right)
$$

**Lean declaration (line 90)**

```lean
instance : IsIsometricSMul (Gp p) (PadicAlgCl p)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{UniformContinuousConstSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{PadicAlgCl}}\left(p\right)\right)$.

$$
\mathord{\text{UniformContinuousConstSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{PadicAlgCl}}\left(p\right)\right)
$$

**Lean declaration (line 93)**

```lean
instance :
    UniformContinuousConstSMul (Gp p) (PadicAlgCl p)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{IsIsometricSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{IsIsometricSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 96)**

```lean
instance : IsIsometricSMul (Gp p) ℂ_[p]
```

## `smul_coe_Cp`

**Lemma**

For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, parameter $x$, $g \cdot x$ equals $\left(g\left(x\right) : \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gp}}\left(p\right),\; x, \\
g \cdot x = \left(g\left(x\right) : \mathord{\text{ℂ\_}}\left[p\right]\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
@[simp] lemma smul_coe_Cp (g : Gp p) x : g • x = (g x : ℂ_[p])
```

## `Instance 6`

> The action of `Gp p` on `ℂ_p` is continuous.

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{ContinuousSMul}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 101)**

```lean
instance : ContinuousSMul (Gp p) ℂ_[p]
```

## `completionAction`

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 105)**

```lean
noncomputable instance completionAction : MulSemiringAction (Gp p) ℂ_[p]
```

## `norm_smul_Cp`

**Lemma**

For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, parameter of type $\mathord{\text{ℂ\_}}\left[p\right]$ $x$, $\left\lVert g \cdot x \right\rVert$ equals $\left\lVert x \right\rVert$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gp}}\left(p\right),\; x : \mathord{\text{ℂ\_}}\left[p\right], \\
\left\lVert g \cdot x \right\rVert = \left\lVert x \right\rVert
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
@[simp] lemma norm_smul_Cp (g : Gp p) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{UniformContinuousConstSMul}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{PadicAlgCl}}\left(p\right)\right)$.

$$
\mathord{\text{UniformContinuousConstSMul}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{PadicAlgCl}}\left(p\right)\right)
$$

**Lean declaration (line 111)**

```lean
instance : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p)
```

## `OC.dvd_iff_norm_le`

**Lemma**

$x$ divides $y$ if and only if $\left\lVert \mathord{\text{y.1}} \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{x.1}} \right\rVert$.

$$
x \mid y \iff \left\lVert \mathord{\text{y.1}} \right\rVert \le \left\lVert \mathord{\text{x.1}} \right\rVert
$$

**Lean declaration (line 115)**

```lean
@[local simp] lemma OC.dvd_iff_norm_le : x ∣ y ↔ ‖y.1‖ ≤ ‖x.1‖
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{OC}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{OC}}\right)
$$

**Lean declaration (line 118)**

```lean
noncomputable instance :
    MulSemiringAction (Gp p) OC
```

## `OC.coe_smul`

**Lemma**

For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, parameter of type $\mathord{\text{OC}}$ $x$, $\left(g \cdot x\right).1$ equals $g \cdot x$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gp}}\left(p\right),\; x : \mathord{\text{OC}}, \\
\left(g \cdot x\right).1 = g \cdot x
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
@[simp] lemma OC.coe_smul (g : Gp p) (x : OC) : (g • x).1 = g • x
```

## `cyclotomicGp`

> The p-adic cyclotomic character of the absolute Galois group of Q_p, obtained from its
> action on the algebraic closure of Q_p.

**Abbreviation**

define $\mathord{\text{cyclotomicGp}}$ as $\mathord{\text{cycChar}}\left(\left(\Gamma := \mathord{\text{Gp}}\left(p\right)\right), \mathord{\text{PadicAlgCl}}\left(p\right), p\right)$.

$$
\mathord{\text{cyclotomicGp}} = \mathord{\text{cycChar}}\left(\left(\Gamma := \mathord{\text{Gp}}\left(p\right)\right), \mathord{\text{PadicAlgCl}}\left(p\right), p\right)
$$

**Lean declaration (line 125)**

```lean
noncomputable abbrev cyclotomicGp := cycChar (Γ := Gp p) (PadicAlgCl p) p
```

## `Instance 9`

This declaration is shown in the original Lean. Unsupported symbol ¬.

**Lean declaration (line 127)**

```lean
instance : Fact ¬IsUnit (p : OC) := ⟨by simp [isUnit_iff_dvd_one, norm_p_lt_one]⟩
```

## `OC.exists_dvd_pow`

**Lemma**

For any parameter of type $\mathord{\text{OC}}$ $s$, $t$, if it is not the case that $\mathord{\text{IsUnit}}\left(s\right)$ holds and $t$ does not equal $0$, then There exists parameter $n$ such that $t$ divides $s^{n}$.

$$
\begin{gathered}
\forall\, s, t : \mathord{\text{OC}}, \\
\neg \mathord{\text{IsUnit}}\left(s\right)\;\Longrightarrow \\
t \ne 0\;\Longrightarrow \\
\exists\, n,\quad t \mid s^{n}
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma OC.exists_dvd_pow {s t : OC} : ¬IsUnit s → t ≠ 0 → ∃ n, t ∣ s ^ n
```

## `Instance 10`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLocalization.Away}}\left(\left(p : \mathord{\text{OC}}\right), \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{IsLocalization.Away}}\left(\left(p : \mathord{\text{OC}}\right), \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 132)**

```lean
instance : IsLocalization.Away (p : OC) ℂ_[p]
```

## `Instance 11`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 135)**

```lean
instance : IsAdicComplete (span {(p : OC)}) OC := (IsAdic.isAdicComplete_iff <|
    IsTopologicalAddGroup.ext ⟨⟩ inferInstance <| (nhds_basis_closedBall_pow (by simp [ne])
    (norm_p_lt_one
  (F := ℂ_[p]))).eq_of_same_basis <| by convert hasBasis_nhds_zero_adic _; ext; simp [
  span_singleton_pow, mem_span_singleton]).2 ⟨(isClosed_integer _).completeSpace_coe, inferInstance⟩
```

## `Instance 12`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAIC}}\left(\mathord{\text{OC}}\right)$.

$$
\mathord{\text{IsAIC}}\left(\mathord{\text{OC}}\right)
$$

**Lean declaration (line 141)**

```lean
instance : IsAIC OC
```

## Lean context

```lean
open Ideal Metric NeZero PadicComplex Perfection ValuationRing Valued UniformSpace.Completion

attribute [-simp] IsUnit.dvd RCLike.norm_natCast

variable {p : ℕ} [Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R'] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] (f : R →+* R') (x : PreTilt R p)

variable [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : R')}) R']

variable [IsDomain R] [ValuationRing R]

variable {p : ℕ} [ThePrime p] (x y : OC)
```
