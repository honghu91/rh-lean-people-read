# Mathematical notes on `CurveTheta.lean`

Source file `src/Lib/CM/Sigma/CurveTheta.lean`

Declarations identified: 62.
Declarations shown in the original Lean: 15.

See the Lean context at the end for file-level parameters and notation.

> Known result: sigma and theta functions of a lattice, addition and doubling formulas, and
> uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
> product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
> modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
> Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
> (1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
> 
> Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
> Lib.CM.FormalGroup.FormalHeight).
> 
> This file: Weierstrass functions cover the cubic; sigma doubling; zeros and derivative of ℘'. Taylor
> series, normalised CM lattice, theta function and coordinates at a 2-torsion origin. Generator of
> the imaginary quadratic integer ring; stability under conjugation. Lattice invariants via E4, E6,
> discriminant; uniformisation of elliptic curves. CM lattices correspond to scaled fractional ideals;
> existence and area formula. Theta function shifted by a two-torsion point: cubic, addition,
> doubling, multiplier.

## `PeriodPair.exists_weierstrassP_eq_of_cubic`

> Every point (x, y) of the Weierstrass cubic y² = 4x³ − g₂x − g₃ of L is (℘(z), ℘′(z)) for
> some z outside the lattice.

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 34)**

```lean
lemma PeriodPair.exists_weierstrassP_eq_of_cubic x y : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
  ∃ z ∉ L.lattice, ℘[L] z = x ∧ ℘'[L] z =
  y := have T := thetaSpace_two_eq_span sigma_mem_thetaSpace L.σ_ne_zero sigma_apply_zero
  by_contra fun _ ↦ IsPosRiemann.nondegenerate.ne_zero (eq_exp_of_ne_zero
  (T.2.2 ▸ mem_span_pair.2 ⟨1, -x, rfl⟩) (by simp; grind [=_
    weierstrassP_neg, derivWeierstrassP_sq, neg_mem_iff, derivWeierstrassP_neg])).1
```

## `analyticAt_`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 43)**

```lean
@[fun_prop] lemma analyticAt_℘ : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz
```

## `analyticAt_`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 45)**

```lean
@[fun_prop] lemma analyticAt_℘' : AnalyticAt ℂ ℘'[L] z := L.analyticOnNhd_derivWeierstrassP z hz
```

## `sigma_two_mul`

> Duplication formula for the sigma function of L: for z outside the lattice, σ(2z) =
> −℘′(z)·σ(z)⁴.

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 49)**

```lean
lemma sigma_two_mul : L.σ (2 * z) = -℘'[L] z * L.σ z ^ 4 := by grind [by simpa (disch := fun_prop)
  [deriv_comp_const_sub] using
  (EqOn.deriv (@sigma_add_mul_sigma_sub L z · hz) L.isClosed_lattice.1 hz)]
```

## `derivWeierstrassP_eq_zero_iff`

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 53)**

```lean
lemma derivWeierstrassP_eq_zero_iff : ℘'[L] z = 0 ↔ z + z ∈ L.lattice := by
  grind [sigma_eq_zero_iff, → sigma_two_mul]
```

## `deriv_derivWeierstrassP`

This declaration is shown in the original Lean. Unsupported symbol ℘.

**Lean declaration (line 56)**

```lean
lemma deriv_derivWeierstrassP : deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have ⟨o⟩ := L.isClosed_lattice
  have e := (EqOn.deriv · o) L.derivWeierstrassP_sq
  simp +contextual (disch := fun_prop) [EqOn] at e
  rcases EqOn.deriv e o hz, EqOn.deriv (@sigma_two_mul L) o hz
  simp (disch := fun_prop) [deriv_comp_mul_left] at *
  grind [thetaSpace_two_eq_span sigma_mem_thetaSpace L.σ_ne_zero sigma_apply_zero, sigma_two_mul]
```

## `taylorAtZero`

> The Taylor series ∑ f⁽ⁿ⁾(0) zⁿ/n! at 0 of a function f : ℂ → ℂ, as a formal power series.

**Definition**

Given parameter of type $\mathbb{C} \to \mathbb{C}$ $f$, define $\mathord{\text{taylorAtZero}}\left(f\right)$ as $\mathord{\text{PowerSeries.mk}}\left(n \mapsto \frac{\mathord{\text{iteratedDeriv}}\left(n, f, 0\right)}{\mathord{\text{n.factorial}}}\right)$.

$$
\mathord{\text{taylorAtZero}}\left(f\right) = \mathord{\text{PowerSeries.mk}}\left(n \mapsto \frac{\mathord{\text{iteratedDeriv}}\left(n, f, 0\right)}{\mathord{\text{n.factorial}}}\right)
$$

**Lean declaration (line 65)**

```lean
def taylorAtZero (f : ℂ → ℂ) := PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial
```

## `taylorVia`

> The Taylor series of f at 0 with the ring homomorphism ι : ℂ → K applied to its
> coefficients.

**Abbreviation**

Given parameter $K$, an instance of $\mathord{\text{Semiring}}\left(K\right)$ is available, parameter of type $\mathbb{C} \mathbin{\text{→+*}} K$ $\iota$, parameter $f$, define $\mathord{\text{taylorVia}}\left(K, \iota, f\right)$ as $\mathord{\text{taylorAtZero}}\left(f\right).\mathord{\text{map}}\left(\iota\right)$.

$$
\mathord{\text{taylorVia}}\left(K, \iota, f\right) = \mathord{\text{taylorAtZero}}\left(f\right).\mathord{\text{map}}\left(\iota\right)
$$

**Lean declaration (line 69)**

```lean
abbrev taylorVia {K} [Semiring K] (ι : ℂ →+* K) f := (taylorAtZero f).map ι
```

## `linearSeries`

> The linear form ∑ c_i z_i, as a power series in the variables z_i.

**Definition**

Given parameter $\iota$, $R$, $\iota$ is a finite type, an instance of $\mathord{\text{CommSemiring}}\left(R\right)$ is available, parameter of type $\iota \to R$ $c$, define $\mathord{\text{linearSeries}}\left(\iota, R, c\right)$ as $\sum_{i} c\left(i\right) \cdot \mathord{\text{.X}}\left(i\right)$ with values of type $\mathord{\text{MvPowerSeries}}\left(\iota, R\right)$.

$$
\mathord{\text{linearSeries}}\left(\iota, R, c\right) = \sum_{i} c\left(i\right) \cdot \mathord{\text{.X}}\left(i\right)
$$

**Lean declaration (line 72)**

```lean
def linearSeries {ι R} [Fintype ι] [CommSemiring R] (c : ι → R) : MvPowerSeries ι R := ∑ i,
  c i • .X i
```

## `quadGen`

> The complex number ω = (1 + i√d)/2.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 76)**

```lean
def quadGen := (1 + Complex.I * √d) / 2
```

## `quadInt`

> The image in ℂ of the ring of integers of K = ℚ(i√d), as a subring of ℂ.

**Definition**

define $\mathord{\text{quadInt}}$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{QuadField}}\left(d\right), \mathbb{C}\right).\mathord{\text{comp}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right), \mathord{\text{\_}}\right)\right).\mathord{\text{range}}$.

$$
\mathord{\text{quadInt}} = \mathord{\text{algebraMap}}\left(\mathord{\text{QuadField}}\left(d\right), \mathbb{C}\right).\mathord{\text{comp}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right), \mathord{\text{\_}}\right)\right).\mathord{\text{range}}
$$

**Lean declaration (line 79)**

```lean
def quadInt := ((algebraMap (QuadField d) ℂ).comp (algebraMap (𝓞 (QuadField d)) _)).range
```

## `CMLattice`

> A lattice Λ, a point t of order two with g₂ = 12℘(t)² − 4 (that is, ℘″(t) = 2), and a₁ with
> a₁² = 12℘(t); if d ≠ 0, also 𝒪_K Λ ⊂ Λ and ωt, ω̄t ∉ Λ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 83)**

```lean
structure CMLattice (d) extends periodPair : PeriodPair where
  (t a₁) g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  mul_mem_of_quadInt [NeZero d] {a} : a ∈ quadInt d → ∀ ⦃x⦄, x ∈ periodPair.lattice →
    a * x ∈ periodPair.lattice
  two_t_mem : t + t ∈ periodPair.lattice
  t_notMem : t ∉ periodPair.lattice
  quadGen_mul_t_notMem [NeZero d] :
    quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t
```

## `CMLattice.Λ`

> The period lattice Λ ⊂ ℂ of a CM datum.

**Abbreviation**

define $\mathord{\text{CMLattice.Λ}}$ as $\mathord{\text{C.lattice}}$.

$$
\mathord{\text{CMLattice.Λ}} = \mathord{\text{C.lattice}}
$$

**Lean declaration (line 96)**

```lean
abbrev CMLattice.Λ := C.lattice
```

## `CMLattice.twistedTranslate`

> The twisted translation by y for the form mH: (U^m_y F)(z) = exp(−mπ(zȳ + |y|²/2)/A)·F(z +
> y), A the area of Λ.

**Abbreviation**

Given parameter $y$, $f$, define $\mathord{\text{CMLattice.twistedTranslate}}\left(y, f\right)$ as $\left(m \cdot \mathord{\text{C.hermitianForm}}\right).\mathord{\text{thetaShift}}\left(y, f\right)$.

$$
\mathord{\text{CMLattice.twistedTranslate}}\left(y, f\right) = \left(m \cdot \mathord{\text{C.hermitianForm}}\right).\mathord{\text{thetaShift}}\left(y, f\right)
$$

**Lean declaration (line 100)**

```lean
abbrev CMLattice.twistedTranslate y f := (m • C.hermitianForm).thetaShift y f
```

## `CMLattice.multiplier`

> The multiplier l ↦ ±exp(2πi E(l,t)), with sign + exactly when l/2 ∈ Λ, and E the Riemann
> form of H.

**Definition**

Given parameter $l$, define $\mathord{\text{CMLattice.multiplier}}\left(l\right)$ as $\mathord{\text{sigmaSign}}\left(\mathord{\text{C.1}}, l\right) \cdot \mathord{\text{C.hermitianForm.riemannPhase}}\left(l, \mathord{\text{C.t}}\right)$.

$$
\mathord{\text{CMLattice.multiplier}}\left(l\right) = \mathord{\text{sigmaSign}}\left(\mathord{\text{C.1}}, l\right) \cdot \mathord{\text{C.hermitianForm.riemannPhase}}\left(l, \mathord{\text{C.t}}\right)
$$

**Lean declaration (line 104)**

```lean
def CMLattice.multiplier l := sigmaSign C.1 l * C.hermitianForm.riemannPhase l C.t
```

## `CMLattice.sections`

> The sections of degree m: theta functions for the lattice Λ with hermitian form mH and
> multiplier χ^m, with H = `PeriodPair.hermitianForm` and χ = `CMLattice.multiplier`.

**Abbreviation**

define $\mathord{\text{CMLattice.sections}}$ as $\left(m \cdot \mathord{\text{C.hermitianForm}}\right).\mathord{\text{thetaSpace}}\left(\mathord{\text{C.multiplier}}^{m}\right)$.

$$
\mathord{\text{CMLattice.sections}} = \left(m \cdot \mathord{\text{C.hermitianForm}}\right).\mathord{\text{thetaSpace}}\left(\mathord{\text{C.multiplier}}^{m}\right)
$$

**Lean declaration (line 108)**

```lean
abbrev CMLattice.sections := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)
```

## `CMLattice.θ`

> The function z ↦ (U_tσ)(z)/(U_tσ)(0): the twisted translate of the sigma function by the
> 2-torsion point t, normalised to 1 at 0.

**Definition**

define $\mathord{\text{CMLattice.θ}}$ as $\frac{\mathord{\text{C.twistedTranslate}}\left(1, \mathord{\text{C.t}}, \mathord{\text{C.σ}}, z\right)}{\mathord{\text{C.twistedTranslate}}\left(1, \mathord{\text{C.t}}, \mathord{\text{C.σ}}, 0\right)}$.

$$
\mathord{\text{CMLattice.θ}} = \frac{\mathord{\text{C.twistedTranslate}}\left(1, \mathord{\text{C.t}}, \mathord{\text{C.σ}}, z\right)}{\mathord{\text{C.twistedTranslate}}\left(1, \mathord{\text{C.t}}, \mathord{\text{C.σ}}, 0\right)}
$$

**Lean declaration (line 112)**

```lean
def CMLattice.θ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0
```

## `CMLattice.translatedWp`

> The function z ↦ ℘(z+t)−℘(t) for the lattice Λ and its 2-torsion point t.

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 115)**

```lean
def CMLattice.translatedWp := ℘[C.1] (z + C.t) - ℘[C.1] C.t
```

## `CMLattice.translatedWpDeriv`

> The function φ(z)=½(℘′(z+t)−a₁ξ(z)), where ξ(z)=℘(z+t)−℘(t).

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 118)**

```lean
def CMLattice.translatedWpDeriv := (℘'[C.1] (z + C.t) - C.a₁ * C.translatedWp z) / 2
```

## `CMLattice.phiThetaCube`

> The entire function G = σ·(σ′θ − σθ′ − ½a₁σθ), which equals φθ³ off t + Λ.

**Definition**

define $\mathord{\text{CMLattice.phiThetaCube}}$ as $\mathord{\text{C.σ}} \cdot \left(\mathord{\text{deriv}}\left(\mathord{\text{C.σ}}\right) \cdot \mathord{\text{C.θ}} - \mathord{\text{C.σ}} \cdot \left(\mathord{\text{deriv}}\left(\mathord{\text{C.θ}}\right) + \frac{\mathord{\text{C.a₁}}}{2} \cdot \mathord{\text{C.θ}}\right)\right)$.

$$
\mathord{\text{CMLattice.phiThetaCube}} = \mathord{\text{C.σ}} \cdot \left(\mathord{\text{deriv}}\left(\mathord{\text{C.σ}}\right) \cdot \mathord{\text{C.θ}} - \mathord{\text{C.σ}} \cdot \left(\mathord{\text{deriv}}\left(\mathord{\text{C.θ}}\right) + \frac{\mathord{\text{C.a₁}}}{2} \cdot \mathord{\text{C.θ}}\right)\right)
$$

**Lean declaration (line 121)**

```lean
def CMLattice.phiThetaCube := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))
```

## `CMLattice.translatedWpDeriv_zero`

> The function φ(z) = ½(℘′(z+t) − a₁ξ(z)) vanishes at z = 0.

**Lemma**

$\mathord{\text{C.translatedWpDeriv}}\left(0\right)$ equals $0$.

$$
\mathord{\text{C.translatedWpDeriv}}\left(0\right) = 0
$$

**Lean declaration (line 126)**

```lean
@[simp] lemma CMLattice.translatedWpDeriv_zero : C.translatedWpDeriv 0 = 0
```

## `conj_quadGen`

**Lemma**

$\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{quadGen}}\left(d\right)\right)$ equals $1 - \mathord{\text{quadGen}}\left(d\right)$.

$$
\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{quadGen}}\left(d\right)\right) = 1 - \mathord{\text{quadGen}}\left(d\right)
$$

**Lean declaration (line 129)**

```lean
lemma conj_quadGen : starRingEnd ℂ (quadGen d) = 1 - quadGen d
```

## `CMLattice.quadGen_mem_quadInt`

**Lemma**

assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, $\mathord{\text{quadGen}}\left(d\right)$ belongs to $\mathord{\text{quadInt}}\left(d\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right], \\
\mathord{\text{quadGen}}\left(d\right) \in \mathord{\text{quadInt}}\left(d\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma CMLattice.quadGen_mem_quadInt [PrimeSevenModEight d] : quadGen d ∈ quadInt d
```

## `conj_mem_quadInt`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, if $x$ belongs to $\mathord{\text{quadInt}}\left(d\right)$, then $\mathord{\text{starRingEnd}}\left(\mathbb{C}, x\right)$ belongs to $\mathord{\text{quadInt}}\left(d\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; x, \\
x \in \mathord{\text{quadInt}}\left(d\right)\;\Longrightarrow \\
\mathord{\text{starRingEnd}}\left(\mathbb{C}, x\right) \in \mathord{\text{quadInt}}\left(d\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma conj_mem_quadInt [PrimeSevenModEight d] {x} : x ∈ quadInt d → starRingEnd ℂ x ∈ quadInt d
```

## `exists_lattice_eq_mul_tau`

**Lemma**

There exists parameter $\mathord{\text{ᵉ}}$, parameter $a$, parameter of type $\mathord{\text{ℍ}}$ $\tau$, parameter of type $\mathbb{Z} \times \mathbb{Z} \simeq \mathord{\text{PeriodPair.lattice}}\left(L\right)$ $e$ such that (For any parameter $p$, $e\left(p\right).1$ equals $a \cdot \left(\mathord{\text{p.1}} \cdot \tau + \mathord{\text{p.2}}\right)$) and ($a$ does not equal $0$ and $\mathord{\text{area}}\left(L\right)$ equals $\left\lVert a \right\rVert^{2} \cdot \mathord{\text{τ.im}}$).

$$
\exists\, \mathord{\text{ᵉ}},\;a,\;\tau : \mathord{\text{ℍ}},\;e : \mathbb{Z} \times \mathbb{Z} \simeq \mathord{\text{PeriodPair.lattice}}\left(L\right),\quad \left(\forall\, p,\quad e\left(p\right).1 = a \cdot \left(\mathord{\text{p.1}} \cdot \tau + \mathord{\text{p.2}}\right)\right) \land a \ne 0 \land \mathord{\text{area}}\left(L\right) = \left\lVert a \right\rVert^{2} \cdot \mathord{\text{τ.im}}
$$

**Lean declaration (line 136)**

```lean
lemma exists_lattice_eq_mul_tau : ∃ᵉ (a) (τ : ℍ) (e : ℤ × ℤ ≃ PeriodPair.lattice L),
  (∀ p, (e p).1 = a * (p.1 * τ + p.2)) ∧ a ≠ 0 ∧ area L = ‖a‖ ^ 2 * τ.im
```

## `g₂_g₃_eq_eisenstein`

**Lemma**

For any parameter $L$, $a$, parameter of type $\mathord{\text{ℍ}}$ $\tau$, parameter of type $\mathbb{Z} \times \mathbb{Z} \simeq \mathord{\text{PeriodPair.lattice}}\left(L\right)$ $e$, assuming For any parameter $p$, $e\left(p\right).1$ equals $a \cdot \left(\mathord{\text{p.1}} \cdot \tau + \mathord{\text{p.2}}\right)$ (denoted by $h$), $\mathord{\text{L.g₂}}$ equals $\frac{\frac{2 \cdot \pi}{a}^{4} \cdot \mathord{\text{E₄}}\left(\tau\right)}{12}$ and ($\mathord{\text{L.g₃}}$ equals $\frac{\frac{2 \cdot \pi}{a}^{6} \cdot \mathord{\text{E₆}}\left(\tau\right)}{216}$ and $\mathord{\text{L.g₂}}^{3} - 27 \cdot \mathord{\text{L.g₃}}^{2}$ equals $\frac{2 \cdot \pi}{a}^{12} \cdot \mathord{\text{discriminant}}\left(\tau\right)$).

$$
\begin{gathered}
\forall\, L, a,\; \tau : \mathord{\text{ℍ}},\; e : \mathbb{Z} \times \mathbb{Z} \simeq \mathord{\text{PeriodPair.lattice}}\left(L\right),\; h : \forall\, p,\quad e\left(p\right).1 = a \cdot \left(\mathord{\text{p.1}} \cdot \tau + \mathord{\text{p.2}}\right), \\
\mathord{\text{L.g₂}} = \frac{\frac{2 \cdot \pi}{a}^{4} \cdot \mathord{\text{E₄}}\left(\tau\right)}{12} \land \mathord{\text{L.g₃}} = \frac{\frac{2 \cdot \pi}{a}^{6} \cdot \mathord{\text{E₆}}\left(\tau\right)}{216} \land \mathord{\text{L.g₂}}^{3} - 27 \cdot \mathord{\text{L.g₃}}^{2} = \frac{2 \cdot \pi}{a}^{12} \cdot \mathord{\text{discriminant}}\left(\tau\right)
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma g₂_g₃_eq_eisenstein {L a} {τ : ℍ} {e : ℤ × ℤ ≃ PeriodPair.lattice L} (h : ∀ p, (e p).1 = a *
    (p.1 * τ + p.2)) : L.g₂ = (2 * π / a) ^ 4 * E₄ τ / 12 ∧ L.g₃ = (2 * π / a) ^ 6 * E₆ τ / 216 ∧
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (2 * π / a) ^ 12 * discriminant τ
```

## `weierstrass_disc_ne_zero`

**Lemma**

$\mathord{\text{g₂}}\left(L\right)^{3} - 27 \cdot \mathord{\text{g₃}}\left(L\right)^{2}$ does not equal $0$.

$$
\mathord{\text{g₂}}\left(L\right)^{3} - 27 \cdot \mathord{\text{g₃}}\left(L\right)^{2} \ne 0
$$

**Lean declaration (line 153)**

```lean
lemma weierstrass_disc_ne_zero :
  g₂ L ^ 3 - 27 * g₃ L ^ 2 ≠ 0
```

## `exists_lattice_of_g₂_g₃`

> For complex numbers a, b with a³ − 27b² ≠ 0 there is a period lattice L with Weierstrass
> invariants g₂(L) = a and g₃(L) = b.

**Lemma**

For any parameter $a$, $b$, assuming $a^{3} - 27 \cdot b^{2}$ does not equal $0$ (denoted by $h$), There exists parameter $L$ such that $\mathord{\text{g₂}}\left(L\right)$ equals $a$ and $\mathord{\text{g₃}}\left(L\right)$ equals $b$.

$$
\begin{gathered}
\forall\, a, b,\; h : a^{3} - 27 \cdot b^{2} \ne 0, \\
\exists\, L,\quad \mathord{\text{g₂}}\left(L\right) = a \land \mathord{\text{g₃}}\left(L\right) = b
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma exists_lattice_of_g₂_g₃ {a b} (h : a ^ 3 - 27 * b ^ 2 ≠ 0) : ∃ L, g₂ L = a ∧ g₃ L = b
```

## `CMLattice.latticeModule`

> The lattice Λ of a CM datum regarded as an 𝒪_K-submodule of ℂ.

**Definition**

Given an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, parameter of type $\mathord{\text{CMLattice}}\left(d\right)$ $C$, define $\mathord{\text{CMLattice.latticeModule}}\left(C\right)$ as $\left\langle \mathord{\text{C.Λ.1}}, \left(\mathord{@}\mathord{\text{C.5}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \left\langle \mathord{\cdot}, \mathord{\text{rfl}} \right\rangle\right)\right) \right\rangle$ with values of type $\mathord{\text{Submodule}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{QuadField}}\left(d\right)\right), \mathbb{C}\right)$.

$$
\mathord{\text{CMLattice.latticeModule}}\left(C\right) = \left\langle \mathord{\text{C.Λ.1}}, \left(\mathord{@}\mathord{\text{C.5}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \left\langle \mathord{\cdot}, \mathord{\text{rfl}} \right\rangle\right)\right) \right\rangle
$$

**Lean declaration (line 178)**

```lean
def CMLattice.latticeModule [PrimeSevenModEight d] (C : CMLattice d) :
  Submodule (𝓞 (QuadField d)) ℂ := ⟨C.Λ.1, (@C.5 _ _ ⟨·, rfl⟩)⟩
```

## `QuadField.scaledIdeal`

> The monoid homomorphism (u, 𝔞) ↦ u𝔞 from pairs of a nonzero complex number and a nonzero
> fractional ideal of K to 𝓞_K-submodules of ℂ.

This declaration is shown in the original Lean. Expected ), found ⁰.

**Lean declaration (line 183)**

```lean
def QuadField.scaledIdeal : ℂˣ × (FractionalIdeal (𝓞 (QuadField m))⁰ (QuadField m))ˣ →* Submodule
  (𝓞 (QuadField m)) ℂ := .coprod (.comp (Submodule.spanSingleton _).toMonoidHom (Units.coeHom _))
  (.comp ((mapHom (IsScalarTower.toAlgHom ..)).comp (coeSubmoduleHom ..)).1 (Units.coeHom _))
```

## `QuadField.mem_scaledIdeal`

**Lemma**

For any parameter $z$, $z$ belongs to $\mathord{\text{scaledIdeal}}\left(d, x\right)$ if and only if (There exists parameter $y$ such that $y$ belongs to $\mathord{\text{x.2.1}}$ and $\uparrow \mathord{\text{x.1}} \cdot y$ equals $z$).

$$
\begin{gathered}
\forall\, z, \\
z \in \mathord{\text{scaledIdeal}}\left(d, x\right) \iff \left(\exists\, y,\quad y \in \mathord{\text{x.2.1}} \land \uparrow \mathord{\text{x.1}} \cdot y = z\right)
\end{gathered}
$$

**Lean declaration (line 191)**

```lean
lemma QuadField.mem_scaledIdeal {z} : z ∈ scaledIdeal d x ↔ ∃ y ∈ x.2.1, ↑x.1 * y =
  z
```

## `QuadField.exists_latticeModule_eq_scaledIdeal`

> For d a prime ≡ 7 mod 8, every nonzero fractional ideal 𝔠 of K has a multiple u𝔠, u ∈ ℂ^×,
> that is the lattice of a CM datum.

**Lemma**

For any parameter $\mathord{\text{𝔠}}$, There exists parameter $C$, $u$ such that $\mathord{\text{CMLattice.latticeModule}}\left(C\right)$ equals $\mathord{\text{scaledIdeal}}\left(d, \left(u, \mathord{\text{𝔠}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔠}}, \\
\exists\, C, u,\quad \mathord{\text{CMLattice.latticeModule}}\left(C\right) = \mathord{\text{scaledIdeal}}\left(d, \left(u, \mathord{\text{𝔠}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 198)**

```lean
lemma QuadField.exists_latticeModule_eq_scaledIdeal 𝔠 : ∃ C u, CMLattice.latticeModule C =
  scaledIdeal d (u, 𝔠)
```

## `QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one`

**Lemma**

For any parameter $\mathord{\text{𝔠}}$, parameter $N$, assuming $\mathord{\text{ClassGroup.mk}}\left(\mathord{\text{\_}}, \mathord{\text{𝔠}}\right)$ equals $1$ (denoted by $h$), There exists parameter $u$ such that $N$ equals $\mathord{\text{scaledIdeal}}\left(d, \left(u, \mathord{\text{𝔠}}\right)\right) \cdot N$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔠}},\; h : \mathord{\text{ClassGroup.mk}}\left(\mathord{\text{\_}}, \mathord{\text{𝔠}}\right) = 1,\; N, \\
\exists\, u,\quad N = \mathord{\text{scaledIdeal}}\left(d, \left(u, \mathord{\text{𝔠}}\right)\right) \cdot N
\end{gathered}
$$

**Lean declaration (line 225)**

```lean
lemma QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one {𝔠} (h : ClassGroup.mk _ 𝔠 = 1) N : ∃ u, N =
  scaledIdeal d (u, 𝔠) * N
```

## `CMLattice.exists_latticeModule_eq_scaledIdeal`

**Lemma**

For any parameter $C$, There exists parameter $x$ such that $\mathord{\text{latticeModule}}\left(C\right)$ equals $\mathord{\text{scaledIdeal}}\left(d, x\right)$.

$$
\begin{gathered}
\forall\, C, \\
\exists\, x,\quad \mathord{\text{latticeModule}}\left(C\right) = \mathord{\text{scaledIdeal}}\left(d, x\right)
\end{gathered}
$$

**Lean declaration (line 230)**

```lean
lemma CMLattice.exists_latticeModule_eq_scaledIdeal C : ∃ x, latticeModule C = scaledIdeal d x
```

## `CMLattice.exists_latticeModule_eq_scaledIdeal_mul`

**Lemma**

For any parameter $\mathord{\text{𝔠}}$, $C$, There exists parameter $D$, $u$ such that $\mathord{\text{latticeModule}}\left(D\right)$ equals $\mathord{\text{scaledIdeal}}\left(d, \left(u, \mathord{\text{𝔠}}\right)\right) \cdot \mathord{\text{latticeModule}}\left(C\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔠}}, C, \\
\exists\, D, u,\quad \mathord{\text{latticeModule}}\left(D\right) = \mathord{\text{scaledIdeal}}\left(d, \left(u, \mathord{\text{𝔠}}\right)\right) \cdot \mathord{\text{latticeModule}}\left(C\right)
\end{gathered}
$$

**Lean declaration (line 236)**

```lean
lemma CMLattice.exists_latticeModule_eq_scaledIdeal_mul 𝔠 C : ∃ D u, latticeModule D = scaledIdeal d
  (u, 𝔠) * latticeModule C
```

## `QuadField.latticeEquiv`

> If the lattice Λ of C is u𝔞, x = (u, 𝔞), the additive isomorphism 𝔞 ≅ Λ given by
> multiplication by u.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 243)**

```lean
def QuadField.latticeEquiv : x.2 ≃+ C.Λ :=
  .ofBijective (AddHom.mk (⟨_, id <| h.ge <| mem_scaledIdeal.2 ⟨_, ·.2, rfl⟩⟩)
  (by aesop)) ⟨by aesop_cat, (by simpa [mem_scaledIdeal, Subtype.ext_iff] using h.le ·.2)⟩
```

## `QuadField.area_eq_of_eq_scaledIdeal`

> Let d be a prime ≡ 7 mod 8. If the lattice of C equals u𝔞, with x = (u, 𝔞), u ∈ ℂ^× and 𝔞 a
> nonzero fractional ideal of K = ℚ(√−d), then its area is |u|²·N(𝔞)·√d/2.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 249)**

```lean
lemma QuadField.area_eq_of_eq_scaledIdeal (h : C.latticeModule = scaledIdeal d x) :
  C.area = ‖x.1.1‖ ^ 2 * absNorm x.2.1 * √d / 2 := by
  obtain ⟨⟨_, _, B⟩, rfl, ⟨⟩⟩ : ∃ P : PowerBasis .., P.1 = c₀ d ∧ P.2 = 2 := ⟨.ofAdjoinEqTop'
    (.of_finite ..) (different_eq_span_and_adjoin_c₀ d).2, by simp [← PowerBasis.finrank,
    RingOfIntegers.rank, finrank_K]⟩
  let f := (latticeEquiv h).symm; rw [area, ← latticeBasis_zero, ← abs_det_basis_change B _ (.map
    C.latticeBasis f.toIntLinearEquiv), ← latticeBasis_one, ← sq_eq_sq₀] <;> try bound
  simp [fun z ↦ (B.localizationLocalization ℚ ℤ⁰ (QuadField d)).sum_repr (f z) ▸ (congr($(f.left_inv
    z)) : _ * _ = z.1).symm, det, det_succ_row_zero', toMatrix, div_eq_mul_inv, field, *,
    normSq, ← one_add_one_eq_two, Rat.smul_def, Complex.sq_norm, -Real.sq_sqrt]; ring
```

## `isAppellHumbert_multiplier`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{C'.hermitianForm}}, \mathord{\text{C'.multiplier}}\right)$.

$$
\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{C'.hermitianForm}}, \mathord{\text{C'.multiplier}}\right)
$$

**Lean declaration (line 262)**

```lean
instance isAppellHumbert_multiplier : IsAppellHumbert C'.hermitianForm C'.multiplier
```

## `θ_mem`

> The function θ of a CM lattice is a section of degree one: a theta function for Λ with
> hermitian form H and multiplier χ.

**Lemma**

$\mathord{\text{C'.θ}}$ belongs to $\mathord{\text{C'.sections}}\left(1\right)$.

$$
\mathord{\text{C'.θ}} \in \mathord{\text{C'.sections}}\left(1\right)
$$

**Lean declaration (line 266)**

```lean
lemma θ_mem : C'.θ ∈ C'.sections 1
```

## `differentiable_θ`

**Lemma**

$\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{C'.θ}}\right)$ holds.

$$
\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{C'.θ}}\right)
$$

**Lean declaration (line 269)**

```lean
@[fun_prop] lemma differentiable_θ : Differentiable ℂ C'.θ
```

## `θ_zero`

**Lemma**

$\mathord{\text{C'.θ}}\left(0\right)$ equals $1$.

$$
\mathord{\text{C'.θ}}\left(0\right) = 1
$$

**Lean declaration (line 274)**

```lean
@[simp] lemma θ_zero : C'.θ 0 = 1
```

## `θ_eq_zero_iff`

> The theta function θ of C vanishes at z if and only if z − t lies in Λ, with t the point of
> order two of C.

**Lemma**

$\mathord{\text{C'.θ}}\left(z\right)$ equals $0$ if and only if $z + \mathord{\text{C'.t}}$ belongs to $\mathord{\text{C'.Λ}}$.

$$
\mathord{\text{C'.θ}}\left(z\right) = 0 \iff z + \mathord{\text{C'.t}} \in \mathord{\text{C'.Λ}}
$$

**Lean declaration (line 278)**

```lean
@[simp] lemma θ_eq_zero_iff : C'.θ z = 0 ↔ z + C'.t ∈ C'.Λ
```

## `multiplier_eq_neg_sigmaSign`

> For z in the lattice Λ of a CM datum, the multiplier `CMLattice.multiplier` of sections of
> degree one is −1 at z if (2t + z)/2 ∈ Λ, and 1 otherwise.

**Lemma**

if $z$ belongs to $\mathord{\text{C.Λ}}$, then $\mathord{\text{C.multiplier}}\left(z\right)$ equals $-\mathord{\text{sigmaSign}}\left(\mathord{\text{C.1}}, \mathord{\text{C.t}} + \mathord{\text{C.t}} + z\right)$.

$$
\begin{gathered}
z \in \mathord{\text{C.Λ}}\;\Longrightarrow \\
\mathord{\text{C.multiplier}}\left(z\right) = -\mathord{\text{sigmaSign}}\left(\mathord{\text{C.1}}, \mathord{\text{C.t}} + \mathord{\text{C.t}} + z\right)
\end{gathered}
$$

**Lean declaration (line 284)**

```lean
lemma multiplier_eq_neg_sigmaSign : z ∈ C.Λ → C.multiplier z = -sigmaSign C.1 (C.t + C.t + z)
```

## `θ_neg`

> The theta function θ of a CM lattice is even: θ(−z) = θ(z) for all complex z.

**Lemma**

$\mathord{\text{C.θ}}\left(-z'\right)$ equals $\mathord{\text{C.θ}}\left(z'\right)$.

$$
\mathord{\text{C.θ}}\left(-z'\right) = \mathord{\text{C.θ}}\left(z'\right)
$$

**Lean declaration (line 288)**

```lean
@[simp] lemma θ_neg : C.θ (-z') = C.θ z'
```

## `θ_sq`

> For z outside the lattice Λ, θ(z)² = (℘(z) − ℘(t))·σ(z)², with t the point of order two of
> C.

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 293)**

```lean
lemma θ_sq : z ∉ C.Λ → C.θ z ^ 2 = (℘[C.1] z - ℘[C.1] C.t) * C.σ z ^ 2 := by
  nth_rw 1 [sq, ← θ_neg]; simp; grind [→ sigma_add_mul_sigma_sub, CMLattice]
```

## `g₃_eq`

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 296)**

```lean
lemma g₃_eq : C.g₃ = 4 * ℘[C.1] C.t ^ 3 - C.g₂ * ℘[C.1] C.t := by
  grind [→ derivWeierstrassP_sq, CMLattice, derivWeierstrassP_eq_zero_iff]
```

## `σ_two_mul_sq`

> Duplication formula for the sigma function of a CM lattice: σ(2z)² = σ(z)²θ(z)²(4θ(z)⁴ +
> a₁²θ(z)²σ(z)² + 4σ(z)⁴) for all complex z.

**Lemma**

For any parameter $z$, $\mathord{\text{C.σ}}\left(2 \cdot z\right)^{2}$ equals $\left(\mathord{\text{C.σ}}\left(z\right) \cdot \mathord{\text{C.θ}}\left(z\right)\right)^{2} \cdot \left(4 \cdot \left(\mathord{\text{C.θ}}\left(z\right)^{4} + \mathord{\text{C.σ}}\left(z\right)^{4}\right) + \left(\mathord{\text{C.a₁}} \cdot \mathord{\text{C.θ}}\left(z\right) \cdot \mathord{\text{C.σ}}\left(z\right)\right)^{2}\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{C.σ}}\left(2 \cdot z\right)^{2} = \left(\mathord{\text{C.σ}}\left(z\right) \cdot \mathord{\text{C.θ}}\left(z\right)\right)^{2} \cdot \left(4 \cdot \left(\mathord{\text{C.θ}}\left(z\right)^{4} + \mathord{\text{C.σ}}\left(z\right)^{4}\right) + \left(\mathord{\text{C.a₁}} \cdot \mathord{\text{C.θ}}\left(z\right) \cdot \mathord{\text{C.σ}}\left(z\right)\right)^{2}\right)
\end{gathered}
$$

**Lean declaration (line 304)**

```lean
lemma σ_two_mul_sq : ∀ z, C.σ (2 * z) ^ 2 = (C.σ z * C.θ z) ^ 2 * (4 * (C.θ z ^ 4 + C.σ z ^ 4) +
    (C.a₁ * C.θ z * C.σ z) ^ 2)
```

## `disc_eq`

> The discriminant g₂³ − 27g₃² of a CM lattice equals a₁⁴ − 64.

**Lemma**

$\mathord{\text{C.g₂}}^{3} - 27 \cdot \mathord{\text{C.g₃}}^{2}$ equals $\mathord{\text{C.a₁}}^{4} - 64$.

$$
\mathord{\text{C.g₂}}^{3} - 27 \cdot \mathord{\text{C.g₃}}^{2} = \mathord{\text{C.a₁}}^{4} - 64
$$

**Lean declaration (line 308)**

```lean
lemma disc_eq : C.g₂ ^ 3 - 27 * C.g₃ ^ 2 = C.a₁ ^ 4 - 64
```

## `deriv_translatedWp`

**Lemma**

$\mathord{\text{deriv}}\left(\mathord{\text{C.translatedWp}}, z'\right)$ equals $2 \cdot \mathord{\text{C.translatedWpDeriv}}\left(z'\right) + \mathord{\text{C.a₁}} \cdot \mathord{\text{C.translatedWp}}\left(z'\right)$.

$$
\mathord{\text{deriv}}\left(\mathord{\text{C.translatedWp}}, z'\right) = 2 \cdot \mathord{\text{C.translatedWpDeriv}}\left(z'\right) + \mathord{\text{C.a₁}} \cdot \mathord{\text{C.translatedWp}}\left(z'\right)
$$

**Lean declaration (line 310)**

```lean
@[simp] lemma deriv_translatedWp : deriv C.translatedWp z' = 2 * C.translatedWpDeriv z' + C.a₁ *
  C.translatedWp z'
```

## `deriv_translatedWpDeriv_eq`

**Lemma**

assuming $z + \mathord{\text{C.t}}$ does not belong to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hz}}$), $\mathord{\text{deriv}}\left(\mathord{\text{C.translatedWpDeriv}}, z\right)$ equals $1 + 3 \cdot \mathord{\text{C.translatedWp}}\left(z\right)^{2} - \mathord{\text{C.a₁}} \cdot \mathord{\text{C.translatedWpDeriv}}\left(z\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hz}} : z + \mathord{\text{C.t}} \notin \mathord{\text{C.Λ}}, \\
\mathord{\text{deriv}}\left(\mathord{\text{C.translatedWpDeriv}}, z\right) = 1 + 3 \cdot \mathord{\text{C.translatedWp}}\left(z\right)^{2} - \mathord{\text{C.a₁}} \cdot \mathord{\text{C.translatedWpDeriv}}\left(z\right)
\end{gathered}
$$

**Lean declaration (line 313)**

```lean
lemma deriv_translatedWpDeriv_eq (hz : z + C.t ∉ C.Λ) : deriv C.translatedWpDeriv z = 1 + 3 *
  C.translatedWp z ^ 2 - C.a₁ * C.translatedWpDeriv z
```

## `weierstrass_equation`

> For z with z − t ∉ Λ, the functions ξ and φ satisfy the Weierstrass equation φ(z)² +
> a₁ξ(z)φ(z) = ξ(z)³ + ξ(z).

**Lemma**

assuming $z + \mathord{\text{C.t}}$ does not belong to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hz}}$), $\mathord{\text{C.translatedWpDeriv}}\left(z\right)^{2} + \mathord{\text{C.a₁}} \cdot \mathord{\text{C.translatedWp}}\left(z\right) \cdot \mathord{\text{C.translatedWpDeriv}}\left(z\right)$ equals $\mathord{\text{C.translatedWp}}\left(z\right)^{3} + \mathord{\text{C.translatedWp}}\left(z\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hz}} : z + \mathord{\text{C.t}} \notin \mathord{\text{C.Λ}}, \\
\mathord{\text{C.translatedWpDeriv}}\left(z\right)^{2} + \mathord{\text{C.a₁}} \cdot \mathord{\text{C.translatedWp}}\left(z\right) \cdot \mathord{\text{C.translatedWpDeriv}}\left(z\right) = \mathord{\text{C.translatedWp}}\left(z\right)^{3} + \mathord{\text{C.translatedWp}}\left(z\right)
\end{gathered}
$$

**Lean declaration (line 319)**

```lean
lemma weierstrass_equation (hz : z + C.t ∉ C.Λ) :
    C.translatedWpDeriv z ^ 2 + C.a₁ * C.translatedWp z * C.translatedWpDeriv z =
  C.translatedWp z ^ 3 + C.translatedWp z
```

## `theta_add_mul_theta_sub`

**Lemma**

assuming $z + \mathord{\text{C.t}}$ does not belong to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hz}}$), For any parameter $w$, $\mathord{\text{C.θ}}\left(z + w\right) \cdot \mathord{\text{C.θ}}\left(z - w\right)$ equals $\mathord{\text{C.θ}}\left(z\right)^{2} \cdot \left(\mathord{\text{C.θ}}\left(w\right)^{2} - \mathord{\text{C.translatedWp}}\left(z\right) \cdot \mathord{\text{C.σ}}\left(w\right)^{2}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hz}} : z + \mathord{\text{C.t}} \notin \mathord{\text{C.Λ}}, \\
\forall\, w, \\
\mathord{\text{C.θ}}\left(z + w\right) \cdot \mathord{\text{C.θ}}\left(z - w\right) = \mathord{\text{C.θ}}\left(z\right)^{2} \cdot \left(\mathord{\text{C.θ}}\left(w\right)^{2} - \mathord{\text{C.translatedWp}}\left(z\right) \cdot \mathord{\text{C.σ}}\left(w\right)^{2}\right)
\end{gathered}
$$

**Lean declaration (line 323)**

```lean
lemma theta_add_mul_theta_sub (hz : z + C.t ∉ C.Λ) : ∀ w, C.θ (z + w) * C.θ (z - w) =
  C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedWp z * C.σ w ^ 2)
```

## `analyticAt_translatedWp_zero`

**Lemma**

$\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{C.translatedWp}}, 0\right)$ holds.

$$
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{C.translatedWp}}, 0\right)
$$

**Lean declaration (line 327)**

```lean
@[fun_prop] lemma analyticAt_translatedWp_zero :
  AnalyticAt ℂ C.translatedWp 0
```

## `analyticAt_translatedWpDeriv_zero`

**Lemma**

$\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{C.translatedWpDeriv}}, 0\right)$ holds.

$$
\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \mathord{\text{C.translatedWpDeriv}}, 0\right)
$$

**Lean declaration (line 330)**

```lean
@[fun_prop] lemma analyticAt_translatedWpDeriv_zero :
  AnalyticAt ℂ C.translatedWpDeriv 0
```

## `deriv_translatedWpDeriv_zero`

> For a CM datum, the function φ(z) = ½(℘′(z + t) − a₁ξ(z)), with ξ(z) = ℘(z + t) − ℘(t), has
> derivative 1 at 0.

**Lemma**

$\mathord{\text{deriv}}\left(\mathord{\text{C.translatedWpDeriv}}, 0\right)$ equals $1$.

$$
\mathord{\text{deriv}}\left(\mathord{\text{C.translatedWpDeriv}}, 0\right) = 1
$$

**Lean declaration (line 337)**

```lean
@[simp] lemma deriv_translatedWpDeriv_zero :
  deriv C.translatedWpDeriv 0 = 1
```

## `phiThetaCube_spec`

> At every z outside t + Λ one has σ² = ξθ² and G = φθ³, where G = `CMLattice.phiThetaCube` and φ
> = `CMLattice.translatedWpDeriv`.

**Lemma**

For any parameter $z$, if $z + \mathord{\text{C.t}}$ does not belong to $\mathord{\text{C.Λ}}$, then $\mathord{\text{C.σ}}\left(z\right)^{2}$ equals $\mathord{\text{C.translatedWp}}\left(z\right) \cdot \mathord{\text{C.θ}}\left(z\right)^{2}$ and $\mathord{\text{C.phiThetaCube}}\left(z\right)$ equals $\mathord{\text{C.translatedWpDeriv}}\left(z\right) \cdot \mathord{\text{C.θ}}\left(z\right)^{3}$.

$$
\begin{gathered}
\forall\, z, \\
z + \mathord{\text{C.t}} \notin \mathord{\text{C.Λ}}\;\Longrightarrow \\
\mathord{\text{C.σ}}\left(z\right)^{2} = \mathord{\text{C.translatedWp}}\left(z\right) \cdot \mathord{\text{C.θ}}\left(z\right)^{2} \land \mathord{\text{C.phiThetaCube}}\left(z\right) = \mathord{\text{C.translatedWpDeriv}}\left(z\right) \cdot \mathord{\text{C.θ}}\left(z\right)^{3}
\end{gathered}
$$

**Lean declaration (line 342)**

```lean
lemma phiThetaCube_spec : ∀ z, z + C.t ∉ C.Λ → C.σ z ^ 2 = C.translatedWp z * C.θ z ^ 2 ∧
  C.phiThetaCube z = C.translatedWpDeriv z * C.θ z ^ 3
```

## `phiThetaCube_sq_add`

> For a CM datum, G² + a₁σ²θG = σ⁶ + σ²θ⁴ on ℂ, where G is `CMLattice.phiThetaCube`: the cubic φ²
> + a₁ξφ = ξ³ + ξ multiplied by θ⁶, with G in the role of φθ³.

**Lemma**

For any parameter $z$, $\mathord{\text{C.phiThetaCube}}\left(z\right)^{2} + \mathord{\text{C.a₁}} \cdot \mathord{\text{C.σ}}\left(z\right)^{2} \cdot \mathord{\text{C.θ}}\left(z\right) \cdot \mathord{\text{C.phiThetaCube}}\left(z\right)$ equals $\mathord{\text{C.σ}}\left(z\right)^{6} + \mathord{\text{C.σ}}\left(z\right)^{2} \cdot \mathord{\text{C.θ}}\left(z\right)^{4}$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{C.phiThetaCube}}\left(z\right)^{2} + \mathord{\text{C.a₁}} \cdot \mathord{\text{C.σ}}\left(z\right)^{2} \cdot \mathord{\text{C.θ}}\left(z\right) \cdot \mathord{\text{C.phiThetaCube}}\left(z\right) = \mathord{\text{C.σ}}\left(z\right)^{6} + \mathord{\text{C.σ}}\left(z\right)^{2} \cdot \mathord{\text{C.θ}}\left(z\right)^{4}
\end{gathered}
$$

**Lean declaration (line 354)**

```lean
lemma phiThetaCube_sq_add : ∀ z, C.phiThetaCube z ^ 2 + C.a₁ * C.σ z ^ 2 * C.θ z * C.phiThetaCube
  z = C.σ z ^ 6 + C.σ z ^ 2 * C.θ z ^ 4
```

## `θ_two_mul`

> Duplication formula for the theta function of a CM lattice: θ(2z) = θ(z)⁴ − σ(z)⁴ for all
> complex z.

**Lemma**

For any parameter $z$, $\mathord{\text{C.θ}}\left(2 \cdot z\right)$ equals $\mathord{\text{C.θ}}\left(z\right)^{4} - \mathord{\text{C.σ}}\left(z\right)^{4}$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{C.θ}}\left(2 \cdot z\right) = \mathord{\text{C.θ}}\left(z\right)^{4} - \mathord{\text{C.σ}}\left(z\right)^{4}
\end{gathered}
$$

**Lean declaration (line 360)**

```lean
@[simp] lemma θ_two_mul : ∀ z, C.θ (2 * z) = C.θ z ^ 4 - C.σ z ^ 4
```

## `multiplier_quadGen_mul`

**Lemma**

For any parameter $a$, assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available and $a$ equals $\mathord{\text{quadGen}}\left(d\right)$ or $a$ equals $\mathord{\text{conj}}\left(\mathord{\text{quadGen}}\left(d\right)\right)$ (denoted by $h$) and $z$ belongs to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hl}}$), $\mathord{\text{C.multiplier}}\left(a \cdot z\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; a,\; h : a = \mathord{\text{quadGen}}\left(d\right) \lor a = \mathord{\text{conj}}\left(\mathord{\text{quadGen}}\left(d\right)\right),\; \mathord{\text{hl}} : z \in \mathord{\text{C.Λ}}, \\
\mathord{\text{C.multiplier}}\left(a \cdot z\right) = 1
\end{gathered}
$$

**Lean declaration (line 363)**

```lean
lemma multiplier_quadGen_mul [PrimeSevenModEight d] {a} (h : a = quadGen d ∨ a = conj (quadGen d))
  (hl : z ∈ C.Λ) : C.multiplier (a * z) = 1
```

## `mul_mem_or_mul_sub_t_mem`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available and $z$ equals $\mathord{\text{quadGen}}\left(d\right)$ or $z$ equals $\mathord{\text{conj}}\left(\mathord{\text{quadGen}}\left(d\right)\right)$ (denoted by $\mathord{\text{hc}}$) and $x + x$ belongs to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hx}}$), $z \cdot x$ belongs to $\mathord{\text{C.Λ}}$ or $z \cdot \left(x - \mathord{\text{C.t}}\right)$ belongs to $\mathord{\text{C.Λ}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; \mathord{\text{hc}} : z = \mathord{\text{quadGen}}\left(d\right) \lor z = \mathord{\text{conj}}\left(\mathord{\text{quadGen}}\left(d\right)\right),\; x,\; \mathord{\text{hx}} : x + x \in \mathord{\text{C.Λ}}, \\
z \cdot x \in \mathord{\text{C.Λ}} \lor z \cdot \left(x - \mathord{\text{C.t}}\right) \in \mathord{\text{C.Λ}}
\end{gathered}
$$

**Lean declaration (line 369)**

```lean
lemma mul_mem_or_mul_sub_t_mem [PrimeSevenModEight d] (hc : z = quadGen d ∨
  z = conj (quadGen d)) x (hx : x + x ∈ C.Λ) : z * x ∈ C.Λ ∨ z * (x - C.t) ∈ C.Λ
```

## `multiplier_eq_canonicalMultiplier`

> For z in Λ, the multiplier χ(z) of a CM lattice is the canonical one for multiplication by
> ω̄: χ(z) = exp(πi E(ω̄z, z)), with ω = (1 + √−d)/2 and E the Riemann form of H.

**Lemma**

assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available and $z$ belongs to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hl}}$), $\mathord{\text{C.multiplier}}\left(z\right)$ equals $\mathord{\text{canonicalMultiplier}}\left(\mathord{\text{C.hermitianForm}}, \mathord{\text{conj}}\left(\mathord{\text{quadGen}}\left(d\right)\right) \cdot 1, z\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; \mathord{\text{hl}} : z \in \mathord{\text{C.Λ}}, \\
\mathord{\text{C.multiplier}}\left(z\right) = \mathord{\text{canonicalMultiplier}}\left(\mathord{\text{C.hermitianForm}}, \mathord{\text{conj}}\left(\mathord{\text{quadGen}}\left(d\right)\right) \cdot 1, z\right)
\end{gathered}
$$

**Lean declaration (line 377)**

```lean
lemma multiplier_eq_canonicalMultiplier [PrimeSevenModEight d] (hl : z ∈ C.Λ) : C.multiplier z =
  canonicalMultiplier C.hermitianForm (conj (quadGen d) • 1) z
```

## `comp_mul_mem_sections`

> Let C, C′ be CM data for a prime d ≡ 7 mod 8, with aΛ ⊂ Λ′ and a·ā·area(Λ) = N·area(Λ′), N
> natural. If g is a section of degree k for C′, then z ↦ g(az) is a section of degree kN for
> C.

**Lemma**

For any parameter $C'$, $a$, $N$, parameter of type $\mathord{\text{C.IsIsogeny}}\left(\mathord{@}\mathord{\text{CMLattice.periodPair}}\left(d, C'\right), a, N\right)$ $h$, parameter $k$, $g$, assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, if $g$ belongs to $\mathord{\text{C'.sections}}\left(k\right)$, then $\left(g \mathbin{<\!|} a \cdot \mathord{\cdot}\right)$ belongs to $\mathord{\text{C.sections}}\left(k \cdot N\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; C', a, N,\; h : \mathord{\text{C.IsIsogeny}}\left(\mathord{@}\mathord{\text{CMLattice.periodPair}}\left(d, C'\right), a, N\right),\; k, g, \\
g \in \mathord{\text{C'.sections}}\left(k\right)\;\Longrightarrow \\
\left(g \mathbin{<\!|} a \cdot \mathord{\cdot}\right) \in \mathord{\text{C.sections}}\left(k \cdot N\right)
\end{gathered}
$$

**Lean declaration (line 386)**

```lean
lemma comp_mul_mem_sections [PrimeSevenModEight d] {C' a N} (h :
  C.IsIsogeny (@CMLattice.periodPair d C') a N) {k g} : g ∈ C'.sections k → (g <| a * ·) ∈
  C.sections (k * N)
```

## Lean context

```lean
noncomputable section

open Set Complex ComplexConjugate EisensteinSeries FractionalIdeal IsAppellHumbert QuadField
  ModularForm ModularFormClass Module NeZero NumberField PeriodPair Submodule UpperHalfPlane
  nonZeroDivisors Module.Basis

open scoped Real

variable (L) {z} (hz : z ∉ PeriodPair.lattice L) (d : ℕ)

include hz

variable {d : ℕ} (C : CMLattice d) (m : ℕ) (z : ℂ)

omit hz

variable [PrimeSevenModEight d] {C : CMLattice d} {x} (h : CMLattice.latticeModule C =
  scaledIdeal d x) {d'} (C' : CMLattice d') {z : ℂ}

omit [PrimeSevenModEight d] in

attribute [-simp] map_zero

omit [PrimeSevenModEight d] in

namespace CMLattice

attribute [local simp] thetaShift_apply CMLattice.t_notMem CMLattice.two_t_mem CMLattice.θ exp_add
  exp_neg exp_sub canonicalMultiplier deriv_comp_add_const fieldEq riemannForm_def sigmaSign

variable {d : ℕ} (C : CMLattice d) {z : ℂ} (z' : ℂ)

attribute [local grind! .] CMLattice.a₁_sq CMLattice.g₃_eq CMLattice.quadGen_mul_t_notMem
  CMLattice.g₂_eq CMLattice.translatedWp.eq_1 ofReal_ne_zero derivWeierstrassP_sq area_pos

attribute [-simp] CMLattice.θ hermitianForm_apply map_mul
```
