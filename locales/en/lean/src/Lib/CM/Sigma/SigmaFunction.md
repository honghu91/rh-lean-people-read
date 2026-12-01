# Mathematical notes on `SigmaFunction.lean`

Source file `src/Lib/CM/Sigma/SigmaFunction.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
> (known result; see Lib.CM.Sigma.CurveTheta).
> 
> This file: From degree two on, theta functions have no common zero. Sigma function as odd canonical
> theta function; zeros, dimension, addition formula.

## `eq_zero_of_entire_mul_eq_zero`

> If f, g are entire functions on a finite-dimensional complex space with fg = 0 and f ≠ 0,
> then g = 0.

**Lemma**

For any parameter of type $V \to \mathbb{C}$ $f$, $g$, parameter of type $\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)$ $a$, parameter of type $\mathord{\text{Differentiable}}\left(\mathbb{C}, g\right)$ $b$, assuming $f \cdot g$ equals $0$ (denoted by $h$) and $f$ does not equal $0$ (denoted by $n$), $g$ equals $0$.

$$
\begin{gathered}
\forall\, f, g : V \to \mathbb{C},\; a : \mathord{\text{Differentiable}}\left(\mathbb{C}, f\right),\; b : \mathord{\text{Differentiable}}\left(\mathbb{C}, g\right),\; h : f \cdot g = 0,\; n : f \ne 0, \\
g = 0
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma eq_zero_of_entire_mul_eq_zero {f g : V → ℂ} (a : Differentiable ℂ f) (b :
  Differentiable ℂ g) (h : f * g = 0)
  (n : f ≠ 0) : g = 0
```

## `IsAppellHumbert.exists_apply_ne_zero`

> For Appell–Humbert data (B, χ) with positive Riemann form and n ≥ 2, the theta functions of
> type (nB, χⁿ) have no common zero.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 24)**

```lean
lemma IsAppellHumbert.exists_apply_ne_zero {L : Submodule ℤ V} [IsFullRankLattice L] {B :
  LatticeForm L} {χ : V → ℂ} (hB : IsAppellHumbert B χ)
  [IsPosRiemann B] z : ∀ n > 1, ∃ f ∈ (n • B).thetaSpace (χ ^ n), f z ≠ 0
  | n + 2, _ => hB.exists_theta_ne_zero.rec fun _ ⟨k@⟨_, _⟩, hs⟩ ↦ not_subset.1 fun h ↦ hs (((
add_left_surjective z).comp ((MulAction.surjective₀ (by norm_cast : -(n + 1 : ℝ) ≠ 0)).comp
(add_left_surjective (-z)))).injective_comp_right (eq_zero_of_entire_mul_eq_zero k.1 (by fun_prop)
    (funext fun a ↦ by simpa [thetaShift_apply] using
    (h ((mul (thetaShift_mem (pow k n.succ) (-z + a)) (thetaShift_mem k _)).imp_right (by
    simp [exp_neg, field, succ_nsmul, mul_add, add_mul, exp_add, pow_succ]))).symm) hs))
```

## `PeriodPair.eq_of_eq_off_lattice`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 34)**

```lean
lemma PeriodPair.eq_of_eq_off_lattice t (h : ∀ z, z + t ∉ L.lattice → f z = g z) (k : Differentiable
  ℂ fun z ↦ (f z, g z) := by fun_prop) : ∀ z, f z = g z := ((countable_range (L.lattice.subtype · -
  t)).dense_compl ℝ).induction (by aesop) (isClosed_diagonal.preimage k.continuous)
```

## `PeriodPair.area`

> The area |Im(ω̄₁ω₂)| of the fundamental parallelogram spanned by the periods ω₁, ω₂ of the
> period pair L.

**Definition**

define $\mathord{\text{PeriodPair.area}}$ as $\left\lvert \left(\mathord{\text{conj}}\left(\mathord{\text{L.ω₁}}\right) \cdot \mathord{\text{L.ω₂}}\right).\mathord{\text{im}} \right\rvert$.

$$
\mathord{\text{PeriodPair.area}} = \left\lvert \left(\mathord{\text{conj}}\left(\mathord{\text{L.ω₁}}\right) \cdot \mathord{\text{L.ω₂}}\right).\mathord{\text{im}} \right\rvert
$$

**Lean declaration (line 40)**

```lean
def PeriodPair.area := |(conj L.ω₁ * L.ω₂).im|
```

## `PeriodPair.hermitianForm`

> The hermitian form (l, z) ↦ (π/A)·l̄·z on ℂ, A the area of the lattice of L, as a map
> real-linear in l and complex-linear in z.

**Definition**

define $\mathord{\text{PeriodPair.hermitianForm}}$ as $\frac{\mathord{\text{.pi}}}{\mathord{\text{L.area}}} \cdot \mathord{\text{.restrictScalars}}\left(\mathbb{R}, \mathord{\text{.mul}}\left(\mathbb{C}, \mathbb{C}\right)\right) \circ L\left(\mathord{\text{conjCLE}}\right)$ with values of type $\mathord{\text{LatticeForm}}\left(\mathord{\text{L.lattice}}\right)$.

$$
\mathord{\text{PeriodPair.hermitianForm}} = \frac{\mathord{\text{.pi}}}{\mathord{\text{L.area}}} \cdot \mathord{\text{.restrictScalars}}\left(\mathbb{R}, \mathord{\text{.mul}}\left(\mathbb{C}, \mathbb{C}\right)\right) \circ L\left(\mathord{\text{conjCLE}}\right)
$$

**Lean declaration (line 44)**

```lean
noncomputable def PeriodPair.hermitianForm :
    LatticeForm L.lattice := (.pi / L.area) • .restrictScalars ℝ (.mul ℂ ℂ) ∘L conjCLE
```

## `PeriodPair.IsIsogeny`

> Multiplication by a maps the lattice of L into that of M, and aā·area(L) = N·area(M); for a
> ≠ 0, an isogeny of degree N.

**Definition of the proposition**

For any parameter $M$, $a$, natural number $N$, (For any parameter $x$, if $x$ belongs to $\mathord{\text{L.lattice}}$, then $a \cdot x$ belongs to $\mathord{\text{lattice}}\left(M\right)$) and $a \cdot \mathord{\text{conj}}\left(a\right) \cdot \mathord{\text{L.area}}$ equals $N \cdot \mathord{\text{M.area}}$.

$$
\begin{gathered}
\forall\, M, a,\; N\in \mathbb{N}, \\
\left(\forall\, x,\quad x \in \mathord{\text{L.lattice}} \Longrightarrow a \cdot x \in \mathord{\text{lattice}}\left(M\right)\right) \land a \cdot \mathord{\text{conj}}\left(a\right) \cdot \mathord{\text{L.area}} = N \cdot \mathord{\text{M.area}}
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
@[simp] def PeriodPair.IsIsogeny M a (N : ℕ) := (∀ x ∈ L.lattice, a * x ∈ lattice M) ∧ a * conj a *
    L.area = N * M.area
```

## `area_pos`

**Lemma**

$0$ is less than $\mathord{\text{L.area}}$.

$$
0 < \mathord{\text{L.area}}
$$

**Lean declaration (line 52)**

```lean
@[simp] lemma area_pos : 0 < L.area
```

## `sigmaSign`

> For a period lattice Λ and complex number w, the complex number 1 if w/2 lies in Λ and −1
> otherwise.

**Definition**

Given parameter $w$, define $\mathord{\text{sigmaSign}}\left(w\right)$ as $\mathord{\text{ite}}\left(\frac{w}{2} \in \mathord{\text{L.lattice}}, \left(1 : \mathbb{C}\right), -1\right)$.

$$
\mathord{\text{sigmaSign}}\left(w\right) = \mathord{\text{ite}}\left(\frac{w}{2} \in \mathord{\text{L.lattice}}, \left(1 : \mathbb{C}\right), -1\right)
$$

**Lean declaration (line 57)**

```lean
noncomputable def sigmaSign w := ite (w / 2 ∈ L.lattice) (1 : ℂ) (-1)
```

## `hermitianForm_apply`

**Lemma**

For any parameter $l$, $z$, $\mathord{\text{L.hermitianForm}}\left(l, z\right)$ equals $\frac{\mathord{\text{Real.pi}}}{\mathord{\text{L.area}}} \cdot \left(z \cdot \mathord{\text{conj}}\left(l\right)\right)$.

$$
\begin{gathered}
\forall\, l, z, \\
\mathord{\text{L.hermitianForm}}\left(l, z\right) = \frac{\mathord{\text{Real.pi}}}{\mathord{\text{L.area}}} \cdot \left(z \cdot \mathord{\text{conj}}\left(l\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
@[simp] lemma hermitianForm_apply l z : L.hermitianForm l z =
  Real.pi / L.area * (z * conj l)
```

## `riemannForm_hermitianForm`

> The Riemann form of the hermitian form (l, z) ↦ (π/A)·l̄·z of a period pair L is E(u, v) =
> Im(ū·v)/A, where A is the area of the lattice.

**Lemma**

For any parameter $u$, $v$, $\mathord{\text{L.hermitianForm.riemannForm}}\left(u, v\right)$ equals $\frac{\left(\mathord{\text{conj}}\left(u\right) \cdot v\right).\mathord{\text{im}}}{\mathord{\text{L.area}}}$.

$$
\begin{gathered}
\forall\, u, v, \\
\mathord{\text{L.hermitianForm.riemannForm}}\left(u, v\right) = \frac{\left(\mathord{\text{conj}}\left(u\right) \cdot v\right).\mathord{\text{im}}}{\mathord{\text{L.area}}}
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma riemannForm_hermitianForm u v : L.hermitianForm.riemannForm u v =
  (conj u * v).im / L.area
```

## `exists_riemannForm_periods_eq_sign`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 67)**

```lean
lemma exists_riemannForm_periods_eq_sign : ∃ k ∈ [1, -1], L.hermitianForm.riemannForm L.ω₁ L.ω₂ =
  (k : ℤ) := by simp; grind [riemannForm_hermitianForm, area, area_pos]
```

## `half_mem_lattice_iff_even`

**Lemma**

For any integer $m$, $n$, $\frac{m \cdot \mathord{\text{L.ω₁}} + n \cdot \mathord{\text{L.ω₂}}}{2}$ belongs to $\mathord{\text{L.lattice}}$ if and only if ($\mathord{\text{Even}}\left(m\right)$ holds and $\mathord{\text{Even}}\left(n\right)$ holds).

$$
\begin{gathered}
\forall\, m, n\in \mathbb{Z}, \\
\frac{m \cdot \mathord{\text{L.ω₁}} + n \cdot \mathord{\text{L.ω₂}}}{2} \in \mathord{\text{L.lattice}} \iff \mathord{\text{Even}}\left(m\right) \land \mathord{\text{Even}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma half_mem_lattice_iff_even (m n : ℤ) : (m * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice ↔ Even m ∧
  Even n
```

## `isAppellHumbert_hermitianForm`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{L.hermitianForm}}, \mathord{\text{sigmaSign}}\left(L\right)\right)$.

$$
\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{L.hermitianForm}}, \mathord{\text{sigmaSign}}\left(L\right)\right)
$$

**Lean declaration (line 80)**

```lean
instance isAppellHumbert_hermitianForm : IsAppellHumbert L.hermitianForm (sigmaSign L)
```

## `exists_isIsogeny_of_mul_mem_lattice`

> If multiplication by the complex number a maps the lattice of L into the lattice of M, then
> a·ā·area(L) = N·area(M) for some natural number N.

**Lemma**

For any parameter $M$, $a$, assuming For any parameter $x$, if $x$ belongs to $\mathord{\text{L.lattice}}$, then $a \cdot x$ belongs to $\mathord{\text{lattice}}\left(M\right)$ (denoted by $\mathord{\text{ha}}$), There exists parameter $N$ such that $\mathord{\text{L.IsIsogeny}}\left(M, a, N\right)$ holds.

$$
\begin{gathered}
\forall\, M, a,\; \mathord{\text{ha}} : \forall\, x,\quad x \in \mathord{\text{L.lattice}} \Longrightarrow a \cdot x \in \mathord{\text{lattice}}\left(M\right), \\
\exists\, N,\quad \mathord{\text{L.IsIsogeny}}\left(M, a, N\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma exists_isIsogeny_of_mul_mem_lattice {M a} (ha : ∀ x ∈ L.lattice, a * x ∈ lattice M) : ∃ N,
  L.IsIsogeny M a N
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsPosRiemann}}\left(\mathord{\text{L.hermitianForm}}\right)$.

$$
\mathord{\text{IsPosRiemann}}\left(\mathord{\text{L.hermitianForm}}\right)
$$

**Lean declaration (line 95)**

```lean
instance : IsPosRiemann L.hermitianForm
```

## `IsAppellHumbert.finrank_thetaSpace_nsmul`

**Lemma**

assuming an instance of $\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{L.hermitianForm}}, \chi\right)$ is available and $m$ is nonzero, $\mathord{\text{finrank}}\left(\mathbb{C}, \left(m \cdot \mathord{\text{L.hermitianForm}}\right).\mathord{\text{thetaSpace}}\left(\chi^{m}\right)\right)$ equals $m$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsAppellHumbert}}\left(\mathord{\text{L.hermitianForm}}, \chi\right)\right],\; \left[m\ne 0\right], \\
\mathord{\text{finrank}}\left(\mathbb{C}, \left(m \cdot \mathord{\text{L.hermitianForm}}\right).\mathord{\text{thetaSpace}}\left(\chi^{m}\right)\right) = m
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma IsAppellHumbert.finrank_thetaSpace_nsmul [h : IsAppellHumbert L.hermitianForm χ] [NeZero m] :
  finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) = m
```

## `IsAppellHumbert.thetaSpace_two_eq_span`

> For Appell–Humbert data (H, χ) on L, a nonzero theta function f with f(0) = 0 has simple
> zeros exactly at the lattice points, and ℘f² (extended by f′² on the lattice) and f² span
> the theta functions of type (2H, χ²).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 112)**

```lean
lemma IsAppellHumbert.thetaSpace_two_eq_span [h : IsAppellHumbert L.hermitianForm χ] (hf :
  f ∈ L.hermitianForm.thetaSpace χ) (hf0 : f ≠ 0) (h0 : f 0 = 0)
  : let Q z := if z ∈ L.lattice then deriv f z ^ 2 else ℘[L] z * f z ^ 2
  (∀ z, f z = 0 ↔ z ∈ L.lattice) ∧ (∀ z ∈ L.lattice, deriv f z ≠ 0) ∧
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = Submodule.span ℂ {Q, f ^ 2} := by
  intro Q; have := (hf.2 · · 0)
  have : Differentiable ℂ Q := fun z ↦ .congr_of_eventuallyEq (f := ite (z ∈ L.lattice) (dslope f z
    ^ 2 - (z⁻¹ • f) ^ 2) 0 + ℘[L - z] * f ^ 2) (by split <;> rcases hf.1, (hf.1.analyticAt z
    ).choose_spec.has_fpower_series_dslope_fslope.analyticAt <;> fun_prop) (.mono
    (L.compl_lattice_sdiff_singleton_mem_nhds z) (by split <;> simp [*, dslope,
    weierstrassPExcept_of_notMem] <;> grind [slope_def_field, weierstrassPExcept_add L ⟨z, _⟩]))
  have := congr($(((LinearIndependent.pair_iff' (by simp [*])).2 fun c e ↦ hf0
    (hf.1.contDiff.analyticOnNhd.eq_of_frequently_eq analyticOnNhd_const
    (((tendsto_cobounded_of_meromorphicOrderAt_neg ((L.order_weierstrassP 0 (by simp)).trans_lt (by
    decide))).eventually_ne_cobounded c).frequently.mono (by simp_all; grind)))
    ).span_eq_top_of_card_eq_finrank (b := ![⟨_, pow hf 2⟩, ⟨Q, this, Subtype.forall'.2 fun l
    ↦ L.eq_of_eq_off_lattice 0 (by simp [Q, add_mem_cancel_right, hf.2, ← exp_nsmul]; grind)⟩])
    (by simp [finrank_thetaSpace_nsmul])).map (thetaSpace ..).subtype)
  simp_all [Submodule.map_span, image_pair, SetLike.ext_iff, Submodule.mem_span_pair, ← forall_and]
  intro; grind [h.exists_apply_ne_zero ‹_› 2 (by lia)]
```

## `exists_sigma`

> For every period lattice Λ there is an odd theta function f with f′(0) = 1 for the hermitian
> form (π/A)·l̄·z, A the area, and the multiplier equal to 1 on 2Λ and −1 elsewhere.
> 
> Known result: Sigma and theta functions of a lattice, addition and doubling formulas,
> uniformisation.

**Lemma**

There exists parameter $f$ such that $f$ belongs to $\mathord{\text{L.hermitianForm.thetaSpace}}\left(\mathord{\text{sigmaSign}}\left(L\right)\right)$ and ($\mathord{\text{f.Odd}}$ holds and $\mathord{\text{deriv}}\left(f, 0\right)$ equals $1$).

$$
\exists\, f,\quad f \in \mathord{\text{L.hermitianForm.thetaSpace}}\left(\mathord{\text{sigmaSign}}\left(L\right)\right) \land \mathord{\text{f.Odd}} \land \mathord{\text{deriv}}\left(f, 0\right) = 1
$$

**Lean declaration (line 138)**

```lean
lemma exists_sigma : ∃ f ∈ L.hermitianForm.thetaSpace (sigmaSign L), f.Odd ∧ deriv f 0 = 1
```

## `PeriodPair.σ`

> The sigma function of L: a chosen odd theta function for the lattice, the form H and the
> multiplier `sigmaSign`, with derivative 1 at 0.

**Definition**

Given parameter $L$, define $\mathord{\text{PeriodPair.σ}}\left(L\right)$ as $\mathord{@}\mathord{\text{exists\_sigma}}\left(L\right).\mathord{\text{choose}}$.

$$
\mathord{\text{PeriodPair.σ}}\left(L\right) = \mathord{@}\mathord{\text{exists\_sigma}}\left(L\right).\mathord{\text{choose}}
$$

**Lean declaration (line 150)**

```lean
noncomputable def PeriodPair.σ L := (@exists_sigma L).choose
```

## `sigma_mem_thetaSpace`

> The sigma function of L is entire, and σ(z + l) = ±exp(π(l̄z + |l|²/2)/A)·σ(z) for l in the
> lattice Λ of area A, with sign + if l/2 ∈ Λ and − otherwise.

**Lemma**

$\mathord{\text{L.σ}}$ belongs to $\mathord{\text{L.hermitianForm.thetaSpace}}\left(\mathord{\text{sigmaSign}}\left(L\right)\right)$.

$$
\mathord{\text{L.σ}} \in \mathord{\text{L.hermitianForm.thetaSpace}}\left(\mathord{\text{sigmaSign}}\left(L\right)\right)
$$

**Lean declaration (line 154)**

```lean
lemma sigma_mem_thetaSpace : L.σ ∈ L.hermitianForm.thetaSpace (sigmaSign L)
```

## `differentiable_sigma`

**Lemma**

$\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{L.σ}}\right)$ holds.

$$
\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{L.σ}}\right)
$$

**Lean declaration (line 156)**

```lean
@[fun_prop] lemma differentiable_sigma : Differentiable ℂ L.σ
```

## `sigma_neg`

> The sigma function of a period pair L is odd: σ(−z) = −σ(z) for all complex z.

**Lemma**

For any parameter $z$, $\mathord{\text{L.σ}}\left(-z\right)$ equals $-\mathord{\text{L.σ}}\left(z\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{L.σ}}\left(-z\right) = -\mathord{\text{L.σ}}\left(z\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
@[simp] lemma sigma_neg z : L.σ (-z) = -L.σ z
```

## `sigma_apply_zero`

**Lemma**

$\mathord{\text{L.σ}}\left(0\right)$ equals $0$.

$$
\mathord{\text{L.σ}}\left(0\right) = 0
$$

**Lean declaration (line 161)**

```lean
@[simp] lemma sigma_apply_zero : L.σ 0 = 0
```

## `deriv_sigma_zero`

> The sigma function of a period pair L has derivative 1 at 0.

**Lemma**

$\mathord{\text{deriv}}\left(\mathord{\text{L.σ}}, 0\right)$ equals $1$.

$$
\mathord{\text{deriv}}\left(\mathord{\text{L.σ}}, 0\right) = 1
$$

**Lean declaration (line 164)**

```lean
@[simp] lemma deriv_sigma_zero : deriv L.σ 0 = 1
```

## `PeriodPair.σ_ne_zero`

> The sigma function is not identically zero.

**Lemma**

$\mathord{\text{L.σ}}$ does not equal $0$.

$$
\mathord{\text{L.σ}} \ne 0
$$

**Lean declaration (line 167)**

```lean
lemma PeriodPair.σ_ne_zero : L.σ ≠ 0
```

## `sigma_eq_zero_iff`

**Lemma**

For any parameter $z$, $\mathord{\text{L.σ}}\left(z\right)$ equals $0$ if and only if $z$ belongs to $\mathord{\text{L.lattice}}$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{L.σ}}\left(z\right) = 0 \iff z \in \mathord{\text{L.lattice}}
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
@[simp] lemma sigma_eq_zero_iff {z} : L.σ z = 0 ↔ z ∈ L.lattice
```

## `sigma_add_mul_sigma_sub`

> Addition formula for the sigma function of L: for u and v outside the lattice, σ(u + v)·σ(u
> − v) = (℘(v) − ℘(u))·σ(u)²·σ(v)².
> 
> Known result: Sigma and theta functions of a lattice, addition and doubling formulas,
> uniformisation.

This declaration is shown in the original Lean. Unsupported term ℘.

**Lean declaration (line 177)**

```lean
lemma sigma_add_mul_sigma_sub {u v} : u ∉ L.lattice → v ∉ L.lattice → L.σ (u + v) * L.σ (u - v) =
    (℘[L] v - ℘[L] u) * (L.σ u ^ 2 * L.σ v ^ 2) := by
  have ⟨_, _, e⟩ := Submodule.mem_span_pair.1 ((thetaSpace_two_eq_span sigma_mem_thetaSpace
    L.σ_ne_zero sigma_apply_zero).2.2.le (x := fun z ↦ L.σ (z + v) * L.σ (z - v))
    ⟨by fun_prop, by simp_all [add_right_comm, sigma_mem_thetaSpace.2, exp_add,
    add_sub_right_comm, exp_sub, two_mul, -hermitianForm_apply, ← exp_nsmul, field]⟩)
  grind [sigma_eq_zero_iff, by simpa using congr(($e 0, $e v, $e u))]
```

## Lean context

```lean
open AddSubgroup Complex ComplexConjugate IsAppellHumbert Module PeriodPair Set thetaSpace

variable {V : Type} [FinComplexSpace V] (L : PeriodPair) {f g : ℂ → ℂ}

attribute [local simp] thetaShift_apply Subtype.ext_iff funext_iff mul_pow riemannForm_hermitianForm
  sigmaSign

variable {L : PeriodPair} {m : ℕ} {χ f : ℂ → ℂ}
```
