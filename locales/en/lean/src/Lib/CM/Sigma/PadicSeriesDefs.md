# Mathematical notes on `PadicSeriesDefs.lean`

Source file `src/Lib/CM/Sigma/PadicSeriesDefs.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Supporting lemmas (textbook or folklore).
> 
> Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
> (known result; see Lib.CM.Sigma.CurveTheta).
> 
> This file: Sections of degree m on the curve: division and spanning monomials. Taylor series at 0 of
> analytic functions: ring laws and injectivity. Ring of integers of C_p and inclusion of integral
> power series.

## `CMLattice.monomialDeg`

> The degree a + 2b + 3c of a triple (a, b, c): the degree of the monomial θ^a·σ^{2b}·G^c
> (`CMLattice.monomialSection`) as a section.

**Abbreviation**

define $\mathord{\text{CMLattice.monomialDeg}}$ as $\mathord{\text{x.1}} + \mathord{\text{x.2.1}} \cdot 2 + \mathord{\text{x.2.2}} \cdot 3$.

$$
\mathord{\text{CMLattice.monomialDeg}} = \mathord{\text{x.1}} + \mathord{\text{x.2.1}} \cdot 2 + \mathord{\text{x.2.2}} \cdot 3
$$

**Lean declaration (line 18)**

```lean
@[simp] abbrev CMLattice.monomialDeg := x.1 + x.2.1 * 2 + x.2.2 * 3
```

## `CMLattice.monomialSection`

> For a triple (a, b, c) of natural numbers, the function θ^a·σ^{2b}·G^c on ℂ, with σ the
> sigma function and G = `CMLattice.phiThetaCube` the entire function φθ³.

**Definition**

define $\mathord{\text{CMLattice.monomialSection}}$ as $\mathord{\text{C.θ}}^{\mathord{\text{x.1}}} \cdot \left(\left(\mathord{\text{C.σ}}^{2}\right)^{\mathord{\text{x.2.1}}} \cdot \mathord{\text{C.phiThetaCube}}^{\mathord{\text{x.2.2}}}\right)$.

$$
\mathord{\text{CMLattice.monomialSection}} = \mathord{\text{C.θ}}^{\mathord{\text{x.1}}} \cdot \left(\left(\mathord{\text{C.σ}}^{2}\right)^{\mathord{\text{x.2.1}}} \cdot \mathord{\text{C.phiThetaCube}}^{\mathord{\text{x.2.2}}}\right)
$$

**Lean declaration (line 22)**

```lean
@[local simp] noncomputable def CMLattice.monomialSection :=
  C.θ ^ x.1 * ((C.σ ^ 2) ^ x.2.1 * C.phiThetaCube ^ x.2.2)
```

## `CMLattice.differentiable_monomialSection`

**Lemma**

$\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{C.monomialSection}}\left(x\right)\right)$ holds.

$$
\mathord{\text{Differentiable}}\left(\mathbb{C}, \mathord{\text{C.monomialSection}}\left(x\right)\right)
$$

**Lean declaration (line 25)**

```lean
@[fun_prop] lemma CMLattice.differentiable_monomialSection :
  Differentiable ℂ (C.monomialSection x)
```

## `CMLattice.monomialSection_eq`

> For x = (a, b, c) in ℕ³ and z + t ∉ Λ, the monomial θ^a·σ^{2b}·G^c (G the entire extension of
> φθ³) has value θ(z)^{a+2b+3c}·ξ(z)^b·φ(z)^c at z.

**Lemma**

For any parameter $z$, assuming $z + \mathord{\text{C.t}}$ does not belong to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hz}}$), $\mathord{\text{C.monomialSection}}\left(x, z\right)$ equals $\mathord{\text{C.θ}}\left(z\right)^{\mathord{\text{monomialDeg}}\left(x\right)} \cdot \left(\mathord{\text{C.translatedWp}}\left(z\right)^{\mathord{\text{x.2.1}}} \cdot \mathord{\text{C.translatedWpDeriv}}\left(z\right)^{\mathord{\text{x.2.2}}}\right)$.

$$
\begin{gathered}
\forall\, z,\; \mathord{\text{hz}} : z + \mathord{\text{C.t}} \notin \mathord{\text{C.Λ}}, \\
\mathord{\text{C.monomialSection}}\left(x, z\right) = \mathord{\text{C.θ}}\left(z\right)^{\mathord{\text{monomialDeg}}\left(x\right)} \cdot \left(\mathord{\text{C.translatedWp}}\left(z\right)^{\mathord{\text{x.2.1}}} \cdot \mathord{\text{C.translatedWpDeriv}}\left(z\right)^{\mathord{\text{x.2.2}}}\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma CMLattice.monomialSection_eq z (hz : z + C.t ∉ C.Λ) :
    C.monomialSection x z = C.θ z ^ monomialDeg x *
  (C.translatedWp z ^ x.2.1 * C.translatedWpDeriv z ^ x.2.2)
```

## `CMLattice.monomialSection_mem`

> For a CM datum C and x = (a, b, c) in ℕ³, the monomial θ^a·σ^{2b}·G^c, with G the entire
> extension of φθ³, is a section of degree a + 2b + 3c.

**Lemma**

$\mathord{\text{C.monomialSection}}\left(x\right)$ belongs to $\mathord{\text{C.sections}}\left(\mathord{\text{monomialDeg}}\left(x\right)\right)$.

$$
\mathord{\text{C.monomialSection}}\left(x\right) \in \mathord{\text{C.sections}}\left(\mathord{\text{monomialDeg}}\left(x\right)\right)
$$

**Lean declaration (line 36)**

```lean
lemma CMLattice.monomialSection_mem : C.monomialSection x ∈ C.sections (monomialDeg x)
```

## `CMLattice.sections_zero_le_const`

> Every section of degree 0 of the CM datum C, that is, every entire Λ-periodic function, is
> constant.

**Lemma**

$\mathord{\text{C.sections}}\left(0\right)$ is less than or equal to $1$.

$$
\mathord{\text{C.sections}}\left(0\right) \le 1
$$

**Lean declaration (line 43)**

```lean
lemma CMLattice.sections_zero_le_const : C.sections 0 ≤ 1
```

## `CMLattice.section_division`

> Let g(z) = (U_yθ_D)(az), a ≠ 0, D any CM datum, be a section of degree m of C. A section f of
> degree m + k that vanishes at the zeros of g is cg with c in any subspace S containing the sections
> of degree k.

**Lemma**

For any parameter $e$, parameter $D$, $y$, parameter $m$, $k$, $S$, $f$, $g$, $a$, assuming $\mathord{\text{C.sections}}\left(k\right)$ is less than or equal to $S$ (denoted by $s$) and $g$ belongs to $\mathord{\text{C.sections}}\left(m\right)$ (denoted by $\mathord{\text{hg}}$) and $f$ belongs to $\mathord{\text{C.sections}}\left(m + k\right)$ (denoted by $\mathord{\text{hf}}$) and $a$ does not equal $0$ (denoted by $\mathord{\text{a0}}$) and $g$ equals $\left(\mathord{@}\mathord{\text{twistedTranslate}}\left(e, D, 1, y, \mathord{\text{D.θ}}\right) \mathbin{<\!|} a \cdot \mathord{\cdot}\right)$ (denoted by $E$) and For any parameter $z$, if $g\left(z\right)$ equals $0$, then $f\left(z\right)$ equals $0$ (denoted by $h$), There exists parameter $c$ such that $c$ belongs to $S$ and $c \cdot g$ equals $f$.

$$
\begin{gathered}
\forall\, e,\; D, y,\; m, k, S, f, g, a,\; s : \mathord{\text{C.sections}}\left(k\right) \le S,\; \mathord{\text{hg}} : g \in \mathord{\text{C.sections}}\left(m\right),\; \mathord{\text{hf}} : f \in \mathord{\text{C.sections}}\left(m + k\right),\; \mathord{\text{a0}} : a \ne 0,\; E : g = \left(\mathord{@}\mathord{\text{twistedTranslate}}\left(e, D, 1, y, \mathord{\text{D.θ}}\right) \mathbin{<\!|} a \cdot \mathord{\cdot}\right),\; h : \forall\, z,\quad g\left(z\right) = 0 \Longrightarrow f\left(z\right) = 0, \\
\exists\, c,\quad c \in S \land c \cdot g = f
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma CMLattice.section_division {e} D y {m k S f g a} (s : C.sections k ≤ S) (hg :
  g ∈ C.sections m) (hf : f ∈ C.sections (m + k)) (a0 : a ≠ 0) (E : g =
  (@twistedTranslate e D 1 y D.θ <| a * ·)) (h : ∀ z, g z = 0 → f z = 0) : ∃ c ∈ S, c * g = f
```

## `CMLattice.sections_le_span_monomialSection`

> Every section of degree m is a complex linear combination of the functions θ^a σ^{2b} G^c
> (that is, θ^m ξ^b φ^c) with c ≤ 1 and a + 2b + 3c = m.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 65)**

```lean
lemma CMLattice.sections_le_span_monomialSection m : C.sections m ≤ span ℂ (C.monomialSection ''
  {x | x.2.2 ≤ 1 ∧ monomialDeg x = m}) := m.twoStepInduction (C.sections_zero_le_const.trans
  (by aesop)) ((eq_span_singleton_of_mem_of_finrank_eq_one finrank_thetaSpace_nsmul C.θ_mem
  (ne_iff.2 ⟨0, by simp⟩)).trans_le (span_mono (by simp; use 1, 0; simp))) fun m _ ih f k ↦ by
  let x := (0, m / 2 + 1 - m % 2, m % 2)
  have F := sub_mem k (smul_mem _ ((f / C.monomialSection x) (-C.t))
    (by convert C.monomialSection_mem x using 2; lia))
  refine (sub_mem_iff_left _ (smul_mem _ _ (subset_span (by grind)))).1 ((map_span_le (.mulRight ..)
    ..).2 ?_ (C.section_division C 0 ih C.θ_mem (add_comm 1 _ ▸ F) one_ne_zero (by simp) ?_))
  use fun _ ⟨x, _⟩ ↦ subset_span ⟨x + (1, 0), by simp_all; grind⟩
  simpa [x, t_notMem, by simpa [C.θ_eq_zero_iff.2]
    using congr(($(C.phiThetaCube_sq_add (-C.t))) = 0)] using fun z ↦ (F.2 (z + C.t) · (-C.t))
```

## `CMLattice.twistedTranslate_comp_mem`

> If 0 ≠ δ ∈ ℤ[ω], δδ̄ = N and δy ∈ Λ, then z ↦ (U_yθ)(δ̄z) is a section of degree N.

**Lemma**

For any parameter $\delta$, $y$, $N$, parameter of type $\mathord{\text{C.IsIsogeny}}\left(\mathord{\text{C.1}}, \mathord{\text{conj}}\left(\delta\right), N\right)$ $h$, assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available and $\delta$ does not equal $0$ (denoted by $\mathord{\text{h0}}$) and $\delta \cdot y$ belongs to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hy}}$), $\left(\mathord{\text{C.twistedTranslate}}\left(1, y, \mathord{\text{C.θ}}\right) \mathbin{<\!|} \mathord{\text{conj}}\left(\delta\right) \cdot \mathord{\cdot}\right)$ belongs to $\mathord{\text{C.sections}}\left(N\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; \delta, y, N,\; h : \mathord{\text{C.IsIsogeny}}\left(\mathord{\text{C.1}}, \mathord{\text{conj}}\left(\delta\right), N\right),\; \mathord{\text{h0}} : \delta \ne 0,\; \mathord{\text{hy}} : \delta \cdot y \in \mathord{\text{C.Λ}}, \\
\left(\mathord{\text{C.twistedTranslate}}\left(1, y, \mathord{\text{C.θ}}\right) \mathbin{<\!|} \mathord{\text{conj}}\left(\delta\right) \cdot \mathord{\cdot}\right) \in \mathord{\text{C.sections}}\left(N\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma CMLattice.twistedTranslate_comp_mem [PrimeSevenModEight d] {δ y N} (h : C.IsIsogeny C.1
  (conj δ) N) (h0 : δ ≠ 0) (hy : δ * y ∈ C.Λ) : (C.twistedTranslate 1 y C.θ <| conj δ * ·) ∈
  C.sections N
```

## `coeff_taylorAtZero`

This declaration is shown in the original Lean. Unsupported symbol !.

**Lean declaration (line 87)**

```lean
@[simp] lemma coeff_taylorAtZero n : coeff n (taylorAtZero f) = iteratedDeriv n f 0 / n ! :=
  coeff_mk ..
```

## `constantCoeff_taylorAtZero`

**Lemma**

$\mathord{\text{constantCoeff}}\left(\mathord{\text{taylorAtZero}}\left(f\right)\right)$ equals $f\left(0\right)$.

$$
\mathord{\text{constantCoeff}}\left(\mathord{\text{taylorAtZero}}\left(f\right)\right) = f\left(0\right)
$$

**Lean declaration (line 90)**

```lean
@[simp] lemma constantCoeff_taylorAtZero : constantCoeff (taylorAtZero f) =
  f 0
```

## `taylorAtZero_const`

**Lemma**

For any parameter $c$, $\mathord{\text{taylorAtZero}}\left(\mathord{\text{\_}} \mapsto c\right)$ equals $\mathord{\text{PowerSeries.C}}\left(c\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{taylorAtZero}}\left(\mathord{\text{\_}} \mapsto c\right) = \mathord{\text{PowerSeries.C}}\left(c\right)
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
@[simp] lemma taylorAtZero_const c :
    (taylorAtZero fun _ ↦ c) = PowerSeries.C c
```

## `taylorAtZero_comp_mul`

**Lemma**

For any parameter $a$, $f$, $\mathord{\text{taylorAtZero}}\left(\left(f \mathbin{<\!|} a \cdot \mathord{\cdot}\right)\right)$ equals $\mathord{\text{rescale}}\left(a, \mathord{\text{taylorAtZero}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, a, f, \\
\mathord{\text{taylorAtZero}}\left(\left(f \mathbin{<\!|} a \cdot \mathord{\cdot}\right)\right) = \mathord{\text{rescale}}\left(a, \mathord{\text{taylorAtZero}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
@[simp] lemma taylorAtZero_comp_mul a f : taylorAtZero (f <| a * ·) = rescale a (taylorAtZero f)
```

## `eq_of_taylorAtZero_eq`

**Lemma**

if $\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)$ holds and $\mathord{\text{Differentiable}}\left(\mathbb{C}, g\right)$ holds and $\mathord{\text{taylorAtZero}}\left(f\right)$ equals $\mathord{\text{taylorAtZero}}\left(g\right)$, then $f$ equals $g$.

$$
\begin{gathered}
\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)\;\Longrightarrow \\
\mathord{\text{Differentiable}}\left(\mathbb{C}, g\right)\;\Longrightarrow \\
\mathord{\text{taylorAtZero}}\left(f\right) = \mathord{\text{taylorAtZero}}\left(g\right)\;\Longrightarrow \\
f = g
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma eq_of_taylorAtZero_eq : Differentiable ℂ f → Differentiable ℂ g → taylorAtZero f =
  taylorAtZero g → f = g
```

## `taylorAtZero_add`

**Lemma**

For any parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right)$ $\mathord{\text{hf}}$, parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, 0\right)$ $\mathord{\text{hg}}$, $\mathord{\text{taylorAtZero}}\left(z \mapsto f\left(z\right) + g\left(z\right)\right)$ equals $\mathord{\text{taylorAtZero}}\left(f\right) + \mathord{\text{taylorAtZero}}\left(g\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right),\; \mathord{\text{hg}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, 0\right), \\
\mathord{\text{taylorAtZero}}\left(z \mapsto f\left(z\right) + g\left(z\right)\right) = \mathord{\text{taylorAtZero}}\left(f\right) + \mathord{\text{taylorAtZero}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
@[simp] lemma taylorAtZero_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
  taylorAtZero (fun z ↦ f z + g z) = taylorAtZero f + taylorAtZero g
```

## `taylorAtZero_mul`

**Lemma**

For any parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right)$ $\mathord{\text{hf}}$, parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, 0\right)$ $\mathord{\text{hg}}$, $\mathord{\text{taylorAtZero}}\left(z \mapsto f\left(z\right) \cdot g\left(z\right)\right)$ equals $\mathord{\text{taylorAtZero}}\left(f\right) \cdot \mathord{\text{taylorAtZero}}\left(g\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right),\; \mathord{\text{hg}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, g, 0\right), \\
\mathord{\text{taylorAtZero}}\left(z \mapsto f\left(z\right) \cdot g\left(z\right)\right) = \mathord{\text{taylorAtZero}}\left(f\right) \cdot \mathord{\text{taylorAtZero}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
@[simp] lemma taylorAtZero_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z ↦ f z * g z) = taylorAtZero f * taylorAtZero g
```

## `taylorAtZero_eval`

**Lemma**

For any parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right)$ $\mathord{\text{hf}}$, parameter $P$, $\mathord{\text{taylorAtZero}}\left(\left(\mathord{\text{P.eval}} \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{Polynomial.aeval}}\left(\mathord{\text{taylorAtZero}}\left(f\right), P\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right),\; P, \\
\mathord{\text{taylorAtZero}}\left(\left(\mathord{\text{P.eval}} \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{Polynomial.aeval}}\left(\mathord{\text{taylorAtZero}}\left(f\right), P\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
@[simp] lemma taylorAtZero_eval (hf : AnalyticAt ℂ f 0) P : taylorAtZero (P.eval <| f ·) =
  Polynomial.aeval (taylorAtZero f)
  P
```

## `taylorAtZero_pow`

**Lemma**

For any parameter of type $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right)$ $\mathord{\text{hf}}$, parameter $n$, $\mathord{\text{taylorAtZero}}\left(\left(f\left(\mathord{\cdot}\right)^{n}\right)\right)$ equals $\mathord{\text{taylorAtZero}}\left(f\right)^{n}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{AnalyticAt}}\left(\mathbb{C}, f, 0\right),\; n, \\
\mathord{\text{taylorAtZero}}\left(\left(f\left(\mathord{\cdot}\right)^{n}\right)\right) = \mathord{\text{taylorAtZero}}\left(f\right)^{n}
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
@[simp] lemma taylorAtZero_pow (hf : AnalyticAt ℂ f 0) n :
    taylorAtZero (f · ^ n) = taylorAtZero f ^ n
```

## `valRingCp`

> The valuation ring 𝔬 of ℂ_p.

**Abbreviation**

Given natural number $p$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, define $\mathord{\text{valRingCp}}\left(p\right)$ as $\mathord{\text{NormedField.valuation}}\left(\left(K := \mathord{\text{ℂ\_}}\left[p\right]\right).\mathord{\text{integer}}\right)$.

$$
\mathord{\text{valRingCp}}\left(p\right) = \mathord{\text{NormedField.valuation}}\left(\left(K := \mathord{\text{ℂ\_}}\left[p\right]\right).\mathord{\text{integer}}\right)
$$

**Lean declaration (line 121)**

```lean
noncomputable abbrev valRingCp (p : ℕ) [Fact p.Prime] := NormedField.valuation (K := ℂ_[p]).integer
```

## `seriesToCp`

> The ring homomorphism from power series over the valuation ring 𝔬 to power series over ℂ_p
> induced by the inclusion of coefficients.

**Abbreviation**

define $\mathord{\text{seriesToCp}}$ as $\mathord{\text{MvPowerSeries.map}}\left(\left(\sigma := \sigma\right), \mathord{\text{valRingCp}}\left(p\right).\mathord{\text{subtype}}\right)$.

$$
\mathord{\text{seriesToCp}} = \mathord{\text{MvPowerSeries.map}}\left(\left(\sigma := \sigma\right), \mathord{\text{valRingCp}}\left(p\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 125)**

```lean
noncomputable abbrev seriesToCp := MvPowerSeries.map (σ := σ) (valRingCp p).subtype
```

## `seriesToCp_smul`

**Lemma**

For any parameter of type $\mathord{\text{valRingCp}}\left(p\right)$ $k$, parameter $f$, $\mathord{@}\mathord{\text{seriesToCp}}\left(p, \mathord{\text{\_}}, \sigma, k \cdot f\right)$ equals $\mathord{\text{k.1}} \cdot \mathord{\text{seriesToCp}}\left(f\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{valRingCp}}\left(p\right),\; f, \\
\mathord{@}\mathord{\text{seriesToCp}}\left(p, \mathord{\text{\_}}, \sigma, k \cdot f\right) = \mathord{\text{k.1}} \cdot \mathord{\text{seriesToCp}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
@[simp] lemma seriesToCp_smul (k : valRingCp p) f : @seriesToCp p _ σ (k • f) =
  k.1 • seriesToCp f
```

## Lean context

```lean
open Complex Nat AnalyticAt ComplexConjugate Finset Function IsAppellHumbert PowerSeries Submodule

variable {d} (C : CMLattice d) (x : ℕ × ℕ × ℕ) {f g : ℂ → ℂ} {p : ℕ} [Fact p.Prime] {σ : Type}

attribute [fun_prop] Differentiable.analyticAt
```
