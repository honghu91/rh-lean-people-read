# Mathematical notes on `MixedFockModel.lean`

Source file `src/Lib/Weil/Fock/MixedFockModel.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
> result; see Lib.Weil.Fock.OscillatorPair).
> 
> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Weighted moments on Fock data; polynomial vectors dense in all moment norms. Mixed
> Schrödinger–Fock model; rapid decay of mixed functions in weighted moment norms.

## `weightedNorm`

> The weighted norm mom_N(v) = ∫ (1 + ‖y‖)^N |v(y)| dy in [0, ∞], with ‖y‖ the sup norm and dy
> Lebesgue measure divided by π^|ι|.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 23)**

```lean
noncomputable def weightedNorm := ∫⁻ y, (1 + ‖y‖ₑ) ^ N * ‖v y‖ₑ ∂realMeasure ι
```

## `weightedNorm_zero`

**Lemma**

$\mathord{\text{weightedNorm}}\left(0, v\right)$ equals $\left\lVert v \right\rVert\left(\mathord{\text{ₑ}}\right)$.

$$
\mathord{\text{weightedNorm}}\left(0, v\right) = \left\lVert v \right\rVert\left(\mathord{\text{ₑ}}\right)
$$

**Lean declaration (line 25)**

```lean
lemma weightedNorm_zero : weightedNorm 0 v = ‖v‖ₑ
```

## `weightedNorm_smul`

**Lemma**

$\mathord{\text{weightedNorm}}\left(N, c \cdot v'\right)$ equals $\left\lVert c \right\rVert\left(\mathord{\text{ₑ}}\right) \cdot \mathord{\text{weightedNorm}}\left(N, v'\right)$.

$$
\mathord{\text{weightedNorm}}\left(N, c \cdot v'\right) = \left\lVert c \right\rVert\left(\mathord{\text{ₑ}}\right) \cdot \mathord{\text{weightedNorm}}\left(N, v'\right)
$$

**Lean declaration (line 28)**

```lean
lemma weightedNorm_smul :
  weightedNorm N (c • v') = ‖c‖ₑ * weightedNorm N v'
```

## `weightedNorm_eq`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 31)**

```lean
lemma weightedNorm_eq : weightedNorm N v = ∫⁻ y, .ofReal ((1 + ‖y‖) ^ N * ‖v y‖) ∂realMeasure
  ι := by simp (disch := bound) [weightedNorm, ofReal_add]
```

## `weightedNorm_realHeisOp_le`

**Lemma**

For any parameter $y$, $\mathord{\text{weightedNorm}}\left(N, \mathord{\text{realHeisOp}}\left(y, v\right)\right)$ is less than or equal to $\left(1 + \left\lVert y \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{N} \cdot \mathord{\text{weightedNorm}}\left(N, v\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{weightedNorm}}\left(N, \mathord{\text{realHeisOp}}\left(y, v\right)\right) \le \left(1 + \left\lVert y \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{N} \cdot \mathord{\text{weightedNorm}}\left(N, v\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma weightedNorm_realHeisOp_le y : weightedNorm N (realHeisOp y v) ≤
  (1 + ‖y‖ₑ) ^ N * weightedNorm N v
```

## `IsRapidDatum`

> The Fock vector v has all weighted norms mom_N(v) finite.

**Definition of the proposition**

For any parameter $N$, $\mathord{\text{weightedNorm}}\left(N, v\right)$ does not equal $\top$.

$$
\begin{gathered}
\forall\, N, \\
\mathord{\text{weightedNorm}}\left(N, v\right) \ne \top
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
def IsRapidDatum := ∀ N, weightedNorm N v ≠ ⊤
```

## `norm_le_weightedNorm`

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$ $\mathord{\text{ℓ}}$, assuming For any parameter $z$, $\frac{\left\lVert \mathord{\text{ℓ}}\left(\mathord{\text{realHeisOp}}\left(z, \mathord{\text{vacVector}}\right)\right) \right\rVert}{\left(1 + \left\lVert z \right\rVert\right)^{N}}$ is less than or equal to $S$ (denoted by $h$), $\left\lVert \mathord{\text{ℓ}}\left(v\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(S\right) \cdot \mathord{\text{weightedNorm}}\left(N, v\right)$.

$$
\begin{gathered}
\forall\, S,\; \mathord{\text{ℓ}} : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\; h : \forall\, z,\quad \frac{\left\lVert \mathord{\text{ℓ}}\left(\mathord{\text{realHeisOp}}\left(z, \mathord{\text{vacVector}}\right)\right) \right\rVert}{\left(1 + \left\lVert z \right\rVert\right)^{N}} \le S, \\
\left\lVert \mathord{\text{ℓ}}\left(v\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \le \mathord{\text{.ofReal}}\left(S\right) \cdot \mathord{\text{weightedNorm}}\left(N, v\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma norm_le_weightedNorm {S} {ℓ : _ →L[ℂ] ℂ} (h : ∀ z, ‖ℓ (realHeisOp z vacVector)‖ / (1 + ‖z‖) ^
  N ≤ S) : ‖ℓ v‖ₑ ≤ .ofReal S * weightedNorm N v
```

## `weightedNorm_polyVector_ne_top`

**Lemma**

For any parameter $P$, $\mathord{\text{weightedNorm}}\left(N, \mathord{\text{polyVector}}\left(\varepsilon, P\right)\right)$ does not equal $\top$.

$$
\begin{gathered}
\forall\, P, \\
\mathord{\text{weightedNorm}}\left(N, \mathord{\text{polyVector}}\left(\varepsilon, P\right)\right) \ne \top
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma weightedNorm_polyVector_ne_top P : weightedNorm N (polyVector ε P) ≠ ⊤
```

## `isRapidDatum_vacVector`

**Lemma**

$\mathord{\text{IsRapidDatum}}\left(\left(\mathord{\text{vacVector}} : \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)\right)$ holds.

$$
\mathord{\text{IsRapidDatum}}\left(\left(\mathord{\text{vacVector}} : \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)\right)
$$

**Lean declaration (line 55)**

```lean
lemma isRapidDatum_vacVector : IsRapidDatum (vacVector : fockSpace ε)
```

## `weightedNorm_integral_le`

> For an s-finite measure ν and any map F to the Fock space, the weighted norm `weightedNorm`
> of the Bochner integral satisfies mom_N(∫ F dν) ≤ ∫ mom_N(F(t)) dν(t) in [0, ∞].

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 60)**

```lean
lemma weightedNorm_integral_le : weightedNorm N (integral ν F) ≤ ∫⁻ t, weightedNorm N (F t) ∂ν := by
  by_cases hF : Integrable F ν <;> simp_all [weightedNorm, ← modelInner_heisOp_vacElem,
    integral_undef, -ofReal_norm]
  grw [enorm_integral_le_lintegral_enorm, lintegral_lintegral_swap]; simp
  refine' .mul _ (Continuous.comp_aestronglyMeasurable₂ (g := (modelInner <| heisOp · vacElem)) _ _
    hF.1.comp_fst).enorm <;> fun_prop
```

## `isRapidDatum_integral`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 67)**

```lean
lemma isRapidDatum_integral (hF : AEStronglyMeasurable F ν) (h : ∀ N, ∫⁻ y, weightedNorm N
  (F y) ∂ν ≠ ⊤) : Integrable F ν ∧ IsRapidDatum (integral ν F) := ⟨⟨hF, (h 0).lt_top.trans_eq'
  (by simp [weightedNorm_zero])⟩, (h · ∘ eq_top_mono (weightedNorm_integral_le _))⟩
```

## `lintegral_weightedNorm_smul_le`

> If F maps ℂ^ι to a Fock space with mom_{N'}(F(y)) ≤ C(1 + ‖y‖)^N for all y (sup norm), then
> ∫ mom_{N'}(v(y)F(y)) dy ≤ C·mom_N(v) for v in the Fock space on ℂ^ι; dy is Lebesgue measure
> divided by π^|ι|.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 74)**

```lean
lemma lintegral_weightedNorm_smul_le {κ} [Fintype κ] {η} {F : _ → @fockSpace κ _ η} {N N' C} (h :
  ∀ y, weightedNorm N' (F y) ≤ C *
  (1 + ‖y‖ₑ) ^ N) : ∫⁻ y, weightedNorm N' (v y • F y) ∂realMeasure ι ≤ C * weightedNorm N v := by
  grw [(weightedNorm_smul ..).le, h, weightedNorm, ← lintegral_const_mul]
  ac_nf; fun_prop
```

## `pow_mul_realVac_le`

> If s, t ≥ 0 and s ≤ (‖u‖ + 1)t, with ‖u‖ the sup norm of u in ℂ^ι, then s^N · exp(−|u|²/2) ≤
> exp(N²) · t^N.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 82)**

```lean
lemma pow_mul_realVac_le {s t} {u : ι → ℂ} (h : s ≤ (‖u‖ + 1) * t) (hs : 0 ≤ s := by positivity)
    (ht : 0 ≤ t := by positivity) : s ^ N * ‖realVac u‖ ≤ .exp (N ^ 2) * t ^ N := by
  grw [h, add_one_le_exp, mul_comm, mul_pow]
  simp [realVac]; gcongr; nlinarith [norm_sq_le_re_star_dot u]
```

## `exists_tendsto_weightedNorm`

> If all weighted norms of v in 𝓕 are finite, there is one sequence of polynomials P_n such
> that mom_N(v − v_{P_n}) tends to 0 for every N.

**Lemma**

For any parameter of type $\mathord{\text{IsRapidDatum}}\left(v\right)$ $\mathord{\text{hv}}$, There exists parameter of type $\mathbb{N} \to \mathord{\text{\_}}$ $P$ such that For any parameter $N$, $\mathord{\text{Tendsto}}\left(n \mapsto \mathord{\text{weightedNorm}}\left(N, v - \mathord{\text{polyVector}}\left(\varepsilon, P\left(n\right)\right)\right), \mathord{\text{atTop}}, \mathord{\text{nhds}}\left(0\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hv}} : \mathord{\text{IsRapidDatum}}\left(v\right), \\
\exists\, P : \mathbb{N} \to \mathord{\text{\_}},\quad \forall\, N,\quad \mathord{\text{Tendsto}}\left(n \mapsto \mathord{\text{weightedNorm}}\left(N, v - \mathord{\text{polyVector}}\left(\varepsilon, P\left(n\right)\right)\right), \mathord{\text{atTop}}, \mathord{\text{nhds}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma exists_tendsto_weightedNorm (hv : IsRapidDatum v) : ∃ P :
    ℕ → _, ∀ N, Tendsto (fun n ↦ weightedNorm N (v - polyVector ε (P n))) atTop (nhds 0)
```

## `one_add_enorm_mulVec_le`

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{Matrix}}\left(\iota, p, \mathbb{C}\right)$ $A$, parameter $y$, assuming $p$ is a finite type, $1 + \left\lVert A \cdot \mathord{\text{ᵥ}}\left(y\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ is less than or equal to $\left(1 + \left\lVert A \right\rVert\left(\mathord{\text{ₑ}}\right)\right) \cdot \left(1 + \left\lVert y \right\rVert\left(\mathord{\text{ₑ}}\right)\right)$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{Fintype}}\left(p\right)\right],\; A : \mathord{\text{Matrix}}\left(\iota, p, \mathbb{C}\right),\; y, \\
1 + \left\lVert A \cdot \mathord{\text{ᵥ}}\left(y\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \le \left(1 + \left\lVert A \right\rVert\left(\mathord{\text{ₑ}}\right)\right) \cdot \left(1 + \left\lVert y \right\rVert\left(\mathord{\text{ₑ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma one_add_enorm_mulVec_le {p} [Fintype p] (A : Matrix ι p ℂ) y : 1 + ‖A *ᵥ y‖ₑ ≤ (1 + ‖A‖ₑ) *
    (1 + ‖y‖ₑ)
```

## `weightedNorm_realWeil_le`

**Lemma**

For any parameter $u$, $\mathord{\text{weightedNorm}}\left(N, \mathord{\text{realWeil}}\left(u, v\right)\right)$ is less than or equal to $\left\lVert \mathord{\text{realMultiplier}}\left(u\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \cdot \left(\left(1 + \left\lVert \mathord{\text{u.1.1}} \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{N} \cdot \mathord{\text{weightedNorm}}\left(N, \left(\mathord{\text{vacVector}} : \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)\right) \cdot \mathord{\text{weightedNorm}}\left(N, v\right)\right)$.

$$
\begin{gathered}
\forall\, u, \\
\mathord{\text{weightedNorm}}\left(N, \mathord{\text{realWeil}}\left(u, v\right)\right) \le \left\lVert \mathord{\text{realMultiplier}}\left(u\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \cdot \left(\left(1 + \left\lVert \mathord{\text{u.1.1}} \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{N} \cdot \mathord{\text{weightedNorm}}\left(N, \left(\mathord{\text{vacVector}} : \mathord{\text{fockSpace}}\left(\varepsilon\right)\right)\right) \cdot \mathord{\text{weightedNorm}}\left(N, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma weightedNorm_realWeil_le u : weightedNorm N (realWeil u v) ≤ ‖realMultiplier u‖ₑ *
  ((1 + ‖u.1.1‖ₑ) ^ N * weightedNorm N (vacVector : fockSpace ε) *
  weightedNorm N v)
```

## `MixedModel`

> A mixed Schrödinger–Fock model along ℂ^ι′ = Lℂ^p + Iℂ^ι + Kℂ^p: maps v ↦ v[a] between Fock
> spaces, with (ρ(La′+Iw+Kb)v)[a] = exp(i Im b*(2a+a′)) ρ(w)v[a+a′] and vac[a] = exp(−|a|²)
> vac.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 133)**

```lean
structure MixedModel (ε' : ι' → _) (ε : ι → _) (p) [Fintype p] where
  (L K : Matrix ι' p ℂ) I : Matrix _ ι ℂ
  slice : _ → fockSpace ε' →L[ℂ] fockSpace ε
  exists_decomp : ∃ A W B, ∀ y, L *ᵥ A *ᵥ y + I *ᵥ W *ᵥ y + K *ᵥ B *ᵥ y = y
  slice_realHeisOp a a' w b v : slice a (realHeisOp (L *ᵥ a' + I *ᵥ w + K *ᵥ b) v) =
    (realHeis 1).β (a + (a + a')) b • realHeisOp w (slice (a + a') v)
  slice_vac a : slice a vacVector = (-(Star.star a ⬝ᵥ a)).exp • vacVector
```

## `MixedModel.exists_weightedNorm_slice_le`

> Rapid decay in a mixed model: for all N, M there is a finite C with (1 + ‖a‖)^M mom_N(v[a])
> ≤ C mom_{N+M}(v) for all a and v.

**Lemma**

For any parameter of type $\mathord{\text{MixedModel}}\left(\mathord{\text{ε'}}, \varepsilon, p\right)$ $h$, parameter $N$, $M$, There exists parameter $C$ such that $C$ does not equal $\top$ and (For any parameter $a$, $v$, $\left(1 + \left\lVert a \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{M} \cdot \mathord{\text{weightedNorm}}\left(N, \mathord{\text{h.slice}}\left(a, v\right)\right)$ is less than or equal to $C \cdot \mathord{\text{weightedNorm}}\left(N + M, v\right)$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{MixedModel}}\left(\mathord{\text{ε'}}, \varepsilon, p\right),\; N, M, \\
\exists\, C,\quad C \ne \top \land \left(\forall\, a, v,\quad \left(1 + \left\lVert a \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{M} \cdot \mathord{\text{weightedNorm}}\left(N, \mathord{\text{h.slice}}\left(a, v\right)\right) \le C \cdot \mathord{\text{weightedNorm}}\left(N + M, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma MixedModel.exists_weightedNorm_slice_le (h : MixedModel ε' ε p) N M : ∃ C ≠ ⊤, ∀ a v,
  (1 + ‖a‖ₑ) ^ M * weightedNorm N (h.slice a v) ≤ C * weightedNorm (N + M) v
```

## `MixedModel.isRapidDatum_slice`

> In a mixed model, if all weighted norms mom_N(v) are finite, then so are those of v[a] for
> every point a.

**Lemma**

For any parameter of type $\mathord{\text{MixedModel}}\left(\mathord{\text{ε'}}, \varepsilon, p\right)$ $h$, parameter $a$, parameter $v$, parameter of type $\mathord{\text{IsRapidDatum}}\left(v\right)$ $\mathord{\text{\_}}$, $\mathord{\text{IsRapidDatum}}\left(\mathord{\text{h.slice}}\left(a, v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{MixedModel}}\left(\mathord{\text{ε'}}, \varepsilon, p\right),\; a,\; v,\; \mathord{\text{\_}} : \mathord{\text{IsRapidDatum}}\left(v\right), \\
\mathord{\text{IsRapidDatum}}\left(\mathord{\text{h.slice}}\left(a, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma MixedModel.isRapidDatum_slice (h : MixedModel ε' ε p) a {v} (_ : IsRapidDatum v) :
    IsRapidDatum (h.slice a v)
```

## Lean context

```lean
open Calc ENNReal Filter Matrix MeasureTheory Real Heisenberg.IsVacuum

variable {ι} [Fintype ι] {ε : ι → ℤˣ} (N : ℕ) (v : fockSpace ε) (c : ℂ) (v' : fockSpace ε)

section

attribute [local simp ←] Complex.ofReal_sub ContinuousLinearMap.integral_comp_comm Finset.mul_sum
  lintegral_const_mul' Real.exp_add Real.exp_nsmul mul_assoc mul_pow ofReal_norm

variable {v : fockSpace ε} {Y} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {F : Y → fockSpace ε}

open Norms.Operator

end

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {ε' : ι' → _} {ε : ι → _} {p} [Fintype p]
```
