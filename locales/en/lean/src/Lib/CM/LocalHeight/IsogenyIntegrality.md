# Mathematical notes on `IsogenyIntegrality.lean`

Source file `src/Lib/CM/LocalHeight/IsogenyIntegrality.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Supporting lemmas (textbook or folklore).
> 
> Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion translates
> (known result; see Lib.CM.LocalHeight.IntegralParameter).
> 
> Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
> Lib.CM.FormalGroup.FormalHeight).
> 
> This file: Transport of sections and points to a Galois conjugate curve. Sections bounded by the
> local height are integral in the formal parameter. Roots-of-unity filter on power series; iterating
> an Artin-Schreier relation. Torsion translates and isogeny pull-backs of the CM theta function are
> integral series.

## `thetaQuotient`

> The power series θ′/σθ: the Taylor series of the theta function of C' times the inverse of
> the σ-conjugate of that of C.

**Definition**

Given parameter of type $\mathord{\text{CMLattice}}\left(d\right)$ $C$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter of type $\mathord{\text{CMLattice}}\left(d'\right)$ $C'$, define $\mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)$ as $\mathord{\text{taylorAtZero}}\left(\mathord{\text{C'.θ}}\right) \cdot \mathord{\text{taylorVia}}\left(\sigma, \mathord{\text{C.θ}}\right)^{-1}$.

$$
\mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right) = \mathord{\text{taylorAtZero}}\left(\mathord{\text{C'.θ}}\right) \cdot \mathord{\text{taylorVia}}\left(\sigma, \mathord{\text{C.θ}}\right)^{-1}
$$

**Lean declaration (line 23)**

```lean
noncomputable def thetaQuotient (C : CMLattice d) (σ : ℂ ≃+* ℂ) (C' : CMLattice d') :=
  taylorAtZero C'.θ * (taylorVia σ C.θ)⁻¹
```

## `taylorAtZero_monomialSection`

**Lemma**

For any parameter $x$, assuming $\mathord{\text{C'.a₁}}$ equals $\sigma\left(\mathord{\text{C.a₁}}\right)$ (denoted by $h$), $\mathord{\text{taylorAtZero}}\left(\mathord{\text{C'.monomialSection}}\left(x\right)\right)$ equals $\mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)^{\mathord{\text{monomialDeg}}\left(x\right)} \cdot \mathord{\text{taylorVia}}\left(\sigma, \mathord{\text{C.monomialSection}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{C'.a₁}} = \sigma\left(\mathord{\text{C.a₁}}\right),\; x, \\
\mathord{\text{taylorAtZero}}\left(\mathord{\text{C'.monomialSection}}\left(x\right)\right) = \mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)^{\mathord{\text{monomialDeg}}\left(x\right)} \cdot \mathord{\text{taylorVia}}\left(\sigma, \mathord{\text{C.monomialSection}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma taylorAtZero_monomialSection (h : C'.a₁ = σ C.a₁) x : taylorAtZero (C'.monomialSection x) =
  thetaQuotient C σ C' ^ monomialDeg x * taylorVia σ (C.monomialSection x)
```

## `exists_conjugate_section`

> Let a₁(C') = σ(a₁(C)), σ an automorphism of ℂ. Each z has y and μ ≠ 0, with y = t if θ′(z) =
> 0, such that every degree-m section f of C has a degree-m section g of C' with Taylor series
> (θ′/σθ)^m·σf and g(z) = μ^m σ(f(y)).

**Lemma**

For any parameter $z$, assuming $\mathord{\text{C'.a₁}}$ equals $\sigma\left(\mathord{\text{C.a₁}}\right)$ (denoted by $h$), There exists parameter $y$ such that There exists parameter $\mu$ such that $\mu$ does not equal $0$ and ((if $\mathord{\text{C'.θ}}\left(z\right)$ equals $0$, then $y$ equals $\mathord{\text{C.t}}$) and (For any parameter $m$, $f$, if $f$ belongs to $\mathord{\text{C.sections}}\left(m\right)$, then There exists parameter $g$ such that $g$ belongs to $\mathord{\text{C'.sections}}\left(m\right)$ and ($\mathord{\text{taylorAtZero}}\left(g\right)$ equals $\mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)^{m} \cdot \mathord{\text{taylorVia}}\left(\sigma, f\right)$ and $g\left(z\right)$ equals $\mu^{m} \cdot \sigma\left(f\left(y\right)\right)$))).

$$
\begin{gathered}
\forall\, h : \mathord{\text{C'.a₁}} = \sigma\left(\mathord{\text{C.a₁}}\right),\; z, \\
\exists\, y,\quad \exists\, \mu,\quad \mu \ne 0 \land \left(\mathord{\text{C'.θ}}\left(z\right) = 0 \Longrightarrow y = \mathord{\text{C.t}}\right) \land \left(\forall\, m, f,\quad f \in \mathord{\text{C.sections}}\left(m\right) \Longrightarrow \left(\exists\, g,\quad g \in \mathord{\text{C'.sections}}\left(m\right) \land \mathord{\text{taylorAtZero}}\left(g\right) = \mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)^{m} \cdot \mathord{\text{taylorVia}}\left(\sigma, f\right) \land g\left(z\right) = \mu^{m} \cdot \sigma\left(f\left(y\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma exists_conjugate_section (h : C'.a₁ = σ C.a₁) z : ∃ y, ∃ μ ≠ 0, (C'.θ z = 0 → y = C.t) ∧ ∀ {m
  f}, f ∈ C.sections m → ∃ g ∈ C'.sections m, taylorAtZero g = thetaQuotient C σ C' ^ m * taylorVia
  σ f ∧ g z = μ ^ m * σ (f y)
```

## `exists_val_coeff_le_val_eval`

> For a valuation v on an algebraically closed field K and finitely many multivariate
> polynomials f_i over K, there is a point y with coordinates in the valuation ring such that
> v(c) ≤ v(f_i(y)) (v multiplicative) for every i and every coefficient c of f_i.

**Lemma**

For any parameter $K$, $\sigma$, $n$, parameter of type $\mathord{\text{Valuation}}\left(K, \mathord{\text{NNReal}}\right)$ $v$, parameter of type $\mathord{\text{Fin}}\left(n\right) \to \mathord{\text{\_}}$ $f$, assuming $K$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available, There exists parameter of type $\sigma \to \mathord{\text{v.valuationSubring}}$ $y$ such that For any parameter $i$, $m$, $v\left(f\left(i\right).\mathord{\text{coeff}}\left(m\right)\right)$ is less than or equal to $v\left(\mathord{\text{eval}}\left(\mathord{\text{algebraMap}}\,\ldots \circ y, f\left(i\right)\right)\right)$.

$$
\begin{gathered}
\forall\, K, \sigma, n,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\; v : \mathord{\text{Valuation}}\left(K, \mathord{\text{NNReal}}\right),\; f : \mathord{\text{Fin}}\left(n\right) \to \mathord{\text{\_}}, \\
\exists\, y : \sigma \to \mathord{\text{v.valuationSubring}},\quad \forall\, i, m,\quad v\left(f\left(i\right).\mathord{\text{coeff}}\left(m\right)\right) \le v\left(\mathord{\text{eval}}\left(\mathord{\text{algebraMap}}\,\ldots \circ y, f\left(i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma exists_val_coeff_le_val_eval {K σ n} [Field K] [IsAlgClosed K] (v : Valuation K NNReal) (f :
  Fin n → _) : ∃ y : σ → v.valuationSubring, ∀ i m, v ((f i).coeff m) ≤ v
  (eval (algebraMap .. ∘ y) (f i))
```

## `CMLattice.exists_eq_theta_pow_mul_of_norm_le`

> Integrality principle: if f is a section of degree m with |ιf(z)| ≤ ht(z)^m for all z, its
> series over ℂ_p is θ^m·u, u ∈ 𝔬[[φ]]. For even f, u = (ιP)(ξ) with ιP an integral
> polynomial, and f(t) = P_{m/2}σ(t)^m if m is even.

**Lemma**

For any parameter $f$, $m$, assuming $f$ belongs to $\mathord{\text{C.sections}}\left(m\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $z$, $\left\lVert \mathord{\text{ιₚ}}\left(f\left(z\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{C.naiveHeight}}\left(z\right)^{m}$ (denoted by $\mathord{\text{hi}}$), There exists parameter $u$ such that $u$ belongs to $\mathord{\text{C.phiSeriesRing}}$ and ($\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, f\right)$ equals $\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.θ}}\right)^{m} \cdot u$ and (if $\mathord{\text{f.Even}}$ holds, then There exists parameter of type $\mathord{\text{Polynomial}}\left(\mathbb{C}\right)$ $P$ such that (For any parameter $i$, $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.coeff}}\left(i\right)\right) \right\rVert$ is less than or equal to $1$) and ($u$ equals $\mathord{\text{P.map}}\left(\mathord{\text{ιₚ}}\right).\mathord{\text{aeval}}\left(\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.translatedWp}}\right)\right)$ and (if $\mathord{\text{Even}}\left(m\right)$ holds, then $f\left(\mathord{\text{C.t}}\right)$ equals $\mathord{\text{P.coeff}}\left(\frac{m}{2}\right) \cdot \mathord{\text{C.σ}}\left(\mathord{\text{C.t}}\right)^{m}$)))).

$$
\begin{gathered}
\forall\, f, m,\; \mathord{\text{hf}} : f \in \mathord{\text{C.sections}}\left(m\right),\; \mathord{\text{hi}} : \forall\, z,\quad \left\lVert \mathord{\text{ιₚ}}\left(f\left(z\right)\right) \right\rVert \le \mathord{\text{C.naiveHeight}}\left(z\right)^{m}, \\
\exists\, u,\quad u \in \mathord{\text{C.phiSeriesRing}} \land \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, f\right) = \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.θ}}\right)^{m} \cdot u \land \left(\mathord{\text{f.Even}} \Longrightarrow \left(\exists\, P : \mathord{\text{Polynomial}}\left(\mathbb{C}\right),\quad \left(\forall\, i,\quad \left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.coeff}}\left(i\right)\right) \right\rVert \le 1\right) \land u = \mathord{\text{P.map}}\left(\mathord{\text{ιₚ}}\right).\mathord{\text{aeval}}\left(\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.translatedWp}}\right)\right) \land \left(\mathord{\text{Even}}\left(m\right) \Longrightarrow f\left(\mathord{\text{C.t}}\right) = \mathord{\text{P.coeff}}\left(\frac{m}{2}\right) \cdot \mathord{\text{C.σ}}\left(\mathord{\text{C.t}}\right)^{m}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma CMLattice.exists_eq_theta_pow_mul_of_norm_le {f m} (hf : f ∈ C.sections m) (hi :
  ∀ z, ‖ιₚ (f z)‖ ≤ C.naiveHeight z ^ m) : ∃ u ∈ C.phiSeriesRing, taylorVia ιₚ f =
  taylorVia ιₚ C.θ ^ m * u ∧ (f.Even → ∃ P : Polynomial ℂ, (∀ i, ‖ιₚ (P.coeff i)‖ ≤ 1) ∧ u = (P.map
  ιₚ).aeval (taylorVia ιₚ C.translatedWp) ∧ (Even m → f C.t = P.coeff (m / 2) * C.σ C.t ^ m))
```

## `congruencePart`

> The part of the power series f in the degrees congruent to r modulo m.

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 122)**

```lean
noncomputable def congruencePart m r (f : ℂ_[p]⟦X⟧) := PowerSeries.mk fun n ↦ ite (n ≡ r [MOD m])
    (f.coeff n) 0
```

## `congruencePart_eq_sum`

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{ℂ\_}}\left[d'\right]$ $\zeta$, parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(\zeta, m\right)$ $\mathord{\text{hζ}}$, parameter $r$, $f$, assuming $m$ is nonzero, $\mathord{\text{congruencePart}}\left(m, r, f\right)$ equals $\left(m : \mathord{\text{ℂ\_}}\left[d'\right]\right)^{-1} \cdot \left(\sum_{i \in \mathord{\text{range}}\left(m\right)} \left(\left(\zeta^{i}\right)^{-1}\right)^{r} \cdot \mathord{\text{rescale}}\left(\zeta^{i}, f\right)\right)$.

$$
\begin{gathered}
\forall\, m,\; \left[M : m\ne 0\right],\; \zeta : \mathord{\text{ℂ\_}}\left[d'\right],\; \mathord{\text{hζ}} : \mathord{\text{IsPrimitiveRoot}}\left(\zeta, m\right),\; r, f, \\
\mathord{\text{congruencePart}}\left(m, r, f\right) = \left(m : \mathord{\text{ℂ\_}}\left[d'\right]\right)^{-1} \cdot \left(\sum_{i \in \mathord{\text{range}}\left(m\right)} \left(\left(\zeta^{i}\right)^{-1}\right)^{r} \cdot \mathord{\text{rescale}}\left(\zeta^{i}, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma congruencePart_eq_sum {m} [M : NeZero m] {ζ : ℂ_[d']} (hζ : IsPrimitiveRoot ζ m) r f :
    congruencePart m r f = (m : ℂ_[d'])⁻¹ • ∑ i ∈ range m, (ζ ^ i)⁻¹ ^ r • rescale (ζ ^ i) f
```

## `eq_sum_pow_of_sub_pow_eq`

**Lemma**

For any parameter $R$, parameter of type $R$ $x$, $s$, parameter $e$, parameter $B$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{CharP}}\left(R, d'\right)$ is available and $s - s^{d'^{e}}$ equals $x$ (denoted by $h$), $s$ equals $\sum_{l \in \mathord{\text{range}}\left(B\right)} x^{d'^{e \cdot l}} + s^{d'^{e \cdot B}}$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{CharP}}\left(R, d'\right)\right],\; x, s : R,\; e,\; h : s - s^{d'^{e}} = x,\; B, \\
s = \sum_{l \in \mathord{\text{range}}\left(B\right)} x^{d'^{e \cdot l}} + s^{d'^{e \cdot B}}
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma eq_sum_pow_of_sub_pow_eq {R} [CommRing R] [CharP R d'] {x s : R} {e} (h : s - s ^ d' ^ e =
  x) B : s = ∑ l ∈ range B, x ^ d' ^ (e * l) + s ^ d' ^ (e * B)
```

## `CMLattice.rescale_translate_eq_theta_pow_mul`

> Let 0 ≠ δ ∈ 𝓞_K with δδ̄ = N and δy ∈ Λ. Then, read in ℂ_p, the series (U_yθ)(δ̄z) lies in
> θ^N·𝔬[[φ]].
> 
> Known result: Local heights and Tate's trick; integrality of CM theta functions and torsion
> translates.

**Lemma**

For any parameter $\delta$, $y$, $N$, parameter of type $\mathord{\text{C.IsIsogeny}}\left(\mathord{\text{C.1}}, \mathord{\text{conj}}\left(\delta\right), N\right)$ $h$, assuming $\delta$ does not equal $0$ (denoted by $\mathord{\text{h0}}$) and $\delta \cdot y$ belongs to $\mathord{\text{C.Λ}}$ (denoted by $\mathord{\text{hy}}$), There exists parameter $u$ such that $u$ belongs to $\mathord{\text{C.phiSeriesRing}}$ and $\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.twistedTranslate}}\left(1, y, \mathord{\text{C.θ}}\right)\right).\mathord{\text{rescale}}\left(\mathord{\text{ιₚ}}\left(\mathord{\text{conj}}\left(\delta\right)\right)\right)$ equals $\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.θ}}\right)^{N} \cdot u$.

$$
\begin{gathered}
\forall\, \delta, y, N,\; h : \mathord{\text{C.IsIsogeny}}\left(\mathord{\text{C.1}}, \mathord{\text{conj}}\left(\delta\right), N\right),\; \mathord{\text{h0}} : \delta \ne 0,\; \mathord{\text{hy}} : \delta \cdot y \in \mathord{\text{C.Λ}}, \\
\exists\, u,\quad u \in \mathord{\text{C.phiSeriesRing}} \land \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.twistedTranslate}}\left(1, y, \mathord{\text{C.θ}}\right)\right).\mathord{\text{rescale}}\left(\mathord{\text{ιₚ}}\left(\mathord{\text{conj}}\left(\delta\right)\right)\right) = \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.θ}}\right)^{N} \cdot u
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma CMLattice.rescale_translate_eq_theta_pow_mul {δ y N} (h : C.IsIsogeny C.1 (conj δ) N) (h0 :
  δ ≠ 0) (hy : δ * y ∈ C.Λ) : ∃ u ∈ C.phiSeriesRing, (taylorVia ιₚ (C.twistedTranslate 1 y
  C.θ)).rescale (ιₚ (conj δ)) = taylorVia ιₚ C.θ ^ N * u
```

## `CMLattice.rescale_translatedWpDeriv_mem`

> Let aΛ ⊂ Λ' for CM lattices of areas A, A', with aāA = NA', N a natural number. Then, read
> in ℂ_p, φ'(az) lies in 𝔬[[φ]] and θ'(az) lies in θ^N·𝔬[[φ]].

**Lemma**

For any parameter $C'$, $a$, $N$, parameter of type $\mathord{\text{C.IsIsogeny}}\left(\mathord{@}\mathord{\text{periodPair}}\left(d, C'\right), a, N\right)$ $h$, $\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C'.translatedWpDeriv}}\right).\mathord{\text{rescale}}\left(\mathord{\text{ιₚ}}\left(a\right)\right)$ belongs to $\mathord{\text{C.phiSeriesRing}}$ and (There exists parameter $v$ such that $v$ belongs to $\mathord{\text{C.phiSeriesRing}}$ and $\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C'.θ}}\right).\mathord{\text{rescale}}\left(\mathord{\text{ιₚ}}\left(a\right)\right)$ equals $\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.θ}}\right)^{N} \cdot v$).

$$
\begin{gathered}
\forall\, C', a, N,\; h : \mathord{\text{C.IsIsogeny}}\left(\mathord{@}\mathord{\text{periodPair}}\left(d, C'\right), a, N\right), \\
\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C'.translatedWpDeriv}}\right).\mathord{\text{rescale}}\left(\mathord{\text{ιₚ}}\left(a\right)\right) \in \mathord{\text{C.phiSeriesRing}} \land \left(\exists\, v,\quad v \in \mathord{\text{C.phiSeriesRing}} \land \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C'.θ}}\right).\mathord{\text{rescale}}\left(\mathord{\text{ιₚ}}\left(a\right)\right) = \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.θ}}\right)^{N} \cdot v\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma CMLattice.rescale_translatedWpDeriv_mem {C' a N} (h : C.IsIsogeny (@periodPair d C') a N) :
  (taylorVia ιₚ C'.translatedWpDeriv).rescale (ιₚ a) ∈ C.phiSeriesRing ∧
  ∃ v ∈ C.phiSeriesRing, (taylorVia ιₚ C'.θ).rescale (ιₚ a) = taylorVia ιₚ C.θ ^ N * v
```

## `CMLattice.norm_le_one_of_isogeny`

> If a complex number a satisfies aΛ ⊂ Λ' for the lattices of two CM data for d (a prime ≡ 7
> mod 8), then a is p-adically integral: |ι(a)|_p ≤ 1.

**Lemma**

For any parameter $C'$, $a$, assuming For any parameter $x$, if $x$ belongs to $\mathord{\text{C.Λ}}$, then $a \cdot x$ belongs to $\mathord{@}\Lambda\left(d, C'\right)$ (denoted by $h$), $\left\lVert \mathord{\text{ιₚ}}\left(a\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, C', a,\; h : \forall\, x,\quad x \in \mathord{\text{C.Λ}} \Longrightarrow a \cdot x \in \mathord{@}\Lambda\left(d, C'\right), \\
\left\lVert \mathord{\text{ιₚ}}\left(a\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma CMLattice.norm_le_one_of_isogeny {C' a} (h : ∀ x ∈ C.Λ, a * x ∈ @Λ d C') : ‖ιₚ a‖ ≤ 1
```

## Lean context

```lean
open CMLattice ComplexConjugate Finset IsAIC IsLocalRing MvPolynomial NormedField PeriodPair
  PowerSeries Submodule Valued.integer

variable {d d'} {C : CMLattice d} (σ : ℂ ≃+* ℂ) {C' : CMLattice d'}

variable [PrimeSevenModEight d] (C :
  CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] [Fact d'.Prime]

section

attribute [local simp] Algebra.smul_def Polynomial.aeval_eq_sum_range Polynomial.hom_eval₂ map_ofNat

end
```
