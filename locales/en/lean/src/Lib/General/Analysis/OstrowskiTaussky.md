# Mathematical notes on `OstrowskiTaussky.lean`

Source file `src/Lib/General/Analysis/OstrowskiTaussky.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of real and complex analysis (textbook or folklore).
> 
> This file: Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient. Schur polynomials in
> polynomial coefficients; bialternant formula with the Vandermonde determinant. Tube lemma for a
> jointly continuous map over a compact set. Strong integral of a family of bounded operators; small
> calculus helpers. Ostrowski-Taussky determinant inequality; operator norm versus matrix entries.

## `le_totient_mul_log`

**Lemma**

For any parameter $n$, assuming $0$ is less than $n$ (denoted by $h$), $n$ is less than or equal to $\varphi\left(n\right) \cdot \left(2 \cdot \mathord{\text{Real.log}}\left(n\right) + 1\right)$.

$$
\begin{gathered}
\forall\, n,\; h : 0 < n, \\
n \le \varphi\left(n\right) \cdot \left(2 \cdot \mathord{\text{Real.log}}\left(n\right) + 1\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma le_totient_mul_log {n} (h : 0 < n) : n ≤ φ n * (2 * Real.log n + 1)
```

## `genericSchur`

> For l in ℕ^a, the determinant of the coefficients of the X^(l j) modulo the generic monic
> polynomial of degree a: an integer polynomial in the generic coefficients.

**Definition**

define $\mathord{\text{genericSchur}}$ as $\mathord{\text{of}}\left(k, j \mapsto \left(X^{l\left(j\right)} \bmod \mathord{\text{ₘ}}\left(\mathord{\text{freeMonic}}, \mathbb{Z}, a\right)\right).\mathord{\text{coeff}}\left(\mathord{\text{k.1}}\right)\right).\mathord{\text{det}}$.

$$
\mathord{\text{genericSchur}} = \mathord{\text{of}}\left(k, j \mapsto \left(X^{l\left(j\right)} \bmod \mathord{\text{ₘ}}\left(\mathord{\text{freeMonic}}, \mathbb{Z}, a\right)\right).\mathord{\text{coeff}}\left(\mathord{\text{k.1}}\right)\right).\mathord{\text{det}}
$$

**Lean declaration (line 26)**

```lean
noncomputable def genericSchur := (of fun k j ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.1).det
```

## `rootCoeffEval`

> The ring homomorphism from integer polynomials in a variables to R sending the i-th variable
> to the coefficient of X^i in ∏ (X − r), r running over the multiset s.

**Definition**

define $\mathord{\text{rootCoeffEval}}$ as $\mathord{\text{MvPolynomial.aeval}}\left(\left(R := \mathbb{Z}\right), i : \mathord{\text{Fin}}\left(a\right) \mapsto \left(\mathord{\text{s.map}}\left(\left(X - C\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{prod.coeff}}\left(i\right)\right)$.

$$
\mathord{\text{rootCoeffEval}} = \mathord{\text{MvPolynomial.aeval}}\left(\left(R := \mathbb{Z}\right), i : \mathord{\text{Fin}}\left(a\right) \mapsto \left(\mathord{\text{s.map}}\left(\left(X - C\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{prod.coeff}}\left(i\right)\right)
$$

**Lean declaration (line 30)**

```lean
noncomputable def rootCoeffEval := MvPolynomial.aeval (R := ℤ) fun i : Fin a ↦
  (s.map (X - C ·)).prod.coeff i
```

## `rootCoeffEval_map`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $f$, parameter $q$, $\mathord{@}\mathord{\text{rootCoeffEval}}\left(a, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{s.map}}\left(f\right), q\right)$ equals $f\left(\mathord{\text{rootCoeffEval}}\left(s, q\right)\right)$.

$$
\begin{gathered}
\forall\, f : R \mathbin{\text{→+*}} S,\; q, \\
\mathord{@}\mathord{\text{rootCoeffEval}}\left(a, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{s.map}}\left(f\right), q\right) = f\left(\mathord{\text{rootCoeffEval}}\left(s, q\right)\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma rootCoeffEval_map (f : R →+* S) q : @rootCoeffEval a _ _ (s.map f) q = f (rootCoeffEval s
  q)
```

## `rootCoeffEval_genericSchur_mul_det`

**Lemma**

assuming an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available, $\mathord{\text{rootCoeffEval}}\left(\mathord{\text{univ.1.map}}\left(r\right), \mathord{\text{genericSchur}}\left(l\right)\right) \cdot \mathord{\text{vandermonde}}\left(r\right).\mathord{\text{det}}$ equals $\left(\mathord{\text{of}}\left(\left(r\left(\mathord{\cdot}\right)^{l\left(\mathord{\cdot}\right)}\right)\right)\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(R\right)\right], \\
\mathord{\text{rootCoeffEval}}\left(\mathord{\text{univ.1.map}}\left(r\right), \mathord{\text{genericSchur}}\left(l\right)\right) \cdot \mathord{\text{vandermonde}}\left(r\right).\mathord{\text{det}} = \left(\mathord{\text{of}}\left(\left(r\left(\mathord{\cdot}\right)^{l\left(\mathord{\cdot}\right)}\right)\right)\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma rootCoeffEval_genericSchur_mul_det [IsDomain R] :
  rootCoeffEval (univ.1.map r) (genericSchur l) * (vandermonde r).det = (of (r · ^ l ·)).det
```

## `Subgroup.IsOpen`

> The subgroup U of G is an open subset of G.

**Abbreviation**

Given parameter $G$, $G$ is a group, an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available, parameter of type $\mathord{\text{Subgroup}}\left(G\right)$ $U$, define $\mathord{\text{Subgroup.IsOpen}}\left(G, U\right)$ as $\mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, U\right)$.

$$
\mathord{\text{Subgroup.IsOpen}}\left(G, U\right) = \mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, U\right)
$$

**Lean declaration (line 45)**

```lean
@[to_additive] protected abbrev Subgroup.IsOpen {G} [Group G] [TopologicalSpace G]
  (U : Subgroup G) := @IsOpen G _ U
```

## `IsCompact.eventually_forall_mem`

> Tube lemma for a jointly continuous f: if W is a neighbourhood of f(x₀, y) for each y in a
> compact set K, then f(x, y) ∈ W for all y in K and all x near x₀.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 50)**

```lean
lemma IsCompact.eventually_forall_mem {X Y Z} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {K x₀} (hK : IsCompact K) (f : X → Y → Z) W (h : ∀ y ∈ K, W ∈ nhds (f x₀ y))
    (hf : Continuous f.uncurry := by fun_prop) : ∀ᶠ x in nhds x₀, ∀ y ∈ K, f x y ∈ W :=
  hK.eventually_forall_of_forall_eventually (hf.continuousAt <| h · ·)
```

## `Ideal.mk_span_eq_iff_dvd_sub`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 55)**

```lean
lemma Ideal.mk_span_eq_iff_dvd_sub {R} [CommRing R] {a x y : R} :
    Quotient.mk (span {a}) x = Quotient.mk _ y ↔ a ∣ x - y := Quotient.eq.trans mem_span_singleton
```

## `strongIntegral`

> The strong integral of a family F of bounded operators: the bounded operator x ↦ ∫ F(y)x
> dμ(y) if this map is one, an unspecified operator otherwise.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 63)**

```lean
noncomputable def strongIntegral : X →L[ℂ] Z := invFun (⇑) (∫ y, F y · ∂μ)
```

## `rep_apply_apply`

> For a monoid homomorphism ρ from G to the bounded operators on X, ρ(g)(ρ(h)v) = ρ(gh)v.

**Lemma**

For any parameter $G$, parameter of type $G \mathbin{\text{→*}} X \mathbin{\text{→L}_{\mathbb{C}}} X$ $\rho$, parameter $g$, $h$, $v$, assuming $G$ is a monoid, $\rho\left(g, \rho\left(h, v\right)\right)$ equals $\rho\left(g \cdot h, v\right)$.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{Monoid}}\left(G\right)\right],\; \rho : G \mathbin{\text{→*}} X \mathbin{\text{→L}_{\mathbb{C}}} X,\; g, h, v, \\
\rho\left(g, \rho\left(h, v\right)\right) = \rho\left(g \cdot h, v\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma rep_apply_apply {G} [Monoid G] (ρ : G →* X →L[ℂ] X) g h v : ρ g (ρ h v) =
  ρ (g * h) v
```

## `HasDerivAt.map_clm`

**Lemma**

For any parameter $f$, $f'$, real number $t$, parameter of type $\mathord{\text{HasDerivAt}}\left(f, f', t\right)$ $h$, parameter of type $X \mathbin{\text{→L}_{\mathbb{C}}} Z$ $L$, $\mathord{\text{HasDerivAt}}\left(\left(L \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right), L\left(f'\right), t\right)$ holds.

$$
\begin{gathered}
\forall\, f, f',\; t\in \mathbb{R},\; h : \mathord{\text{HasDerivAt}}\left(f, f', t\right),\; L : X \mathbin{\text{→L}_{\mathbb{C}}} Z, \\
\mathord{\text{HasDerivAt}}\left(\left(L \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right), L\left(f'\right), t\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma HasDerivAt.map_clm {f f'} {t : ℝ} (h : HasDerivAt f f' t) (L : X →L[ℂ] Z) :
    HasDerivAt (L <| f ·) (L f') t
```

## `strongIntegral_apply`

> For Banach spaces X, Z and a family F of bounded operators with y ↦ F(y)x integrable for
> every x, the strong integral of F sends x to the integral of F(y)x.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 74)**

```lean
lemma strongIntegral_apply [CompleteSpace X] [CompleteSpace Z] (h : ∀ x, Integrable (F · x) μ) x :
    strongIntegral μ F x = ∫ y, F y x ∂μ := congrFun (invFun_eq ⟨_ ∘L .ofSeqClosedGraph (g :=
  ⟨⟨(h · |>.toL1), by aesop⟩, by aesop⟩) fun _ x _ hu hg ↦ have ⟨_, a, b⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hg).congr_left fun _ ↦ (h _).coeFn_toL1).exists_seq_tendsto_ae'
  Lp.ext (.symm ((h x).coeFn_toL1.trans (b.mono fun y ↦ tendsto_nhds_unique
  ((F y).2.seqContinuous (hu.comp a))))), by simp [integral, *, L1.integral_eq' ℂ]; rfl⟩) x
```

## `l2_opNorm_single`

**Lemma**

For any parameter of type $m$ $i$, parameter of type $n$ $j$, complex number $c$, $\left\lVert \mathord{\text{single}}\left(i, j, c\right) \right\rVert$ equals $\left\lVert c \right\rVert$.

$$
\begin{gathered}
\forall\, i : m,\; j : n,\; c\in \mathbb{C}, \\
\left\lVert \mathord{\text{single}}\left(i, j, c\right) \right\rVert = \left\lVert c \right\rVert
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma l2_opNorm_single {i : m} {j : n} {c : ℂ} : ‖single i j c‖ = ‖c‖
```

## `l2_opNorm_le_of_apply`

**Lemma**

For any parameter $M$, assuming For any parameter $i$, $j$, $\left\lVert A\left(i, j\right) \right\rVert$ is less than or equal to $M$ (denoted by $h$), $\left\lVert A \right\rVert$ is less than or equal to $\mathord{\text{Fintype.card}}\left(m\right) \cdot \mathord{\text{Fintype.card}}\left(n\right) \cdot M$.

$$
\begin{gathered}
\forall\, M,\; h : \forall\, i, j,\quad \left\lVert A\left(i, j\right) \right\rVert \le M, \\
\left\lVert A \right\rVert \le \mathord{\text{Fintype.card}}\left(m\right) \cdot \mathord{\text{Fintype.card}}\left(n\right) \cdot M
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma l2_opNorm_le_of_apply {M} (h : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤
  Fintype.card m * Fintype.card n * M
```

## `norm_apply_le_l2_opNorm`

**Lemma**

For any parameter $i$, $j$, $\left\lVert A\left(i, j\right) \right\rVert$ is less than or equal to $\left\lVert A \right\rVert$.

$$
\begin{gathered}
\forall\, i, j, \\
\left\lVert A\left(i, j\right) \right\rVert \le \left\lVert A \right\rVert
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma norm_apply_le_l2_opNorm i j : ‖A i j‖ ≤ ‖A‖
```

## `ostrowski_taussky`

> Ostrowski–Taussky inequality: if H is a positive semidefinite complex n × n matrix and
> Θ + Θ* − H is positive semidefinite, then |det H| ≤ 2^n |det Θ|.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $\Theta$, $H$, parameter of type $\mathord{\text{H.PosSemidef}}$ $\mathord{\text{hH}}$, parameter of type $\left(\Theta + \mathord{\text{Θᴴ}} - H\right).\mathord{\text{PosSemidef}}$ $h$, $\left\lVert \mathord{\text{H.det}} \right\rVert$ is less than or equal to $2^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \left\lVert \mathord{\text{Θ.det}} \right\rVert$.

$$
\begin{gathered}
\forall\, \Theta, H : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right),\; \mathord{\text{hH}} : \mathord{\text{H.PosSemidef}},\; h : \left(\Theta + \mathord{\text{Θᴴ}} - H\right).\mathord{\text{PosSemidef}}, \\
\left\lVert \mathord{\text{H.det}} \right\rVert \le 2^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \left\lVert \mathord{\text{Θ.det}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ Fintype.card n * ‖Θ.det‖
```

## Lean context

```lean
open Finset Real Nat Prime Matrix Polynomial Fin Lagrange MeasureTheory Function

variable {a} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S] (r : Fin a → R)
  (s : Multiset R)

variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (μ : Measure Y) (F : Y → X →L[ℂ] Z)

open Norms.L2Operator ComplexOrder Fintype

variable {m n} [Fintype m] [Fintype n] {A : Matrix m n ℂ}
```
