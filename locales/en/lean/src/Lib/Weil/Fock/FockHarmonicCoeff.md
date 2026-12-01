# Mathematical notes on `FockHarmonicCoeff.lean`

Source file `src/Lib/Weil/Fock/FockHarmonicCoeff.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
> result; see Lib.Weil.Fock.OscillatorPair).
> 
> This file: Functional bounded by its small-shift differences decays as any power of the shift. Fock
> inner product equals Fischer product; polynomials dense; intertwining relations for coefficients.
> Matrix coefficients of the oscillator representation between harmonic polynomials.

## `exists_enorm_le_mul_weightedNorm_of_sub`

> For each N some C gives ‖ℓ v‖ₑ ≤ C‖ℓ‖tᴺ·weightedNorm N v for all v in 𝓕, t ≥ 0 and bounded
> functionals ℓ such that, if t < 1, |ℓw| ≤ sup over ‖y‖ ≤ t of |ℓw − ℓ(ϱ(y)w)| for every w.

**Lemma**

For any parameter $N$, There exists parameter of type $\mathord{\text{NNReal}}$ $C$ such that For any parameter $t$, parameter of type $\mathord{@}\mathord{\text{fockSpace}}\left(\iota, \mathord{\text{\_}}, \varepsilon\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C}$ $\mathord{\text{ℓ}}$, parameter $v$, if $0$ is less than or equal to $t$ and (if $t$ is less than $1$, then For any parameter $v$, $B$, if (For any parameter $y$, if $\left\lVert y \right\rVert$ is less than or equal to $t$, then $\left\lVert \mathord{\text{ℓ}}\left(v\right) - \mathord{\text{ℓ}}\left(\mathord{\text{realHeisOp}}\left(y, v\right)\right) \right\rVert$ is less than or equal to $B$), then $\left\lVert \mathord{\text{ℓ}}\left(v\right) \right\rVert$ is less than or equal to $B$), then $\left\lVert \mathord{\text{ℓ}}\left(v\right) \right\rVert\left(\mathord{\text{ₑ}}\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(C \cdot \left\lVert \mathord{\text{ℓ}} \right\rVert \cdot t^{N}\right) \cdot \mathord{\text{weightedNorm}}\left(N, v\right)$.

$$
\begin{gathered}
\forall\, N, \\
\exists\, C : \mathord{\text{NNReal}},\quad \forall\, t,\;\mathord{\text{ℓ}} : \mathord{@}\mathord{\text{fockSpace}}\left(\iota, \mathord{\text{\_}}, \varepsilon\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\;v,\quad 0 \le t \Longrightarrow \left(t < 1 \Longrightarrow \left(\forall\, v, B,\quad \left(\forall\, y,\quad \left\lVert y \right\rVert \le t \Longrightarrow \left\lVert \mathord{\text{ℓ}}\left(v\right) - \mathord{\text{ℓ}}\left(\mathord{\text{realHeisOp}}\left(y, v\right)\right) \right\rVert \le B\right) \Longrightarrow \left\lVert \mathord{\text{ℓ}}\left(v\right) \right\rVert \le B\right)\right) \Longrightarrow \left\lVert \mathord{\text{ℓ}}\left(v\right) \right\rVert\left(\mathord{\text{ₑ}}\right) \le \mathord{\text{.ofReal}}\left(C \cdot \left\lVert \mathord{\text{ℓ}} \right\rVert \cdot t^{N}\right) \cdot \mathord{\text{weightedNorm}}\left(N, v\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma exists_enorm_le_mul_weightedNorm_of_sub N : ∃ C : NNReal, ∀ t (ℓ : @fockSpace ι _ ε →L[ℂ] ℂ)
  {v}, 0 ≤ t → (t < 1 → ∀ v B, (∀ y, ‖y‖ ≤ t → ‖ℓ v - ℓ (realHeisOp y v)‖ ≤ B) → ‖ℓ v‖ ≤
  B) → ‖ℓ v‖ₑ ≤ .ofReal (C * ‖ℓ‖ * t ^ N) * weightedNorm N v
```

## `realWeil_vacVector_zero`

**Lemma**

$\mathord{\text{realWeil}}\left(u, \mathord{\text{vacVector}}, 0\right)$ equals $\left(\mathord{\text{principalMinor}}\left(u, \left(\varepsilon\left(\mathord{\cdot}\right) = -1\right)\right)\right)^{-1}$.

$$
\mathord{\text{realWeil}}\left(u, \mathord{\text{vacVector}}, 0\right) = \left(\mathord{\text{principalMinor}}\left(u, \left(\varepsilon\left(\mathord{\cdot}\right) = -1\right)\right)\right)^{-1}
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma realWeil_vacVector_zero : realWeil u vacVector 0 = (principalMinor u (ε · =
  -1))⁻¹
```

## `fockMatrixCoeff`

> The matrix coefficient ⟨v_P, ω₀(u)v_Q⟩ on Fock space, conjugate-linear in P, for u in U(ε)
> and complex polynomials P, Q with Fock vectors v_P, v_Q (`polyVector`).

**Abbreviation**

define $\mathord{\text{fockMatrixCoeff}}$ as $\mathord{\text{realInner}}\left(P, \mathord{\text{realWeil}}\left(u, Q\right)\right)$.

$$
\mathord{\text{fockMatrixCoeff}} = \mathord{\text{realInner}}\left(P, \mathord{\text{realWeil}}\left(u, Q\right)\right)
$$

**Lean declaration (line 46)**

```lean
@[simp] noncomputable abbrev fockMatrixCoeff := realInner P (realWeil u Q)
```

## `fockMatrixCoeff_raiseOp_lowerOp`

**Lemma**

For any parameter $j$, $\mathord{\text{fockMatrixCoeff}}\left(u, Q, \mathord{\text{raiseOp}}\left(\varepsilon, j, P\right)\right)$ equals $\sum_{i} \mathord{\text{u.1}}\left(i, j\right) \cdot \varepsilon\left(i\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, \mathord{\text{lowerOp}}\left(\varepsilon, i, Q\right), P\right)$ and $\varepsilon\left(j\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, Q, \mathord{\text{lowerOp}}\left(\varepsilon, j, P\right)\right)$ equals $\sum_{i} \mathord{\text{conj}}\left(\mathord{\text{u.1}}\left(i, j\right)\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, \mathord{\text{raiseOp}}\left(\varepsilon, i, Q\right), P\right)$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{fockMatrixCoeff}}\left(u, Q, \mathord{\text{raiseOp}}\left(\varepsilon, j, P\right)\right) = \sum_{i} \mathord{\text{u.1}}\left(i, j\right) \cdot \varepsilon\left(i\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, \mathord{\text{lowerOp}}\left(\varepsilon, i, Q\right), P\right) \land \varepsilon\left(j\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, Q, \mathord{\text{lowerOp}}\left(\varepsilon, j, P\right)\right) = \sum_{i} \mathord{\text{conj}}\left(\mathord{\text{u.1}}\left(i, j\right)\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, \mathord{\text{raiseOp}}\left(\varepsilon, i, Q\right), P\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma fockMatrixCoeff_raiseOp_lowerOp j : fockMatrixCoeff u Q (raiseOp ε j P) = ∑ i,
  u.1 i j * ε i * fockMatrixCoeff u (lowerOp ε i Q) P ∧ ε j * fockMatrixCoeff u Q
  (lowerOp ε j P) = ∑ i, conj (u.1 i j) * fockMatrixCoeff u (raiseOp ε i Q) P
```

## `realInner_X_mul`

**Lemma**

For any parameter $i$, $\mathord{\text{realInner}}\left(\mathord{\text{polyVector}}\left(\varepsilon, X\left(i\right) \cdot P\right), Q\right)$ equals $\mathord{\text{realInner}}\left(\mathord{\text{polyVector}}\left(\varepsilon, P\right), \mathord{\text{pderiv}}\left(i, Q\right)\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{realInner}}\left(\mathord{\text{polyVector}}\left(\varepsilon, X\left(i\right) \cdot P\right), Q\right) = \mathord{\text{realInner}}\left(\mathord{\text{polyVector}}\left(\varepsilon, P\right), \mathord{\text{pderiv}}\left(i, Q\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma realInner_X_mul i : realInner (polyVector ε (X i * P)) Q =
  realInner (polyVector ε P) (pderiv i Q)
```

## `realInner_polyVector`

> For polynomials P, Q, the inner product ⟨v_P, v_Q⟩ equals (P̄(∂)Q)(0), where P̄ has the
> complex conjugate coefficients of P.

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{ℤˣ}}$ $\varepsilon$, parameter of type $\mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)$ $P$, assuming $\iota$ is a finite type, For any parameter $Q$, $\mathord{\text{realInner}}\left(P, \mathord{\text{polyVector}}\left(\varepsilon, Q\right)\right)$ equals $\mathord{\text{fockPairing}}\left(\mathbb{C}, \mathord{\text{map}}\left(\mathord{\text{conj}}, P\right), Q\right)$.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \varepsilon : \iota \to \mathord{\text{ℤˣ}},\; P : \mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right), \\
\forall\, Q, \\
\mathord{\text{realInner}}\left(P, \mathord{\text{polyVector}}\left(\varepsilon, Q\right)\right) = \mathord{\text{fockPairing}}\left(\mathbb{C}, \mathord{\text{map}}\left(\mathord{\text{conj}}, P\right), Q\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma realInner_polyVector {ι} [Fintype ι] {ε : ι → ℤˣ} (P : MvPolynomial ι ℂ) :
    ∀ Q, realInner P (polyVector ε Q) = fockPairing ℂ (map conj P) Q
```

## `denseRange_polyVector`

> The vectors v_P = P(ζ)·exp(−|x|²/2), P a complex polynomial, are dense in the Fock space 𝓕.

**Lemma**

$\mathord{\text{DenseRange}}\left(\mathord{\text{polyVector}}\left(\varepsilon\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\mathord{\text{polyVector}}\left(\varepsilon\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma denseRange_polyVector : DenseRange (polyVector ε)
```

## `complexLinearPart`

> For u in U(diag ε) with positive block a and negative block d, the block diagonal matrix
> with blocks a and the entrywise conjugate of d.

**Definition**

define $\mathord{\text{complexLinearPart}}$ as $\mathord{\text{posProj}}\left(\varepsilon\right) \cdot u \cdot \mathord{\text{posProj}}\left(\varepsilon\right) + \mathord{\text{posProj}}\left(-\varepsilon\right) \cdot \mathord{\text{u.1.1}}\left(\mathord{\text{ᴴᵀ}}\right) \cdot \mathord{\text{posProj}}\left(-\varepsilon\right)$.

$$
\mathord{\text{complexLinearPart}} = \mathord{\text{posProj}}\left(\varepsilon\right) \cdot u \cdot \mathord{\text{posProj}}\left(\varepsilon\right) + \mathord{\text{posProj}}\left(-\varepsilon\right) \cdot \mathord{\text{u.1.1}}\left(\mathord{\text{ᴴᵀ}}\right) \cdot \mathord{\text{posProj}}\left(-\varepsilon\right)
$$

**Lean declaration (line 80)**

```lean
noncomputable def complexLinearPart :=
  posProj ε * u * posProj ε + posProj (-ε) * u.1.1ᴴᵀ * posProj (-ε)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Invertible}}\left(\mathord{\text{complexLinearPart}}\left(u\right)\right)$.

$$
\mathord{\text{Invertible}}\left(\mathord{\text{complexLinearPart}}\left(u\right)\right)
$$

**Lean declaration (line 86)**

```lean
noncomputable instance : Invertible (complexLinearPart u)
```

## `harmonic_induction`

**Lemma**

For any parameter of type $\mathord{\text{Rel}}\left(\iota, \iota\right)$ $r$, parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)\right)$ $S$, parameter $P$, assuming $1$ belongs to $S$ (denoted by $\mathord{\text{h1}}$) and For any parameter $j$, For any parameter $P$, if $P$ belongs to $S$ and (For any parameter $i$, if $r\left(i, j\right)$ holds, then $\mathord{\text{pderiv}}\left(i, P\right)$ equals $0$), then $X\left(j\right) \cdot P$ belongs to $S$ (denoted by $h$) and For any parameter $i$, $j$, if $r\left(i, j\right)$ holds, then $\mathord{\text{pderiv}}\left(i, \mathord{\text{pderiv}}\left(j, P\right)\right)$ equals $0$ (denoted by $\mathord{\text{hP}}$), $P$ belongs to $S$.

$$
\begin{gathered}
\forall\, r : \mathord{\text{Rel}}\left(\iota, \iota\right),\; S : \mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)\right),\; \mathord{\text{h1}} : 1 \in S,\; h : \forall\, j,\quad \forall\, P,\quad P \in S \Longrightarrow \left(\forall\, i,\quad r\left(i, j\right) \Longrightarrow \mathord{\text{pderiv}}\left(i, P\right) = 0\right) \Longrightarrow X\left(j\right) \cdot P \in S,\; P,\; \mathord{\text{hP}} : \forall\, i, j,\quad r\left(i, j\right) \Longrightarrow \mathord{\text{pderiv}}\left(i, \mathord{\text{pderiv}}\left(j, P\right)\right) = 0, \\
P \in S
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma harmonic_induction {r : Rel ι ι} (S : Submodule ℂ (MvPolynomial ι ℂ)) (h1 : 1 ∈ S)
    (h : ∀ j, ∀ P ∈ S, (∀ i, r i j → pderiv i P = 0) → X j * P ∈ S) P (hP : ∀ i j, r i j → pderiv
    i (pderiv j P) = 0) : P ∈ S
```

## `fockMatrixCoeff_X_mul`

> Let u in U(ε) be block diagonal for labels d, A = (`complexLinearPart` u)⁻¹. If ∂_iQ = 0 for
> all i with d_i = d_j, ε_i ≠ ε_j, then ⟨v_{X_jQ}, ω₀(u)v_P⟩ = ∑_i conj(A_ij) ⟨v_Q,
> ω₀(u)v_{∂_iP}⟩.

**Lemma**

For any parameter of type $\iota \to \kappa$ $d$, parameter $P$, parameter $Q$, $j$, assuming For any parameter $i$, $j$, if $d\left(i\right)$ does not equal $d\left(j\right)$, then $\mathord{\text{u.1}}\left(i, j\right)$ equals $0$ (denoted by $\mathord{\text{hd}}$) and For any parameter $i$, if ($d\left(i\right)$ equals $d\left(j\right)$ and $\varepsilon\left(i\right)$ does not equal $\varepsilon\left(j\right)$), then $\mathord{\text{pderiv}}\left(i, Q\right)$ equals $0$ (denoted by $h$), $\mathord{\text{fockMatrixCoeff}}\left(u, X\left(j\right) \cdot Q, P\right)$ equals $\sum_{i} \mathord{\text{complexLinearPart}}\left(u, \mathord{\text{ᴴ}}^{-1}, j, i\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, Q, \mathord{\text{pderiv}}\left(i, P\right)\right)$.

$$
\begin{gathered}
\forall\, d : \iota \to \kappa,\; \mathord{\text{hd}} : \forall\, i, j,\quad d\left(i\right) \ne d\left(j\right) \Longrightarrow \mathord{\text{u.1}}\left(i, j\right) = 0,\; P,\; Q, j,\; h : \forall\, i,\quad d\left(i\right) = d\left(j\right) \land \varepsilon\left(i\right) \ne \varepsilon\left(j\right) \Longrightarrow \mathord{\text{pderiv}}\left(i, Q\right) = 0, \\
\mathord{\text{fockMatrixCoeff}}\left(u, X\left(j\right) \cdot Q, P\right) = \sum_{i} \mathord{\text{complexLinearPart}}\left(u, \mathord{\text{ᴴ}}^{-1}, j, i\right) \cdot \mathord{\text{fockMatrixCoeff}}\left(u, Q, \mathord{\text{pderiv}}\left(i, P\right)\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma fockMatrixCoeff_X_mul {d : ι → κ} (hd : ∀ i j, d i ≠ d j → u.1 i j = 0) P {Q j}
    (h : ∀ i, d i = d j ∧ ε i ≠ ε j → pderiv i Q = 0) : fockMatrixCoeff u (X j * Q) P = ∑ i,
  (complexLinearPart u)ᴴ⁻¹ j i * fockMatrixCoeff u Q (pderiv i P)
```

## `fockMatrixCoeff_eq_realInner`

> Let u in U(ε) be block diagonal for labels d, and ∂_i∂_j kill P, Q whenever d_i = d_j, ε_i ≠
> ε_j. Then ⟨v_Q, ω₀(u)v_P⟩ = (det u₋)⁻¹⟨v_Q′, v_P⟩, u₋ the negative block, Q′ = Q under X_j ↦
> ∑_i A_ij X_i, A = (`complexLinearPart` u)⁻¹.
> 
> Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 121)**

```lean
lemma fockMatrixCoeff_eq_realInner {κ} {d : ι → κ} (hd : ∀ i j, d i ≠ d j → u.1 i j = 0)
    : let K := {P | ∀ i j, d i = d j ∧ ε i ≠ ε j → pderiv i (pderiv j P) = 0}
  ∀ Q ∈ K, ∀ P ∈ K, fockMatrixCoeff u Q P = (principalMinor u (ε · = -1))⁻¹ * realInner
    (polyVector ε (linSubst (complexLinearPart u)⁻¹ Q)) P := by
  refine harmonic_induction ⟨⟨⟨{Q | _}, ?_⟩, ?_⟩, ?_⟩ (harmonic_induction ⟨⟨⟨{P | _}, ?_⟩, ?_⟩, ?_⟩
    ?_ fun _ _ _ h ↦ star_inj.1 (by simpa [conj_modelInner, -polyVector_one, rep_apply_apply] using
    (modelInner_weilRep (realAction ε) u ..).trans (fockMatrixCoeff_X_mul u⁻¹ (by
    simp [↓U.coe_inv IsHermInvolution.mul_self, signMatrix]; tauto) 1 h))) ?_ <;> simp_all
    [fockMatrixCoeff_X_mul u hd, ↓← conjTranspose_nonsing_inv] <;> clear * - <;>
    grind [_root_.pderiv_comm]
```

## Lean context

```lean
open Complex ComplexConjugate Finset Matrix MvPolynomial Sgn Heisenberg.IsVacuum

variable {ι} [Fintype ι] {ε : ι → _} (u : USign ε) (P Q : MvPolynomial ι ℂ) {κ : Sort*}

attribute [local simp] mul_sum sum_mul C_eq_smul_one coeff_homogeneousComponent coeff_pderiv
  complexLinearPart realInner_X_mul linSubst neg_eq_iff_eq_neg raiseOp lowerOp posProj realVac

attribute [local instance] Prop.linearOrder in

variable {ι : Type} [Fintype ι] {ε : ι → _} (u : USign ε)
```
