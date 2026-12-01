# Mathematical notes on `TightFrameExists.lean`

Source file `src/New/Curve/TightFrameExists.lean`

Declarations identified: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).
> 
> This file: For each prime p, tight frames of every large length with a vector v such that every
> s₁·conj τ(v) is a p-adic unit, s₁ = `Parameters.periodFactor`.

## `Parameters.coe_trace_eq_sum`

**Lemma**

For any parameter $z$, $\mathord{\text{Algebra.trace}}\left(\mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right), z\right)$ equals $\sum_{\tau} \Phi\left(\tau, z\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{Algebra.trace}}\left(\mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right), z\right) = \sum_{\tau} \Phi\left(\tau, z\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma Parameters.coe_trace_eq_sum z : Algebra.trace P.K (P.E s) z = ∑ τ, Φ τ z
```

## `Parameters.herm_mem_quadInt`

**Lemma**

For any parameter $y$, parameter $x$, assuming $\mathord{\text{finiteImage}}\left(\mathord{\text{id}}, x\right)$ belongs to $\mathord{\text{Ô}}\left(\mathord{\text{P.E}}\left(s\right)\right)$ (denoted by $h$) and $\mathord{\text{finiteImage}}\left(\mathord{\text{id}}, y\right)$ belongs to $\mathord{\text{Ô}}\left(\mathord{\text{\_}}\right)$ (denoted by $k$), $\sum_{\tau} \Phi\left(\tau, x\right) \cdot \mathord{\text{conj}}\left(\Phi\left(\tau, y\right)\right)$ belongs to $\mathord{\text{quadInt}}\left(\mathord{\text{P.d}}\right)$.

$$
\begin{gathered}
\forall\, y,\; x,\; h : \mathord{\text{finiteImage}}\left(\mathord{\text{id}}, x\right) \in \mathord{\text{Ô}}\left(\mathord{\text{P.E}}\left(s\right)\right),\; k : \mathord{\text{finiteImage}}\left(\mathord{\text{id}}, y\right) \in \mathord{\text{Ô}}\left(\mathord{\text{\_}}\right), \\
\sum_{\tau} \Phi\left(\tau, x\right) \cdot \mathord{\text{conj}}\left(\Phi\left(\tau, y\right)\right) \in \mathord{\text{quadInt}}\left(\mathord{\text{P.d}}\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma Parameters.herm_mem_quadInt {y} x (h : finiteImage id x ∈ Ô (P.E s)) (k :
  finiteImage id y ∈ Ô _) : ∑ τ, Φ τ x * conj (Φ τ y) ∈ quadInt P.d
```

## `Parameters.adeleExtension_alpha`

> For φ : E → ℂ_p, the component of the idele α at the place induced by φ, read through φ, is
> 1/φ(P′(ζ)) (P the N₁-th cyclotomic polynomial) if that place divides (1 + √−d)/2, and 1
> otherwise.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[p\right]$ $\varphi$, $\mathord{\text{adeleExtension}}\left(\varphi, \mathord{\text{P.α}}\left(s\right).1\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{P.c₀InE}}\left(s\right) \in \mathord{\text{placeOfEmb}}\left(\varphi\right).1, \varphi\left(\mathord{\text{P.relDifferentGen}}\left(s\right)\right)^{-1}, 1\right)$.

$$
\begin{gathered}
\forall\, \varphi : \mathord{\text{\_}} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[p\right], \\
\mathord{\text{adeleExtension}}\left(\varphi, \mathord{\text{P.α}}\left(s\right).1\right) = \mathord{\text{ite}}\left(\mathord{\text{P.c₀InE}}\left(s\right) \in \mathord{\text{placeOfEmb}}\left(\varphi\right).1, \varphi\left(\mathord{\text{P.relDifferentGen}}\left(s\right)\right)^{-1}, 1\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
@[local simp] lemma Parameters.adeleExtension_alpha (φ : _ →+* ℂ_[p]) : adeleExtension φ (P.α s).1 =
  ite (P.c₀InE s ∈ (placeOfEmb φ).1)
  (φ (P.relDifferentGen s))⁻¹ 1
```

## `Parameters.norm_iota_periodFactor`

> For every ring map ι : ℂ → ℂ_p and every place τ, |ι(s₁)|, s₁ = `Parameters.periodFactor`,
> is the inverse of the absolute
> value of the component of the idele α along the embedding x ↦ ι(τ(x̄)) of E into ℂ_p.

**Lemma**

For any parameter $\tau$, $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right)\right) \right\rVert$ equals $\left\lVert \mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right), \mathord{\text{P.α}}\left(s\right).1\right) \right\rVert^{-1}$.

$$
\begin{gathered}
\forall\, \tau, \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right)\right) \right\rVert = \left\lVert \mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right), \mathord{\text{P.α}}\left(s\right).1\right) \right\rVert^{-1}
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma Parameters.norm_iota_periodFactor τ : ‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension
  (weightEmbedding ιₚ τ) (P.α s).1‖⁻¹
```

## `Parameters.norm_periodFactor_mul_conj_le_one`

**Lemma**

For any parameter $y$, parameter $\tau$, assuming $\mathord{\text{finiteImage}}\left(\mathord{\text{id}}, y\right)$ belongs to $\mathord{\text{Ô}}\left(\mathord{\text{P.E}}\left(s\right)\right)$ (denoted by $h$), $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right) \cdot \mathord{\text{conj}}\left(\Phi\left(\tau, y\right)\right)\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, y,\; h : \mathord{\text{finiteImage}}\left(\mathord{\text{id}}, y\right) \in \mathord{\text{Ô}}\left(\mathord{\text{P.E}}\left(s\right)\right),\; \tau, \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right) \cdot \mathord{\text{conj}}\left(\Phi\left(\tau, y\right)\right)\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma Parameters.norm_periodFactor_mul_conj_le_one {y} (h :
  finiteImage id y ∈ Ô (P.E s)) τ : ‖ιₚ (P.periodFactor s * conj (Φ τ y))‖ ≤ 1
```

## `Parameters.norm_iota_periodFactor_eq_one`

**Lemma**

assuming it is not the case that $p$ divides $\mathord{\text{P.N₁}}\left(s\right)$ (denoted by $h$), $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right)\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, h : \neg p \mid \mathord{\text{P.N₁}}\left(s\right), \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right)\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma Parameters.norm_iota_periodFactor_eq_one (h : ¬p ∣ P.N₁ s) : ‖ιₚ
  (P.periodFactor s)‖ = 1
```

## `Parameters.isTightFrame_zeta_pow`

> The powers ζ^i, 0 ≤ i < N₁, of the primitive N₁-th root of unity ζ in E, each taken k times,
> form a tight frame of length kN₁ in the sense of `IsTightFrame`.

**Lemma**

For any parameter $k$, $\mathord{\text{IsTightFrame}}\left(i : \mathord{\text{Fin}}\left(\mathord{\text{N₁}}\left(P, s\right)\right) \mapsto \mathord{\text{P.ζ}}\left(s\right)^{\mathord{\text{i.1}}}, \mathord{\text{\_}} \mapsto k, k \cdot \mathord{\text{P.N₁}}\left(s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{IsTightFrame}}\left(i : \mathord{\text{Fin}}\left(\mathord{\text{N₁}}\left(P, s\right)\right) \mapsto \mathord{\text{P.ζ}}\left(s\right)^{\mathord{\text{i.1}}}, \mathord{\text{\_}} \mapsto k, k \cdot \mathord{\text{P.N₁}}\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma Parameters.isTightFrame_zeta_pow k :
  IsTightFrame (fun i : Fin (N₁ P s) ↦ P.ζ s ^ i.1) (fun _ ↦ k) (k * P.N₁ s)
```

## `Parameters.exists_cyclotomic_different_factor`

> Let ζ be a primitive N-th root of unity in a domain R of characteristic 0, l a prime factor
> of N = lr. Some M ≤ N, divisible by every prime factor of N but l, and some V dividing M in
> R have Φ_N′(ζ)(ζ^r − 1)M = NV.

**Lemma**

For any parameter $R$, $N$, parameter $\zeta$, parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(\zeta, N\right)$ $\mathord{\text{hζ}}$, parameter of type $\mathord{\text{N.primeFactors}}$ $l$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(R\right)$ is available, There exists parameter $r$ such that There exists parameter $M$ such that $M$ is less than or equal to $N$ and ($N$ equals $l \cdot r$ and ((For any parameter $p$, if $p$ belongs to $\mathord{\text{N.primeFactors}}$, then $p$ divides $M$ if and only if $p$ does not equal $l$) and (There exists parameter $V$ such that $V$ divides $\uparrow M$ and $\mathord{\text{cyclotomic}}\left(N, R\right).\mathord{\text{derivative.eval}}\left(\zeta\right) \cdot \left(\zeta^{r} - 1\right) \cdot M$ equals $N \cdot V$))).

$$
\begin{gathered}
\forall\, R, N,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; \left[\mathord{\text{CharZero}}\left(R\right)\right],\; \zeta,\; \mathord{\text{hζ}} : \mathord{\text{IsPrimitiveRoot}}\left(\zeta, N\right),\; l : \mathord{\text{N.primeFactors}}, \\
\exists\, r,\quad \exists\, M,\quad M \le N \land N = l \cdot r \land \left(\forall\, p,\quad p \in \mathord{\text{N.primeFactors}} \Longrightarrow \left(p \mid M \iff p \ne l\right)\right) \land \left(\exists\, V,\quad V \mid \uparrow M \land \mathord{\text{cyclotomic}}\left(N, R\right).\mathord{\text{derivative.eval}}\left(\zeta\right) \cdot \left(\zeta^{r} - 1\right) \cdot M = N \cdot V\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma Parameters.exists_cyclotomic_different_factor {R N} [CommRing R] [IsDomain R] [CharZero R] {ζ}
  (hζ : IsPrimitiveRoot ζ N) (l : N.primeFactors) : ∃ r, ∃ M ≤ N, N = l * r ∧ (∀ p ∈ N.primeFactors,
  p ∣ M ↔ p ≠ l) ∧ ∃ V, V ∣ ↑M ∧ (cyclotomic N R).derivative.eval ζ * (ζ ^ r - 1) * M = N * V
```

## `Parameters.exists_isTightFrame`

> Tight frames: for m ≥ (dN₁)⁶(R + 1) and ι: ℂ → ℂ_p there is a finite tight frame (v_i) of length
> m with multiplicities c_i ≥ R (`IsTightFrame`) in which, for some i, ι(s₁·conj τ(v_i)) is a p-adic
> unit at every place τ; s₁ = `Parameters.periodFactor`.

**Lemma**

For any parameter $m$, $R$, assuming $\left(\mathord{\text{P.d}} \cdot \mathord{\text{P.N₁}}\left(s\right)\right)^{6} \cdot \left(R + 1\right)$ is less than or equal to $m$ (denoted by $\mathord{\text{hR}}$), There exists parameter $I$ such that There exists parameter of type $\mathord{\text{Fintype}}\left(I\right)$ $\mathord{\text{\_}}$, parameter of type $I \to \mathord{\text{\_}}$ $v$, $c$ such that $\mathord{\text{IsTightFrame}}\left(v, c, m\right)$ holds and ((For any parameter $i$, $R$ is less than or equal to $c\left(i\right)$) and (There exists parameter $i$ such that For any parameter $\tau$, $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right) \cdot \mathord{\text{conj}}\left(\Phi\left(\tau, \left(v\left(i\right) : \mathord{\text{P.E}}\left(s\right)\right)\right)\right)\right) \right\rVert$ equals $1$)).

$$
\begin{gathered}
\forall\, m, R,\; \mathord{\text{hR}} : \left(\mathord{\text{P.d}} \cdot \mathord{\text{P.N₁}}\left(s\right)\right)^{6} \cdot \left(R + 1\right) \le m, \\
\exists\, I,\quad \exists\, \mathord{\text{\_}} : \mathord{\text{Fintype}}\left(I\right),\;v, c : I \to \mathord{\text{\_}},\quad \mathord{\text{IsTightFrame}}\left(v, c, m\right) \land \left(\forall\, i,\quad R \le c\left(i\right)\right) \land \left(\exists\, i,\quad \forall\, \tau,\quad \left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{P.periodFactor}}\left(s\right) \cdot \mathord{\text{conj}}\left(\Phi\left(\tau, \left(v\left(i\right) : \mathord{\text{P.E}}\left(s\right)\right)\right)\right)\right) \right\rVert = 1\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma Parameters.exists_isTightFrame {m R} (hR : (P.d * P.N₁ s) ^ 6 * (R + 1) ≤ m) :
    ∃ I, ∃ (_ : Fintype I) (v c : I → _), IsTightFrame v c m ∧ (∀ i, R ≤ c i) ∧ ∃ i, ∀ τ, ‖ιₚ
    (P.periodFactor s * conj (Φ τ (v i : P.E s)))‖ = 1
```

## Lean context

```lean
open ComplexConjugate Finset Ideal NeZero Polynomial ZMod

variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

omit [PadicPlace p] in

variable (P s)
```
