# Mathematical notes on `JetExponentBound.lean`

Source file `src/New/Columns/JetExponentBound.lean`

Declarations identified: 26.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
> New.Columns.LocalStatement).
> 
> Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).
> 
> This file: Marked primes at inert p: orders of -p, parity, balance; scaled Hecke operator. Sum of
> jet exponents along the chain is at least gain minus error.

## `Data.instUbCastRealRrLogLx₁`

**Typeclass instance**

Given an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.ceilLogM}}\left(p\right), \mathord{\text{log}}\left(\mathord{\text{D.logX₁}}\right)\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.ceilLogM}}\left(p\right), \mathord{\text{log}}\left(\mathord{\text{D.logX₁}}\right)\right)
$$

**Lean declaration (line 15)**

```lean
instance Data.instUbCastRealRrLogLx₁ [hq : Fact p.Prime] :
  D.HasLogUpper (D.ceilLogM p) (log D.logX₁)
```

## `Data.IsServed.m_dvd_orderOf`

> If the prime p is served, then m divides the order of the place named by −p in the group of
> infinite places (ℤ/N₁)^×.

**Lemma**

For any parameter of type $\mathord{\text{D.IsServed}}\left(p\right)$ $h$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, $\mathord{\text{D.m}}$ divides $\mathord{\text{orderOf}}\left(\mathord{\text{D.placeOfInt}}\left(-p\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{hq}} : \mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; h : \mathord{\text{D.IsServed}}\left(p\right), \\
\mathord{\text{D.m}} \mid \mathord{\text{orderOf}}\left(\mathord{\text{D.placeOfInt}}\left(-p\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma Data.IsServed.m_dvd_orderOf [hq : Fact p.Prime] (h : D.IsServed p) :
  D.m ∣ orderOf (D.placeOfInt (-p))
```

## `Data.le_loss`

**Lemma**

For any parameter $p$, $\mathord{\text{D'.f}} \cdot \mathord{\text{D'.logB}}^{2} \cdot \frac{\mathord{\text{D'.a}}}{p}$ is less than or equal to $\mathord{\text{D'.loss}}\left(p\right)$.

$$
\begin{gathered}
\forall\, p, \\
\mathord{\text{D'.f}} \cdot \mathord{\text{D'.logB}}^{2} \cdot \frac{\mathord{\text{D'.a}}}{p} \le \mathord{\text{D'.loss}}\left(p\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma Data.le_loss p : D'.f * D'.logB ^ 2 * (D'.a / p) ≤ D'.loss p
```

## `Data.placeOfInt_mul_mem_tops_iff`

> For odd e and a top τ (`Data.tops`), the place (−p^e)τ is a top if and only if `Data.o₀` p
> divides e.

**Lemma**

For any parameter of type $\mathord{\text{Odd}}\left(e\right)$ $o$, For any parameter $\tau$, if $\tau$ belongs to $\mathord{\text{D'.tops}}$, then $\mathord{\text{D'.placeOfInt}}\left(-p^{e}\right) \cdot \tau$ belongs to $\mathord{\text{D'.tops}}$ if and only if $\mathord{\text{D'.o₀}}\left(p\right)$ divides $e$.

$$
\begin{gathered}
\forall\, o : \mathord{\text{Odd}}\left(e\right), \\
\forall\, \tau, \\
\tau \in \mathord{\text{D'.tops}}\;\Longrightarrow \\
\mathord{\text{D'.placeOfInt}}\left(-p^{e}\right) \cdot \tau \in \mathord{\text{D'.tops}} \iff \mathord{\text{D'.o₀}}\left(p\right) \mid e
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma Data.placeOfInt_mul_mem_tops_iff (o : Odd e) : ∀ τ ∈ D'.tops,
  D'.placeOfInt (-p ^ e) * τ ∈ D'.tops ↔ D'.o₀ p ∣ e
```

## `Data.p_mem_inducedPlace`

**Lemma**

For any parameter $\sigma$, $\uparrow p$ belongs to $\mathord{\text{D'.inducedPlace}}\left(\sigma\right).1$.

$$
\begin{gathered}
\forall\, \sigma, \\
\uparrow p \in \mathord{\text{D'.inducedPlace}}\left(\sigma\right).1
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma Data.p_mem_inducedPlace σ : ↑p ∈ (D'.inducedPlace σ).1
```

## `Data.inducedPlace_mul`

**Lemma**

For any parameter $\sigma$, $\tau$, $\mathord{\text{D'.inducedPlace}}\left(\sigma \cdot \tau\right)$ equals $\tau \cdot \mathord{\text{inducedPlace}}\left(\sigma\right)$.

$$
\begin{gathered}
\forall\, \sigma, \tau, \\
\mathord{\text{D'.inducedPlace}}\left(\sigma \cdot \tau\right) = \tau \cdot \mathord{\text{inducedPlace}}\left(\sigma\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma Data.inducedPlace_mul σ τ : D'.inducedPlace (σ * τ) =
  τ • inducedPlace σ
```

## `Data.inducedPlace_neg_pow_mul_of_odd`

> If p is inert in K and e is odd, the place (−p^e)σ induces the conjugate of the prime that σ
> induces.

**Lemma**

For any parameter of type $\mathord{\text{Odd}}\left(e\right)$ $\mathord{\text{he}}$, parameter $\sigma$, assuming $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ equals $-1$ (denoted by $h$), $\mathord{\text{D'.inducedPlace}}\left(\mathord{\text{D'.placeOfInt}}\left(-p^{e}\right) \cdot \sigma\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\sigma\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) = -1,\; \mathord{\text{he}} : \mathord{\text{Odd}}\left(e\right),\; \sigma, \\
\mathord{\text{D'.inducedPlace}}\left(\mathord{\text{D'.placeOfInt}}\left(-p^{e}\right) \cdot \sigma\right) = \mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\sigma\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma Data.inducedPlace_neg_pow_mul_of_odd (h : chiK P.d p = -1) (he : Odd e) σ :
    D'.inducedPlace (D'.placeOfInt (-p ^ e) * σ) =
  star (inducedPlace σ)
```

## `Data.exists_isMarked`

> For a served prime p < x₁ there is a marked set Λ (`Data.IsMarked`) such that every top
> induces a prime in Λ or the conjugate of one.

**Lemma**

For any parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{D.IsServed}}\left(p\right)$ $h$, assuming $p$ is less than $\mathord{\text{D.x₁}}$ (denoted by $\mathord{\text{hp}}$), There exists parameter $\Lambda$ such that $\mathord{\text{D.IsFullMark}}\left(\Lambda\right)$ holds.

$$
\begin{gathered}
\forall\, D : \mathord{\text{Data}}\left(P\right),\; \mathord{\text{hp}} : p < \mathord{\text{D.x₁}},\; h : \mathord{\text{D.IsServed}}\left(p\right), \\
\exists\, \Lambda,\quad \mathord{\text{D.IsFullMark}}\left(\Lambda\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Data.exists_isMarked (D : Data P) (hp : p < D.x₁) (h : D.IsServed p) : ∃ Λ,
  D.IsFullMark Λ
```

## `Data.inducedPlace_eq_or_star_iff`

> If p is inert in K, the place σ induces the prime induced by τ or its conjugate if and only
> if σ = (−p)^i τ for some i.

**Lemma**

For any parameter $\sigma$, $\tau$, assuming $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ equals $-1$ (denoted by $h$), ($\mathord{\text{D.inducedPlace}}\left(\sigma\right)$ equals $\mathord{\text{inducedPlace}}\left(\tau\right)$ or $\mathord{\text{inducedPlace}}\left(\sigma\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right)$) if and only if (There exists parameter $i$ such that $\sigma$ equals $\mathord{\text{D.placeOfInt}}\left(-p\right)^{i} \cdot \tau$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) = -1,\; \sigma, \tau, \\
\mathord{\text{D.inducedPlace}}\left(\sigma\right) = \mathord{\text{inducedPlace}}\left(\tau\right) \lor \mathord{\text{inducedPlace}}\left(\sigma\right) = \mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \iff \left(\exists\, i,\quad \sigma = \mathord{\text{D.placeOfInt}}\left(-p\right)^{i} \cdot \tau\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma Data.inducedPlace_eq_or_star_iff (h : chiK P.d p = -1) σ τ : D.inducedPlace σ =
  inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔ ∃ i, σ =
  D.placeOfInt (-p) ^ i * τ
```

## `Data.IsMarked.card_le`

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, $\#\Lambda$ is less than or equal to $\mathord{\text{D.f}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right), \\
\#\Lambda \le \mathord{\text{D.f}}
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma Data.IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f
```

## `Data.IsMarked.not_dvd_gProd_mul_N`

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, it is not the case that $p$ divides $\mathord{\text{D.gProd}}$ and ($p$ does not equal $\mathord{\text{D.N}}$ and it is not the case that $p$ divides $\mathord{\text{D.gProd}} \cdot \mathord{\text{D.N}}$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right), \\
\neg p \mid \mathord{\text{D.gProd}} \land p \ne \mathord{\text{D.N}} \land \neg p \mid \mathord{\text{D.gProd}} \cdot \mathord{\text{D.N}}
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma Data.IsMarked.not_dvd_gProd_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.gProd ∧ p ≠ D.N ∧
  ¬p ∣ D.gProd * D.N
```

## `Data.IsMarked.notMem_thick`

> If Λ is marked and the prime induced at ι by the infinite place σ, or its conjugate, lies in
> Λ, then σ is not in `Data.thick`.

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, parameter $\sigma$, assuming $\mathord{\text{inducedPlace}}\left(\sigma\right)$ belongs to $\Lambda$ or $\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\sigma\right)\right)$ belongs to $\Lambda$ (denoted by $a$), $\sigma$ does not belong to $\mathord{\text{D.thick}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; \sigma,\; a : \mathord{\text{inducedPlace}}\left(\sigma\right) \in \Lambda \lor \mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\sigma\right)\right) \in \Lambda, \\
\sigma \notin \mathord{\text{D.thick}}
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma Data.IsMarked.notMem_thick (h : D.IsMarked Λ) σ (a : inducedPlace σ ∈ Λ ∨
  star (inducedPlace σ) ∈ Λ) : σ ∉ D.thick
```

## `Data.IsMarked.sum_inducedPlace_sub_star_eq_zero`

> Let Λ be marked and G(c, l) a real function vanishing for l outside Λ. Then ∑_τ G(w_j(τ),
> l(τ)) = ∑_τ G(w_j(τ), conj l(τ)), with l(τ) the prime induced by τ at ι.

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, parameter $j$, parameter of type $\mathbb{N} \to \mathord{\text{\_}} \to \mathbb{R}$ $G$, $0$ equals $\sum_{\tau} \left(\mathord{\text{ite}}\left(\mathord{\text{inducedPlace}}\left(\tau\right) \in \Lambda, G\left(\mathord{\text{D.w}}\left(j, \tau\right), \mathord{\text{inducedPlace}}\left(\tau\right)\right), 0\right) - \mathord{\text{ite}}\left(\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \in \Lambda, G\left(\mathord{\text{D.w}}\left(j, \tau\right), \mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right)\right), 0\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; j,\; G : \mathbb{N} \to \mathord{\text{\_}} \to \mathbb{R}, \\
0 = \sum_{\tau} \left(\mathord{\text{ite}}\left(\mathord{\text{inducedPlace}}\left(\tau\right) \in \Lambda, G\left(\mathord{\text{D.w}}\left(j, \tau\right), \mathord{\text{inducedPlace}}\left(\tau\right)\right), 0\right) - \mathord{\text{ite}}\left(\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \in \Lambda, G\left(\mathord{\text{D.w}}\left(j, \tau\right), \mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right)\right), 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma Data.IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) j (G : ℕ → _ → ℝ) : 0 =
  ∑ τ, (ite (inducedPlace τ ∈ Λ) (G (D.w j τ) (inducedPlace τ)) 0 - ite (star (inducedPlace τ) ∈ Λ)
  (G (D.w j τ) (star (inducedPlace τ))) 0)
```

## `Data.IsMarked.p_mem`

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, assuming $l$ belongs to $\Lambda$ (denoted by $a$), $\uparrow p$ belongs to $\mathord{\text{l.1}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; a : l \in \Lambda, \\
\uparrow p \in \mathord{\text{l.1}}
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma Data.IsMarked.p_mem (h : D.IsMarked Λ) (a : l ∈ Λ) : ↑p ∈ l.1
```

## `Data.IsMarked.valuation_p`

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, assuming $l$ belongs to $\Lambda$ (denoted by $a$), $\mathord{\text{l.valuation}}\left(\mathord{\text{D.E}}, p\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; a : l \in \Lambda, \\
\mathord{\text{l.valuation}}\left(\mathord{\text{D.E}}, p\right) = \mathord{\text{.exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma Data.IsMarked.valuation_p (h : D.IsMarked Λ) (a : l ∈ Λ) : l.valuation D.E p = .exp (-1)
```

## `Data.IsMarked.star_ne`

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, assuming $l$ belongs to $\Lambda$ (denoted by $a$), $\mathord{\text{l.IsSplit}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; a : l \in \Lambda, \\
\mathord{\text{l.IsSplit}}
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma Data.IsMarked.star_ne (h : D.IsMarked Λ) (a : l ∈ Λ) : l.IsSplit
```

## `Data.IsMarked.maxCompactAt_le_columnLevel`

**Lemma**

For any parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, assuming $l$ belongs to $\Lambda$ (denoted by $a$), $\mathord{\text{maxCompactAt}}\left(\mathord{\text{\_}}, l\right)$ is less than or equal to $\mathord{\text{D.columnLevel}}\left(0\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; a : l \in \Lambda, \\
\mathord{\text{maxCompactAt}}\left(\mathord{\text{\_}}, l\right) \le \mathord{\text{D.columnLevel}}\left(0\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma Data.IsMarked.maxCompactAt_le_columnLevel (h : D.IsMarked Λ) (a : l ∈ Λ) :
    maxCompactAt _ l ≤ D.columnLevel 0
```

## `Data.IsMarked.markOperator`

> For p < x₁ and a marked prime l, the O_ι-linear operator p^{A_l} T_{l,𝔯} on columns, with
> A_l = `Data.markExponent` and 𝔯 least with m ≤ p^𝔯.

**Definition**

Given parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $h$, parameter of type $\Lambda$ $l$, define $\mathord{\text{Data.IsMarked.markOperator}}\left(h, l\right)$ as $\mathord{\text{.restrictScalars}}\left(\mathord{\text{\_}}\right) \mathbin{<\!|} \left(p : \mathbb{C}\right)^{\mathord{\text{markExponent}}\left(\mathord{\text{l.1}}\right)} \cdot \mathord{\text{heckeSplit}}\left(\mathord{\text{\_}}, \mathord{\text{h.star\_ne}}\left(\mathord{\text{l.2}}\right), \mathord{\text{D.ceilLogM}}\left(p\right)\right).\mathord{\text{restrict}}\left(\mathord{\text{\_}}, a \mapsto \mathord{\text{heckeSplit\_mem\_levelSpace}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{levelSpace\_anti}}\left(\mathord{\text{h.maxCompactAt\_le\_columnLevel}}\left(\mathord{\text{l.2}}\right), a\right), \mathord{\text{IsLevel.le}}, a\right)\right)$ with values of type $\mathord{\text{Module.End}}\left(\mathord{\text{embValRing}}, \mathord{\text{D.Column}}\right)$.

$$
\mathord{\text{Data.IsMarked.markOperator}}\left(h, l\right) = \mathord{\text{.restrictScalars}}\left(\mathord{\text{\_}}\right) \mathbin{<\!|} \left(p : \mathbb{C}\right)^{\mathord{\text{markExponent}}\left(\mathord{\text{l.1}}\right)} \cdot \mathord{\text{heckeSplit}}\left(\mathord{\text{\_}}, \mathord{\text{h.star\_ne}}\left(\mathord{\text{l.2}}\right), \mathord{\text{D.ceilLogM}}\left(p\right)\right).\mathord{\text{restrict}}\left(\mathord{\text{\_}}, a \mapsto \mathord{\text{heckeSplit\_mem\_levelSpace}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{levelSpace\_anti}}\left(\mathord{\text{h.maxCompactAt\_le\_columnLevel}}\left(\mathord{\text{l.2}}\right), a\right), \mathord{\text{IsLevel.le}}, a\right)\right)
$$

**Lean declaration (line 108)**

```lean
noncomputable def Data.IsMarked.markOperator (h : D.IsMarked Λ) (l : Λ) :
  Module.End embValRing D.Column := .restrictScalars _
  <| (p : ℂ) ^ markExponent l.1 • (heckeSplit _ (h.star_ne l.2) (D.ceilLogM p)).restrict fun _ a ↦
  heckeSplit_mem_levelSpace _ _ (levelSpace_anti (h.maxCompactAt_le_columnLevel l.2) a) IsLevel.le a
```

## `Data.jetExponent`

> The number (1/(p−1) − ρ_p)L − ((1 − (p/d))/2)·C − fn³(⌊log_p L⌋ + 1), L the boxes in columns
> of height below n, C a sum of coupling counts `couplingCount`; compare `norm_schurJet_le`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 115)**

```lean
noncomputable def Data.jetExponent p j ev := let n := D.n (j + 1); let N := boxes D.κ n
    (1 / (p - 1) - nonsplitWeight P.d p) * N + (chiK P.d p - 1) / 2 * ∑ e ≤ p.log N with Odd e ∨ p =
      P.d,
      ∑ σ, couplingCount p D.κ n ev σ (D.placeOfInt (-p ^ e) * σ) e - D.f * n ^ 3 * (p.log N + 1)
```

## `Data.IsCollision.ne_and_odd_and_dvd`

> If (τ, e) is a collision at p outside ev, then p ≠ d, e is odd and o₀ divides e.

**Lemma**

For any parameter $p$, $\mathord{\text{ev}}$, $\tau$, parameter of type $\mathord{\text{D.IsCollision}}\left(p, \mathord{\text{ev}}, \tau, e\right)$ $h$, $p$ does not equal $\mathord{\text{P.d}}$ and ($\mathord{\text{Odd}}\left(e\right)$ holds and $\mathord{\text{D.o₀}}\left(p\right)$ divides $e$).

$$
\begin{gathered}
\forall\, p, \mathord{\text{ev}}, \tau,\; h : \mathord{\text{D.IsCollision}}\left(p, \mathord{\text{ev}}, \tau, e\right), \\
p \ne \mathord{\text{P.d}} \land \mathord{\text{Odd}}\left(e\right) \land \mathord{\text{D.o₀}}\left(p\right) \mid e
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma Data.IsCollision.ne_and_odd_and_dvd {p ev τ} (h : D.IsCollision p ev τ e) : p ≠ P.d ∧ Odd e ∧
  D.o₀ p ∣ e
```

## `Data.collisionSum_le`

> For p prime, if every collision (τ, e) outside ev has e ≥ o, then `Data.collisionSum` p ev is at
> most 2fa/p^o.

**Lemma**

For any parameter $S$, $o$, assuming For any parameter $\tau$, $e$, if $\mathord{\text{D.IsCollision}}\left(p, S, \tau, e\right)$ holds, then $o$ is less than or equal to $e$ (denoted by $h$), $\mathord{\text{D.collisionSum}}\left(p, S\right)$ is less than or equal to $\frac{2 \cdot \mathord{\text{D.f}} \cdot \mathord{\text{D.a}}}{p^{o}}$.

$$
\begin{gathered}
\forall\, S, o,\; h : \forall\, \tau, e,\quad \mathord{\text{D.IsCollision}}\left(p, S, \tau, e\right) \Longrightarrow o \le e, \\
\mathord{\text{D.collisionSum}}\left(p, S\right) \le \frac{2 \cdot \mathord{\text{D.f}} \cdot \mathord{\text{D.a}}}{p^{o}}
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma Data.collisionSum_le {S o} (h : ∀ {τ e}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o
```

## `Data.mul_collisionSum_le_loss`

> Let p < x₁ be a prime with χ_K(p) ≠ 1 that is not served. Then m times the sum of a/p^e over
> all collisions (τ, e), no place being excluded (`Data.collisionSum` at the empty set), is at
> most `Data.loss` at p.

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 138)**

```lean
lemma Data.mul_collisionSum_le_loss (H : D.IsSmallNonsplit p) (h : ¬D.IsServed p) :
  D.m * D.collisionSum p ∅ ≤ D.loss p := by
  grw [loss, ← (D.le_of_hasLogBound : 2 ≤ D.logB ^ 2)]; split; grw [collisionSum_le (·.1.1)]; grind
  grw [collisionSum_le (o := D.ceilLogM p + 1) (by grind [IsServed, IsCollision.ne_and_odd_and_dvd,
    IsCollision, chiK_cases, Odd.of_dvd_nat,
    → le_of_dvd]), le_pow_clog q.1.one_lt D.m, ← ceilLogM]
  have := q.1.ne_zero; simp [pow_succ, field]
```

## `Data.IsFullMark.collisionSum_evenPlaces_eq_zero`

> If Λ is full (`Data.IsFullMark`), the sum `Data.collisionSum` of a/p^e over the collisions (τ,
> e) outside the even places of Λ is zero.

**Lemma**

For any parameter of type $\mathord{\text{IsFullMark}}\left(\Lambda\right)$ $h$, assuming an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, $\mathord{\text{D.collisionSum}}\left(p, \mathord{\text{evenPlaces}}\left(\Lambda\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicPlace}}\left(p\right)\right],\; h : \mathord{\text{IsFullMark}}\left(\Lambda\right), \\
\mathord{\text{D.collisionSum}}\left(p, \mathord{\text{evenPlaces}}\left(\Lambda\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma Data.IsFullMark.collisionSum_evenPlaces_eq_zero [PadicPlace p] (h : IsFullMark Λ) :
  D.collisionSum p (evenPlaces Λ) = 0
```

## `Data.lowColumns_lowBoxes_bounds`

> For j < m and every infinite place σ, with w = `Data.nominalWeight` σ: kw ≤ `Data.lowBoxes` j σ
> ≤ kw + x^60, and `Data.lowColumns` j σ ≤ w + x^60.

**Lemma**

For any parameter $\sigma$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{D.k}} \cdot \mathord{\text{D.nominalWeight}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{D.lowBoxes}}\left(j, \sigma\right)$ and ($\mathord{\text{D.lowColumns}}\left(j, \sigma\right)$ is less than or equal to $\mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{60}$ and $\mathord{\text{D.lowBoxes}}\left(j, \sigma\right)$ is less than or equal to $\mathord{\text{D.k}} \cdot \mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{60}$).

$$
\begin{gathered}
\forall\, \mathord{\text{hj}} : j < \mathord{\text{D.m}},\; \sigma, \\
\mathord{\text{D.k}} \cdot \mathord{\text{D.nominalWeight}}\left(\sigma\right) \le \mathord{\text{D.lowBoxes}}\left(j, \sigma\right) \land \mathord{\text{D.lowColumns}}\left(j, \sigma\right) \le \mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{60} \land \mathord{\text{D.lowBoxes}}\left(j, \sigma\right) \le \mathord{\text{D.k}} \cdot \mathord{\text{D.nominalWeight}}\left(\sigma\right) + \mathord{\text{D.x}}^{60}
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma Data.lowColumns_lowBoxes_bounds (hj : j < D.m) σ : D.k * D.nominalWeight σ ≤ D.lowBoxes j σ ∧
  D.lowColumns j σ ≤ D.nominalWeight σ + D.x ^ 60 ∧
  D.lowBoxes j σ ≤ D.k * D.nominalWeight σ + D.x ^ 60
```

## `Data.le_jetExponent`

> For a non-split prime p < x₁, j < m and any finite set ev of infinite places,
> `Data.jetExponent` p j ev is at least gain(p)/m − coll + ½(1 − χ_K(p))·#(tops in ev)·a/x₁ −
> f(log b)²a/(pm), with coll = `Data.collisionSum` p ev.

**Lemma**

For any parameter of type $\mathord{\text{D.IsSmallNonsplit}}\left(p\right)$ $H$, parameter $\mathord{\text{ev}}$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$), $\frac{\mathord{\text{D.gain}}\left(p\right)}{\mathord{\text{D.m}}} - \mathord{\text{D.collisionSum}}\left(p, \mathord{\text{ev}}\right) + \frac{1 - \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)}{2} \cdot \#\left(\mathord{\text{D.tops}} \cap \mathord{\text{ev}}\right) \cdot \frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}} - \frac{\mathord{\text{D.f}} \cdot \mathord{\text{D.logB}}^{2} \cdot \frac{\mathord{\text{D.a}}}{p}}{\mathord{\text{D.m}}}$ is less than or equal to $\mathord{\text{D.jetExponent}}\left(p, j, \mathord{\text{ev}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hj}} : j < \mathord{\text{D.m}},\; H : \mathord{\text{D.IsSmallNonsplit}}\left(p\right),\; \mathord{\text{ev}}, \\
\frac{\mathord{\text{D.gain}}\left(p\right)}{\mathord{\text{D.m}}} - \mathord{\text{D.collisionSum}}\left(p, \mathord{\text{ev}}\right) + \frac{1 - \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)}{2} \cdot \#\left(\mathord{\text{D.tops}} \cap \mathord{\text{ev}}\right) \cdot \frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}} - \frac{\mathord{\text{D.f}} \cdot \mathord{\text{D.logB}}^{2} \cdot \frac{\mathord{\text{D.a}}}{p}}{\mathord{\text{D.m}}} \le \mathord{\text{D.jetExponent}}\left(p, j, \mathord{\text{ev}}\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma Data.le_jetExponent (hj : j < D.m) (H : D.IsSmallNonsplit p) ev :
  D.gain p / D.m - D.collisionSum p ev + (1 - chiK P.d p) / 2 * #(D.tops ∩ ev) * (D.a / D.x₁) -
  D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.jetExponent p j ev
```

## `Data.IsMarked.sum_lowColumns_le`

> For marked Λ and j < m: #Λ·δ_p + 𝔯·∑_σ `Data.lowColumns` j σ ≤ loss(p)/m + #(even tops)·a/x₁,
> the sum over the even places σ (those inducing a prime in Λ), with δ_p = `Data.deltaP` p.

**Lemma**

For any parameter of type $\mathord{\text{IsMarked}}\left(\Lambda\right)$ $H$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$) and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, $\#\Lambda \cdot \mathord{\text{D.deltaP}}\left(p\right) + \mathord{\text{D.ceilLogM}}\left(p\right) \cdot \left(\sum_{\sigma \in \mathord{\text{evenPlaces}}\left(\Lambda\right)} \mathord{\text{D.lowColumns}}\left(j, \sigma\right)\right)$ is less than or equal to $\frac{\mathord{\text{D.loss}}\left(p\right)}{\mathord{\text{D.m}}} + \#\left(\mathord{\text{D.tops}} \cap \mathord{\text{evenPlaces}}\left(\Lambda\right)\right) \cdot \frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hj}} : j < \mathord{\text{D.m}},\; \left[\mathord{\text{PadicPlace}}\left(p\right)\right],\; H : \mathord{\text{IsMarked}}\left(\Lambda\right), \\
\#\Lambda \cdot \mathord{\text{D.deltaP}}\left(p\right) + \mathord{\text{D.ceilLogM}}\left(p\right) \cdot \left(\sum_{\sigma \in \mathord{\text{evenPlaces}}\left(\Lambda\right)} \mathord{\text{D.lowColumns}}\left(j, \sigma\right)\right) \le \frac{\mathord{\text{D.loss}}\left(p\right)}{\mathord{\text{D.m}}} + \#\left(\mathord{\text{D.tops}} \cap \mathord{\text{evenPlaces}}\left(\Lambda\right)\right) \cdot \frac{\mathord{\text{D.a}}}{\mathord{\text{D.x₁}}}
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma Data.IsMarked.sum_lowColumns_le (hj : j < D.m) [PadicPlace p] (H :
  IsMarked Λ) : #Λ * D.deltaP p + D.ceilLogM p * ∑ σ
  ∈ evenPlaces Λ, D.lowColumns j σ ≤ D.loss p / D.m + #(D.tops ∩ evenPlaces Λ) * (D.a / D.x₁)
```

## Lean context

```lean
open Nat Finset Parameters Real

variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}

variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

attribute [local grind] Data.IsMarked Data.IsServed Data.p_mem_inducedPlace
  Data.inducedPlace_mul Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert smul_eq_star_iff_inert star_star

variable {p : ℕ} [q : Fact p.Prime] {j : ℕ}
```
