# Mathematical notes on `SizeEstimates.lean`

Source file `src/New/Columns/SizeEstimates.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).
> 
> This file: Size bookkeeping: row lengths, factorial sizes, class counts, sum of allowed losses.

## `heightPerRow`

> The number m(∑_τ (st(a) − Ask(a, τ)) + kU) − |𝒯|·a·log N, τ over the set 𝒯 of tops; see
> `Data.jetSize`, `Data.primeSum`, U = `Data.dirCost`.

**Definition**

define $\mathord{\text{heightPerRow}}$ as $\mathord{\text{D.m}} \cdot \left(\sum_{\tau \in \mathord{\text{D.tops}}} \left(\mathord{\text{D.jetSize}}\left(\mathord{\text{D.a}}\right) - \mathord{\text{D.primeSum}}\left(\mathord{\text{D.a}}, \tau\right)\right) + \mathord{\text{D.k}} \cdot \mathord{\text{D.dirCost}}\right) - \#\mathord{\text{D.tops}} \cdot \mathord{\text{D.a}} \cdot \mathord{\text{.log}}\left(\mathord{\text{D.N}}\right)$.

$$
\mathord{\text{heightPerRow}} = \mathord{\text{D.m}} \cdot \left(\sum_{\tau \in \mathord{\text{D.tops}}} \left(\mathord{\text{D.jetSize}}\left(\mathord{\text{D.a}}\right) - \mathord{\text{D.primeSum}}\left(\mathord{\text{D.a}}, \tau\right)\right) + \mathord{\text{D.k}} \cdot \mathord{\text{D.dirCost}}\right) - \#\mathord{\text{D.tops}} \cdot \mathord{\text{D.a}} \cdot \mathord{\text{.log}}\left(\mathord{\text{D.N}}\right)
$$

**Lean declaration (line 20)**

```lean
noncomputable def heightPerRow := D.m * (∑ τ ∈ D.tops,
  (D.jetSize D.a - D.primeSum D.a τ) + D.k * D.dirCost) - #D.tops * D.a * .log D.N
```

## `nonsplitPrimes`

> The set of primes p < x₁ with Legendre symbol (p|d) ≠ 1, the primes below x₁ that do not
> split in K.

This declaration is shown in the original Lean. Expected ,, found ⌈.

**Lean declaration (line 25)**

```lean
noncomputable abbrev nonsplitPrimes := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}
```

## `primeSum_eq_sum_localAsk`

> For y ≤ a, an infinite place σ and a natural number U ≥ ⌈x₁⌉, Ask(y, σ) = ∑ 2·ask_p(y,
> σ)·log p over the primes p < U, with Ask = `Data.primeSum` and ask_p = `Data.localAsk` at p.

This declaration is shown in the original Lean. Unsupported term ⌈.

**Lean declaration (line 29)**

```lean
lemma primeSum_eq_sum_localAsk {U} (hU : ⌈D.x₁⌉₊ ≤ U) {y} σ (hy : y ≤ ↑D.a) :
    D.primeSum y σ = ∑ p ∈ range U with p.Prime, 2 * D.localAsk p y σ * .log p := by
  simp [primeSum, lambdaClass, Unique.eq_default, ← sum_subtype_eq_sum_filter]; set G := fun _ ↦ _
  have h0 : ∀ ν ∉ range ⌈D.x₁⌉₊, G ν = 0 := by simp [G]; grw [← (nominalWeight_mem_Icc ..).1]; bound
  convert tsum_eq_tsum_primes_of_support_subset_prime_powers (summable_of_ne_finset_zero h0) (by
    simp_all [G, vonMangoldt]) <;> rw [tsum_eq_sum]
  grind [(D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a), vonMangoldt.map_zero]; congr with ⟨p, hp⟩
  erw [mul_right_comm, ← mul_assoc, ← tsum_mul_left, ← succ_injective.tsum_eq (by aesop)]
  obtain ⟨rfl, _⟩ | ⟨_, ⟨⟩⟩ := @chiK_cases P.d p ⟨hp⟩ _ <;> simp_all [G, neg_one_pow_eq_ite,
    vonMangoldt_apply_pow, vonMangoldt_apply_prime] <;> grind
  simp +contextual (disch := grind [le_self_pow₀, Primes]) [h0]
```

## `diagramWeight_le_by_index`

> For j < m, row i (from 0) of the weight on X_{j+1} at τ has length at most h₂² plus: κ_τ(1)
> + b₁ + b₂ if i = 0, w_0(τ) if 0 < i < k, and nothing otherwise.

**Lemma**

For any parameter $j$, parameter $\tau$, $i$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(\mathord{\text{D.X}}\left(j + 1\right)\right), \mathord{\text{D.κ}}, \left(\tau, i\right)\right)$ is less than or equal to $\mathord{\text{ite}}\left(i = 0, \mathord{\text{D.κ}}\left(\tau, 1\right), \mathord{\text{ite}}\left(i < \mathord{\text{D.k}}, \mathord{\text{D.w}}\left(0, \tau\right), 0\right)\right) + \left(\mathord{\text{ite}}\left(i = 0, \mathord{\text{D.b₁}} + \mathord{\text{D.b₂}}, 0\right) + \mathord{\text{D.h₂}}^{2}\right)$.

$$
\begin{gathered}
\forall\, j,\; \mathord{\text{hj}} : j < \mathord{\text{D.m}},\; \tau, i, \\
\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(\mathord{\text{D.X}}\left(j + 1\right)\right), \mathord{\text{D.κ}}, \left(\tau, i\right)\right) \le \mathord{\text{ite}}\left(i = 0, \mathord{\text{D.κ}}\left(\tau, 1\right), \mathord{\text{ite}}\left(i < \mathord{\text{D.k}}, \mathord{\text{D.w}}\left(0, \tau\right), 0\right)\right) + \left(\mathord{\text{ite}}\left(i = 0, \mathord{\text{D.b₁}} + \mathord{\text{D.b₂}}, 0\right) + \mathord{\text{D.h₂}}^{2}\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma diagramWeight_le_by_index {j} (hj : j < D.m) τ i :
  diagramWeight (rankAt (D.X (j + 1))) D.κ (τ, i) ≤ ite (i = 0)
  (D.κ τ 1) (ite (i < D.k) (D.w 0 τ) 0) + (ite (i = 0) (D.b₁ + D.b₂) 0 + D.h₂ ^ 2)
```

## `norm_map_star_piG_sq`

**Lemma**

$\left\lVert \sigma\left(\mathord{\text{star}}\left(\left(\mathord{\text{D.piG}} : \mathord{\text{P.K}}\right).1\right)\right) \right\rVert^{2}$ equals $\mathord{\text{D.gProd}}$.

$$
\left\lVert \sigma\left(\mathord{\text{star}}\left(\left(\mathord{\text{D.piG}} : \mathord{\text{P.K}}\right).1\right)\right) \right\rVert^{2} = \mathord{\text{D.gProd}}
$$

**Lean declaration (line 50)**

```lean
lemma norm_map_star_piG_sq : ‖σ (star (D.piG : P.K).1)‖ ^ 2 = D.gProd
```

## `jetSize_le_add`

> For natural numbers l ≤ r + e, the Stirling term st = `Data.jetSize` satisfies st(l) ≤ st(r)
> + e·(log(r + e + 1) − log(Ω/g)), with Ω = `Parameters.bigOmega` and g = g₀g₁.

**Lemma**

For any natural number $l$, $r$, $e$, assuming $l$ is less than or equal to $r + e$ (denoted by $h$), $\mathord{\text{D.jetSize}}\left(l\right)$ is less than or equal to $\mathord{\text{D.jetSize}}\left(r\right) + \left(\mathord{\text{.log}}\left(\uparrow \left(r + e\right) + 1\right) - \frac{\mathord{\text{P.bigOmega}}\left(\mathord{\text{D.s}}\right)}{\mathord{\text{D.gProd}}}.\mathord{\text{log}}\right) \cdot e$.

$$
\begin{gathered}
\forall\, l, r, e\in \mathbb{N},\; h : l \le r + e, \\
\mathord{\text{D.jetSize}}\left(l\right) \le \mathord{\text{D.jetSize}}\left(r\right) + \left(\mathord{\text{.log}}\left(\uparrow \left(r + e\right) + 1\right) - \frac{\mathord{\text{P.bigOmega}}\left(\mathord{\text{D.s}}\right)}{\mathord{\text{D.gProd}}}.\mathord{\text{log}}\right) \cdot e
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma jetSize_le_add {l r e : ℕ} (h : l ≤ r + e) :
    D.jetSize l ≤ D.jetSize r + (.log (↑(r + e) + 1) - (P.bigOmega D.s / D.gProd).log) * e
```

## `card_stdClasses_le_exp_mul_log`

> Let G ≥ 1 be an integer and n an index set of size at most 2𝗇_m. If K contains the principal
> level K(G), then I_n has at most exp(x^29(1 + log G)) classes at level K.

**Lemma**

For any nonzero natural number $G$, assuming $\mathord{\text{Fintype.card}}\left(n\right)$ is less than or equal to $2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$ (denoted by $\mathord{\text{hn}}$) and $\mathord{\text{principalLevel}}\left(n, G\right)$ is less than or equal to $K$ (denoted by $h$), $\mathord{\text{Nat.card}}\left(\mathord{\text{StdClasses}}\left(K\right)\right)$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{D.x}}^{29} \cdot \left(1 + \mathord{\text{.log}}\left(G\right)\right)\right)$.

$$
\begin{gathered}
\forall\, G\in \mathbb{N}\setminus\{0\},\; \mathord{\text{hn}} : \mathord{\text{Fintype.card}}\left(n\right) \le 2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right),\; h : \mathord{\text{principalLevel}}\left(n, G\right) \le K, \\
\mathord{\text{Nat.card}}\left(\mathord{\text{StdClasses}}\left(K\right)\right) \le \mathord{\text{exp}}\left(\mathord{\text{D.x}}^{29} \cdot \left(1 + \mathord{\text{.log}}\left(G\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma card_stdClasses_le_exp_mul_log (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m) (h :
  principalLevel n G ≤ K) : Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + .log G))
```

## `card_stdClasses_le_exp`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 75)**

```lean
lemma card_stdClasses_le_exp (h : principalLevel n (D.piGBar * D.π) ≤ K) (hn : Fintype.card n ≤
  D.n D.m := by simpa using D.nat_le_of_hasLogBound) : Nat.card (StdClasses K) ≤ exp (D.x ^ 30) :=
  (D.card_stdClasses_le_exp_mul_log (D.gProd * D.N) (by lia) (by
  grw [← h, principalLevel_le_of_dvd]; simp [← piGBar_mul_star, ← π_mul_star, mul_dvd_mul])).trans
  (by simpa using D.le_of_hasLogBound)
```

## `allowedLoss`

> The allowed loss err(p): 3·loss(p) for a non-split prime p < x₁ (`Data.loss`, with the
> factor m if p is short), otherwise 4mfb for p = N, and 0 for every other p.

**Definition**

Given parameter $p$, define $\mathord{\text{allowedLoss}}\left(p\right)$ as $\mathord{\text{ite}}\left(p \in \mathord{\text{D.nonsplitPrimes}}, 3 \cdot \mathord{\text{D.loss}}\left(p\right), \mathord{\text{ite}}\left(p = \mathord{\text{D.N}}, 4 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.f}} \cdot \mathord{\text{D.b}}, 0\right)\right)$.

$$
\mathord{\text{allowedLoss}}\left(p\right) = \mathord{\text{ite}}\left(p \in \mathord{\text{D.nonsplitPrimes}}, 3 \cdot \mathord{\text{D.loss}}\left(p\right), \mathord{\text{ite}}\left(p = \mathord{\text{D.N}}, 4 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.f}} \cdot \mathord{\text{D.b}}, 0\right)\right)
$$

**Lean declaration (line 83)**

```lean
noncomputable def allowedLoss p :=
  ite (p ∈ D.nonsplitPrimes) (3 * D.loss p) (ite (p = D.N) (4 * D.m * D.f * D.b) 0)
```

## `sum_allowedLoss_mul_log_le`

> For every finite set U of natural numbers, ∑_{p∈U} err(p) log p ≤ fa(log b)³, with
> err = `Data.allowedLoss` the allowed loss; the bound is `Data.budget`.

**Lemma**

For any parameter $U$, $\sum_{p \in U} \mathord{\text{D.allowedLoss}}\left(p\right) \cdot \mathord{\text{.log}}\left(p\right)$ is less than or equal to $\mathord{\text{D.budget}}$.

$$
\begin{gathered}
\forall\, U, \\
\sum_{p \in U} \mathord{\text{D.allowedLoss}}\left(p\right) \cdot \mathord{\text{.log}}\left(p\right) \le \mathord{\text{D.budget}}
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma sum_allowedLoss_mul_log_le U : ∑ p ∈ U, D.allowedLoss p * .log p ≤ D.budget
```

## Lean context

```lean
open Nat ArithmeticFunction Finset NeZero NumberField Real Space Subgroup

namespace Data

attribute [-simp] posPart_of_nonneg posPart_of_nonpos

variable {P} (D : Data P) (σ : ℂ ≃+* ℂ) {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}
```
