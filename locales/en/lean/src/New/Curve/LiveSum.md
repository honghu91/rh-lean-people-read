# Mathematical notes on `LiveSum.lean`

Source file `src/New/Curve/LiveSum.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Divisibility of the chain of theta lifts at each prime (see
> New.Columns.LocalStatement).
> 
> This file: Names for asked divisibility, gain, loss, short and served primes. Coupling count and
> exponent of the jet divisibility theorem; weights of the data. The sum of p^{−e} over e ≥ 1,
> e odd or p = d, is
> (1/(p−1) − ρ_p)/ω_p for non-split p, ω_p = (1 − (p/d))/2, ρ_p = `nonsplitWeight`.

## `localAsk`

> The ask at p: ((1 − (p/d))/2)·∑ (y/p^e − w(−p^e σ))⁺ over e ≥ 1 with e
> odd or p = d, where w = `Data.nominalWeight`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 19)**

```lean
def localAsk (y : ℝ) σ := (1 - chiK P.d p) / 2 * ∑' e, ite (0 < e ∧ (Odd e ∨ p = P.d))
    (y / p ^ e - D.nominalWeight (D.placeOfInt (-p ^ e) * σ))⁺ 0
```

## `forcedPart`

> The forced divisibility F(p) = ∑_σ ask_p(w(σ), σ), the sum over infinite places σ, with w =
> `Data.nominalWeight`.

**Definition**

define $\mathord{\text{forcedPart}}$ as $\sum_{\sigma} \mathord{\text{D.localAsk}}\left(p, \mathord{\text{D.nominalWeight}}\left(\sigma\right), \sigma\right)$.

$$
\mathord{\text{forcedPart}} = \sum_{\sigma} \mathord{\text{D.localAsk}}\left(p, \mathord{\text{D.nominalWeight}}\left(\sigma\right), \sigma\right)
$$

**Lean declaration (line 24)**

```lean
def forcedPart := ∑ σ, D.localAsk p (D.nominalWeight σ) σ
```

## `gain`

> The divisibility asked of the chain of lifts at p: gain(p) = m(∑_τ ask_p(a, τ) + k·F(p)), τ
> over the tops; see `Data.localAsk`, `Data.forcedPart`.

**Definition**

define $\mathord{\text{gain}}$ as $\mathord{\text{D.m}} \cdot \left(\sum_{\tau \in \mathord{\text{D.tops}}} \mathord{\text{D.localAsk}}\left(p, \mathord{\text{D.a}}, \tau\right) + \mathord{\text{D.k}} \cdot \mathord{\text{D.forcedPart}}\left(p\right)\right)$.

$$
\mathord{\text{gain}} = \mathord{\text{D.m}} \cdot \left(\sum_{\tau \in \mathord{\text{D.tops}}} \mathord{\text{D.localAsk}}\left(p, \mathord{\text{D.a}}, \tau\right) + \mathord{\text{D.k}} \cdot \mathord{\text{D.forcedPart}}\left(p\right)\right)
$$

**Lean declaration (line 28)**

```lean
def gain := D.m * (∑ τ ∈ D.tops, D.localAsk p D.a τ + D.k * D.forcedPart p)
```

## `IsSmallNonsplit`

> The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
> x₁ and inert or ramified in K.

**Definition of the proposition**

$p$ is less than $\mathord{\text{D.x₁}}$ and $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ does not equal $1$.

$$
p < \mathord{\text{D.x₁}} \land \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) \ne 1
$$

**Lean declaration (line 32)**

```lean
abbrev IsSmallNonsplit := p < D.x₁ ∧ chiK P.d p ≠ 1
```

## `IsShortPrime`

> p is short if p ≡ ±1 modulo m.

**Definition of the proposition**

$\mathord{\text{D.m}}$ divides $p - 1$ or $\mathord{\text{D.m}}$ divides $p + 1$.

$$
\mathord{\text{D.m}} \mid p - 1 \lor \mathord{\text{D.m}} \mid p + 1
$$

**Lean declaration (line 35)**

```lean
def IsShortPrime := D.m ∣ p - 1 ∨ D.m ∣ p + 1
```

## `loss`

> The unit of allowed loss at p: fa(log b)²/p, multiplied by m if p is short, that is, p ≡ ±1
> modulo m.

**Definition**

define $\mathord{\text{loss}}$ as $\mathord{\text{D.f}} \cdot \mathord{\text{D.logB}}^{2} \cdot \left(\frac{\mathord{\text{D.a}}}{p} \cdot \mathord{\text{ite}}\left(\mathord{\text{D.IsShortPrime}}\left(p\right), \mathord{\text{D.m}}, 1\right)\right)$.

$$
\mathord{\text{loss}} = \mathord{\text{D.f}} \cdot \mathord{\text{D.logB}}^{2} \cdot \left(\frac{\mathord{\text{D.a}}}{p} \cdot \mathord{\text{ite}}\left(\mathord{\text{D.IsShortPrime}}\left(p\right), \mathord{\text{D.m}}, 1\right)\right)
$$

**Lean declaration (line 39)**

```lean
def loss := D.f * D.logB ^ 2 * (D.a / p * ite (D.IsShortPrime p) D.m 1)
```

## `ceilLogM`

> The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1).

**Definition**

define $\mathord{\text{ceilLogM}}$ as $\mathord{\text{p.clog}}\left(\mathord{\text{D.m}}\right)$.

$$
\mathord{\text{ceilLogM}} = \mathord{\text{p.clog}}\left(\mathord{\text{D.m}}\right)
$$

**Lean declaration (line 42)**

```lean
def ceilLogM := p.clog D.m
```

## `deltaP`

> The natural number δ_p = 𝔯f(n_m + 𝔯), with 𝔯 = `Data.ceilLogM` p, f the number of infinite
> places of E and n_m the last rank.

**Definition**

define $\mathord{\text{deltaP}}$ as $\mathord{\text{D.ceilLogM}}\left(p\right) \cdot \mathord{\text{D.f}} \cdot \left(\mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right) + \mathord{\text{D.ceilLogM}}\left(p\right)\right)$.

$$
\mathord{\text{deltaP}} = \mathord{\text{D.ceilLogM}}\left(p\right) \cdot \mathord{\text{D.f}} \cdot \left(\mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right) + \mathord{\text{D.ceilLogM}}\left(p\right)\right)
$$

**Lean declaration (line 46)**

```lean
def deltaP := D.ceilLogM p * D.f * (D.n D.m + D.ceilLogM p)
```

## `jetCeil`

> The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E.

This declaration is shown in the original Lean. Unsupported term ⌈.

**Lean declaration (line 49)**

```lean
def jetCeil := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊
```

## `o₀`

> The order o₀ of the class modulo N₀ of the infinite place named by −p; for p prime to N₁,
> the order of −p in (ℤ/N₀)^×.

**Definition**

define $\mathord{\text{o₀}}$ as $\mathord{\text{orderOf}}\left(\mathord{\text{P.placeClass}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{rfl}} \right\rangle, \mathord{\text{D.placeOfInt}}\left(-p\right)\right)\right)$.

$$
\mathord{\text{o₀}} = \mathord{\text{orderOf}}\left(\mathord{\text{P.placeClass}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{rfl}} \right\rangle, \mathord{\text{D.placeOfInt}}\left(-p\right)\right)\right)
$$

**Lean declaration (line 53)**

```lean
def o₀ := orderOf (P.placeClass ⟨_, rfl⟩ (D.placeOfInt (-p)))
```

## `IsServed`

> p is served if (p|d) = −1, p is not short, and the order o₀ of −p modulo N₀ is odd and at most
> 𝔯 = `Data.ceilLogM` p; so −p^e ≡ 1 modulo N₀ for some odd e ≤ 𝔯.

**Definition of the proposition**

$\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ equals $-1$ and (it is not the case that $\mathord{\text{D.IsShortPrime}}\left(p\right)$ holds and ($\mathord{\text{Odd}}\left(\mathord{\text{D.o₀}}\left(p\right)\right)$ holds and $\mathord{\text{D.o₀}}\left(p\right)$ is less than or equal to $\mathord{\text{D.ceilLogM}}\left(p\right)$)).

$$
\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) = -1 \land \neg \mathord{\text{D.IsShortPrime}}\left(p\right) \land \mathord{\text{Odd}}\left(\mathord{\text{D.o₀}}\left(p\right)\right) \land \mathord{\text{D.o₀}}\left(p\right) \le \mathord{\text{D.ceilLogM}}\left(p\right)
$$

**Lean declaration (line 57)**

```lean
def IsServed := chiK P.d p = -1 ∧ ¬D.IsShortPrime p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogM p
```

## `IsCollision`

> A collision outside ev: e ≥ 1, e is odd or p = d, and both τ and its product with the place
> named by −p^e are tops not in ev.

This declaration is shown in the original Lean. Unsupported symbol \.

**Lean declaration (line 61)**

```lean
def IsCollision ev τ e := (0 < e ∧ (Odd e ∨ p = P.d)) ∧ τ ∈ D.tops \ ev ∧
  D.placeOfInt (-p ^ e) * τ ∈ D.tops \ ev
```

## `collisionSum`

> The sum of a/p^e over all pairs (τ, e) that are collisions outside ev (`Data.IsCollision`).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 65)**

```lean
def collisionSum ev := ∑ τ, ∑' e, ite (D.IsCollision p ev τ e) (D.a / p ^ e : ℝ) 0
```

## `_root_.couplingCount`

> The number min(t_σ/p^e, r_σ' + t_σ') + r_σ/p^e + min(B_σ/p^e, B_σ'): t counts columns of
> height one (0 on ev), r the other columns of height < n', B their boxes.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 69)**

```lean
def _root_.couplingCount {Φ} (p : ℕ) (κ : Φ → ℕ → ℕ) n' (ev : Finset Φ) σ σ' e :=
  let t σ := ∑ h ∈ .range n', ite (h = 1 ∧ σ ∉ ev) (κ σ h) 0
  let r σ := ∑ h ∈ .range n', ite (h = 1) 0 (κ σ h)
  let B σ := ∑ h ∈ .range n', h * ite (h = 1) 0 (κ σ h)
  (t σ / p ^ e : ℝ) ⊓ (r σ' + t σ') + r σ / p ^ e + (B σ / p ^ e : ℝ) ⊓ B σ'
```

## `κ`

> The number of columns of height h at τ: a for h = 1 at tops, w_1(τ) − ⌊(k+t+1)/2⌋ for h = k,
> 𝗁 − (t+1) for h > k, h ≡ k mod t+1, else 0.

**Definition**

define $\kappa$ as $\mathord{\text{ite}}\left(h = 1, \mathord{\text{ite}}\left(\tau \in \mathord{\text{D.tops}}, \mathord{\text{D.a}}, 0\right), \mathord{\text{ite}}\left(h = \mathord{\text{D.k}}, \mathord{\text{D.w}}\left(1, \tau\right) - \frac{\mathord{\text{D.k}} + \mathord{\text{D.t}} + 1}{2}, \mathord{\text{ite}}\left(\mathord{\text{D.k}} < h \land \mathord{\text{D.t}} + 1 \mid h - \mathord{\text{D.k}}, \mathord{\text{D.h}} - \left(\mathord{\text{D.t}} + 1\right), 0\right)\right)\right)$.

$$
\kappa = \mathord{\text{ite}}\left(h = 1, \mathord{\text{ite}}\left(\tau \in \mathord{\text{D.tops}}, \mathord{\text{D.a}}, 0\right), \mathord{\text{ite}}\left(h = \mathord{\text{D.k}}, \mathord{\text{D.w}}\left(1, \tau\right) - \frac{\mathord{\text{D.k}} + \mathord{\text{D.t}} + 1}{2}, \mathord{\text{ite}}\left(\mathord{\text{D.k}} < h \land \mathord{\text{D.t}} + 1 \mid h - \mathord{\text{D.k}}, \mathord{\text{D.h}} - \left(\mathord{\text{D.t}} + 1\right), 0\right)\right)\right)
$$

**Lean declaration (line 77)**

```lean
def κ := ite (h = 1) (ite (τ ∈ D.tops) D.a 0) (ite (h = D.k) (D.w 1 τ - (D.k + D.t + 1) / 2)
    (ite (D.k < h ∧ D.t + 1 ∣ h - D.k) (D.h - (D.t + 1)) 0))
```

## `κ_le`

**Lemma**

For any parameter $a$, $\mathord{\text{ite}}\left(h = 1, a, \mathord{\text{D.κ}}\left(\tau, h\right)\right)$ is less than or equal to $\mathord{\text{ite}}\left(h = 1, a, 0\right) + \mathord{\text{ite}}\left(h = \mathord{\text{D.k}}, \mathord{\text{D.w}}\left(1, \tau\right), 0\right) + \mathord{\text{D.h}}$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{ite}}\left(h = 1, a, \mathord{\text{D.κ}}\left(\tau, h\right)\right) \le \mathord{\text{ite}}\left(h = 1, a, 0\right) + \mathord{\text{ite}}\left(h = \mathord{\text{D.k}}, \mathord{\text{D.w}}\left(1, \tau\right), 0\right) + \mathord{\text{D.h}}
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma κ_le a : ite (h = 1) a (D.κ τ h) ≤ ite (h = 1) a 0 + ite (h = D.k) (D.w 1 τ) 0 + D.h
```

## `lastEntry`

> The determinant exponent of the weight at stage j and place τ: 0 for j = 0, else ⌊𝗇_{j−1}/2⌋
> − w_j(τ).

**Definition**

Given parameter $j$, $\tau$, define $\mathord{\text{lastEntry}}\left(j, \tau\right)$ as $\mathord{\text{ite}}\left(j = 0, 0, \left(\frac{\mathord{\text{D.n}}\left(j - 1\right)}{2} - \mathord{\text{D.w}}\left(j, \tau\right) : \mathbb{Z}\right)\right)$.

$$
\mathord{\text{lastEntry}}\left(j, \tau\right) = \mathord{\text{ite}}\left(j = 0, 0, \left(\frac{\mathord{\text{D.n}}\left(j - 1\right)}{2} - \mathord{\text{D.w}}\left(j, \tau\right) : \mathbb{Z}\right)\right)
$$

**Lean declaration (line 85)**

```lean
def lastEntry j τ := ite (j = 0) 0 (D.n (j - 1) / 2 - D.w j τ : ℤ)
```

## `keptColumns`

> The number h₂ − ⌊(t+1)/2⌋ if h ≥ k and h ≡ k mod t+1, else 0: the columns of height h that
> keep their height under branching to Y_m.

**Definition**

define $\mathord{\text{keptColumns}}$ as $\mathord{\text{ite}}\left(\mathord{\text{D.k}} \le h \land \mathord{\text{D.t}} + 1 \mid h - \mathord{\text{D.k}}, \mathord{\text{D.reducedHalfGap}}, 0\right)$.

$$
\mathord{\text{keptColumns}} = \mathord{\text{ite}}\left(\mathord{\text{D.k}} \le h \land \mathord{\text{D.t}} + 1 \mid h - \mathord{\text{D.k}}, \mathord{\text{D.reducedHalfGap}}, 0\right)
$$

**Lean declaration (line 89)**

```lean
def keptColumns := ite (D.k ≤ h ∧ D.t + 1 ∣ h - D.k) D.reducedHalfGap 0
```

## `columnsY`

> Columns of height h at τ of the weight on Y_m: c(h) + (κ_τ(h+1) − c(h+1)), c = `keptColumns`.

**Definition**

define $\mathord{\text{columnsY}}$ as $\mathord{\text{D.keptColumns}}\left(h\right) + \left(\mathord{\text{D.κ}}\left(\tau, h + 1\right) - \mathord{\text{D.keptColumns}}\left(h + 1\right)\right)$.

$$
\mathord{\text{columnsY}} = \mathord{\text{D.keptColumns}}\left(h\right) + \left(\mathord{\text{D.κ}}\left(\tau, h + 1\right) - \mathord{\text{D.keptColumns}}\left(h + 1\right)\right)
$$

**Lean declaration (line 92)**

```lean
def columnsY := D.keptColumns h + (D.κ τ (h + 1) - D.keptColumns (h + 1))
```

## `_root_.hasSum_live_inv_pow`

> If (p/d) ≠ 1, the sum of p^{−e} over the e ≥ 1 with e odd or p = d is (1/(p − 1) − ρ_p)/ω_p,
> where ω_p = (1 − (p/d))/2 and ρ_p is `nonsplitWeight`.

**Lemma**

For any natural number $d$, $p$, parameter $c$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and $\mathord{\text{chiK}}\left(d, p\right)$ does not equal $1$ (denoted by $h$), $\mathord{\text{HasSum}}\left(e \mapsto \mathord{\text{ite}}\left(0 < e \land \left(\mathord{\text{Odd}}\left(e\right) \lor p = d\right), \left(\frac{c}{p^{e}} : \mathbb{R}\right), 0\right), \frac{2}{1 - \mathord{\text{chiK}}\left(d, p\right)} \cdot c \cdot \left(\frac{1}{p - 1} - \mathord{\text{nonsplitWeight}}\left(d, p\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, d, p\in \mathbb{N},\; \left[\mathord{\text{Fact}}\left(\mathord{\text{d.Prime}}\right)\right],\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; h : \mathord{\text{chiK}}\left(d, p\right) \ne 1,\; c, \\
\mathord{\text{HasSum}}\left(e \mapsto \mathord{\text{ite}}\left(0 < e \land \left(\mathord{\text{Odd}}\left(e\right) \lor p = d\right), \left(\frac{c}{p^{e}} : \mathbb{R}\right), 0\right), \frac{2}{1 - \mathord{\text{chiK}}\left(d, p\right)} \cdot c \cdot \left(\frac{1}{p - 1} - \mathord{\text{nonsplitWeight}}\left(d, p\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma _root_.hasSum_live_inv_pow {d p : ℕ} [Fact d.Prime] [Fact p.Prime] (h : chiK d p ≠ 1) c :
    HasSum (fun e ↦ ite (0 < e ∧ (Odd e ∨ p = d)) (c / p ^ e : ℝ) 0)
    (2 / (1 - chiK d p) * c * (1 / (p - 1) - nonsplitWeight d p))
```

## Lean context

```lean
noncomputable section

namespace Data

variable {P} (D : Data P) (p : ℕ) (τ h)
```
