# Mathematical notes on `IndexTypes.lean`

Source file `src/New/Seesaw/IndexTypes.lean`

Declarations identified: 73.
Declarations shown in the original Lean: 15.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Different generator and root discriminant lie between x^10 and x^12. Chosen places above
> g, tame characters there, base characters and pairs for the data. Row parameter, level prime N and
> its size, tame twists, characters of the lifts. Index types, signs, parameters, level group and good
> idempotent for the proof's spaces.

## `hasLogBound_varpi`

**Typeclass instance**

Given parameter of type $\mathord{\text{D.Φ}}$ $v$, parameter $u$, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, v\left(\mathord{\text{P.ϖ}}\left(\mathord{\text{D.s}}\right)\right), \mathord{\text{ite}}\left(u, 12, 10\right) \cdot \mathord{\text{D.logX}}\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, v\left(\mathord{\text{P.ϖ}}\left(\mathord{\text{D.s}}\right)\right), \mathord{\text{ite}}\left(u, 12, 10\right) \cdot \mathord{\text{D.logX}}\right)
$$

**Lean declaration (line 19)**

```lean
instance hasLogBound_varpi (v : D.Φ) (u) :
  D.HasLogBound u (v (P.ϖ D.s)) (ite u 12 10 * D.logX)
```

## `hasLogBound_rootDisc`

> The root discriminant is the geometric mean of the `|ϖ|_v`, so lies in `[x¹⁰, x¹²]`.

**Typeclass instance**

Given parameter $u$, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.rootDisc}}, \mathord{\text{ite}}\left(u, 12, 10\right) \cdot \mathord{\text{D.logX}}\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.rootDisc}}, \mathord{\text{ite}}\left(u, 12, 10\right) \cdot \mathord{\text{D.logX}}\right)
$$

**Lean declaration (line 30)**

```lean
instance hasLogBound_rootDisc (u) : D.HasLogBound u D.rootDisc (ite u 12 10 * D.logX)
```

## `piGBar`

> The complex conjugate of the element piG ∈ 𝓞_K of norm g₀g₁, as an integer of E; the chosen
> places are its prime divisors.

**Abbreviation**

define $\mathord{\text{piGBar}}$ as $\mathord{\text{star}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{𝓞}}\left(\mathord{\text{D.E}}\right), \mathord{\text{D.piG}}\right)\right)$.

$$
\mathord{\text{piGBar}} = \mathord{\text{star}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{𝓞}}\left(\mathord{\text{D.E}}\right), \mathord{\text{D.piG}}\right)\right)
$$

**Lean declaration (line 37)**

```lean
abbrev piGBar := star (algebraMap _ (𝓞 D.E) D.piG)
```

## `IsChosen`

> The finite place w of E is chosen: it divides the complex conjugate of the element piG ∈ 𝓞_K of
> norm g₀g₁.

**Definition of the proposition**

For any parameter of type $\mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right)$ $w$, $\mathord{\text{D.piGBar}}$ belongs to $\mathord{\text{w.1}}$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right), \\
\mathord{\text{D.piGBar}} \in \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
def IsChosen (w : FinPlace D.E) := D.piGBar ∈ w.1
```

## `ChosenPlace`

> The chosen places above the prime g_i: the finite places of E dividing both g_i and the complex
> conjugate of the element piG ∈ 𝓞_K of norm g₀g₁.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 45)**

```lean
protected abbrev ChosenPlace i := {w : FinPlace _ // D.piGBar ∈ w.1 ∧ ↑(D.g i) ∈ w.1}
```

## `piGBar_mul_star`

**Lemma**

$\mathord{\text{D.piGBar}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.piGBar}}\right)$ equals $\mathord{\text{D.gProd}}$.

$$
\mathord{\text{D.piGBar}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.piGBar}}\right) = \mathord{\text{D.gProd}}
$$

**Lean declaration (line 47)**

```lean
lemma piGBar_mul_star : D.piGBar * star D.piGBar = D.gProd
```

## `piG_ne_zero`

**Lemma**

$\mathord{\text{D.piG}}$ does not equal $0$.

$$
\mathord{\text{D.piG}} \ne 0
$$

**Lean declaration (line 50)**

```lean
@[simp] lemma piG_ne_zero : D.piG ≠ 0
```

## `piGBar_ne_zero`

**Lemma**

$\mathord{\text{D.piGBar}}$ does not equal $0$.

$$
\mathord{\text{D.piGBar}} \ne 0
$$

**Lean declaration (line 52)**

```lean
lemma piGBar_ne_zero : D.piGBar ≠ 0
```

## `exists_cofactor`

**Lemma**

For any parameter $i$, There exists natural number $c$ such that $\mathord{\text{D.piGBar}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.piGBar}}\right)$ equals $\mathord{\text{D.g}}\left(i\right) \cdot c$ and $\mathord{\text{D.g}}\left(i\right).\mathord{\text{Coprime}}\left(c\right)$ holds.

$$
\begin{gathered}
\forall\, i, \\
\exists\, c\in \mathbb{N},\quad \mathord{\text{D.piGBar}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.piGBar}}\right) = \mathord{\text{D.g}}\left(i\right) \cdot c \land \mathord{\text{D.g}}\left(i\right).\mathord{\text{Coprime}}\left(c\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma exists_cofactor {i} : ∃ c : ℕ, D.piGBar * star D.piGBar = D.g i * c ∧ (D.g i).Coprime c
```

## `isChosen_iff`

**Lemma**

$\mathord{\text{D.IsChosen}}\left(w\right)$ holds if and only if (There exists parameter $i$ such that $\mathord{\text{D.IsChosen}}\left(w\right)$ holds and $\uparrow \mathord{\text{D.g}}\left(i\right)$ belongs to $\mathord{\text{w.1}}$).

$$
\mathord{\text{D.IsChosen}}\left(w\right) \iff \left(\exists\, i,\quad \mathord{\text{D.IsChosen}}\left(w\right) \land \uparrow \mathord{\text{D.g}}\left(i\right) \in \mathord{\text{w.1}}\right)
$$

**Lean declaration (line 57)**

```lean
lemma isChosen_iff : D.IsChosen w ↔ ∃ i, D.IsChosen w ∧ ↑(D.g i) ∈ w.1
```

## `q_eq_g`

> If a finite place w of E lies above the prime g_i of the data, then its absolute norm equals
> g_i; that is, w has residue degree one.

**Lemma**

For any parameter $i$, parameter of type $\mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right)$ $w$, if $\uparrow \mathord{\text{D.g}}\left(i\right)$ belongs to $\mathord{\text{w.1}}$, then $\mathord{\text{w.q}}$ equals $\mathord{\text{D.g}}\left(i\right)$.

$$
\begin{gathered}
\forall\, i,\; w : \mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right), \\
\uparrow \mathord{\text{D.g}}\left(i\right) \in \mathord{\text{w.1}}\;\Longrightarrow \\
\mathord{\text{w.q}} = \mathord{\text{D.g}}\left(i\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma q_eq_g {i} {w : FinPlace D.E} : ↑(D.g i) ∈ w.1 → w.q = D.g i
```

## `finite_isChosen`

**Lemma**

$\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\}.\mathord{\text{Finite}}$ holds.

$$
\left\{ w \;\middle|\; \mathord{\text{D.IsChosen}}\left(w\right) \right\}.\mathord{\text{Finite}}
$$

**Lean declaration (line 65)**

```lean
lemma finite_isChosen :
  {w | D.IsChosen w}.Finite
```

## `exists_residue_char_of_order`

> At every chosen place w of E, the residue field has a complex multiplicative character of
> order exactly M_ω², where M_ω = `Parameters.Mω`.

**Lemma**

For any parameter of type $\mathord{\text{D.IsChosen}}\left(w\right)$ $h$, There exists parameter of type $\mathord{\text{MulChar}}\left(\mathord{\text{ResField}}\left(w\right), \mathbb{C}\right)$ $T$ such that $\mathord{\text{orderOf}}\left(T\right)$ equals $\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)^{2}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsChosen}}\left(w\right), \\
\exists\, T : \mathord{\text{MulChar}}\left(\mathord{\text{ResField}}\left(w\right), \mathbb{C}\right),\quad \mathord{\text{orderOf}}\left(T\right) = \mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)^{2}
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma exists_residue_char_of_order (h : D.IsChosen w) : ∃ T : MulChar (ResField w) ℂ, orderOf T =
  P.Mω D.s ^ 2
```

## `ω`

> The family of residue characters ω_w: at a chosen place the M-th power of a fixed character
> of order M², M = `Parameters.Mω`, and trivial elsewhere.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 76)**

```lean
def ω w := if h : D.IsChosen w then (D.exists_residue_char_of_order h).choose ^ P.Mω D.s else 1
```

## `orderOf_ω`

> At a chosen place w of E, the residue character ω_w has order exactly M_ω = (N₀d)^{s+6}.

**Lemma**

For any parameter of type $\mathord{\text{D.IsChosen}}\left(w\right)$ $h$, $\mathord{\text{orderOf}}\left(\mathord{\text{D.ω}}\left(w\right)\right)$ equals $\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsChosen}}\left(w\right), \\
\mathord{\text{orderOf}}\left(\mathord{\text{D.ω}}\left(w\right)\right) = \mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma orderOf_ω (h : D.IsChosen w) : orderOf (D.ω w) = P.Mω D.s
```

## `omega_eq_one_of_not_isChosen`

**Lemma**

if it is not the case that $\mathord{\text{D.IsChosen}}\left(w\right)$ holds, then $\mathord{\text{D.ω}}\left(w\right)$ equals $1$.

$$
\begin{gathered}
\neg \mathord{\text{D.IsChosen}}\left(w\right)\;\Longrightarrow \\
\mathord{\text{D.ω}}\left(w\right) = 1
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
@[simp] lemma omega_eq_one_of_not_isChosen : ¬D.IsChosen w → D.ω w = 1
```

## `omega_zpow_mul_pow_eq_one`

**Lemma**

For any parameter $\psi$, integer $n$, assuming $\psi\left(w\right)$ equals $1$ (denoted by $h$), $\left(\mathord{\text{D.ω}}^{n} \cdot \psi\right)\left(w\right)^{\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)}$ equals $1$.

$$
\begin{gathered}
\forall\, \psi,\; n\in \mathbb{Z},\; h : \psi\left(w\right) = 1, \\
\left(\mathord{\text{D.ω}}^{n} \cdot \psi\right)\left(w\right)^{\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)} = 1
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma omega_zpow_mul_pow_eq_one {ψ} (n : ℤ) (h : ψ w = 1) : (D.ω ^ n * ψ) w ^ P.Mω D.s = 1
```

## `exists_char_hasWeight`

> For all natural numbers a and n there is a unitary automorphic character of U(1)(𝔸) of
> weight σ ↦ −a·w₀(σ) and tame part (ω_w^n)_w.

**Lemma**

There exists parameter $\mu$ such that $\mathord{\text{HasWeight}}\left(\mu, \left(-a \cdot \mathord{\text{D.w}}\left(0, \mathord{\cdot}\right)\right), \mathord{\text{D.ω}}^{n}\right)$ holds.

$$
\exists\, \mu,\quad \mathord{\text{HasWeight}}\left(\mu, \left(-a \cdot \mathord{\text{D.w}}\left(0, \mathord{\cdot}\right)\right), \mathord{\text{D.ω}}^{n}\right)
$$

**Lean declaration (line 89)**

```lean
lemma exists_char_hasWeight : ∃ μ, HasWeight μ (-a * D.w 0 ·) (D.ω ^ n)
```

## `muFlat`

> A fixed character of U(1)(𝔸), trivial on rational points, of weight −w₀ (`Data.w` at j =
> 0) and trivial tame part.

**Definition**

define $\mathord{\text{muFlat}}$ as $\mathord{\text{D.exists\_char\_hasWeight}}\left(1, 0\right).\mathord{\text{choose}}$.

$$
\mathord{\text{muFlat}} = \mathord{\text{D.exists\_char\_hasWeight}}\left(1, 0\right).\mathord{\text{choose}}
$$

**Lean declaration (line 101)**

```lean
def muFlat := (D.exists_char_hasWeight 1 0).choose
```

## `χ`

> A fixed character of U(1)(𝔸), trivial on rational points, of weight 0 and tame part ω
> (`Data.ω`).

**Definition**

define $\chi$ as $\mathord{\text{D.exists\_char\_hasWeight}}\left(0, 1\right).\mathord{\text{choose}}$.

$$
\chi = \mathord{\text{D.exists\_char\_hasWeight}}\left(0, 1\right).\mathord{\text{choose}}
$$

**Lean declaration (line 105)**

```lean
def χ := (D.exists_char_hasWeight 0 1).choose
```

## `muFlat_hasWeight`

> The character μ♭ = `Data.muFlat` of U(1)(𝔸) has weight σ ↦ −w₀(σ) and trivial tame part.

**Lemma**

$\mathord{\text{D.muFlat.HasWeight}}\left(\left(-\mathord{\text{D.w}}\left(0, \mathord{\cdot}\right)\right), 1\right)$ holds.

$$
\mathord{\text{D.muFlat.HasWeight}}\left(\left(-\mathord{\text{D.w}}\left(0, \mathord{\cdot}\right)\right), 1\right)
$$

**Lean declaration (line 108)**

```lean
lemma muFlat_hasWeight : D.muFlat.HasWeight (-D.w 0 ·) 1
```

## `chi_hasWeight`

> The character χ = `Data.χ` of U(1)(𝔸) has weight 0 and tame part ω = `Data.ω`.

**Lemma**

$\mathord{\text{D.χ.HasWeight}}\left(0, \mathord{\text{D.ω}}\right)$ holds.

$$
\mathord{\text{D.χ.HasWeight}}\left(0, \mathord{\text{D.ω}}\right)
$$

**Lean declaration (line 111)**

```lean
lemma chi_hasWeight : D.χ.HasWeight 0 D.ω
```

## `Pair`

> A pair: an integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c, z ≤ c(v) ≤ 4b, with
> tame part supported on the chosen places.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 115)**

```lean
structure Pair where
  ν : AutChar D.E
  c : D.Φ → ℕ
  (ψ z) hasWeight : ν.HasWeight (-c ·) ψ
  ψ_eq_one w : ¬D.IsChosen w → ψ w = 1
  z_mem : z ∈ Set.Icc 1 D.t
  le_c v : z ≤ c v
  c_le v : c v ≤ 4 * D.b
```

## `rowParameter`

> The entry i (from 0) of the row parameter at v: k/2 − 1 − i for i < k − 1, and
> −w⁻_{i+2−k}(v) otherwise, where w⁻_j = `Data.w` j − h₂.

**Definition**

Given parameter $v$, $i$, define $\mathord{\text{rowParameter}}\left(v, i\right)$ as $\mathord{\text{ite}}\left(i + 1 < \mathord{\text{D.k}}, \left(\frac{\mathord{\text{D.k}}}{2} - 1 - i : \mathbb{Z}\right), \mathord{\text{D.h₂}} - \mathord{\text{D.w}}\left(i + 2 - \mathord{\text{D.k}}, v\right)\right)$.

$$
\mathord{\text{rowParameter}}\left(v, i\right) = \mathord{\text{ite}}\left(i + 1 < \mathord{\text{D.k}}, \left(\frac{\mathord{\text{D.k}}}{2} - 1 - i : \mathbb{Z}\right), \mathord{\text{D.h₂}} - \mathord{\text{D.w}}\left(i + 2 - \mathord{\text{D.k}}, v\right)\right)
$$

**Lean declaration (line 126)**

```lean
def rowParameter v i := ite (i + 1 < D.k) (D.k / 2 - 1 - i : ℤ) (D.h₂ - D.w (i + 2 - D.k) v)
```

## `Instance 1`

**Typeclass instance**

Given parameter $u$, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{P.bigOmega}}\left(\mathord{\text{D.s}}\right), \mathord{\text{ite}}\left(u, 0, -13 \cdot \mathord{\text{D.logX}}\right)\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{P.bigOmega}}\left(\mathord{\text{D.s}}\right), \mathord{\text{ite}}\left(u, 0, -13 \cdot \mathord{\text{D.logX}}\right)\right)
$$

**Lean declaration (line 128)**

```lean
instance {u} : D.HasLogBound u (P.bigOmega D.s) (ite u 0 (-13 * D.logX))
```

## `logLevelTarget`

> The real number λ = m·(mean over infinite places v of log w(v)) + (m − 1) log(g·rd_E/2π) −
> (15/2) log b, with w = `Data.nominalWeight`, g = g₀g₁.

**Definition**

define $\mathord{\text{logLevelTarget}}$ as $\mathord{\text{D.m}} \cdot \frac{\sum_{v} \mathord{\text{.log}}\left(\mathord{\text{D.nominalWeight}}\left(v\right)\right)}{\mathord{\text{D.f}}} + \left(\mathord{\text{D.m}} - 1\right) \cdot \mathord{\text{.log}}\left(\frac{\mathord{\text{D.gProd}} \cdot \mathord{\text{D.rootDisc}}}{2 \cdot \mathord{\text{.pi}}}\right) - \frac{15}{2} \cdot \mathord{\text{D.logB}}$.

$$
\mathord{\text{logLevelTarget}} = \mathord{\text{D.m}} \cdot \frac{\sum_{v} \mathord{\text{.log}}\left(\mathord{\text{D.nominalWeight}}\left(v\right)\right)}{\mathord{\text{D.f}}} + \left(\mathord{\text{D.m}} - 1\right) \cdot \mathord{\text{.log}}\left(\frac{\mathord{\text{D.gProd}} \cdot \mathord{\text{D.rootDisc}}}{2 \cdot \mathord{\text{.pi}}}\right) - \frac{15}{2} \cdot \mathord{\text{D.logB}}
$$

**Lean declaration (line 133)**

```lean
def logLevelTarget := D.m * ((∑ v, .log (D.nominalWeight v)) / D.f) + (D.m - 1) * .log
  (D.gProd * D.rootDisc / (2 * .pi)) - 15 / 2 * D.logB
```

## `logLevelTarget_mem_Icc`

> The number λ = `Data.logLevelTarget` satisfies m log b ≤ λ ≤ 29 m log b.

**Lemma**

$\mathord{\text{D.logLevelTarget}}$ belongs to $\mathord{\text{Set.Icc}}\left(\mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}, 29 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{D.logLevelTarget}} \in \mathord{\text{Set.Icc}}\left(\mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}, 29 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 137)**

```lean
lemma logLevelTarget_mem_Icc : D.logLevelTarget ∈ Set.Icc (D.m * D.logB) (29 * D.m * D.logB)
```

## `N`

> The level: a chosen prime N ≡ 1 mod M_ω² with log N ∈ [λ, λ + √(log b)], where λ =
> `Data.logLevelTarget` and M_ω = `Parameters.Mω`.

**Definition**

define $N$ as $\mathord{\text{D.exists\_prime\_window}}\left(\mathord{\text{\_}}, \mathord{\text{Set.Icc\_subset\_Icc}}\left(\mathord{\text{D.le\_of\_hasLogBound}}, \mathord{\text{D.le\_of\_hasLogBound}}, \mathord{\text{D.logLevelTarget\_mem\_Icc}}\right)\right).\mathord{\text{choose}}$.

$$
N = \mathord{\text{D.exists\_prime\_window}}\left(\mathord{\text{\_}}, \mathord{\text{Set.Icc\_subset\_Icc}}\left(\mathord{\text{D.le\_of\_hasLogBound}}, \mathord{\text{D.le\_of\_hasLogBound}}, \mathord{\text{D.logLevelTarget\_mem\_Icc}}\right)\right).\mathord{\text{choose}}
$$

**Lean declaration (line 145)**

```lean
def N := (D.exists_prime_window _
  (Set.Icc_subset_Icc D.le_of_hasLogBound D.le_of_hasLogBound D.logLevelTarget_mem_Icc)).choose
```

## `N_prime`

> The level N of the data is a prime number.

**Lemma**

$\mathord{\text{D.N.Prime}}$ holds.

$$
\mathord{\text{D.N.Prime}}
$$

**Lean declaration (line 149)**

```lean
lemma N_prime : D.N.Prime
```

## `N_modEq_one`

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 151)**

```lean
lemma N_modEq_one : D.N ≡ 1 [MOD D.cycloConductor] := by grind [N, ModEq.of_dvd,
  N₁_mul_d_dvd_M_omega, sq]
```

## `log_N_mem_window`

> The level N satisfies λ ≤ log N ≤ λ + √(log b), where λ = `Data.logLevelTarget`.
> 
> Choice of the level prime.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 157)**

```lean
lemma log_N_mem_window :
  .log D.N ∈ Set.Icc D.logLevelTarget (D.logLevelTarget + √D.logB) := by grind [N]
```

## `log_N_mem_Icc`

> The level N satisfies m log b ≤ log N ≤ 30 m log b.

**Lemma**

$\mathord{\text{.log}}\left(\mathord{\text{D.N}}\right)$ belongs to $\mathord{\text{Set.Icc}}\left(\mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}, 30 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{.log}}\left(\mathord{\text{D.N}}\right) \in \mathord{\text{Set.Icc}}\left(\mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}, 30 \cdot \mathord{\text{D.m}} \cdot \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 161)**

```lean
lemma log_N_mem_Icc : .log D.N ∈ Set.Icc (D.m * D.logB) (30 * D.m * D.logB)
```

## `Instance 2`

**Typeclass instance**

Given parameter $u$, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{.log}}\left(\mathord{\text{D.N}}\right), \frac{\mathord{\text{D.logX}}}{2} + \mathord{\text{D.logB.log}} + \mathord{\text{ite}}\left(u, 32, 0\right)\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{.log}}\left(\mathord{\text{D.N}}\right), \frac{\mathord{\text{D.logX}}}{2} + \mathord{\text{D.logB.log}} + \mathord{\text{ite}}\left(u, 32, 0\right)\right)
$$

**Lean declaration (line 164)**

```lean
instance {u} : D.HasLogBound u (.log D.N) (D.logX / 2 + D.logB.log + ite u 32 0)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{D.N.Prime}}\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{D.N.Prime}}\right)
$$

**Lean declaration (line 167)**

```lean
instance : Fact D.N.Prime
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogLower}}\left(\mathord{\text{D.N}}, 101 \cdot \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{D.HasLogLower}}\left(\mathord{\text{D.N}}, 101 \cdot \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 169)**

```lean
instance : D.HasLogLower D.N (101 * D.logB)
```

## `exists_pi_mul_star`

> There is an integer π of E with ππ̄ = N, the level.

**Lemma**

There exists parameter of type $\mathord{\text{𝓞}}\left(\mathord{\text{D.E}}\right)$ $\pi$ such that $\pi \cdot \mathord{\text{star}}\left(\pi\right)$ equals $\mathord{\text{D.N}}$.

$$
\exists\, \pi : \mathord{\text{𝓞}}\left(\mathord{\text{D.E}}\right),\quad \pi \cdot \mathord{\text{star}}\left(\pi\right) = \mathord{\text{D.N}}
$$

**Lean declaration (line 173)**

```lean
lemma exists_pi_mul_star : ∃ π : 𝓞 D.E, π * star π = D.N
```

## `π`

> A chosen integer π of E with ππ̄ = N, the level.

**Definition**

define $\pi$ as $\mathord{\text{D.exists\_pi\_mul\_star.choose}}$.

$$
\pi = \mathord{\text{D.exists\_pi\_mul\_star.choose}}
$$

**Lean declaration (line 178)**

```lean
def π := D.exists_pi_mul_star.choose
```

## `π_mul_star`

> The chosen integer π of E satisfies ππ̄ = N, where N is the level and the bar is complex
> conjugation.

**Lemma**

$\mathord{\text{D.π}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.π}}\right)$ equals $\mathord{\text{D.N}}$.

$$
\mathord{\text{D.π}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.π}}\right) = \mathord{\text{D.N}}
$$

**Lean declaration (line 182)**

```lean
lemma π_mul_star : D.π * star D.π = D.N
```

## `TameChar`

> A character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q of places of
> norm prime to gN, Q disjoint from its conjugate.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 186)**

```lean
structure TameChar where
  toAutChar : AutChar D.E
  Q : Finset _
  (ψ) hasWeight : toAutChar.HasWeight 0 ψ
  ψ_eq_one : ∀ w ∉ Q, ψ w = 1
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  coprime : (D.gProd * D.N).Coprime (∏ w ∈ Q, w.q)
```

## `TameChar.levelNorm`

> The product of the norms of the places in the finite set Q of the tame character ϑ.

**Abbreviation**

Given parameter $D$, parameter of type $\mathord{@}\mathord{\text{TameChar}}\left(P, D\right)$ $\mathord{\text{ϑ}}$, define $\mathord{\text{TameChar.levelNorm}}\left(D, \mathord{\text{ϑ}}\right)$ as $\prod_{w \in \mathord{\text{ϑ.Q}}} \mathord{\text{w.q}}$.

$$
\mathord{\text{TameChar.levelNorm}}\left(D, \mathord{\text{ϑ}}\right) = \prod_{w \in \mathord{\text{ϑ.Q}}} \mathord{\text{w.q}}
$$

**Lean declaration (line 195)**

```lean
abbrev TameChar.levelNorm {D} (ϑ : @TameChar P D) := ∏ w ∈ ϑ.Q, w.q
```

## `Twist`

> A twist: a tame character (`Data.TameChar`) whose tame part is non-trivial at every place of
> its set Q.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 199)**

```lean
structure Twist extends D.TameChar where psi_ne_one : ∀ w ∈ Q, ψ w ≠ 1
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{One}}\left(\mathord{\text{D.Twist}}\right)$.

$$
\mathord{\text{One}}\left(\mathord{\text{D.Twist}}\right)
$$

**Lean declaration (line 201)**

```lean
instance : One D.Twist
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{Coe}}\left(\mathord{\text{D.Twist}}, \mathord{\text{D.TameChar}}\right)$.

$$
\mathord{\text{Coe}}\left(\mathord{\text{D.Twist}}, \mathord{\text{D.TameChar}}\right)
$$

**Lean declaration (line 203)**

```lean
instance : Coe D.Twist D.TameChar
```

## `TameChar.one`

> The trivial character, as a tame character with empty set Q and trivial tame part.

**Abbreviation**

Given parameter $D$, define $\mathord{\text{TameChar.one}}\left(D\right)$ as $\mathord{\text{Twist.toTameChar}}\left(1\right)$ with values of type $\mathord{@}\mathord{\text{TameChar}}\left(P, D\right)$.

$$
\mathord{\text{TameChar.one}}\left(D\right) = \mathord{\text{Twist.toTameChar}}\left(1\right)
$$

**Lean declaration (line 206)**

```lean
abbrev TameChar.one {D} : @TameChar P D := Twist.toTameChar 1
```

## `μ₀`

> The character μ_j⁰ = μ♭(υ^{−h}χ)^j of U(1)(𝔸), with μ♭ = `Data.muFlat`, χ = `Data.χ`, υ
> the restricted splitting character and h the gap.

**Definition**

define $\mathord{\text{μ₀}}$ as $\mathord{\text{D.muFlat}} \cdot \left(\mathord{\text{WeilData.upsilonU1}}^{\left(-\mathord{\text{D.h}} : \mathbb{Z}\right)} \cdot \mathord{\text{D.χ}}\right)^{j}$.

$$
\mathord{\text{μ₀}} = \mathord{\text{D.muFlat}} \cdot \left(\mathord{\text{WeilData.upsilonU1}}^{\left(-\mathord{\text{D.h}} : \mathbb{Z}\right)} \cdot \mathord{\text{D.χ}}\right)^{j}
$$

**Lean declaration (line 210)**

```lean
def μ₀ := D.muFlat * (WeilData.upsilonU1 ^ (-D.h : ℤ) * D.χ) ^ j
```

## `mu₀_hasWeight`

> For every natural number j, the character μ_j⁰ of U(1)(𝔸) has weight −w_j and tame part ω^j.

**Lemma**

$\mathord{\text{D.μ₀}}\left(j\right).\mathord{\text{HasWeight}}\left(\left(-\mathord{\text{D.w}}\left(j, \mathord{\cdot}\right)\right), \mathord{\text{D.ω}}^{\left(j : \mathbb{Z}\right)}\right)$ holds.

$$
\mathord{\text{D.μ₀}}\left(j\right).\mathord{\text{HasWeight}}\left(\left(-\mathord{\text{D.w}}\left(j, \mathord{\cdot}\right)\right), \mathord{\text{D.ω}}^{\left(j : \mathbb{Z}\right)}\right)
$$

**Lean declaration (line 213)**

```lean
lemma mu₀_hasWeight : (D.μ₀ j).HasWeight (-D.w j ·) (D.ω ^ (j : ℤ))
```

## `liftChar`

> For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸).

**Definition**

Given parameter $\mathord{\text{ϑ}}$, $j$, define $\mathord{\text{liftChar}}\left(\mathord{\text{ϑ}}, j\right)$ as $\mathord{\text{D.μ₀}}\left(j\right) \cdot \mathord{\text{TameChar.toAutChar}}\left(\mathord{\text{ϑ}}\right)$.

$$
\mathord{\text{liftChar}}\left(\mathord{\text{ϑ}}, j\right) = \mathord{\text{D.μ₀}}\left(j\right) \cdot \mathord{\text{TameChar.toAutChar}}\left(\mathord{\text{ϑ}}\right)
$$

**Lean declaration (line 218)**

```lean
def liftChar ϑ j := D.μ₀ j * TameChar.toAutChar ϑ
```

## `liftTamePart`

> The family of residue field characters ω_w^j ϑ_w, with ϑ_w the tame part of ϑ; it is the
> tame part of μ_j⁰ϑ.

**Definition**

Given parameter $\mathord{\text{ϑ}}$, natural number $j$, define $\mathord{\text{liftTamePart}}\left(\mathord{\text{ϑ}}, j\right)$ as $\mathord{\text{D.ω}}^{\left(j : \mathbb{Z}\right)} \cdot \mathord{\text{TameChar.ψ}}\left(\mathord{\text{ϑ}}\right)$.

$$
\mathord{\text{liftTamePart}}\left(\mathord{\text{ϑ}}, j\right) = \mathord{\text{D.ω}}^{\left(j : \mathbb{Z}\right)} \cdot \mathord{\text{TameChar.ψ}}\left(\mathord{\text{ϑ}}\right)
$$

**Lean declaration (line 222)**

```lean
def liftTamePart ϑ (j : ℕ) := D.ω ^ (j : ℤ) * TameChar.ψ ϑ
```

## `hasWeight_liftChar`

**Typeclass instance**

Given parameter $\mathord{\text{ϑ}}$, $j$, provide an instance of $\mathord{\text{D.liftChar}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{HasWeight}}\left(\left(-\mathord{\text{D.w}}\left(j, \mathord{\cdot}\right)\right), \mathord{\text{D.liftTamePart}}\left(\mathord{\text{ϑ}}, j\right)\right)$.

$$
\mathord{\text{D.liftChar}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{HasWeight}}\left(\left(-\mathord{\text{D.w}}\left(j, \mathord{\cdot}\right)\right), \mathord{\text{D.liftTamePart}}\left(\mathord{\text{ϑ}}, j\right)\right)
$$

**Lean declaration (line 224)**

```lean
instance hasWeight_liftChar {ϑ j} : (D.liftChar ϑ j).HasWeight (-D.w j ·)
  (D.liftTamePart ϑ j)
```

## `LiftIndex`

> The natural numbers j with 1 ≤ j ≤ m, m the number of lifts; they index the lifts.

**Abbreviation**

define $\mathord{\text{LiftIndex}}$ as $\mathord{\text{Set.Icc}}\left(1, \mathord{\text{D.m}}\right)$.

$$
\mathord{\text{LiftIndex}} = \mathord{\text{Set.Icc}}\left(1, \mathord{\text{D.m}}\right)
$$

**Lean declaration (line 228)**

```lean
abbrev LiftIndex := Set.Icc 1 D.m
```

## `_root_.BlockIndex`

> The disjoint union of S and j copies of T, the index type of Y_j.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 231)**

```lean
@[instance_reducible] def _root_.BlockIndex (S T : Type) | 0 => S | j + 1 => BlockIndex S T j ⊕ T
```

## `_root_.BlockIndex.firstBlock`

> The inclusion of the first block S into the union of S and j copies of T.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 234)**

```lean
def _root_.BlockIndex.firstBlock : ∀ j,
  S ↪ BlockIndex S T j | 0 => .refl _ | j + 1 => (BlockIndex.firstBlock j).trans .inl
```

## `_root_.BlockIndex.equivSum`

> Given a bijection ν from S to α, a chosen bijection from `BlockIndex` S T j to the disjoint
> union of α and {0, …, j − 1} × T; for j = 0 it is ν.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 239)**

```lean
def _root_.BlockIndex.equivSum (ν : S ≃ α) : ∀ j, BlockIndex S T j ≃ α ⊕ Fin j × T
  | 0 => ν.trans (.symm (.sumEmpty ..))
  | j + 1 => (Cardinal.eq.1 (by simp! [(BlockIndex.equivSum ν j).cardinal_eq]; ring)).some
```

## `_root_.instFintypeYT`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 245)**

```lean
instance _root_.instFintypeYT :
    ∀ j, Fintype (BlockIndex S T j) | 0 => ‹_› | j + 1 => @instFintypeSum _ T (instFintypeYT j) _
```

## `_root_.BlockIndex.card`

**Lemma**

$\mathord{\text{Fintype.card}}\left(\mathord{\text{BlockIndex}}\left(S, T, j\right)\right)$ equals $\mathord{\text{Fintype.card}}\left(S\right) + j \cdot \mathord{\text{Fintype.card}}\left(T\right)$.

$$
\mathord{\text{Fintype.card}}\left(\mathord{\text{BlockIndex}}\left(S, T, j\right)\right) = \mathord{\text{Fintype.card}}\left(S\right) + j \cdot \mathord{\text{Fintype.card}}\left(T\right)
$$

**Lean declaration (line 248)**

```lean
@[simp] lemma _root_.BlockIndex.card : Fintype.card (BlockIndex S T j) = Fintype.card S + j *
  Fintype.card T
```

## `ϱ`

> The natural number ⌊m/2⌋ − 1 (truncated at zero), where m is the number of lifts.

**Definition**

define $\mathord{\text{ϱ}}$ as $\frac{\mathord{\text{D.m}}}{2} - 1$.

$$
\mathord{\text{ϱ}} = \frac{\mathord{\text{D.m}}}{2} - 1
$$

**Lean declaration (line 252)**

```lean
def ϱ := D.m / 2 - 1
```

## `InitIndex`

> The basis indices of X_j other than the last: a set with n_j − 1 elements.

**Abbreviation**

define $\mathord{\text{InitIndex}}$ as $\mathord{\text{Fin}}\left(\mathord{\text{D.n}}\left(j\right) - 1\right)$.

$$
\mathord{\text{InitIndex}} = \mathord{\text{Fin}}\left(\mathord{\text{D.n}}\left(j\right) - 1\right)
$$

**Lean declaration (line 255)**

```lean
abbrev InitIndex := Fin (D.n j - 1)
```

## `X`

> The basis index set of X_j: n_j − 1 indices together with one extra point for the last basis
> vector e.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 259)**

```lean
abbrev X := D.InitIndex j ⊕ Unit
```

## `shape`

> The shape of Y₀: ϱ = `Data.ϱ` hyperbolic planes, the basis indices of X₀, and the last
> of them as distinguished index.

**Abbreviation**

define $\mathord{\text{shape}}$ as $\left\langle \mathord{\text{D.ϱ}}, \mathord{\text{D.X}}\left(0\right), \mathord{\text{.inr}}\left(\left(\right)\right) \right\rangle$ with values of type $\mathord{\text{Shape}}$.

$$
\mathord{\text{shape}} = \left\langle \mathord{\text{D.ϱ}}, \mathord{\text{D.X}}\left(0\right), \mathord{\text{.inr}}\left(\left(\right)\right) \right\rangle
$$

**Lean declaration (line 263)**

```lean
abbrev shape : Shape := ⟨D.ϱ, D.X 0, .inr ()⟩
```

## `RowIndex`

> The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
> e*_ϱ.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 267)**

```lean
@[reducible] def RowIndex := D.shape.BesselIndex deriving DecidableEq, Fintype
```

## `Y`

> The basis index set of Y_j: block R followed by j blocks of t indices each.

**Abbreviation**

define $Y$ as $\mathord{\text{BlockIndex}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{Fin}}\left(\mathord{\text{D.t}}\right), j\right)$.

$$
Y = \mathord{\text{BlockIndex}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{Fin}}\left(\mathord{\text{D.t}}\right), j\right)
$$

**Lean declaration (line 270)**

```lean
abbrev Y := BlockIndex D.RowIndex (Fin D.t) j
```

## `card_rowIndex`

> The basis index set `Data.RowIndex` of Y₀ has exactly r elements, r the rank parameter of the
> data.

**Lemma**

$\mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right)$ equals $\mathord{\text{D.r}}$.

$$
\mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right) = \mathord{\text{D.r}}
$$

**Lean declaration (line 274)**

```lean
lemma card_rowIndex : Fintype.card D.RowIndex = D.r
```

## `Instance 7`

**Typeclass instance**

Given parameter $u$, $l$, an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.r}}, l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right), l\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right), l\right)
$$

**Lean declaration (line 276)**

```lean
instance {u l} [D.HasLogBound u D.r l] : D.HasLogBound u (Fintype.card D.RowIndex) l
```

## `basisNumber`

> A chosen numbering of the basis indices of Y₀: a bijection from `Data.RowIndex` to {0, …, r −
> 1}.

**Definition**

define $\mathord{\text{basisNumber}}$ as $\mathord{\text{Fintype.equivFinOfCardEq}}\left(\mathord{\text{D.card\_rowIndex}}\right)$.

$$
\mathord{\text{basisNumber}} = \mathord{\text{Fintype.equivFinOfCardEq}}\left(\mathord{\text{D.card\_rowIndex}}\right)
$$

**Lean declaration (line 281)**

```lean
def basisNumber := Fintype.equivFinOfCardEq D.card_rowIndex
```

## `paramW`

> Twice the entry of ς = `Data.rowParameter` at τ numbered by i: the doubled parameter on the
> spaces W_j of signs `Data.signsW` and on Y₀.

**Definition**

Given parameter $\tau$, $i$, define $\mathord{\text{paramW}}\left(\tau, i\right)$ as $2 \cdot \mathord{\text{D.rowParameter}}\left(\tau, \mathord{\text{D.basisNumber}}\left(i\right)\right)$.

$$
\mathord{\text{paramW}}\left(\tau, i\right) = 2 \cdot \mathord{\text{D.rowParameter}}\left(\tau, \mathord{\text{D.basisNumber}}\left(i\right)\right)
$$

**Lean declaration (line 285)**

```lean
def paramW τ i := 2 * D.rowParameter τ (D.basisNumber i)
```

## `entrySign`

> The sign (−1)^{o + a + min(a − o, j)} of natural numbers o, j, a, with a − o truncated at
> zero.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 289)**

```lean
def entrySign : ℕ → ℕ → ℕ → ℤˣ | o + 1, 0, a => -entrySign o 0 a | o, j, a => (-1) ^ (o + a + min (a - o) j)
```

## `ite_odd_eq_sub_emod`

**Lemma**

For any integer $y$, $\mathord{\text{ite}}\left(j \bmod 2 = 1, y - 1, y\right)$ equals $y - j \bmod 2$.

$$
\begin{gathered}
\forall\, y\in \mathbb{Z}, \\
\mathord{\text{ite}}\left(j \bmod 2 = 1, y - 1, y\right) = y - j \bmod 2
\end{gathered}
$$

**Lean declaration (line 291)**

```lean
lemma ite_odd_eq_sub_emod (y : ℤ) : ite (j % 2 = 1) (y - 1) y = y - j % 2
```

## `signsW`

> Signs ±1 for W_j on the indices i of Y₀: −1 when `Data.basisNumber` i + 1 ≥ k + j, and +1
> otherwise.

**Definition**

Given parameter $i$, define $\mathord{\text{signsW}}\left(i\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{D.posRank}}\left(j\right) \le \mathord{\text{D.basisNumber}}\left(i\right), \left(-1 : \mathord{\text{ℤˣ}}\right), 1\right)$.

$$
\mathord{\text{signsW}}\left(i\right) = \mathord{\text{ite}}\left(\mathord{\text{D.posRank}}\left(j\right) \le \mathord{\text{D.basisNumber}}\left(i\right), \left(-1 : \mathord{\text{ℤˣ}}\right), 1\right)
$$

**Lean declaration (line 295)**

```lean
def signsW i := ite (D.posRank j ≤ D.basisNumber i) (-1 : ℤˣ) 1
```

## `chosen`

> The map sending a pair (i, w), with w in the i-th family of places above g, to the
> underlying finite place w of E.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 299)**

```lean
def chosen (x : Σ i, D.ChosenPlace i) := x.2.1
```

## `G`

> The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above g₀ and g₁.

**Abbreviation**

define $G$ as $\forall\, x,\quad \mathord{\text{GL}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(x\right)\right)\right)$.

$$
G = \forall\, x,\quad \mathord{\text{GL}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(x\right)\right)\right)
$$

**Lean declaration (line 302)**

```lean
abbrev G := ∀ x, GL D.RowIndex (ResField (D.chosen x))
```

## `Instance 8`

**Typeclass instance**

Given parameter $i$, provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{D.ChosenPlace}}\left(i\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{D.ChosenPlace}}\left(i\right)\right)
$$

**Lean declaration (line 304)**

```lean
instance (i) : Fintype (D.ChosenPlace i)
```

## `goodTupleFamilies`

> The finite set of families of monic polynomials c_w of degree r over the residue fields at
> the chosen places w above g₀, g₁ that lie in `goodTuples` over each g_i.

**Definition**

define $\mathord{\text{goodTupleFamilies}}$ as $\mathord{\text{Fintype.piFinset}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{goodTuples}}\left(\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right), \mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{Equiv.piCurry}}\left(i, w \mapsto \mathord{\text{Polynomial}}\left(\mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(\left\langle i, w \right\rangle\right)\right)\right)\right).\mathord{\text{symm.toEmbedding}}\right)$.

$$
\mathord{\text{goodTupleFamilies}} = \mathord{\text{Fintype.piFinset}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{goodTuples}}\left(\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right), \mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{Equiv.piCurry}}\left(i, w \mapsto \mathord{\text{Polynomial}}\left(\mathord{\text{ResField}}\left(\mathord{\text{D.chosen}}\left(\left\langle i, w \right\rangle\right)\right)\right)\right).\mathord{\text{symm.toEmbedding}}\right)
$$

**Lean declaration (line 308)**

```lean
def goodTupleFamilies :=
  (Fintype.piFinset fun _ ↦ goodTuples (P.Mω D.s) (Fintype.card D.RowIndex)).map
  (Equiv.piCurry fun i w ↦ Polynomial (ResField (D.chosen ⟨i, w⟩))).symm.toEmbedding
```

## `e₀`

> The element e₀ of ℂ[𝖦], the sum of `tupleIdem` c over c in `goodTupleFamilies` for the integer
> `Parameters.Mω`.

**Definition**

define $\mathord{\text{e₀}}$ as $\sum_{c \in \mathord{\text{D.goodTupleFamilies}}} \mathord{\text{tupleIdem}}\left(\mathord{\text{D.RowIndex}}, c\right)$.

$$
\mathord{\text{e₀}} = \sum_{c \in \mathord{\text{D.goodTupleFamilies}}} \mathord{\text{tupleIdem}}\left(\mathord{\text{D.RowIndex}}, c\right)
$$

**Lean declaration (line 314)**

```lean
def e₀ := ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c
```

## Lean context

```lean
noncomputable section

open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial

variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}

namespace Data

variable [Fintype S] [Fintype T] {P : Parameters} (D : Data P) (j : ℕ)
```
