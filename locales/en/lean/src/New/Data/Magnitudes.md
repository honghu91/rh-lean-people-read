# Mathematical notes on `Magnitudes.lean`

Source file `src/New/Data/Magnitudes.lean`

Declarations identified: 71.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> This file: Logarithmic size calculus (upper and lower exponent bounds) for the parameters of the
> data.

## `HasLogBound`

> A bound on the size of the real F on a logarithmic scale: |F| ≤ exp(l) if u is true, and
> exp(l) ≤ F if u is false.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 18)**

```lean
class HasLogBound (D : Data P) (u : Bool) F (l :
  outParam ℝ) where out : ite u (|F| ≤ exp l) (exp l ≤ F)
```

## `c_ge`

**Lemma**

$64$ is less than or equal to $\mathord{\text{P.c}}$ and ($\mathord{\text{P.N₀}}$ is less than or equal to $\mathord{\text{P.c}}$ and ($\mathord{\text{P.d}}$ is less than or equal to $\mathord{\text{P.c}}$ and $\varphi\left(\mathord{\text{P.N₀}}\right)$ is less than or equal to $\mathord{\text{P.c}}$)).

$$
64 \le \mathord{\text{P.c}} \land \mathord{\text{P.N₀}} \le \mathord{\text{P.c}} \land \mathord{\text{P.d}} \le \mathord{\text{P.c}} \land \varphi\left(\mathord{\text{P.N₀}}\right) \le \mathord{\text{P.c}}
$$

**Lean declaration (line 21)**

```lean
lemma c_ge : 64 ≤ P.c ∧ P.N₀ ≤ P.c ∧ P.d ≤ P.c ∧ φ P.N₀ ≤ P.c
```

## `r_odd`

**Lemma**

$\mathord{\text{Odd}}\left(\mathord{\text{D.r}}\right)$ holds.

$$
\mathord{\text{Odd}}\left(\mathord{\text{D.r}}\right)
$$

**Lean declaration (line 27)**

```lean
lemma r_odd : Odd D.r
```

## `m_even`

> The number m of the data is even.

**Lemma**

$\mathord{\text{Even}}\left(\mathord{\text{D.m}}\right)$ holds.

$$
\mathord{\text{Even}}\left(\mathord{\text{D.m}}\right)
$$

**Lean declaration (line 30)**

```lean
lemma m_even : Even D.m
```

## `placeClass_of_thick`

**Lemma**

For any parameter $\sigma$, if $\sigma$ belongs to $\mathord{\text{D.thick}}$, then $\mathord{\text{P.placeClass}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{rfl}} \right\rangle, \sigma\right)$ equals $-1$.

$$
\begin{gathered}
\forall\, \sigma, \\
\sigma \in \mathord{\text{D.thick}}\;\Longrightarrow \\
\mathord{\text{P.placeClass}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{rfl}} \right\rangle, \sigma\right) = -1
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma placeClass_of_thick : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1
```

## `HasLogUpper`

> For reals F and l, the statement that |F| ≤ exp(l).

**Abbreviation**

define $\mathord{\text{HasLogUpper}}$ as $\mathord{\text{D.HasLogBound}}\left(\mathord{\text{true}}\right)$.

$$
\mathord{\text{HasLogUpper}} = \mathord{\text{D.HasLogBound}}\left(\mathord{\text{true}}\right)
$$

**Lean declaration (line 38)**

```lean
abbrev HasLogUpper := D.HasLogBound true
```

## `HasLogLower`

> For reals F and l, the statement that exp(l) ≤ F.

**Abbreviation**

define $\mathord{\text{HasLogLower}}$ as $\mathord{\text{D.HasLogBound}}\left(\mathord{\text{false}}\right)$.

$$
\mathord{\text{HasLogLower}} = \mathord{\text{D.HasLogBound}}\left(\mathord{\text{false}}\right)
$$

**Lean declaration (line 41)**

```lean
abbrev HasLogLower := D.HasLogBound false
```

## `HasLogBound.pos`

**Lemma**

assuming an instance of $\mathord{\text{D.HasLogLower}}\left(F, l\right)$ is available, $0$ is less than $F$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{D.HasLogLower}}\left(F, l\right)\right], \\
0 < F
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F
```

## `HasLogBound.of_mem_Icc`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 49)**

```lean
lemma HasLogBound.of_mem_Icc {l} (G H := F) [D.HasLogLower G l] [D.HasLogUpper H l'] (e :
  F ∈ Icc G H := by simp) (a : ite u (l' ≤ c)
  (c ≤ l) := by cases u <;> grind [D.scale]) : HasLogBound D u F c := by grind [=_ exp_le_exp]
```

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 53)**

```lean
instance (priority := low) hasLogBound_natCast [NeZero A] :
  HasLogBound D u A (ite u A 0) := by grind
```

## `Instance 2`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 56)**

```lean
instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (ite u ofNat(A) 0) :=
  hasLogBound_natCast
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, 1, 0\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, 1, 0\right)
$$

**Lean declaration (line 59)**

```lean
instance : HasLogBound D u 1 0
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{c.exp}}, c\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{c.exp}}, c\right)
$$

**Lean declaration (line 61)**

```lean
instance : HasLogBound D u c.exp c
```

## `hasLogBound_mul`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, F \cdot G, l + l'\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, F \cdot G, l + l'\right)
$$

**Lean declaration (line 63)**

```lean
instance hasLogBound_mul : HasLogBound D u (F * G) (l + l')
```

## `hasLogBound_add`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, F + G, \mathord{\text{max}}\left(l, l'\right) + \mathord{\text{ite}}\left(u, 1, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, F + G, \mathord{\text{max}}\left(l, l'\right) + \mathord{\text{ite}}\left(u, 1, 0\right)\right)
$$

**Lean declaration (line 65)**

```lean
instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + ite u 1 0)
```

## `Instance 5`

**Typeclass instance**

Given an instance of $\mathord{\text{D.HasLogLower}}\left(F, l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(F^{-1}, -l\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(F^{-1}, -l\right)
$$

**Lean declaration (line 68)**

```lean
instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l)
```

## `Instance 6`

**Typeclass instance**

Given an instance of $\mathord{\text{D.HasLogUpper}}\left(F, l\right)$ is available, an instance of $\mathord{\text{D.HasLogLower}}\left(F, l'\right)$ is available, provide an instance of $\mathord{\text{D.HasLogLower}}\left(F^{-1}, -l\right)$.

$$
\mathord{\text{D.HasLogLower}}\left(F^{-1}, -l\right)
$$

**Lean declaration (line 70)**

```lean
instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l)
```

## `Instance 7`

**Typeclass instance**

Given an instance of $\mathord{\text{HasLogBound}}\left(D, u, G^{-1}, l'\right)$ is available, provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \frac{F}{G}, l + l'\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \frac{F}{G}, l + l'\right)
$$

**Lean declaration (line 72)**

```lean
instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l')
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, F^{A}, A \cdot l\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, F^{A}, A \cdot l\right)
$$

**Lean declaration (line 74)**

```lean
instance : HasLogBound D u (F ^ A) (A * l)
```

## `Instance 9`

This declaration is shown in the original Lean. Unsupported symbol √.

**Lean declaration (line 76)**

```lean
instance : HasLogBound D u √F (l / 2) := by grind [exp_half, abs_le_sqrt, Real.le_sqrt]
```

## `Instance 10`

**Typeclass instance**

Given an instance of $\mathord{\text{HasLogBound}}\left(D, u, A \cdot B, l\right)$ is available, provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \uparrow \left(A \cdot B\right), l\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \uparrow \left(A \cdot B\right), l\right)
$$

**Lean declaration (line 78)**

```lean
instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l
```

## `Instance 11`

**Typeclass instance**

Given an instance of $\mathord{\text{HasLogBound}}\left(D, u, A + B, l\right)$ is available, provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \uparrow \left(A + B\right), l\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \uparrow \left(A + B\right), l\right)
$$

**Lean declaration (line 80)**

```lean
instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l
```

## `Instance 12`

**Typeclass instance**

Given an instance of $\mathord{\text{HasLogBound}}\left(D, u, A^{B}, l\right)$ is available, provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \uparrow \left(A^{B}\right), l\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \uparrow \left(A^{B}\right), l\right)
$$

**Lean declaration (line 82)**

```lean
instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l
```

## `Instance 13`

This declaration is shown in the original Lean. Unsupported symbol ⌈.

**Lean declaration (line 84)**

```lean
instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (ite u c l) := by grind
```

## `Instance 14`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.logB}}, \mathord{\text{D.logB.log}}\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.logB}}, \mathord{\text{D.logB.log}}\right)
$$

**Lean declaration (line 86)**

```lean
instance : HasLogBound D u D.logB D.logB.log
```

## `Instance 15`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.logX₁}}, \mathord{\text{D.logX₁.log}}\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.logX₁}}, \mathord{\text{D.logX₁.log}}\right)
$$

**Lean declaration (line 88)**

```lean
instance : HasLogBound D u D.logX₁ D.logX₁.log
```

## `Instance 16`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.s}}, \mathord{\text{D.logX₁.log}}\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.s}}, \mathord{\text{D.logX₁.log}}\right)
$$

**Lean declaration (line 90)**

```lean
instance : D.HasLogUpper D.s D.logX₁.log
```

## `hasLogUpper_of_abs_le`

**Lemma**

if $\left\lvert G \right\rvert$ is less than or equal to $F$, then $\mathord{\text{D.HasLogUpper}}\left(G, l\right)$ holds.

$$
\begin{gathered}
\left\lvert G \right\rvert \le F\;\Longrightarrow \\
\mathord{\text{D.HasLogUpper}}\left(G, l\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma hasLogUpper_of_abs_le : |G| ≤ F → D.HasLogUpper G l
```

## `hasLogUpper_of_le_of_nonneg`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 96)**

```lean
lemma hasLogUpper_of_le_of_nonneg (e : G ≤ F) (h : 0 ≤ G := by positivity) :
  D.HasLogUpper G l := by grind
```

## `Instance 17`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 99)**

```lean
instance : D.HasLogUpper |F| l := by grind
```

## `Instance 18`

**Typeclass instance**

Given an instance of $\mathord{\text{D.HasLogUpper}}\left(G, l'\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(F - G, \mathord{\text{max}}\left(l, l'\right) + 1\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(F - G, \mathord{\text{max}}\left(l, l'\right) + 1\right)
$$

**Lean declaration (line 101)**

```lean
instance [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1)
```

## `Instance 19`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 104)**

```lean
instance (priority := low) [D.HasLogLower F l'] :
  D.HasLogUpper F.log (max (99 + D.logB.log) (max l (-l') - 99 *
  D.logB) + 1) := hasLogUpper_of_abs_le (F := 99 * D.logB + exp _) (by grind [exp_le_exp])
```

## `hasLogUpper_of_le`

**Lemma**

if $B$ is less than or equal to $A$, then $\mathord{\text{D.HasLogUpper}}\left(B, l\right)$ holds.

$$
\begin{gathered}
B \le A\;\Longrightarrow \\
\mathord{\text{D.HasLogUpper}}\left(B, l\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma hasLogUpper_of_le : B ≤ A → D.HasLogUpper B l
```

## `hasLogLower_of_le`

**Lemma**

if $G$ is less than or equal to $F$, then $\mathord{\text{D.HasLogLower}}\left(F, l'\right)$ holds.

$$
\begin{gathered}
G \le F\;\Longrightarrow \\
\mathord{\text{D.HasLogLower}}\left(F, l'\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma hasLogLower_of_le : G ≤ F → D.HasLogLower F l'
```

## `lt_of_hasLogBound`

**Lemma**

$F$ is less than $G$.

$$
F < G
$$

**Lean declaration (line 117)**

```lean
protected lemma lt_of_hasLogBound : F < G
```

## `le_of_hasLogBound`

> If |F| ≤ exp l, exp l' ≤ G and l < l', then F ≤ G. The exponents are found by instance search,
> and l < l' is by default proved from the scale conditions of the data.

**Lemma**

$F$ is less than or equal to $G$.

$$
F \le G
$$

**Lean declaration (line 121)**

```lean
protected lemma le_of_hasLogBound : F ≤ G
```

## `nat_lt_of_hasLogBound`

**Lemma**

$A$ is less than $B$.

$$
A < B
$$

**Lean declaration (line 123)**

```lean
lemma nat_lt_of_hasLogBound : A < B
```

## `nat_le_of_hasLogBound`

**Lemma**

$A$ is less than or equal to $B$.

$$
A \le B
$$

**Lean declaration (line 125)**

```lean
lemma nat_le_of_hasLogBound : A ≤ B
```

## `Instance 20`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \pi, \mathord{\text{ite}}\left(u, 4, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \pi, \mathord{\text{ite}}\left(u, 4, 0\right)\right)
$$

**Lean declaration (line 129)**

```lean
instance : HasLogBound D u π (ite u 4 0)
```

## `Instance 21`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.m}}, \frac{\mathord{\text{D.logX}}}{2} + \mathord{\text{ite}}\left(u, 2, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.m}}, \frac{\mathord{\text{D.logX}}}{2} + \mathord{\text{ite}}\left(u, 2, 0\right)\right)
$$

**Lean declaration (line 131)**

```lean
instance : HasLogBound D u D.m (D.logX / 2 + ite u 2 0)
```

## `Instance 22`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.r}}, 5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 3, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.r}}, 5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 3, 0\right)\right)
$$

**Lean declaration (line 133)**

```lean
instance : HasLogBound D u D.r (5 * D.logX + ite u 3 0)
```

## `Instance 23`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{P.c}}, \mathord{\text{D.logB.log}}\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{P.c}}, \mathord{\text{D.logB.log}}\right)
$$

**Lean declaration (line 135)**

```lean
instance : D.HasLogUpper P.c D.logB.log
```

## `le_m`

**Lemma**

$10000$ is less than or equal to $\mathord{\text{D.m}}$.

$$
10000 \le \mathord{\text{D.m}}
$$

**Lean declaration (line 137)**

```lean
lemma le_m : 10000 ≤ D.m
```

## `r_add`

**Lemma**

$\mathord{\text{D.r}} + 1$ equals $\mathord{\text{D.k}} + \mathord{\text{D.m}}$.

$$
\mathord{\text{D.r}} + 1 = \mathord{\text{D.k}} + \mathord{\text{D.m}}
$$

**Lean declaration (line 139)**

```lean
@[grind! .] lemma r_add : D.r + 1 = D.k + D.m
```

## `k_le_r`

**Lemma**

$\mathord{\text{D.k}}$ is less than or equal to $\mathord{\text{D.r}}$.

$$
\mathord{\text{D.k}} \le \mathord{\text{D.r}}
$$

**Lean declaration (line 141)**

```lean
lemma k_le_r : D.k ≤ D.r
```

## `Instance 24`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.k}}, 5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 3, -2\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.k}}, 5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 3, -2\right)\right)
$$

**Lean declaration (line 143)**

```lean
instance : HasLogBound D u D.k (5 * D.logX + ite u 3 (-2))
```

## `Instance 25`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.t}}, 5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 8, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.t}}, 5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 8, 0\right)\right)
$$

**Lean declaration (line 146)**

```lean
instance : HasLogBound D u D.t (5 * D.logX + ite u 8 0)
```

## `Instance 26`

**Typeclass instance**

Given an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.m}}^{22}, l\right)$ is available, provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{ofNat}}\left(2\right)^{\mathord{\text{D.s}}}, l\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{ofNat}}\left(2\right)^{\mathord{\text{D.s}}}, l\right)
$$

**Lean declaration (line 148)**

```lean
instance [HasLogBound D u (D.m ^ 22) l] :
  HasLogBound D u (ofNat(2) ^ D.s) l
```

## `Instance 27`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{towerDeg}}\left(\mathord{\text{D.s}}\right), 11 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, \frac{\mathord{\text{D.logB.log}}}{5}, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{towerDeg}}\left(\mathord{\text{D.s}}\right), 11 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, \frac{\mathord{\text{D.logB.log}}}{5}, 0\right)\right)
$$

**Lean declaration (line 151)**

```lean
instance : HasLogBound D u (towerDeg D.s) (11 * D.logX + ite u (D.logB.log / 5) 0)
```

## `hasLogBound_f`

> `x¹¹ ≤ f ≤ e^c x¹¹ (log b)^{1/5}`.

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.f}}, 11 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, \frac{\mathord{\text{D.logB.log}}}{5} + \mathord{\text{P.c}}, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.f}}, 11 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, \frac{\mathord{\text{D.logB.log}}}{5} + \mathord{\text{P.c}}, 0\right)\right)
$$

**Lean declaration (line 155)**

```lean
instance hasLogBound_f : HasLogBound D u D.f (11 * D.logX + ite u (D.logB.log / 5 + P.c) 0)
```

## `Instance 28`

**Typeclass instance**

Given parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{D.Φ}}\right)$ $S$, an instance of $\mathord{\text{D.HasLogUpper}}\left(\mathord{\text{D.f}}, l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\#S, l\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\#S, l\right)
$$

**Lean declaration (line 158)**

```lean
instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l
```

## `Instance 29`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right), 5.5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 12, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right), 5.5 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 12, 0\right)\right)
$$

**Lean declaration (line 161)**

```lean
instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + ite u 12 0)
```

## `Instance 30`

**Typeclass instance**

Given parameter $i$, provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.g}}\left(i\right), \mathord{\text{ite}}\left(u, 11, 10\right) \cdot \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.g}}\left(i\right), \mathord{\text{ite}}\left(u, 11, 10\right) \cdot \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 163)**

```lean
instance (i) : HasLogBound D u (D.g i) (ite u 11 10 * D.logB)
```

## `Instance 31`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.gProd}}, \mathord{\text{ite}}\left(u, 22, 20\right) \cdot \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.gProd}}, \mathord{\text{ite}}\left(u, 22, 20\right) \cdot \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 165)**

```lean
instance : HasLogBound D u D.gProd (ite u 22 20 * D.logB)
```

## `roundUp_mem_Icc`

> If the real number F satisfies exp(l) ≤ F for some real l, so that F > 0, then the rounded
> value N₁⌈F/N₁⌉ (`Data.roundUp`) lies in the closed interval [F, F + N₁].

**Lemma**

assuming an instance of $\mathord{\text{D.HasLogLower}}\left(F, l\right)$ is available, $\uparrow \mathord{\text{D.roundUp}}\left(F\right)$ belongs to $\mathord{\text{Icc}}\left(F, F + \mathord{\text{D.N₁}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{D.HasLogLower}}\left(F, l\right)\right], \\
\uparrow \mathord{\text{D.roundUp}}\left(F\right) \in \mathord{\text{Icc}}\left(F, F + \mathord{\text{D.N₁}}\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma roundUp_mem_Icc [D.HasLogLower F l] : ↑(D.roundUp F) ∈ Icc F (F + D.N₁)
```

## `Instance 32`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.h₂}}, 40 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 25, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.h₂}}, 40 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 25, 0\right)\right)
$$

**Lean declaration (line 173)**

```lean
instance : HasLogBound D u D.h₂ (40 * D.logX + ite u 25 0)
```

## `Instance 33`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.h}}, 40 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 27, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.h}}, 40 \cdot \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 27, 0\right)\right)
$$

**Lean declaration (line 175)**

```lean
instance : HasLogBound D u D.h (40 * D.logX + ite u 27 0)
```

## `Instance 34`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.a}}, \mathord{\text{D.logB}} + \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 1, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.a}}, \mathord{\text{D.logB}} + \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 1, 0\right)\right)
$$

**Lean declaration (line 177)**

```lean
instance : HasLogBound D u D.a (D.logB + D.logX + ite u 1 0)
```

## `Instance 35`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.b₁}}, \mathord{\text{D.logB}} + \mathord{\text{ite}}\left(u, 2, -2\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.b₁}}, \mathord{\text{D.logB}} + \mathord{\text{ite}}\left(u, 2, -2\right)\right)
$$

**Lean declaration (line 179)**

```lean
instance : HasLogBound D u D.b₁ (D.logB + ite u 2 (-2))
```

## `Instance 36`

**Typeclass instance**

provide an instance of $\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.b₂}}, \mathord{\text{D.logB}} - \mathord{\text{D.logX₁}} + \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 2, 0\right)\right)$.

$$
\mathord{\text{HasLogBound}}\left(D, u, \mathord{\text{D.b₂}}, \mathord{\text{D.logB}} - \mathord{\text{D.logX₁}} + \mathord{\text{D.logX}} + \mathord{\text{ite}}\left(u, 2, 0\right)\right)
$$

**Lean declaration (line 181)**

```lean
instance : HasLogBound D u D.b₂ (D.logB - D.logX₁ + D.logX + ite u 2 0)
```

## `Instance 37`

**Typeclass instance**

Given parameter $\kappa$, $S$, parameter of type $\kappa \to \mathbb{R}$ $v$, an instance of $\mathord{\text{D.HasLogUpper}}\left(\#S, l\right)$ is available, an instance of $\forall\, y,\quad \mathord{\text{D.HasLogUpper}}\left(v\left(y\right), l'\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\sum_{y \in S} v\left(y\right), l + l'\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\sum_{y \in S} v\left(y\right), l + l'\right)
$$

**Lean declaration (line 184)**

```lean
instance {κ S} {v : κ → ℝ} [D.HasLogUpper #S l] [g : ∀ y, D.HasLogUpper (v y) l'] :
  D.HasLogUpper (∑ y ∈ S, v y) (l + l')
```

## `Instance 38`

**Typeclass instance**

Given an instance of $\mathord{\text{D.HasLogUpper}}\left(\left\lvert \mathord{\text{log}}\left(F\right) \right\rvert + \left\lvert \mathord{\text{log}}\left(G\right) \right\rvert, l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\left(F \cdot G\right).\mathord{\text{log}}, l\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\left(F \cdot G\right).\mathord{\text{log}}, l\right)
$$

**Lean declaration (line 188)**

```lean
instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (F * G).log l
```

## `Instance 39`

**Typeclass instance**

Given an instance of $\mathord{\text{D.HasLogUpper}}\left(A \cdot \mathord{\text{log}}\left(F\right), l\right)$ is available, provide an instance of $\mathord{\text{D.HasLogUpper}}\left(\left(F^{A}\right).\mathord{\text{log}}, l\right)$.

$$
\mathord{\text{D.HasLogUpper}}\left(\left(F^{A}\right).\mathord{\text{log}}, l\right)
$$

**Lean declaration (line 190)**

```lean
instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (F ^ A).log l
```

## `Instance 40`

This declaration is shown in the original Lean. Expected ), found !.

**Lean declaration (line 192)**

```lean
instance [D.HasLogUpper (A * .log A) l] : D.HasLogUpper (log A !) l :=
  hasLogUpper_of_le_of_nonneg (by grw [factorial_le_pow, cast_pow])
```

## `hundred_mul_m_le_k`

**Lemma**

$100 \cdot \mathord{\text{D.m}}$ is less than or equal to $\mathord{\text{D.k}}$.

$$
100 \cdot \mathord{\text{D.m}} \le \mathord{\text{D.k}}
$$

**Lean declaration (line 195)**

```lean
lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k
```

## `k_pos`

**Lemma**

$0$ is less than $\mathord{\text{D.k}}$.

$$
0 < \mathord{\text{D.k}}
$$

**Lean declaration (line 197)**

```lean
@[simp] lemma k_pos : 0 < D.k
```

## `n_mono`

**Lemma**

$\mathord{\text{Monotone}}\left(\mathord{\text{D.n}}\right)$ holds.

$$
\mathord{\text{Monotone}}\left(\mathord{\text{D.n}}\right)
$$

**Lean declaration (line 199)**

```lean
lemma n_mono : Monotone D.n
```

## `k_even`

**Lemma**

$\mathord{\text{Even}}\left(\mathord{\text{D.k}}\right)$ holds.

$$
\mathord{\text{Even}}\left(\mathord{\text{D.k}}\right)
$$

**Lean declaration (line 201)**

```lean
lemma k_even : Even D.k
```

## `t_odd`

**Lemma**

$\mathord{\text{Odd}}\left(\mathord{\text{D.t}}\right)$ holds.

$$
\mathord{\text{Odd}}\left(\mathord{\text{D.t}}\right)
$$

**Lean declaration (line 205)**

```lean
lemma t_odd : Odd D.t
```

## `r_add_six_le_t`

**Lemma**

$\mathord{\text{D.r}} + 6$ is less than or equal to $\mathord{\text{D.t}}$.

$$
\mathord{\text{D.r}} + 6 \le \mathord{\text{D.t}}
$$

**Lean declaration (line 207)**

```lean
lemma r_add_six_le_t : D.r + 6 ≤ D.t
```

## `k_add_t_add_one_le_h₂`

> The number k + t + 1 is at most the half-gap h₂ = r⁸.

**Lemma**

$\mathord{\text{D.k}} + \mathord{\text{D.t}} + 1$ is less than or equal to $\mathord{\text{D.h₂}}$.

$$
\mathord{\text{D.k}} + \mathord{\text{D.t}} + 1 \le \mathord{\text{D.h₂}}
$$

**Lean declaration (line 210)**

```lean
lemma k_add_t_add_one_le_h₂ : D.k + D.t + 1 ≤ D.h₂
```

## Lean context

```lean
noncomputable section

open Real Set Finset Nat NeZero

namespace Data

variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}

attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

attribute [grind! .] c_ge r_odd m_even

section

variable {D} [HasLogBound D u F l] [HasLogBound D u G l']

variable [D.HasLogUpper F l]

variable (D) [D.HasLogUpper A l] [D.HasLogLower G l'] [D.HasLogLower B l']
  (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale])

include D e

end

attribute [grind] t h w

attribute [grind! .] k_add_t_add_one_le_h₂ k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t
```
