# Mathematical notes on `CrudeModularData.lean`

Source file `src/New/Exchange/CrudeModularData.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Part of: Crude denominators and conjugate bounds for theta jets (see New.Rows.MemberKernels).
> 
> Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
> New.Columns.LocalStatement).
> 
> This file: Kernels, data and the definite chain B of the proof, named. The level generator's ideal
> is the product of the chosen primes. Marked primes above a served prime, integral forms, even
> places, counts of low columns. Functions modulo a modulus give crude data, by finite Fourier
> expansion.

## `Data.isLiftWeight_kappa`

> The weight goes up from X_j to X_{j+1} (`IsLiftWeight`): |X_j| < |X_{j+1}|, κ has no column of
> height strictly between them, and `Data.lastEntry` j at τ is ⌊|X_{j+1}|/2⌋ − w_{j+1}(τ) + κ(τ,
> |X_j|).

**Lemma**

For any natural number $j$, $\mathord{\text{IsLiftWeight}}\left(\mathord{\text{D.X}}\left(j\right), \mathord{\text{D.X}}\left(j + 1\right), \mathord{\text{D.κ}}, \left(\left(\frac{\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(j + 1\right)\right)}{2} : \mathbb{N}\right) - \mathord{\text{D.w}}\left(j + 1, \mathord{\cdot}\right)\right), \mathord{\text{D.lastEntry}}\left(j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, j\in \mathbb{N}, \\
\mathord{\text{IsLiftWeight}}\left(\mathord{\text{D.X}}\left(j\right), \mathord{\text{D.X}}\left(j + 1\right), \mathord{\text{D.κ}}, \left(\left(\frac{\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(j + 1\right)\right)}{2} : \mathbb{N}\right) - \mathord{\text{D.w}}\left(j + 1, \mathord{\cdot}\right)\right), \mathord{\text{D.lastEntry}}\left(j\right)\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma Data.isLiftWeight_kappa (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) D.κ ((Fintype.card
  (D.X (j + 1)) / 2 : ℕ) - D.w (j + 1) ·) (D.lastEntry j)
```

## `Data.homX`

> The hermitian space Hom(X_j, X_{j+1}) of the standard definite spaces on the index sets X_j
> and X_{j+1}.

**Abbreviation**

Given natural number $j$, define $\mathord{\text{Data.homX}}\left(j\right)$ as $\mathord{\text{stdSpace}}\left(\mathord{\text{D.E}}, \mathord{\text{D.X}}\left(j\right)\right).\mathord{\text{hom}}\left(\mathord{\text{stdSpace}}\left(\mathord{\text{\_}}, \mathord{\text{D.X}}\left(j + 1\right)\right)\right)$.

$$
\mathord{\text{Data.homX}}\left(j\right) = \mathord{\text{stdSpace}}\left(\mathord{\text{D.E}}, \mathord{\text{D.X}}\left(j\right)\right).\mathord{\text{hom}}\left(\mathord{\text{stdSpace}}\left(\mathord{\text{\_}}, \mathord{\text{D.X}}\left(j + 1\right)\right)\right)
$$

**Lean declaration (line 35)**

```lean
abbrev Data.homX (j : ℕ) := (stdSpace D.E (D.X j)).hom (stdSpace _ (D.X (j + 1)))
```

## `Data.liftKernel`

> The theta kernel of lift j + 1, from forms on X_j to forms on X_{j+1} at the levels
> `Data.columnLevel`, for the character μ_{j+1} twisted by ϑ^{j+1} and scale
> conj(`Data.piG`)·`jetScale`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 40)**

```lean
@[simps! -isSimp ω] def Data.liftKernel (j : ℕ) : Kernel _ (D.X (j + 1)) D.κ (D.lastEntry j)
  (D.lastEntry (j + 1)) (D.columnLevel j) (D.homX j).finitePart := by
  obtain h : (D.chainChar ϑ j.succ).HasWeight .. := D.hasWeight_liftChar
  apply thetaKernel (D.isLiftWeight_kappa j) (star ↑D.piG * P.jetScale D.s)
    (by convert h.hasWeight_rankTwist (n := D.X j); grind [lastEntry]) h.hasWeight_rankTwist
```

## `Data.Translations`

> Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
> that define the data of a chain.

**Abbreviation**

define $\mathord{\text{Data.Translations}}$ as $\forall\, j,\quad \mathord{\text{D.X}}\left(j + 1\right) \times \mathord{\text{D.X}}\left(j\right) \Longrightarrow \mathord{\text{𝔸f}}\left(\mathord{\text{D.E}}\right)$.

$$
\mathord{\text{Data.Translations}} = \forall\, j,\quad \mathord{\text{D.X}}\left(j + 1\right) \times \mathord{\text{D.X}}\left(j\right) \Longrightarrow \mathord{\text{𝔸f}}\left(\mathord{\text{D.E}}\right)
$$

**Lean declaration (line 48)**

```lean
abbrev Data.Translations := ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E
```

## `Data.translateDatum`

> The j-th datum of the tuple x: the normalised vacuum `Parameters.intVacuum` of Hom(X_j, X_{j+1})
> translated by the finite Heisenberg operator of x_j.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 52)**

```lean
def Data.translateDatum (x : D.Translations) j :=
  (homX j).heisFinPart (x j) ⟨P.intVacuum _, SMulMemClass.smul_mem _ (by simp)⟩
```

## `Data.chainComb`

> The linear map ∑_x Ψ(x)·C_x from smooth forms of stage 0 to stage j, where C_x is the chain
> (`chain`) of j theta lifts with data Φ x.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 57)**

```lean
abbrev Data.chainComb (Ψ : D.Translations →₀ ℂ) (Φ : _ → ∀ _, _) j := Ψ.sum fun x ↦
  (· • chain (liftKernel ϑ) (Φ x) j)
```

## `Data.Bμ`

> The map B_μ from columns to algebraic forms on Y_m: the combination ∑_x Ψ(x)·(chain of m
> lifts with the data of x), followed by the restriction `Data.restrictToY`.

**Definition**

Given parameter $\Psi$, define $\mathord{\text{Data.Bμ}}\left(\Psi\right)$ as $\mathord{\text{D.restrictToY}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{chainComb}}, \mathord{\text{ϑ}}, \Psi, \mathord{\text{translateDatum}}, \mathord{\text{\_}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.Column.subtype}}\right)$.

$$
\mathord{\text{Data.Bμ}}\left(\Psi\right) = \mathord{\text{D.restrictToY}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{chainComb}}, \mathord{\text{ϑ}}, \Psi, \mathord{\text{translateDatum}}, \mathord{\text{\_}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.Column.subtype}}\right)
$$

**Lean declaration (line 62)**

```lean
def Data.Bμ Ψ := D.restrictToY ∘ₗ chainComb ϑ Ψ translateDatum _ ∘ₗ D.Column.subtype
```

## `span_piGBar`

> For admissible data D, the ideal of 𝓞_E generated by `Data.piGBar`, the complex conjugate of
> `Data.piG`, is the product, over i = 0, 1, of the prime ideals containing both it and g_i.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 66)**

```lean
lemma span_piGBar (D : Data P) : .span {D.piGBar} = ∏ i, (D.chosen i).1 := by
  ext; simpa [mem_prod_finPlace_iff D.isConjApart_chosen.1, mem_span_singleton,
    ← dvd_iff_Ô D.piGBar_ne_zero, D.range_chosen, dvd_iff_reduceAt_eq_zero fun h ↦
    (D.isChosen_iff.1 h).rec fun _ ↦ (Parameters.intValuation_eq_of_mul_star (D.g_modEq_one _) ·.2
    D.exists_cofactor h)] using! Set.forall_mem_range (f := D.chosen)
```

## `Data.inducedPlace`

> The prime of E above p induced by the embedding ι∘σ of E into ℂ_p.

**Definition**

define $\mathord{\text{Data.inducedPlace}}$ as $\mathord{\text{placeOfEmb}}\left(\mathord{\text{ιₚ.comp}}\left(\Phi\left(\sigma\right)\right)\right)$.

$$
\mathord{\text{Data.inducedPlace}} = \mathord{\text{placeOfEmb}}\left(\mathord{\text{ιₚ.comp}}\left(\Phi\left(\sigma\right)\right)\right)
$$

**Lean declaration (line 73)**

```lean
def Data.inducedPlace := placeOfEmb (ιₚ.comp (Φ σ))
```

## `Data.IsMarked`

> p < x₁ is non-split in K, and Λ is a set of primes of E induced by tops, disjoint from its
> conjugate, and empty unless `Data.IsServed` p holds.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 77)**

```lean
structure Data.IsMarked where
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  served : Λ.Nonempty → D.IsServed p
  served_top : ∀ l ∈ Λ, ∃ τ ∈ D.tops, inducedPlace τ = l
  nonsplit : D.IsSmallNonsplit p
```

## `Data.IsFullMark`

> Λ satisfies `Data.IsMarked` and, for each top τ, contains the prime of E above p induced
> by τ or its conjugate.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 85)**

```lean
structure Data.IsFullMark extends D.IsMarked Λ where
  cover : ∀ τ ∈ D.tops, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ
```

## `Data.integralColumns`

> The O_ι-module of integral columns: the forms φ in `Data.Column` whose value φ(g) has gauge
> (`weylGauge`) at most 1 at g, for every g.

**Abbreviation**

define $\mathord{\text{Data.integralColumns}}$ as $\mathord{\text{integralFormsAt}}\left(\mathord{\text{D.Column}}, 1\right).\mathord{\text{comap}}\left(\mathord{\text{D.Column.subtype.restrictScalars}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{Data.integralColumns}} = \mathord{\text{integralFormsAt}}\left(\mathord{\text{D.Column}}, 1\right).\mathord{\text{comap}}\left(\mathord{\text{D.Column.subtype.restrictScalars}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 90)**

```lean
abbrev Data.integralColumns :=
  (integralFormsAt D.Column 1).comap (D.Column.subtype.restrictScalars _)
```

## `Data.evenPlaces`

> The even places for Λ: the infinite places σ of E whose induced prime `Data.inducedPlace` σ lies
> in Λ.

**Abbreviation**

define $\mathord{\text{Data.evenPlaces}}$ as $\left\{ \sigma \;\middle|\; \mathord{\text{inducedPlace}}\left(\sigma\right) \in \Lambda \right\}$ with values of type $\mathord{\text{Finset}}\left(\mathord{\text{D.Φ}}\right)$.

$$
\mathord{\text{Data.evenPlaces}} = \left\{ \sigma \;\middle|\; \mathord{\text{inducedPlace}}\left(\sigma\right) \in \Lambda \right\}
$$

**Lean declaration (line 95)**

```lean
abbrev Data.evenPlaces : Finset D.Φ := {σ | inducedPlace σ ∈ Λ}
```

## `Data.markExponent`

> The number A_l = a · #{tops inducing the prime l at ι}.

**Definition**

Given parameter $l$, define $\mathord{\text{Data.markExponent}}\left(l\right)$ as $\mathord{\text{D.a}} \cdot \#\left\{ \tau \in \mathord{\text{D.tops}} \;\middle|\; \mathord{\text{inducedPlace}}\left(\tau\right) = l \right\}$.

$$
\mathord{\text{Data.markExponent}}\left(l\right) = \mathord{\text{D.a}} \cdot \#\left\{ \tau \in \mathord{\text{D.tops}} \;\middle|\; \mathord{\text{inducedPlace}}\left(\tau\right) = l \right\}
$$

**Lean declaration (line 98)**

```lean
def Data.markExponent l := D.a * #{τ ∈ D.tops | inducedPlace τ = l}
```

## `Data.lowColumns`

> The number of columns at τ of height below n_{j+1} and different from 1: the sum of κ_τ(h)
> over h < n_{j+1}, h ≠ 1.

**Definition**

Given parameter $j$, $\tau$, define $\mathord{\text{Data.lowColumns}}\left(j, \tau\right)$ as $\sum_{h \in \mathord{\text{range}}\left(\mathord{\text{D.n}}\left(j + 1\right)\right)} \mathord{\text{ite}}\left(h = 1, 0, \mathord{\text{D.κ}}\left(\tau, h\right)\right)$.

$$
\mathord{\text{Data.lowColumns}}\left(j, \tau\right) = \sum_{h \in \mathord{\text{range}}\left(\mathord{\text{D.n}}\left(j + 1\right)\right)} \mathord{\text{ite}}\left(h = 1, 0, \mathord{\text{D.κ}}\left(\tau, h\right)\right)
$$

**Lean declaration (line 102)**

```lean
def Data.lowColumns j τ := ∑ h ∈ range (D.n (j + 1)), ite (h = 1) 0 (D.κ τ h)
```

## `Data.lowBoxes`

> The number of boxes in the columns counted by `Data.lowColumns` j τ: the sum of h·κ_τ(h) over h
> < n_{j+1}, h ≠ 1.

**Definition**

Given parameter $j$, $\tau$, define $\mathord{\text{Data.lowBoxes}}\left(j, \tau\right)$ as $\sum_{h \in \mathord{\text{range}}\left(\mathord{\text{D.n}}\left(j + 1\right)\right)} h \cdot \mathord{\text{ite}}\left(h = 1, 0, \mathord{\text{D.κ}}\left(\tau, h\right)\right)$.

$$
\mathord{\text{Data.lowBoxes}}\left(j, \tau\right) = \sum_{h \in \mathord{\text{range}}\left(\mathord{\text{D.n}}\left(j + 1\right)\right)} h \cdot \mathord{\text{ite}}\left(h = 1, 0, \mathord{\text{D.κ}}\left(\tau, h\right)\right)
$$

**Lean declaration (line 106)**

```lean
def Data.lowBoxes j τ := ∑ h ∈ range (D.n (j + 1)), h * ite (h = 1) 0 (D.κ τ h)
```

## `Modulus.card_resRing_le`

**Lemma**

For any natural number $k$, assuming $\uparrow k$ belongs to $\mathord{\text{𝔪.ideal}}$ (denoted by $h$) and $0$ is less than $k$ (denoted by $p$), $\mathord{\text{.card}}\left(\mathord{\text{𝔪.ResRing}}\right)$ is less than or equal to $k^{2 \cdot \mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right)}$.

$$
\begin{gathered}
\forall\, k\in \mathbb{N},\; h : \uparrow k \in \mathord{\text{𝔪.ideal}},\; p : 0 < k, \\
\mathord{\text{.card}}\left(\mathord{\text{𝔪.ResRing}}\right) \le k^{2 \cdot \mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right)}
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma Modulus.card_resRing_le {k : ℕ} (h : ↑k ∈ 𝔪.ideal) (p : 0 < k) : .card 𝔪.ResRing ≤
  k ^ (2 * numInfPlaces (P.E s))
```

## `Parameters.smul_vacuumDatum_mem_standardData`

> If qN ∈ 𝔪, Ψ is integral away from q and l is prime to q, then N^(2fnn′) times the datum Ψ ⊗
> θ° lies in the module `Parameters.standardData` for N at l, where θ° is the vacuum scaled by
> κ₀^(nn′).

**Lemma**

For any natural number $N$, $q$, $l$, parameter of type $\mathord{\text{l.Coprime}}\left(q\right)$ $\mathord{\text{hl}}$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(l\right)$ is available and $\uparrow \left(q \cdot N\right)$ belongs to $\mathord{\text{𝔪.ideal}}$ (denoted by $\mathord{\text{hd}}$) and For any parameter $x$, $\Psi\left(x\right)$ belongs to $\mathord{\text{integralAway}}\left(q\right)$ (denoted by $\mathord{\text{hΨ}}$), $\left(\left(N^{2 \cdot \mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right) \cdot \mathord{\text{Fintype.card}}\left(n' \times n\right)} : \mathbb{N}\right) : \mathbb{C}\right) \cdot \mathord{\text{P.vacuumScale}}\left(s\right)^{\mathord{\text{Fintype.card}}\left(n' \times n\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{𝔪}}, \Psi\right).1$ belongs to $\mathord{\text{standardData}}\left(\mathord{\text{\_}}, N\right)$.

$$
\begin{gathered}
\forall\, N, q, l\in \mathbb{N},\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \left[\mathord{\text{PadicPlace}}\left(l\right)\right],\; \mathord{\text{hd}} : \uparrow \left(q \cdot N\right) \in \mathord{\text{𝔪.ideal}},\; \mathord{\text{hΨ}} : \forall\, x,\quad \Psi\left(x\right) \in \mathord{\text{integralAway}}\left(q\right),\; \mathord{\text{hl}} : \mathord{\text{l.Coprime}}\left(q\right), \\
\left(\left(N^{2 \cdot \mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right) \cdot \mathord{\text{Fintype.card}}\left(n' \times n\right)} : \mathbb{N}\right) : \mathbb{C}\right) \cdot \mathord{\text{P.vacuumScale}}\left(s\right)^{\mathord{\text{Fintype.card}}\left(n' \times n\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{𝔪}}, \Psi\right).1 \in \mathord{\text{standardData}}\left(\mathord{\text{\_}}, N\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma Parameters.smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l] (hd :
  ↑(q * N) ∈ 𝔪.ideal) (hΨ : ∀ x, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
  ((N ^ (2 * numInfPlaces (P.E s) * Fintype.card (n' × n)) : ℕ) : ℂ) • P.vacuumScale s ^
  Fintype.card (n' × n) • (vacuumDatum (stdSpace ..) (stdSpace ..) 𝔪 Ψ).1 ∈ standardData _ N
```

## `Parameters.isAdmissibleComb_vacuumDatum`

> If all conjugates of the values of Ψ have modulus at most M, the datum Ψ ⊗ θ° is a finite
> combination of translates of θ° whose coefficients have, under every automorphism of ℂ,
> total modulus at most |O_E/𝔪|^(nn′)·M.

**Lemma**

For any parameter $M$, assuming For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter $x$, $\left\lVert \sigma\left(\Psi\left(x\right)\right) \right\rVert$ is less than or equal to $M$ (denoted by $\mathord{\text{hM}}$), $\mathord{\text{IsAdmissibleComb}}\left(\left(\mathord{\text{Space.finHeisOp}}\left(\mathord{\text{\_}}, \mathord{\cdot}, \mathord{\text{intVacuum}}\left(\mathord{\text{\_}}\right)\right)\right), \mathord{\text{.univ}}, 0, 0, \top, \mathord{\text{Fintype.card}}\left(n' \times n \to \mathord{\text{𝔪.ResRing}}\right) \cdot M, \mathord{\text{P.vacuumScale}}\left(s\right)^{\mathord{\text{Fintype.card}}\left(n' \times n\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{𝔪}}, \Psi\right).1\right)$ holds.

$$
\begin{gathered}
\forall\, M,\; \mathord{\text{hM}} : \forall\, \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\;x,\quad \left\lVert \sigma\left(\Psi\left(x\right)\right) \right\rVert \le M, \\
\mathord{\text{IsAdmissibleComb}}\left(\left(\mathord{\text{Space.finHeisOp}}\left(\mathord{\text{\_}}, \mathord{\cdot}, \mathord{\text{intVacuum}}\left(\mathord{\text{\_}}\right)\right)\right), \mathord{\text{.univ}}, 0, 0, \top, \mathord{\text{Fintype.card}}\left(n' \times n \to \mathord{\text{𝔪.ResRing}}\right) \cdot M, \mathord{\text{P.vacuumScale}}\left(s\right)^{\mathord{\text{Fintype.card}}\left(n' \times n\right)} \cdot \mathord{\text{vacuumDatum}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{𝔪}}, \Psi\right).1\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma Parameters.isAdmissibleComb_vacuumDatum M (hM : ∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleComb (Space.finHeisOp _ · (intVacuum _)) .univ 0 0 True (Fintype.card (n' × n →
  𝔪.ResRing) * M)
  (P.vacuumScale s ^ Fintype.card (n' × n) • (vacuumDatum (stdSpace ..) (stdSpace ..) 𝔪 Ψ).1)
```

## Lean context

```lean
noncomputable section

open Finset Fintype Function Ideal

attribute [local grind] Data.card_X Data.n

variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}

attribute [local simp↓] absNorm_span_natCast NumberField.RingOfIntegers.rank
  finrank_eq_two_mul_card_infinitePlace pow_mul

variable {n n' : Type} [Fintype n] [Fintype n'] {𝔪 : Modulus (Parameters.E P s)} {Ψ :
  Matrix n' n 𝔪.ResRing → ℂ}
```
