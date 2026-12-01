# Mathematical notes on `AptTuples.lean`

Source file `src/New/Selmer/AptTuples.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Divisibility and counting bookkeeping at the level; lattice versus representation
> dictionary. Basic properties of apt label tuples and their idempotents; a place off the level.

## `g_pow_sub_one_dvd_chosenGroupOrder`

> For 1 ≤ d ≤ rt, g_i^d − 1 divides `Data.chosenGroupOrder`.

**Lemma**

For any parameter $i$, $d$, assuming $d$ belongs to $\mathord{\text{Set.Icc}}\left(1, \mathord{\text{D.r}} \cdot \mathord{\text{D.t}}\right)$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{D.g}}\left(i\right)^{d} - 1$ divides $\mathord{\text{D.chosenGroupOrder}}$.

$$
\begin{gathered}
\forall\, i, d,\; \mathord{\text{hd}} : d \in \mathord{\text{Set.Icc}}\left(1, \mathord{\text{D.r}} \cdot \mathord{\text{D.t}}\right), \\
\mathord{\text{D.g}}\left(i\right)^{d} - 1 \mid \mathord{\text{D.chosenGroupOrder}}
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma g_pow_sub_one_dvd_chosenGroupOrder {i d} (hd : d ∈ Set.Icc 1 (D.r * D.t)) :
  D.g i ^ d - 1 ∣ D.chosenGroupOrder
```

## `ellVal_le_crudeUnit`

> For each of the two primes g_i and each 1 ≤ d ≤ rt, the ℓ-adic valuation of g_i^d − 1 is at
> most `crudeUnit`.

**Lemma**

For any parameter $i$, parameter $d$, assuming $d$ belongs to $\mathord{\text{Set.Icc}}\left(1, \mathord{\text{D.r}} \cdot \mathord{\text{D.t}}\right)$ (denoted by $h$), $\mathord{@}\mathord{\text{ellVal}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{D.g}}\left(i\right)^{d} - 1\right)$ is less than or equal to $\mathord{\text{crudeUnit}}\left(\mathord{\text{ℓ}}, D\right)$.

$$
\begin{gathered}
\forall\, i,\; d,\; h : d \in \mathord{\text{Set.Icc}}\left(1, \mathord{\text{D.r}} \cdot \mathord{\text{D.t}}\right), \\
\mathord{@}\mathord{\text{ellVal}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{D.g}}\left(i\right)^{d} - 1\right) \le \mathord{\text{crudeUnit}}\left(\mathord{\text{ℓ}}, D\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma ellVal_le_crudeUnit i {d} (h : d ∈ Set.Icc 1 (D.r * D.t)) : @ellVal ℓ _ (D.g i ^ d - 1) ≤
  crudeUnit ℓ D
```

## `card_le_of_subset_placesAboveG`

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right)\right)$ $T$, assuming $\uparrow T$ is contained in $\mathord{\text{placesAboveG}}\left(D\right)$ (denoted by $s$), $\#T$ is less than or equal to $4 \cdot \mathord{\text{D.f}}$.

$$
\begin{gathered}
\forall\, T : \mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(\mathord{\text{D.E}}\right)\right),\; s : \uparrow T \subseteq \mathord{\text{placesAboveG}}\left(D\right), \\
\#T \le 4 \cdot \mathord{\text{D.f}}
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma card_le_of_subset_placesAboveG {T : Finset (FinPlace D.E)} (s : ↑T ⊆ placesAboveG D) :
    #T ≤ 4 * D.f
```

## `exists_chosen_notMem_placesDividing`

This declaration is shown in the original Lean. Unsupported symbol \.

**Lean declaration (line 33)**

```lean
lemma exists_chosen_notMem_placesDividing :
    ∃ w i, D.IsChosen w ∧ w ∈ placesAboveG D \ placesDividing _ ℓ ∧ w.q = D.g i :=
  (D.g_injective.exists_ne ℓ).elim fun i h ↦ ⟨_, i, (D.chosenEquiv i 1).2.imp_right fun b ↦
  ⟨⟨⟨i, b⟩, h ∘ (FinPlace.charP_quotient _ b).eq _ ∘ FinPlace.charP_quotient _⟩, D.q_eq_g b⟩⟩
```

## `IsLatticeIn.exists_algHom`

> If u is a lattice in R over O, some injective O-algebra map F from matrices over O to
> matrices over ℚ̄_ℓ sends u(g) to R(g) and preserves determinants and traces.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{O}} \mathord{\text{Matrix}}\left(n, n, \mathord{\text{\_}}\right)$ $F$ such that $\Uparrow F.\mathord{\text{Injective}}$ holds and ((For any parameter $g$, $F\left(u\left(g\right)\right)$ equals $R\left(g\right)$) and (For any parameter $A$, $F\left(A\right).\mathord{\text{det}}$ equals $\mathord{\text{A.det.1}}$ and $F\left(A\right).\mathord{\text{trace}}$ equals $\mathord{\text{A.trace}}$)).

$$
\exists\, F : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{O}} \mathord{\text{Matrix}}\left(n, n, \mathord{\text{\_}}\right),\quad \Uparrow F.\mathord{\text{Injective}} \land \left(\forall\, g,\quad F\left(u\left(g\right)\right) = R\left(g\right)\right) \land \left(\forall\, A,\quad F\left(A\right).\mathord{\text{det}} = \mathord{\text{A.det.1}} \land F\left(A\right).\mathord{\text{trace}} = \mathord{\text{A.trace}}\right)
$$

**Lean declaration (line 44)**

```lean
lemma IsLatticeIn.exists_algHom : ∃ F : _ →ₐ[O] Matrix n n _, (⇑F).Injective ∧ (∀ g, F (u g) =
  R g) ∧ ∀ A, (F A).det = A.det.1 ∧ (F A).trace = A.trace
```

## `IsLatticeIn.continuous`

**Lemma**

For any parameter of type $\mathord{\text{IsLatticeIn}}\left(R, u\right)$ $h$, parameter of type $\mathord{\text{Continuous}}\left(R\right)$ $\mathord{\text{\_}}$, $\mathord{\text{Continuous}}\left(u\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsLatticeIn}}\left(R, u\right),\; \mathord{\text{\_}} : \mathord{\text{Continuous}}\left(R\right), \\
\mathord{\text{Continuous}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma IsLatticeIn.continuous (h : IsLatticeIn R u) (_ : Continuous R) : Continuous u
```

## `IsLatticeIn.eq_one`

**Lemma**

For any parameter of type $\mathord{\text{IsLatticeIn}}\left(R, u\right)$ $h$, parameter $g$, assuming $R\left(g\right)$ equals $1$ (denoted by $e$), $u\left(g\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsLatticeIn}}\left(R, u\right),\; g,\; e : R\left(g\right) = 1, \\
u\left(g\right) = 1
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma IsLatticeIn.eq_one (h : IsLatticeIn R u) {g} (e : R g = 1) : u g = 1
```

## `IsLatticeIn.trace_eq`

**Lemma**

For any parameter of type $\mathord{\text{IsLatticeIn}}\left(R, u\right)$ $h$, parameter $g$, $u\left(g\right).\mathord{\text{trace.1}}$ equals $R\left(g\right).1.\mathord{\text{trace}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsLatticeIn}}\left(R, u\right),\; g, \\
u\left(g\right).\mathord{\text{trace.1}} = R\left(g\right).1.\mathord{\text{trace}}
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsLatticeIn.trace_eq (h : IsLatticeIn R u) g : (u g).trace.1 = (R g).1.trace
```

## `card_le`

**Lemma**

if $\mathord{\text{IsApt}}\left(O, c, \mathord{\text{ϑ}}\right)$ holds, then $\mathord{\text{Fintype.card}}\left(n\right)$ is less than or equal to $2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$.

$$
\begin{gathered}
\mathord{\text{IsApt}}\left(O, c, \mathord{\text{ϑ}}\right)\;\Longrightarrow \\
\mathord{\text{Fintype.card}}\left(n\right) \le 2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma card_le : IsApt O c ϑ → Fintype.card n ≤ 2 * D.n D.m
```

## `isSymmetric_tupleProj`

**Lemma**

$\mathord{\text{tupleProj}}\left(O, c\right).\mathord{\text{IsSymmetric}}$ holds.

$$
\mathord{\text{tupleProj}}\left(O, c\right).\mathord{\text{IsSymmetric}}
$$

**Lean declaration (line 67)**

```lean
lemma isSymmetric_tupleProj : (tupleProj O c).IsSymmetric
```

## `tupleProj_eq_self_of_mem_range`

**Lemma**

if $y$ belongs to $\mathord{\text{tupleProj}}\left(O, c\right).\mathord{\text{range}}$, then $\mathord{\text{tupleProj}}\left(O, c, y\right)$ equals $y$.

$$
\begin{gathered}
y \in \mathord{\text{tupleProj}}\left(O, c\right).\mathord{\text{range}}\;\Longrightarrow \\
\mathord{\text{tupleProj}}\left(O, c, y\right) = y
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma tupleProj_eq_self_of_mem_range : y ∈ (tupleProj O c).range → tupleProj O c y = y
```

## `range_tupleProj_mem_invtSubmodule`

**Lemma**

For any parameter $X$, $\mathord{\text{tupleProj}}\left(O, c\right).\mathord{\text{range}}$ belongs to $\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X\right).\mathord{\text{invtSubmodule}}$.

$$
\begin{gathered}
\forall\, X, \\
\mathord{\text{tupleProj}}\left(O, c\right).\mathord{\text{range}} \in \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X\right).\mathord{\text{invtSubmodule}}
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma range_tupleProj_mem_invtSubmodule X : (tupleProj O c).range ∈ (O.heckePolyOnForms hw hS
  X).invtSubmodule
```

## `_root_.frequently_isSplit_notMem_places`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 79)**

```lean
lemma _root_.frequently_isSplit_notMem_places (O : AuxPair D.E r n) : ∃ᶠ w in .cofinite, w.IsSplit ∧
  w ∉ O.places.conjClosure := frequently_prime_q.mp
  ((eventually_notMem_star_notMem 1 O.places.toFinset).mono (by grind [isSplit_of_q_prime]))
```

## Lean context

```lean
open Data Finset Fint Gf LinearMap Matrix NeZero

variable {P} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

variable {D ℓ} {n} [Fintype n] {O : CoeffRing ℓ} {R} {u : AbsGal D →* Matrix n n O} (h :
  IsLatticeIn R u)

include h in

variable {r} {n : Type} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {c : (i : O.ChosenIndex) →
  Polynomial (ResField (O.chosenPlace i))} {ϑ y w} (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure)

namespace IsApt
```
