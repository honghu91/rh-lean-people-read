# Mathematical notes on `Places.lean`

Source file `src/Lib/ClassField/Places/Places.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Places as valuation rings over primes: existence, conjugacy, finitely many ramified.

## `algebraMap_ringOfIntegers_mem`

**Lemma**

For any parameter of type $\mathord{\text{𝓞}}\left(K\right)$ $x$, $\mathord{\text{algebraMap}}\left(K, \Omega, x\right)$ belongs to $A$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝓞}}\left(K\right), \\
\mathord{\text{algebraMap}}\left(K, \Omega, x\right) \in A
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω x ∈ A
```

## `centrePrime`

> The centre of the valuation subring A on K: the ideal of the elements of 𝓞_K whose image in
> Ω lies in the maximal ideal of A.

**Definition**

Given parameter $K$, $K$ is a field, an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available, parameter $A$, define $\mathord{\text{centrePrime}}\left(K, A\right)$ as $\mathord{\text{maximalIdeal}}\left(\mathord{\text{\_}}\right).\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right).\mathord{\text{comp}}\left(\mathord{\text{\_}}\right).\mathord{\text{codRestrict}}\left(A, \mathord{\text{algebraMap\_ringOfIntegers\_mem}}\left(A\right)\right)\right)$.

$$
\mathord{\text{centrePrime}}\left(K, A\right) = \mathord{\text{maximalIdeal}}\left(\mathord{\text{\_}}\right).\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right).\mathord{\text{comp}}\left(\mathord{\text{\_}}\right).\mathord{\text{codRestrict}}\left(A, \mathord{\text{algebraMap\_ringOfIntegers\_mem}}\left(A\right)\right)\right)
$$

**Lean declaration (line 21)**

```lean
def centrePrime K [Field K] [Algebra K Ω] A := (maximalIdeal _).comap
  (((algebraMap K Ω).comp _).codRestrict A (algebraMap_ringOfIntegers_mem A))
```

## `mem_centrePrime`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{centrePrime}}\left(K, A\right)$ if and only if $\mathord{\text{valuationVia}}\left(K, A, x\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{centrePrime}}\left(K, A\right) \iff \mathord{\text{valuationVia}}\left(K, A, x\right) < 1
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma mem_centrePrime {x} : x ∈ centrePrime K A ↔ valuationVia K A x < 1
```

## `Instance 1`

**Typeclass instance**

Given parameter $k$, $k$ is a field, an instance of $\mathord{\text{Algebra}}\left(K, k\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(k, \Omega\right)$ is available, an instance of $\mathord{\text{IsScalarTower}}\left(K, k, \Omega\right)$ is available, provide an instance of $\left(\mathord{\text{A.valuation.comap}} \mathbin{<\!|} \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right)\right).\mathord{\text{HasExtension}}\left(\mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(k, \mathord{\text{\_}}\right)\right)\right)$.

$$
\left(\mathord{\text{A.valuation.comap}} \mathbin{<\!|} \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right)\right).\mathord{\text{HasExtension}}\left(\mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(k, \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 26)**

```lean
instance {k} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] : (A.valuation.comap <|
  algebraMap K _).HasExtension (A.valuation.comap (algebraMap k _))
```

## `isUniformiser_iff_of_isEquiv`

**Lemma**

For any parameter of type $\mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{IsEquiv}}\left(w\right)$ $h$, parameter $\pi$, assuming There exists parameter $p$ such that $w\left(p\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ (denoted by $\mathord{\text{hp}}$), $\mathord{\text{IsUniformiser}}\left(A, \pi\right)$ holds if and only if $w\left(\pi\right)$ equals $\mathord{\text{exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{IsEquiv}}\left(w\right),\; \mathord{\text{hp}} : \exists\, p,\quad w\left(p\right) = \mathord{\text{exp}}\left(-1\right),\; \pi, \\
\mathord{\text{IsUniformiser}}\left(A, \pi\right) \iff w\left(\pi\right) = \mathord{\text{exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma isUniformiser_iff_of_isEquiv (h : (A.valuation.comap (algebraMap K Ω)).IsEquiv w) (hp : ∃ p,
  w p =
  exp (-1)) {π} : IsUniformiser A π ↔ w π = exp (-1)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{centrePrime}}\left(K, A\right).\mathord{\text{IsPrime}}$.

$$
\mathord{\text{centrePrime}}\left(K, A\right).\mathord{\text{IsPrime}}
$$

**Lean declaration (line 35)**

```lean
instance : (centrePrime K A).IsPrime
```

## `of_le_centrePrime`

**Lemma**

assuming $\mathord{\text{v.1}}$ is less than or equal to $\mathord{\text{centrePrime}}\left(K, A\right)$ (denoted by $h$), $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{v.1}} \le \mathord{\text{centrePrime}}\left(K, A\right), \\
\mathord{\text{IsPlaceOver}}\left(A, v\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma of_le_centrePrime (h : v.1 ≤ centrePrime K A) : IsPlaceOver A v
```

## `isPlaceOver_below`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $u$, parameter of type $\mathord{\text{IsPlaceOver}}\left(A, u\right)$ $h$, $\mathord{\text{IsPlaceOver}}\left(A, \mathord{\text{u.below}}\left(K\right)\right)$ holds.

$$
\begin{gathered}
\forall\, u : \mathord{\text{FinPlace}}\left(L\right),\; h : \mathord{\text{IsPlaceOver}}\left(A, u\right), \\
\mathord{\text{IsPlaceOver}}\left(A, \mathord{\text{u.below}}\left(K\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma isPlaceOver_below {u : FinPlace L} (h : IsPlaceOver A u) : IsPlaceOver A (u.below K)
```

## `centrePrime_liesOver`

**Lemma**

$\mathord{\text{centrePrime}}\left(\Omega, A\right).\mathord{\text{LiesOver}}\left(\mathord{\text{v.1}}\right)$ holds.

$$
\mathord{\text{centrePrime}}\left(\Omega, A\right).\mathord{\text{LiesOver}}\left(\mathord{\text{v.1}}\right)
$$

**Lean declaration (line 52)**

```lean
lemma centrePrime_liesOver : (centrePrime Ω A).LiesOver v.1
```

## `isEquiv`

> If the valuation subring A of Ω lies over the prime v of the number field K, then the
> valuation of A restricted to K is equivalent to the v-adic valuation.

**Lemma**

$\mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{IsEquiv}}\left(\mathord{\text{v.valuation}}\left(K\right)\right)$ holds.

$$
\mathord{\text{A.valuation.comap}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right).\mathord{\text{IsEquiv}}\left(\mathord{\text{v.valuation}}\left(K\right)\right)
$$

**Lean declaration (line 57)**

```lean
lemma isEquiv : (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K)
```

## `valuationVia_eq_one_iff`

**Lemma**

For any parameter $x$, $\mathord{\text{valuationVia}}\left(K, A, x\right)$ equals $1$ if and only if $\mathord{\text{v.valuation}}\left(K, x\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{valuationVia}}\left(K, A, x\right) = 1 \iff \mathord{\text{v.valuation}}\left(K, x\right) = 1
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma valuationVia_eq_one_iff {x} : valuationVia K A x = 1 ↔ v.valuation K x = 1
```

## `unique`

**Lemma**

if $\mathord{\text{IsPlaceOver}}\left(A, v'\right)$ holds, then $v$ equals $v'$.

$$
\begin{gathered}
\mathord{\text{IsPlaceOver}}\left(A, v'\right)\;\Longrightarrow \\
v = v'
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma unique : IsPlaceOver A v' → v = v'
```

## `valuation_natCast_lt_one_iff`

**Lemma**

For any natural number $n$, $A\left(n\right)$ is less than $1$ if and only if $\uparrow n$ belongs to $\mathord{\text{v.1}}$.

$$
\begin{gathered}
\forall\, n\in \mathbb{N}, \\
A\left(n\right) < 1 \iff \uparrow n \in \mathord{\text{v.1}}
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma valuation_natCast_lt_one_iff {n : ℕ} : A n < 1 ↔ ↑n ∈ v.1
```

## `valuation_natCast_eq_one_iff`

**Lemma**

For any natural number $n$, $A\left(n\right)$ equals $1$ if and only if $\uparrow n$ does not belong to $\mathord{\text{v.1}}$.

$$
\begin{gathered}
\forall\, n\in \mathbb{N}, \\
A\left(n\right) = 1 \iff \uparrow n \notin \mathord{\text{v.1}}
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma valuation_natCast_eq_one_iff {n : ℕ} : A n = 1 ↔ ↑n ∉ v.1
```

## `valuation_q_lt_one`

**Lemma**

$A\left(\mathord{\text{v.q}}\right)$ is less than $1$.

$$
A\left(\mathord{\text{v.q}}\right) < 1
$$

**Lean declaration (line 79)**

```lean
lemma valuation_q_lt_one : A v.q < 1
```

## `isUniformiser_iff`

**Lemma**

For any parameter $\pi$, $\mathord{\text{IsUniformiser}}\left(A, \pi\right)$ holds if and only if $\mathord{\text{v.valuation}}\left(K, \pi\right)$ equals $\mathord{\text{exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, \pi, \\
\mathord{\text{IsUniformiser}}\left(A, \pi\right) \iff \mathord{\text{v.valuation}}\left(K, \pi\right) = \mathord{\text{exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma isUniformiser_iff {π} : IsUniformiser A π ↔ v.valuation K π = exp (-1)
```

## `smul`

**Lemma**

For any parameter of type $\Gamma$ $g$, assuming an instance of $\mathord{\text{SMulCommClass}}\left(\Gamma, K, \Omega\right)$ is available, $\mathord{\text{IsPlaceOver}}\left(g \cdot A, v\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{SMulCommClass}}\left(\Gamma, K, \Omega\right)\right],\; g : \Gamma, \\
\mathord{\text{IsPlaceOver}}\left(g \cdot A, v\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma smul [SMulCommClass Γ K Ω] (g : Γ) : IsPlaceOver (g • A) v
```

## `FinPlace.isPlaceOver_placeOver`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(K\right)$ $v$, assuming an instance of $\mathord{\text{Algebra}}\left(K, \mathord{\text{\_root\_.Ω}}\right)$ is available, $\mathord{\text{IsPlaceOver}}\left(\mathord{\text{placeOver}}\left(v\right), v\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(K, \mathord{\text{\_root\_.Ω}}\right)\right],\; v : \mathord{\text{FinPlace}}\left(K\right), \\
\mathord{\text{IsPlaceOver}}\left(\mathord{\text{placeOver}}\left(v\right), v\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma FinPlace.isPlaceOver_placeOver [Algebra K _root_.Ω] (v : FinPlace K) :
  IsPlaceOver (placeOver v) v
```

## `exists_rat_place_of_prime`

> For a prime p there is a place v of ℚ of norm p, with p a uniformiser at v and a unit
> elsewhere, such that every valuation subring of Ω in whose maximal ideal p lies is over v.

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{Prime}}\left(p\right)$ $\mathord{\text{hp}}$, There exists parameter of type $\mathord{\text{FinPlace}}\left(\mathbb{Q}\right)$ $v$ such that ($\mathord{\text{v.q}}$ equals $p$ and (For any parameter $w$, if $w$ does not equal $v$, then $\mathord{\text{w.valuation}}\left(\mathbb{Q}, p\right)$ equals $1$)) and ($\mathord{\text{v.valuation}}\left(\mathbb{Q}, p\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ and (For any parameter of type $\mathord{\text{ClosurePlace}}$ $A$, if $\mathord{\text{A.valuation}}\left(p\right)$ is less than $1$, then $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ holds)).

$$
\begin{gathered}
\forall\, p,\; \mathord{\text{hp}} : \mathord{\text{Prime}}\left(p\right), \\
\exists\, v : \mathord{\text{FinPlace}}\left(\mathbb{Q}\right),\quad \left(\mathord{\text{v.q}} = p \land \left(\forall\, w,\quad w \ne v \Longrightarrow \mathord{\text{w.valuation}}\left(\mathbb{Q}, p\right) = 1\right)\right) \land \mathord{\text{v.valuation}}\left(\mathbb{Q}, p\right) = \mathord{\text{exp}}\left(-1\right) \land \left(\forall\, A : \mathord{\text{ClosurePlace}},\quad \mathord{\text{A.valuation}}\left(p\right) < 1 \Longrightarrow \mathord{\text{IsPlaceOver}}\left(A, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma exists_rat_place_of_prime {p} (hp : Prime p) : ∃ v : FinPlace ℚ,
  (v.q = p ∧ ∀ w ≠ v, w.valuation ℚ p =
  1) ∧ v.valuation ℚ p = exp (-1) ∧ ∀ A : ClosurePlace, A.valuation p < 1 → IsPlaceOver A v
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra.IsAlgebraic}}\left(\mathord{\text{𝓞}}\left(K\right), \Omega\right)$.

$$
\mathord{\text{Algebra.IsAlgebraic}}\left(\mathord{\text{𝓞}}\left(K\right), \Omega\right)
$$

**Lean declaration (line 109)**

```lean
instance : Algebra.IsAlgebraic (𝓞 K) Ω
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{IsGaloisGroup}}\left(\Gamma, \mathord{\text{𝓞}}\left(K\right), \mathord{\text{𝓞}}\left(\Omega\right)\right)$.

$$
\mathord{\text{IsGaloisGroup}}\left(\Gamma, \mathord{\text{𝓞}}\left(K\right), \mathord{\text{𝓞}}\left(\Omega\right)\right)
$$

**Lean declaration (line 111)**

```lean
instance : IsGaloisGroup Γ (𝓞 K) (𝓞 Ω)
```

## `exists_isPlaceOver_of_val_ne_one`

**Lemma**

For any parameter $x$, assuming $x$ does not equal $0$ (denoted by $a$) and $A\left(x\right)$ does not equal $1$ (denoted by $h$), There exists parameter of type $\mathord{\text{FinPlace}}\left(K\right)$ $v$ such that $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ holds.

$$
\begin{gathered}
\forall\, x,\; a : x \ne 0,\; h : A\left(x\right) \ne 1, \\
\exists\, v : \mathord{\text{FinPlace}}\left(K\right),\quad \mathord{\text{IsPlaceOver}}\left(A, v\right)
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma exists_isPlaceOver_of_val_ne_one {x} (a : x ≠ 0) (h : A x ≠ 1) : ∃ v : FinPlace K,
  IsPlaceOver A v
```

## `finite_ramified`

> For an open subgroup U of the Galois group Γ of Ω/K, only finitely many primes v of K have a
> place above them whose inertia group is not contained in U.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 123)**

```lean
lemma finite_ramified {U} (h : U.IsOpen) : ∀ᶠ v in .cofinite, ∀ A, @IsPlaceOver K Ω _ _ _ A v →
  inertiaGroup Γ A ≤ U := le_nhds_of_unique_clusterPt (l := .bind (.bind .cofinite (.principal ∘ _))
  (.principal ∘ _)) (fun g ↦ ((faithful (𝓞 K)).1 fun x : 𝓞 Ω ↦ by_contra fun n ↦ ·.frequently
  ((isLocallyConstant_smul ↑x).eventually_eq g) ((finite_factors ((span {g • x - x}).under_ne_bot _
  (by aesop))).eventually_cofinite_notMem.mono fun v k A a _ I e ↦ k (dvd_iff_le.2
  ((IsPlaceOver.centrePrime_liesOver a).1 ▸ comap_mono
  (by simpa [e, mem_centrePrime] using! I.2 x (by
                  simpa using algebraMap_ringOfIntegers_mem A x))))))) (h.mem_nhds U.one_mem)
```

## `IsPlaceOver.exists_above`

**Lemma**

assuming an instance of $\mathord{\text{Algebra.IsAlgebraic}}\left(L, \Omega\right)$ is available, There exists parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $u$ such that $\mathord{\text{IsPlaceOver}}\left(A, u\right)$ holds and $\mathord{\text{u.below}}\left(K\right)$ equals $v$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra.IsAlgebraic}}\left(L, \Omega\right)\right], \\
\exists\, u : \mathord{\text{FinPlace}}\left(L\right),\quad \mathord{\text{IsPlaceOver}}\left(A, u\right) \land \mathord{\text{u.below}}\left(K\right) = v
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma IsPlaceOver.exists_above [Algebra.IsAlgebraic L Ω] : ∃ u : FinPlace L, IsPlaceOver A u ∧
  u.below K = v
```

## `IsPlaceOver.exists_smul`

> The Galois group Γ of Ω/K acts transitively on the valuation subrings of Ω lying over a
> given prime v of K.

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A', v\right)$ $h'$, There exists parameter of type $\Gamma$ $g$ such that $g \cdot A$ equals $A'$.

$$
\begin{gathered}
\forall\, h' : \mathord{\text{IsPlaceOver}}\left(A', v\right), \\
\exists\, g : \Gamma,\quad g \cdot A = A'
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma IsPlaceOver.exists_smul (h' : IsPlaceOver A' v) : ∃ g : Γ, g • A = A'
```

## Lean context

```lean
open NumberField IsDedekindDomain.HeightOneSpectrum Pointwise Ideal WithZero Valuation Nat
  IsScalarTower RingOfIntegers IsLocalRing Classical Algebra IsGaloisGroup

variable {K Ω Γ} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

variable (A) in

variable [NumberField K] {v v' : FinPlace K} (h : IsPlaceOver A v) {L} [Field L]
  [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

omit [NumberField K] in

include h

omit [NumberField K] in

section

omit [NumberField K]

end

omit [NumberField K] in

end IsPlaceOver

variable [NumberField L] (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] [Algebra.IsAlgebraic K Ω]

variable {K}

variable (Γ)

include h

omit [Algebra.IsAlgebraic K Ω] in
```
