# Mathematical notes on `ConjugateCurve.lean`

Source file `src/Lib/CM/MainTheorem/ConjugateCurve.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result;
> see Lib.CM.FormalGroup.FormalHeight).
> 
> This file: Conjugate CM curve, conjugation of isogenies, theta function and its torsion
> translates.

## `conj_isogeny_mem_lattice`

> For an isogeny a: C → D of degree N, σ ∈ Aut(ℂ/K), a₁(C′) = σa₁(C), a₁(D′) = σa₁(D):
> σ(a)Λ_{C′} ⊂ Λ_{D′}; σ(a)t_{C′} ∈ Λ_{D′} implies at_C ∈ Λ_D; if `PrimeSevenModEight` d′, a ≠ 0 and
> σ(a): C′ → D′ has degree N, then (θ_{D′}/σθ_D)(σ(a)z) = (θ_{C′}/σθ_C)(z)^N as series.

**Lemma**

For any parameter of type $\mathord{\text{CMLattice}}\left(d'\right)$ $C'$, $D'$, parameter $N$, parameter of type $\mathord{\text{C.IsIsogeny}}\left(\mathord{\text{D.1}}, a, N\right)$ $\mathord{\text{ha}}$, assuming $\mathord{\text{C'.a₁}}$ equals $\sigma\left(\mathord{\text{C.a₁}}\right)$ (denoted by $h$) and $\mathord{\text{D'.a₁}}$ equals $\sigma\left(\mathord{\text{D.a₁}}\right)$ (denoted by $k$), (For any parameter $l$, if $l$ belongs to $\mathord{\text{C'.Λ}}$, then $\sigma\left(a\right) \cdot l$ belongs to $\mathord{\text{D'.Λ}}$) and ((if $\sigma\left(a\right) \cdot \mathord{\text{C'.t}}$ belongs to $\mathord{\text{D'.Λ}}$, then $a \cdot \mathord{\text{C.t}}$ belongs to $\mathord{\text{D.Λ}}$) and (assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d'\right)$ is available, if $a$ does not equal $0$ and $\mathord{\text{C'.IsIsogeny}}\left(\mathord{\text{D'.1}}, \sigma\left(a\right), N\right)$ holds, then $\mathord{\text{rescale}}\left(\sigma\left(a\right), \mathord{\text{thetaQuotient}}\left(D, \sigma, D'\right)\right)$ equals $\mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)^{N}$)).

$$
\begin{gathered}
\forall\, C', D' : \mathord{\text{CMLattice}}\left(d'\right),\; N,\; h : \mathord{\text{C'.a₁}} = \sigma\left(\mathord{\text{C.a₁}}\right),\; k : \mathord{\text{D'.a₁}} = \sigma\left(\mathord{\text{D.a₁}}\right),\; \mathord{\text{ha}} : \mathord{\text{C.IsIsogeny}}\left(\mathord{\text{D.1}}, a, N\right), \\
\left(\forall\, l,\quad l \in \mathord{\text{C'.Λ}} \Longrightarrow \sigma\left(a\right) \cdot l \in \mathord{\text{D'.Λ}}\right) \land \left(\sigma\left(a\right) \cdot \mathord{\text{C'.t}} \in \mathord{\text{D'.Λ}} \Longrightarrow a \cdot \mathord{\text{C.t}} \in \mathord{\text{D.Λ}}\right) \land \left(\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d'\right)\right],\quad a \ne 0 \Longrightarrow \mathord{\text{C'.IsIsogeny}}\left(\mathord{\text{D'.1}}, \sigma\left(a\right), N\right) \Longrightarrow \mathord{\text{rescale}}\left(\sigma\left(a\right), \mathord{\text{thetaQuotient}}\left(D, \sigma, D'\right)\right) = \mathord{\text{thetaQuotient}}\left(C, \sigma, C'\right)^{N}\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma conj_isogeny_mem_lattice {C' D' : CMLattice d'} {N} (h : C'.a₁ = σ C.a₁) (k : D'.a₁ = σ D.a₁)
  (ha : C.IsIsogeny D.1 a N) : (∀ l ∈ C'.Λ, σ a * l ∈ D'.Λ) ∧ (σ a * C'.t ∈ D'.Λ → a * C.t ∈ D.Λ) ∧
    ∀ [PrimeSevenModEight d'], a ≠ 0 → C'.IsIsogeny D'.1 (σ a) N →
  rescale (σ a) (thetaQuotient D σ D') = thetaQuotient C σ C' ^ N
```

## `map_eq_self_of_mem_quadInt`

**Lemma**

if $a$ belongs to $\mathord{\text{quadInt}}\left(d\right)$, then $\sigma\left(a\right)$ equals $a$.

$$
\begin{gathered}
a \in \mathord{\text{quadInt}}\left(d\right)\;\Longrightarrow \\
\sigma\left(a\right) = a
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
@[simp, grind] lemma map_eq_self_of_mem_quadInt : a ∈ quadInt d → σ a = a
```

## `thetaQuotient_eq_one`

> Let d be a prime ≡ 7 mod 8, C, D CM data for d and σ ∈ Aut(ℂ/K) with a₁(D) = σ(a₁(C)). Then
> θ_D/σθ_C = 1: the Taylor series of θ_D is the σ-conjugate of that of θ_C.

**Lemma**

assuming $\mathord{\text{D.a₁}}$ equals $\sigma\left(\mathord{\text{C.a₁}}\right)$ (denoted by $h$), $\mathord{\text{thetaQuotient}}\left(C, \sigma, D\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.a₁}} = \sigma\left(\mathord{\text{C.a₁}}\right), \\
\mathord{\text{thetaQuotient}}\left(C, \sigma, D\right) = 1
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma thetaQuotient_eq_one (h : D.a₁ = σ C.a₁) : thetaQuotient C σ D = 1
```

## `exists_galConjugate`

> For d a prime ≡ 7 mod 8, a CM datum C and an automorphism σ of ℂ over K = ℚ(√−d), there is a
> CM datum C' for the same d with a₁(C') = σ(a₁(C)).

**Lemma**

There exists parameter $C'$ such that $\mathord{@}\mathord{\text{a₁}}\left(d, C'\right)$ equals $\sigma\left(\mathord{\text{C.a₁}}\right)$.

$$
\exists\, C',\quad \mathord{@}\mathord{\text{a₁}}\left(d, C'\right) = \sigma\left(\mathord{\text{C.a₁}}\right)
$$

**Lean declaration (line 60)**

```lean
lemma exists_galConjugate : ∃ C', @a₁ d C' = σ C.a₁
```

## `galConjugate`

> The conjugate curve: a chosen CM datum for d whose invariant a₁ is σ(a₁(C)).

**Definition**

define $\mathord{\text{galConjugate}}$ as $\mathord{\text{C.exists\_galConjugate}}\left(\sigma\right).\mathord{\text{choose}}$.

$$
\mathord{\text{galConjugate}} = \mathord{\text{C.exists\_galConjugate}}\left(\sigma\right).\mathord{\text{choose}}
$$

**Lean declaration (line 71)**

```lean
noncomputable def galConjugate := (C.exists_galConjugate σ).choose
```

## `exists_taylorVia_twistedTranslate_theta`

> Let d be a prime ≡ 7 mod 8, σ ∈ Aut(ℂ/K), a₁(D) = σa₁(C), Λ_C = Ω𝒪_K, S ⊂ K finite. Some v ∈
> Λ_D has: for all x ∈ S, σ maps the Taylor series at 0 of U_{xΩ}θ_C to that of U_{xv}θ_D.
> 
> Known result: Main theorem of complex multiplication for elliptic curves, soft form.

**Lemma**

For any parameter $\Omega$, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{QuadField}}\left(d\right)\right)$ $S$, assuming $\mathord{\text{D.a₁}}$ equals $\sigma\left(\mathord{\text{C.a₁}}\right)$ (denoted by $e$) and For any parameter $z$, $z$ belongs to $\mathord{\text{C.latticeModule}}$ if and only if (There exists parameter $a$ such that $a$ belongs to $\mathord{\text{quadInt}}\left(d\right)$ and $\Omega \cdot a$ equals $z$) (denoted by $H$), There exists parameter $v$ such that $v$ belongs to $\mathord{\text{D.latticeModule}}$ and (For any parameter $x$, if $x$ belongs to $S$, then $\mathord{\text{taylorVia}}\left(\sigma, \mathord{\text{C.twistedTranslate}}\left(1, x \cdot \Omega, \mathord{\text{C.θ}}\right)\right)$ equals $\mathord{\text{taylorAtZero}}\left(\mathord{\text{D.twistedTranslate}}\left(1, x \cdot v, \mathord{\text{D.θ}}\right)\right)$).

$$
\begin{gathered}
\forall\, e : \mathord{\text{D.a₁}} = \sigma\left(\mathord{\text{C.a₁}}\right),\; \Omega,\; H : \forall\, z,\quad z \in \mathord{\text{C.latticeModule}} \iff \left(\exists\, a,\quad a \in \mathord{\text{quadInt}}\left(d\right) \land \Omega \cdot a = z\right),\; S : \mathord{\text{Finset}}\left(\mathord{\text{QuadField}}\left(d\right)\right), \\
\exists\, v,\quad v \in \mathord{\text{D.latticeModule}} \land \left(\forall\, x,\quad x \in S \Longrightarrow \mathord{\text{taylorVia}}\left(\sigma, \mathord{\text{C.twistedTranslate}}\left(1, x \cdot \Omega, \mathord{\text{C.θ}}\right)\right) = \mathord{\text{taylorAtZero}}\left(\mathord{\text{D.twistedTranslate}}\left(1, x \cdot v, \mathord{\text{D.θ}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma exists_taylorVia_twistedTranslate_theta (e : D.a₁ = σ C.a₁) Ω (H : ∀ {z},
  z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z) (S :
  Finset (QuadField d)) : ∃ v ∈ D.latticeModule, ∀ x ∈ S, taylorVia σ
  (C.twistedTranslate 1 (x * Ω) C.θ) = taylorAtZero (D.twistedTranslate 1 (x * v) D.θ)
```

## Lean context

```lean
open CMLattice PowerSeries

variable {d d'} {C D : CMLattice d} {a : ℂ} [PrimeSevenModEight d] (σ : Gal(ℂ/QuadField d))

attribute [local simp, local grind] map_ofNat quadGen_mem_quadInt θ_eq_zero_iff pow_eq_zero_iff'
  monomialSection sigma_eq_zero_iff map_ne_zero two_t_mem t_notMem add_mem_cancel_left sigmaSign
  a₁_sq g₂_eq ne_of_gt

omit [PrimeSevenModEight d] in

namespace CMLattice

variable (C D)
```
