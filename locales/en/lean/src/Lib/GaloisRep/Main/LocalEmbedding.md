# Mathematical notes on `LocalEmbedding.lean`

Source file `src/Lib/GaloisRep/Main/LocalEmbedding.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Local conditions: unramified or crystalline, finite type, killing polynomials, jumps.
> Decomposition group versus local Galois group: Frobenius, inertia, cyclotomic character agree.

## `GalRep`

> A homomorphism from Gal(Ω/E) to the invertible matrices over ℚ̄_ℓ with rows and columns
> indexed by m; continuity is not part of the definition.

**Abbreviation**

define $\mathord{\text{GalRep}}$ as $\mathord{\text{Gal}}\left(\frac{\Omega}{E}\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(m, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$.

$$
\mathord{\text{GalRep}} = \mathord{\text{Gal}}\left(\frac{\Omega}{E}\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(m, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)
$$

**Lean declaration (line 15)**

```lean
abbrev GalRep := Gal(Ω/E) →* GL m (PadicAlgCl ℓ)
```

## `PadicPlaceEmbedding`

> An embedding e : Ω → ℚ̄_ℓ inducing the place A, with a compatible open embedding j of the
> decomposition group of A into Gal(ℚ̄_ℓ over ℚ_ℓ), as in `InducesPlace`.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 19)**

```lean
class PadicPlaceEmbedding (A : ClosurePlace) (ℓ : outParam ℕ) [ThePrime ℓ] extends OverGp
  (decompGroup Gal(Ω/E) A) ℓ where (e) inducesPlace : InducesPlace E A e toGp
```

## `decompRep`

> The restriction of r to the decomposition group of A, acting on column vectors over ℚ̄_ℓ.

**Abbreviation**

define $\mathord{\text{decompRep}}$ as $\mathord{\text{matrixRep}}\left(\mathord{\text{r.comp}}\left(\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A\right).\mathord{\text{subtype}}\right)\right)$.

$$
\mathord{\text{decompRep}} = \mathord{\text{matrixRep}}\left(\mathord{\text{r.comp}}\left(\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A\right).\mathord{\text{subtype}}\right)\right)
$$

**Lean declaration (line 26)**

```lean
noncomputable abbrev decompRep := matrixRep (r.comp (decompGroup _ A).subtype)
```

## `IsGoodAt`

> r is trivial on the inertia group of A if ℓ is a unit at A, and crystalline along every
> embedding in Q̄_ℓ inducing A.

**Definition of the proposition**

(if $\mathord{\text{A.valuation}}\left(\mathord{\text{ℓ}}\right)$ equals $1$, then For any parameter $s$, if $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$, then $r\left(s\right)$ equals $1$) and (assuming an instance of $\mathord{\text{PadicPlaceEmbedding}}\left(E, A, \mathord{\text{ℓ}}\right)$ is available, $\mathord{\text{IsCrystalline}}\left(\mathord{\text{decompRep}}\left(r, A\right)\right)$ holds).

$$
\left(\mathord{\text{A.valuation}}\left(\mathord{\text{ℓ}}\right) = 1 \Longrightarrow \left(\forall\, s,\quad s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right) \Longrightarrow r\left(s\right) = 1\right)\right) \land \left(\forall\, \left[\mathord{\text{PadicPlaceEmbedding}}\left(E, A, \mathord{\text{ℓ}}\right)\right],\quad \mathord{\text{IsCrystalline}}\left(\mathord{\text{decompRep}}\left(r, A\right)\right)\right)
$$

**Lean declaration (line 30)**

```lean
def IsGoodAt := (A.valuation ℓ = 1 → ∀ s ∈ inertiaGroup _ A, r s = 1) ∧
  ∀ [PadicPlaceEmbedding E A ℓ], IsCrystalline (decompRep r A)
```

## `IsFiniteTypeAt`

> r is trivial on the inertia elements near 1 if ℓ is a unit at A, and potentially crystalline
> along every embedding in Q̄_ℓ inducing A.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 35)**

```lean
def IsFiniteTypeAt := (A.valuation ℓ = 1 → ∀ᶠ s in nhds 1, s ∈ inertiaGroup _ A → r s = 1) ∧
  ∀ [PadicPlaceEmbedding E A ℓ], IsPotCrys (decompRep r A)
```

## `PolyKillsAt`

> P kills s at A: P(r(s)) = 0 if ℓ is a unit at A, and `IsKilledBy` holds for every Weil
> pair (s, k) along every embedding in ℚ̄_ℓ inducing A.

**Definition of the proposition**

For any parameter $s$, $P$, (if $\mathord{\text{A.valuation}}\left(\mathord{\text{ℓ}}\right)$ equals $1$, then $\mathord{\text{Polynomial.aeval}}\left(r\left(s\right).1, P\right)$ equals $0$) and (For any parameter $h$, $k$, assuming an instance of $\mathord{\text{PadicPlaceEmbedding}}\,\ldots$ is available, if $\mathord{\text{IsWeilPair}}\left(\mathord{\text{L.toGp}}\left(\left\langle s, h \right\rangle\right), k\right)$ holds, then $\mathord{\text{IsKilledBy}}\left(\mathord{\text{decompRep}}\left(r, A\right), \left\langle s, h \right\rangle, k, P\right)$ holds).

$$
\begin{gathered}
\forall\, s, P, \\
\left(\mathord{\text{A.valuation}}\left(\mathord{\text{ℓ}}\right) = 1 \Longrightarrow \mathord{\text{Polynomial.aeval}}\left(r\left(s\right).1, P\right) = 0\right) \land \left(\forall\, \left[L : \mathord{\text{PadicPlaceEmbedding}}\,\ldots\right],\;h, k,\quad \mathord{\text{IsWeilPair}}\left(\mathord{\text{L.toGp}}\left(\left\langle s, h \right\rangle\right), k\right) \Longrightarrow \mathord{\text{IsKilledBy}}\left(\mathord{\text{decompRep}}\left(r, A\right), \left\langle s, h \right\rangle, k, P\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
def PolyKillsAt s P := (A.valuation ℓ = 1 → Polynomial.aeval (r s).1 P = 0) ∧
  ∀ [L : PadicPlaceEmbedding ..] ⦃h k⦄, IsWeilPair (L.toGp ⟨s, h⟩) k →
  IsKilledBy (decompRep r A) ⟨s, h⟩ k P
```

## `JumpsRelAt`

> For each embedding inducing A above ℓ, each compatible τ: E → Q̄_ℓ and each integer u, R
> relates the multiplicity of u in J(τ) to that as Hodge–Tate jump of r.

**Definition**

define $\mathord{\text{JumpsRelAt}}$ as $\forall\, L : \mathord{\text{PadicPlaceEmbedding}}\left(E, A, \mathord{\text{ℓ}}\right),\;\gamma,\;g : \mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right),\quad \left(\forall\, x,\quad \gamma\left(x\right) = \uparrow g\left(x\right)\right) \Longrightarrow \left(\forall\, u,\quad R\left(J\left(\mathord{\text{.comp}}\left(\mathord{\text{ιℓ.symm}}, \left(\mathord{\text{.comp}}\left(\uparrow g^{-1}, \mathord{\text{L.e.comp}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right) : E \mathbin{\text{→+*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)\right)\right).\mathord{\text{count}}\left(u\right), \mathord{\text{jump}}\left(\mathord{\text{decompRep}}\left(r, A\right), \gamma, u\right)\right)\right)$.

$$
\mathord{\text{JumpsRelAt}} = \forall\, L : \mathord{\text{PadicPlaceEmbedding}}\left(E, A, \mathord{\text{ℓ}}\right),\;\gamma,\;g : \mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right),\quad \left(\forall\, x,\quad \gamma\left(x\right) = \uparrow g\left(x\right)\right) \Longrightarrow \left(\forall\, u,\quad R\left(J\left(\mathord{\text{.comp}}\left(\mathord{\text{ιℓ.symm}}, \left(\mathord{\text{.comp}}\left(\uparrow g^{-1}, \mathord{\text{L.e.comp}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right) : E \mathbin{\text{→+*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)\right)\right).\mathord{\text{count}}\left(u\right), \mathord{\text{jump}}\left(\mathord{\text{decompRep}}\left(r, A\right), \gamma, u\right)\right)\right)
$$

**Lean declaration (line 46)**

```lean
def JumpsRelAt := ∀ ⦃L : PadicPlaceEmbedding E A ℓ⦄ ⦃γ⦄ ⦃g : Gp ℓ⦄, (∀ x, γ x = ↑(g x)) → ∀ u,
  R ((J (.comp ιℓ.symm
  (.comp ↑g⁻¹ (L.e.comp (algebraMap ..)) : E →+* PadicAlgCl ℓ))).count u) (jump (decompRep r A) γ u)
```

## `HasJumpsAt`

> For each embedding inducing A above ℓ and each compatible τ: E → Q̄_ℓ, the Hodge–Tate jumps
> of r, with multiplicity, are J(τ).

**Abbreviation**

define $\mathord{\text{HasJumpsAt}}$ as $\mathord{\text{JumpsRelAt}}\left(r, A, \mathord{\text{Eq}}, J\right)$.

$$
\mathord{\text{HasJumpsAt}} = \mathord{\text{JumpsRelAt}}\left(r, A, \mathord{\text{Eq}}, J\right)
$$

**Lean declaration (line 52)**

```lean
abbrev HasJumpsAt := JumpsRelAt r A Eq J
```

## `OccursIn`

> Occurrence, as a relation between multiplicities: if m is nonzero, so is n.

**Definition of the proposition**

For any parameter $m$, $n$, if $m$ does not equal $0$, then $n$ does not equal $0$.

$$
\begin{gathered}
\forall\, m, n, \\
m \ne 0\;\Longrightarrow \\
n \ne 0
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
abbrev OccursIn m n := m ≠ 0 → n ≠ 0
```

## `SphericalClause`

> At every A above w: r is unramified or crystalline, its jump multiplicities are related to J
> by R, and P kills every geometric Frobenius.

**Definition of the proposition**

For any parameter $P$, For any parameter $A$, if $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ holds, then $\mathord{\text{IsGoodAt}}\left(r, A\right)$ holds and ($\mathord{\text{JumpsRelAt}}\left(r, A, R, J\right)$ holds and (For any parameter $s$, if $\mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}, s^{-1}\right)$ holds, then $\mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)$ holds)).

$$
\begin{gathered}
\forall\, P, \\
\forall\, A, \\
\mathord{\text{IsPlaceOver}}\left(A, w\right)\;\Longrightarrow \\
\mathord{\text{IsGoodAt}}\left(r, A\right) \land \mathord{\text{JumpsRelAt}}\left(r, A, R, J\right) \land \left(\forall\, s,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}, s^{-1}\right) \Longrightarrow \mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
def SphericalClause P := ∀ ⦃A⦄, IsPlaceOver A w → IsGoodAt r A ∧ JumpsRelAt r A R J ∧
  ∀ s, IsFrob A w.q s⁻¹ → PolyKillsAt r A s P
```

## `PadicPlaceEmbedding.isFrob_iff`

> For s in the decomposition group of A and j = h.toGp, the map to Gal(ℚ̄_ℓ/ℚ_ℓ): j(s) induces
> x ↦ x^q on the residue field of ℚ̄_ℓ if and only if s induces x ↦ x^q on that of A.

**Lemma**

For any parameter $q$, $s$, $\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), q, \mathord{\text{h.toGp}}\left(s\right)\right)$ holds if and only if $\mathord{\text{IsFrob}}\left(A, q, \mathord{\text{s.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, q, s, \\
\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), q, \mathord{\text{h.toGp}}\left(s\right)\right) \iff \mathord{\text{IsFrob}}\left(A, q, \mathord{\text{s.1}}\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma PadicPlaceEmbedding.isFrob_iff {q s} : IsFrob (intQpBar ℓ) q (h.toGp s) ↔ IsFrob A q s.1
```

## `PadicPlaceEmbedding.isWeilPair_zero_iff`

**Lemma**

For any parameter $s$, $\mathord{\text{IsWeilPair}}\left(\mathord{\text{h.toGp}}\left(s\right), 0\right)$ holds if and only if $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{IsWeilPair}}\left(\mathord{\text{h.toGp}}\left(s\right), 0\right) \iff s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma PadicPlaceEmbedding.isWeilPair_zero_iff {s} : IsWeilPair (h.toGp s) 0 ↔
  s ∈ inertiaGroup _ A
```

## `PadicPlaceEmbedding.cyclotomicGp_eq_cycChar`

**Lemma**

For any parameter $g$, $\mathord{\text{cyclotomicGp}}\left(\mathord{\text{h.toGp}}\left(g\right)\right)$ equals $\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \mathord{\text{g.1}}\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{cyclotomicGp}}\left(\mathord{\text{h.toGp}}\left(g\right)\right) = \mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \mathord{\text{g.1}}\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma PadicPlaceEmbedding.cyclotomicGp_eq_cycChar g : cyclotomicGp (h.toGp g) = cycChar Ω ℓ g.1
```

## Lean context

```lean
variable (ℓ) [ThePrime ℓ] (E m : Type) [Fintype m] [Field E] [Algebra E Ω]

variable {ℓ E m} (r : GalRep ℓ E m) (A : ClosurePlace) [NumberField E] [PadicIso ℓ] (R : ℕ → ℕ →
  Prop) (J : (E →+* ℂ) → Multiset ℤ) (w : FinPlace E)

variable {ℓ : _} [ThePrime ℓ] {E : _} [Field E] [Algebra E Ω] {A : _} [h :
  PadicPlaceEmbedding E A ℓ]
```
