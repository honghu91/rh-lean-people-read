# Mathematical notes on `BlochKato.lean`

Source file `src/Lib/PadicHodge/BlochKato/BlochKato.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: The rank formula for the Bloch–Kato finite local condition and the size of its
> annihilator. The result is stated on cocycles of a lattice in a potentially crystalline
> representation, and the rank is counted from the fundamental exact sequence. Of the duality, only
> the count of orders modulo p^m is proved. Source: S. Bloch, K. Kato, L-functions and Tamagawa
> numbers of motives, Grothendieck Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An
> introduction to the conjecture of Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm
> 2.1.
> 
> This file: Bloch–Kato rank formula for crystalline cocycles; positive weights and cyclotomic twists
> as consequences.

## `rank_comap_eq_add`

> Rank–nullity for preimages: for a linear map e of modules over a domain and a submodule N of T',
> rk e⁻¹(N) = rk(N ⊓ range e) + rk ker e.

This declaration is shown in the original Lean. Unsupported symbol ↥.

**Lean declaration (line 24)**

```lean
lemma rank_comap_eq_add [IsDomain R] [Module R T'] {e : T →ₗ[R] T'} {N} :
  Module.rank R (N.comap e) = Module.rank R ↥(N ⊓ e.range) + Module.rank R e.ker := by
  erw [← (e.domRestrict _).rank_range_add_rank_ker, range_domRestrict, map_comap_eq, inf_comm,
    (comapSubtypeEquivOfLe e.ker_le_comap).rank_eq]
```

## `crysCocycles.finrank_eq`

> Bloch–Kato rank formula: if T is finite free over Z_p and potentially crystalline with
> multiset of jumps J over Z_p, then Z_f(T) is finitely generated over Z_p of rank rk T + [G_p
> : j(Γ)]·#{negative jumps in J}, counted with multiplicity.
> 
> Known result: Bloch–Kato finite local condition: rank formula.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, parameter $J$, parameter of type $\mathord{\text{HasJumps}}\left(\mathord{\text{overZp}}\left(\rho\right), \mathord{\text{ofId}}\,\ldots, J\right)$ $\mathord{\text{hJ}}$, $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{crysCocycles}}\left(\rho\right)\right)$ holds and $\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{crysCocycles}}\left(\rho\right)\right)$ equals $\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right) + \mathord{\text{𝒥.toGp.range.index}} \cdot \mathord{\text{J.countP}}\left(\left(\mathord{\cdot} < 0\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; J,\; \mathord{\text{hJ}} : \mathord{\text{HasJumps}}\left(\mathord{\text{overZp}}\left(\rho\right), \mathord{\text{ofId}}\,\ldots, J\right), \\
\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{crysCocycles}}\left(\rho\right)\right) \land \mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{crysCocycles}}\left(\rho\right)\right) = \mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right) + \mathord{\text{𝒥.toGp.range.index}} \cdot \mathord{\text{J.countP}}\left(\left(\mathord{\cdot} < 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma crysCocycles.finrank_eq (h : IsPotCrys ρ) {J} (hJ : HasJumps (overZp ρ) (ofId ..) J) :
  Module.Finite ℤ_[p] (crysCocycles ρ) ∧ finrank ℤ_[p] (crysCocycles ρ) =
  finrank ℤ_[p] T + 𝒥.toGp.range.index * J.countP (· < 0)
```

## `crysCocycles.fg`

> If j: Γ → G_p is a homomorphism with open image and the R[Γ]-module T is finite free over
> Z_p and potentially crystalline, then the R-module Z_f(T) of crystalline cocycles is
> finitely generated.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, $\mathord{\text{Module.Finite}}\left(R, \mathord{\text{crysCocycles}}\left(\rho\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPotCrys}}\left(\rho\right), \\
\mathord{\text{Module.Finite}}\left(R, \mathord{\text{crysCocycles}}\left(\rho\right)\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma crysCocycles.fg (h : IsPotCrys ρ) : Module.Finite R (crysCocycles ρ)
```

## `IsPotCrys.exists_coboundary_eq_smul`

> Let j have open image and T be finite free over Z_p, potentially crystalline, with all
> Hodge–Tate jumps over Z_p positive. Then for every crystalline cocycle c there are t ≠ 0 in Z_p and
> x in T with t·c(g) = ρ(g)x − x for all g.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, parameter $c$, assuming For any parameter $u$, if $\mathord{\text{jump}}\left(\mathord{\text{overZp}}\left(\rho\right), \mathord{\text{ofId}}\,\ldots, u\right)$ does not equal $0$, then $0$ is less than $u$ (denoted by $H$) and $c$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$ (denoted by $\mathord{\text{hc}}$), There exists parameter $t$ such that $t$ does not equal $\left(0 : \mathord{\text{ℤ\_}}\left[p\right]\right)$ and (There exists parameter $x$ such that $\left(\rho\left(\mathord{\cdot}, x\right) - x\right)$ equals $t \cdot c$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; H : \forall\, u,\quad \mathord{\text{jump}}\left(\mathord{\text{overZp}}\left(\rho\right), \mathord{\text{ofId}}\,\ldots, u\right) \ne 0 \Longrightarrow 0 < u,\; c,\; \mathord{\text{hc}} : c \in \mathord{\text{crysCocycles}}\left(\rho\right), \\
\exists\, t,\quad t \ne \left(0 : \mathord{\text{ℤ\_}}\left[p\right]\right) \land \left(\exists\, x,\quad \left(\rho\left(\mathord{\cdot}, x\right) - x\right) = t \cdot c\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma IsPotCrys.exists_coboundary_eq_smul (h : IsPotCrys ρ) (H : ∀ u, jump (overZp ρ) (ofId ..)
  u ≠ 0 → 0 < u) {c} (hc : c ∈ crysCocycles ρ) : ∃ t ≠ (0 : ℤ_[p]), ∃ x, (ρ · x - x) = t • c
```

## `crysCocycles.apply_eq_zero_of_cyclotomicGp`

> Let Γ act on T, finite free over Z_p, through χ^(−a) with a ≥ 0. A crystalline cocycle c
> vanishes at every s with ρ(s) = 1, provided j(s) lies in inertia when a = 0.

**Lemma**

For any natural number $a$, parameter $c$, parameter $s$, parameter of type $a = 0 \to \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ $\mathord{\text{hs}}$, assuming For any parameter $g$, $x$, $\rho\left(g, x\right)$ equals $\left(\chi\left(g\right)^{\left(-a : \mathbb{Z}\right)}\right).1 \cdot x$ (denoted by $h$) and $c$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$ (denoted by $\mathord{\text{hc}}$) and $\rho\left(s\right)$ equals $1$ (denoted by $e$), $c\left(s\right)$ equals $0$.

$$
\begin{gathered}
\forall\, a\in \mathbb{N},\; h : \forall\, g, x,\quad \rho\left(g, x\right) = \left(\chi\left(g\right)^{\left(-a : \mathbb{Z}\right)}\right).1 \cdot x,\; c,\; \mathord{\text{hc}} : c \in \mathord{\text{crysCocycles}}\left(\rho\right),\; s,\; e : \rho\left(s\right) = 1,\; \mathord{\text{hs}} : a = 0 \to \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right), \\
c\left(s\right) = 0
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma crysCocycles.apply_eq_zero_of_cyclotomicGp {a : ℕ} (h : ∀ g x, ρ g x =
  (χ g ^ (-a : ℤ)).1 • x) {c}
  (hc : c ∈ crysCocycles ρ) {s} (e : ρ s = 1) (hs : a = 0 → IsWeilPair (toGp s) 0) : c s = 0
```

## Lean context

```lean
attribute [-simp] map_eq_zero map_smul

open Function Module IsScalarTower Submodule Multiset Bcris crysCocycles Algebra IsFractionRing
  LinearMap QuotientAddGroup NeZero algebraMap PadicInt Classical Matrix

variable {p} [ThePrime p] {Γ R T T' : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [𝒥 : OverGp Γ p] {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

attribute [local simp] funext_iff smul_sub coordAction comp_def mulVec.eq_unfold dotProduct ne

attribute [local simp ←] IsScalarTower.algebraMap_apply

attribute [local simp] Algebra.smul_def eq_sub_iff_add_eq
```
