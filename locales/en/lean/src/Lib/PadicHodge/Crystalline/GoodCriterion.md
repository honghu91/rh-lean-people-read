# Mathematical notes on `GoodCriterion.lean`

Source file `src/Lib/PadicHodge/Crystalline/GoodCriterion.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
> (known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> This file: Potentially crystalline with inertia acting trivially on D_pcris implies crystalline.
> Crystalline iff potentially crystalline with trivial inertia action; a multiple of a killing
> polynomial kills.

## `IsPotCrys.isCrystalline_of_inertia_fixes`

> Let j have open image in G_p and T be potentially crystalline. If every s in Γ with j(s) in
> inertia fixes each element of D_pcris(T), the elements of B⊗T fixed near 1, then T is
> crystalline.

**Lemma**

For any parameter $p$, parameter $\Gamma$, $R$, $T$, parameter of type $\mathord{\text{Representation}}\left(R, \Gamma, T\right)$ $\rho$, parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and $\Gamma$ is a group and $R$ is a commutative ring and an instance of $\mathord{\text{AddCommGroup}}\left(T\right)$ is available and an instance of $\mathord{\text{Module}}\left(R, T\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ℤ\_}}\left[p\right], R\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], R, T\right)$ is available and an instance of $\mathord{\text{OverGp}}\left(\Gamma, p\right)$ is available and For any parameter $s$, if $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ holds, then $\mathord{\text{linearFrob}}\left(\rho, s, 0\right)$ equals $1$ (denoted by $\mathord{\text{hI}}$), $\mathord{\text{IsCrystalline}}\left(\rho\right)$ holds.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; \Gamma, R, T,\; \left[\mathord{\text{Group}}\left(\Gamma\right)\right],\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(T\right)\right],\; \left[\mathord{\text{Module}}\left(R, T\right)\right],\; \left[\mathord{\text{Algebra}}\left(\mathord{\text{ℤ\_}}\left[p\right], R\right)\right],\; \left[\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], R, T\right)\right],\; \left[\mathord{\text{𝒥}} : \mathord{\text{OverGp}}\left(\Gamma, p\right)\right],\; \rho : \mathord{\text{Representation}}\left(R, \Gamma, T\right),\; h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; \mathord{\text{hI}} : \forall\, s,\quad \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right) \Longrightarrow \mathord{\text{linearFrob}}\left(\rho, s, 0\right) = 1, \\
\mathord{\text{IsCrystalline}}\left(\rho\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma IsPotCrys.isCrystalline_of_inertia_fixes {p} [ThePrime p] {Γ R T} [Group Γ] [CommRing R]
  [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 :
  OverGp Γ p] {ρ : Representation R Γ T} (h : IsPotCrys ρ) (hI : ∀ s, IsWeilPair (toGp s) 0 →
  linearFrob ρ s 0 = 1) : IsCrystalline ρ
```

## `IsFiniteTypeAt.aeval_eq_zero_of_roots`

> Let A be a place not above ℓ, r finite on inertia at A, and s an inertia element killed by
> P. Then p(r(s)) = 0 for every polynomial p vanishing at all roots of P.

**Lemma**

For any parameter of type $\mathord{\text{IsFiniteTypeAt}}\left(r, A\right)$ $h$, parameter $s$, parameter $P$, parameter of type $\mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)$ $\mathord{\text{hP}}$, parameter $p$, assuming $A\left(\mathord{\text{ℓ}}\right)$ equals $1$ (denoted by $\mathord{\text{hA}}$) and $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$ (denoted by $\mathord{\text{hs}}$), if (For any parameter $x$, if $\mathord{\text{P.IsRoot}}\left(x\right)$ holds, then $\mathord{\text{p.IsRoot}}\left(x\right)$ holds), then $\mathord{\text{Polynomial.aeval}}\left(r\left(s\right).1, p\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsFiniteTypeAt}}\left(r, A\right),\; \mathord{\text{hA}} : A\left(\mathord{\text{ℓ}}\right) = 1,\; s,\; \mathord{\text{hs}} : s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right),\; P,\; \mathord{\text{hP}} : \mathord{\text{PolyKillsAt}}\left(r, A, s, P\right),\; p, \\
\left(\forall\, x,\quad \mathord{\text{P.IsRoot}}\left(x\right) \Longrightarrow \mathord{\text{p.IsRoot}}\left(x\right)\right)\;\Longrightarrow \\
\mathord{\text{Polynomial.aeval}}\left(r\left(s\right).1, p\right) = 0
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma IsFiniteTypeAt.aeval_eq_zero_of_roots (h : IsFiniteTypeAt r A) (hA : A ℓ = 1) {s} (hs :
  s ∈ inertiaGroup _ A) {P} (hP : PolyKillsAt r A s P) p : (∀ x, P.IsRoot x → p.IsRoot x) →
  Polynomial.aeval (r s).1 p = 0
```

## `PolyKillsAt.of_dvd`

**Lemma**

For any parameter $s$, $P$, $Q$, if $\mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)$ holds and $P$ divides $Q$, then $\mathord{\text{PolyKillsAt}}\left(r, A, s, Q\right)$ holds.

$$
\begin{gathered}
\forall\, s, P, Q, \\
\mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)\;\Longrightarrow \\
P \mid Q\;\Longrightarrow \\
\mathord{\text{PolyKillsAt}}\left(r, A, s, Q\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma PolyKillsAt.of_dvd {s P Q} : PolyKillsAt r A s P → P ∣ Q → PolyKillsAt r A s Q
```

## `isGoodAt_iff`

> At a place A above a finite place w, r is unramified (crystalline above ℓ) exactly when it
> is of finite type and X − 1 kills every element of inertia.

**Lemma**

$\mathord{\text{IsGoodAt}}\left(r, A\right)$ holds if and only if ($\mathord{\text{IsFiniteTypeAt}}\left(r, A\right)$ holds and (For any parameter $s$, if $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$, then $\mathord{\text{PolyKillsAt}}\left(r, A, s, \mathord{\text{Polynomial.X}} - 1\right)$ holds)).

$$
\mathord{\text{IsGoodAt}}\left(r, A\right) \iff \mathord{\text{IsFiniteTypeAt}}\left(r, A\right) \land \left(\forall\, s,\quad s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right) \Longrightarrow \mathord{\text{PolyKillsAt}}\left(r, A, s, \mathord{\text{Polynomial.X}} - 1\right)\right)
$$

**Lean declaration (line 51)**

```lean
lemma isGoodAt_iff : IsGoodAt r A ↔ IsFiniteTypeAt r A ∧ ∀ s ∈ inertiaGroup _ A,
  PolyKillsAt r A s (Polynomial.X - 1)
```

## Lean context

```lean
open Submodule Subgroup IsIntegral Module.End NonarchimedeanGroup

variable {ℓ E m A} [ThePrime ℓ] [Field E] [EmbeddedNumberField E] [Fintype m] {r : GalRep ℓ E m}
```
