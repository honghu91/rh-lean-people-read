# Mathematical notes on `SplitPrimeReciprocity.lean`

Source file `src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
> Lib.ClassField.GreenbergWiles.GreenbergWilesBound).
> 
> This file: Power residue symbols of S-units give exactly the relations on tame ramification of
> cocycles.

## `eq_one_or_isComplexConj`

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{InfinitePlace}}\left(\Omega\right)$ $u$, assuming an instance of $\mathord{\text{IsProGalois}}\left(G, K, \Omega\right)$ is available and $\mathord{\text{MulSemiringAction.toAlgAut}}\left(G, \mathbb{Q}, \Omega, g\right) \cdot u$ equals $u$ (denoted by $h$), $g$ equals $1$ or $\mathord{\text{IsComplexConj}}\left(g\right)$ holds.

$$
\begin{gathered}
\forall\, \left[J : \mathord{\text{IsProGalois}}\left(G, K, \Omega\right)\right],\; g,\; u : \mathord{\text{InfinitePlace}}\left(\Omega\right),\; h : \mathord{\text{MulSemiringAction.toAlgAut}}\left(G, \mathbb{Q}, \Omega, g\right) \cdot u = u, \\
g = 1 \lor \mathord{\text{IsComplexConj}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma eq_one_or_isComplexConj [J : IsProGalois G K Ω] {g} {u : InfinitePlace Ω} (h :
  MulSemiringAction.toAlgAut G ℚ Ω g • u = u) : g = 1 ∨ IsComplexConj g
```

## `IsTameGeneratorFor.exists_apply_eq_nsmul`

> Let A lie over v ∤ m, γ satisfy `IsTameGeneratorFor`, V be killed by m, and f : G → V be locally
> constant and additive on inertia. For τ in inertia, f(τ) is a multiple of f(γ).

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ $h$, parameter $\gamma$, $\tau$, parameter of type $\mathord{\text{IsTameGeneratorFor}}\left(m, A, \gamma\right)$ $\mathord{\text{hγ}}$, parameter $V$, parameter of type $G \to V$ $f$, parameter of type $\mathord{\text{IsLocallyConstant}}\left(f\right)$ $l$, assuming $\uparrow m$ does not belong to $\mathord{\text{v.1}}$ (denoted by $\mathord{\text{hm}}$) and $\tau$ belongs to $\mathord{\text{inertiaGroup}}\left(G, A\right)$ (denoted by $\mathord{\text{hτ}}$) and an instance of $\mathord{\text{AddCommGroup}}\left(V\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathord{\text{ZMod}}\left(m\right), V\right)$ is available and For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(G, A\right)$, then For any parameter $k$, if $k$ belongs to $\mathord{\text{inertiaGroup}}\left(G, A\right)$, then $f\left(g \cdot k\right)$ equals $f\left(g\right) + f\left(k\right)$ (denoted by $a$), There exists natural number $c$ such that $f\left(\tau\right)$ equals $c \cdot f\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPlaceOver}}\left(A, v\right),\; \mathord{\text{hm}} : \uparrow m \notin \mathord{\text{v.1}},\; \gamma, \tau,\; \mathord{\text{hγ}} : \mathord{\text{IsTameGeneratorFor}}\left(m, A, \gamma\right),\; \mathord{\text{hτ}} : \tau \in \mathord{\text{inertiaGroup}}\left(G, A\right),\; V,\; \left[\mathord{\text{AddCommGroup}}\left(V\right)\right],\; \left[\mathord{\text{Module}}\left(\mathord{\text{ZMod}}\left(m\right), V\right)\right],\; f : G \to V,\; l : \mathord{\text{IsLocallyConstant}}\left(f\right),\; a : \forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(G, A\right) \Longrightarrow \left(\forall\, k,\quad k \in \mathord{\text{inertiaGroup}}\left(G, A\right) \Longrightarrow f\left(g \cdot k\right) = f\left(g\right) + f\left(k\right)\right), \\
\exists\, c\in \mathbb{N},\quad f\left(\tau\right) = c \cdot f\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma IsTameGeneratorFor.exists_apply_eq_nsmul (h : IsPlaceOver A v) (hm : ↑m ∉ v.1) {γ τ} (hγ :
  IsTameGeneratorFor m A γ) (hτ : τ ∈ inertiaGroup G A) {V} [AddCommGroup V] [Module (ZMod m) V]
  (f : G → V) (l : IsLocallyConstant f) (a : ∀ g ∈ inertiaGroup G A, ∀ k ∈ inertiaGroup G A, f (g *
  k) = f g + f k) : ∃ c : ℕ, f τ = c • f γ
```

## `SplitPlaces.apply_inertia_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ $h$, parameter $i$, $\gamma$, $\tau$, parameter of type $\mathord{\text{IsTameGeneratorFor}}\left(m, \mathord{\text{s.valRing}}\left(i\right), \gamma\right)$ $\mathord{\text{hγ}}$, parameter of type $\mathord{\text{Z1}}\left(\mathord{\text{V.ρ}}\right)$ $z$, parameter of type $\mathord{\text{V.TrivialOn}}\left(\mathord{\text{U.1.1}}\right)$ $t$, assuming $\mathord{\text{s.v}}\left(i\right)$ equals $v$ (denoted by $k$) and $\mathord{\text{z.1}}\left(\gamma\right)$ equals $0$ (denoted by $e$) and $\tau$ belongs to $\mathord{\text{inertiaGroup}}\left(G, A\right)$ (denoted by $\mathord{\text{hτ}}$), $\mathord{\text{z.1}}\left(\tau\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPlaceOver}}\left(A, v\right),\; i, \gamma, \tau,\; k : \mathord{\text{s.v}}\left(i\right) = v,\; \mathord{\text{hγ}} : \mathord{\text{IsTameGeneratorFor}}\left(m, \mathord{\text{s.valRing}}\left(i\right), \gamma\right),\; z : \mathord{\text{Z1}}\left(\mathord{\text{V.ρ}}\right),\; t : \mathord{\text{V.TrivialOn}}\left(\mathord{\text{U.1.1}}\right),\; e : \mathord{\text{z.1}}\left(\gamma\right) = 0,\; \mathord{\text{hτ}} : \tau \in \mathord{\text{inertiaGroup}}\left(G, A\right), \\
\mathord{\text{z.1}}\left(\tau\right) = 0
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma SplitPlaces.apply_inertia_eq_zero (h : IsPlaceOver A v) {i γ τ} (k : s.v i = v) (hγ :
  IsTameGeneratorFor m (s.valRing i) γ) (z : Z1
  V.ρ) (t : V.TrivialOn U.1.1) (e : z.1 γ = 0) (hτ : τ ∈ inertiaGroup G A) : z.1 τ = 0
```

## `SplitPlaces.power_residue_reciprocity`

> Let U fix V, mV = 0, γ_i satisfy `IsTameGeneratorFor`, and ζ^(b(y)_i) = φ_i r/r for N-units y =
> r^m. Trivialised cocycles z obey ∑ b(gy)_i g⁻¹z(γ_i) = 0 and vanish on U if all z(γ_i) = 0. For
> totally complex fixed field, ∑ b(gy)_i f(i,g) = 0 for all y makes (∑_g f(i,g) ga)_i some
> (z(γ_i))_i.

**Lemma**

For any parameter of type $\iota \to G$ $\gamma$, parameter of type $\forall\, i,\quad \mathord{\text{IsTameGeneratorFor}}\left(m, \mathord{\text{s.valRing}}\left(i\right), \gamma\left(i\right)\right)$ $\mathord{\text{hγ}}$, parameter of type $\mathord{\text{V.TrivialOn}}\left(\mathord{\text{U.1.1}}\right)$ $t$, assuming $\iota$ is a finite type, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \iota \to \mathord{\text{\_}}$ $b$ such that (For any parameter $y$, $r$, if $m \cdot r$ equals $\uparrow y$, then For any parameter $i$, $\mathord{\text{rootPowHom}}\left(\Omega, m\right).1\left(b\left(y, i\right)\right)$ equals $\mathord{\text{unitsRep}}\left(\mathord{\text{s.φ}}\left(i\right), r\right) - r$) and ((For any parameter $P$, if $P$ belongs to $\mathord{\text{V.trivialisedCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I\right)$, then (if (For any parameter $i$, $\mathord{\text{P.2}}\left(\gamma\left(i\right)\right)$ equals $0$), then For any parameter $g$, if $g$ belongs to $U$, then $\mathord{\text{P.2}}\left(g\right)$ equals $0$) and (For any parameter $y$, $\sum_{\theta : \mathord{\text{\_}} \times \mathord{\text{\_}}} b\left(\mathord{\text{fixedSUnitsRep}}\left(N, U, \mathord{\text{θ.2}}, y\right), \mathord{\text{θ.1}}\right) \cdot \mathord{\text{V.ρ}}\left(\mathord{\text{θ.2.out}}^{-1}, \mathord{\text{P.2}}\left(\gamma\left(\mathord{\text{θ.1}}\right)\right)\right)$ equals $0$)) and (if $\mathord{\text{IsTotallyComplex}}\left(\mathord{\text{fixedFieldOf}}\left(\mathord{\text{U.1.1}}\right)\right)$ holds, then For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $f$, if (For any parameter $y$, $\sum_{\theta} b\left(\mathord{\text{fixedSUnitsRep}}\left(N, U, \mathord{\text{θ.2}}, y\right), \mathord{\text{θ.1}}\right) \cdot f\left(\theta\right)$ equals $0$), then For any parameter $a$, There exists parameter $P$ such that $P$ belongs to $\mathord{\text{V.trivialisedCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I\right)$ and (For any parameter $i$, $\mathord{\text{P.2}}\left(\gamma\left(i\right)\right)$ equals $\sum_{\delta} \mathord{\text{V.ρ}}\left(\mathord{\text{δ.out}}, f\left(\left(i, \delta\right)\right) \cdot a\right)$))).

$$
\begin{gathered}
\forall\, \gamma : \iota \to G,\; \mathord{\text{hγ}} : \forall\, i,\quad \mathord{\text{IsTameGeneratorFor}}\left(m, \mathord{\text{s.valRing}}\left(i\right), \gamma\left(i\right)\right),\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; t : \mathord{\text{V.TrivialOn}}\left(\mathord{\text{U.1.1}}\right), \\
\exists\, b : \mathord{\text{\_}} \mathbin{\text{→+}} \iota \to \mathord{\text{\_}},\quad \left(\forall\, y, r,\quad m \cdot r = \uparrow y \Longrightarrow \left(\forall\, i,\quad \mathord{\text{rootPowHom}}\left(\Omega, m\right).1\left(b\left(y, i\right)\right) = \mathord{\text{unitsRep}}\left(\mathord{\text{s.φ}}\left(i\right), r\right) - r\right)\right) \land \left(\forall\, P,\quad P \in \mathord{\text{V.trivialisedCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I\right) \Longrightarrow \left(\left(\forall\, i,\quad \mathord{\text{P.2}}\left(\gamma\left(i\right)\right) = 0\right) \Longrightarrow \left(\forall\, g,\quad g \in U \Longrightarrow \mathord{\text{P.2}}\left(g\right) = 0\right)\right) \land \left(\forall\, y,\quad \sum_{\theta : \mathord{\text{\_}} \times \mathord{\text{\_}}} b\left(\mathord{\text{fixedSUnitsRep}}\left(N, U, \mathord{\text{θ.2}}, y\right), \mathord{\text{θ.1}}\right) \cdot \mathord{\text{V.ρ}}\left(\mathord{\text{θ.2.out}}^{-1}, \mathord{\text{P.2}}\left(\gamma\left(\mathord{\text{θ.1}}\right)\right)\right) = 0\right)\right) \land \left(\mathord{\text{IsTotallyComplex}}\left(\mathord{\text{fixedFieldOf}}\left(\mathord{\text{U.1.1}}\right)\right) \Longrightarrow \left(\forall\, f : \mathord{\text{\_}} \to \mathord{\text{\_}},\quad \left(\forall\, y,\quad \sum_{\theta} b\left(\mathord{\text{fixedSUnitsRep}}\left(N, U, \mathord{\text{θ.2}}, y\right), \mathord{\text{θ.1}}\right) \cdot f\left(\theta\right) = 0\right) \Longrightarrow \left(\forall\, a,\quad \exists\, P,\quad P \in \mathord{\text{V.trivialisedCocycles}}\left(\mathord{\text{PlaceAboveS}}\left(N\right), I\right) \land \left(\forall\, i,\quad \mathord{\text{P.2}}\left(\gamma\left(i\right)\right) = \sum_{\delta} \mathord{\text{V.ρ}}\left(\mathord{\text{δ.out}}, f\left(\left(i, \delta\right)\right) \cdot a\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma SplitPlaces.power_residue_reciprocity (γ : ι → G) (hγ : ∀ i, IsTameGeneratorFor m (s.valRing
  i) (γ i)) [Fintype ι] (t : V.TrivialOn U.1.1) : ∃ b : _ →+ ι → _, (∀ y r, m • r = ↑y → ∀ i,
  (rootPowHom Ω m).1 (b y i) = unitsRep (s.φ i) r - r) ∧ (∀ P ∈ V.trivialisedCocycles (PlaceAboveS
  N) I, ((∀ i, P.2 (γ i) = 0) → ∀ g ∈ U, P.2 g = 0) ∧ ∀ y, ∑ θ : _ × _, b (fixedSUnitsRep N U θ.2 y)
  θ.1 • V.ρ θ.2.out⁻¹ (P.2 (γ θ.1)) = 0) ∧ (IsTotallyComplex (fixedFieldOf U.1.1) → ∀ f : _ → _,
  (∀ y, ∑ θ, b (fixedSUnitsRep N U θ.2 y) θ.1 * f θ = 0) → ∀ a, ∃ P ∈ V.trivialisedCocycles
  (PlaceAboveS N) I, ∀ i, P.2 (γ i) = ∑ δ, V.ρ δ.out (f (i, δ) • a))
```

## Lean context

```lean
variable {G K R} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction
  G Ω] [IsProGalois G K Ω] [CommRing R] {m N} [NeZero m] [NeZero N] {ι U} {A : ClosurePlace} {v :
  FinPlace K} {V : DiscreteModule R G} [Module (ZMod m) V] {I : Set G} (s : SplitPlaces m N I U ι)

open NumberField DiscreteModule trivialisedCocycles DiscreteUnits NeZero Subgroup QuotientGroup
  InfinitePlace QZChar QZ ZModModule Fint

omit [IsProGalois G K Ω] in

omit [NeZero N] in
```
