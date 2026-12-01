# Mathematical notes on `PairingDefs.lean`

Source file `src/Lib/PadicHodge/Crystalline/PairingDefs.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
> (known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

## `InClass.of_cyclotomic_pow`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 19)**

```lean
lemma InClass.of_cyclotomic_pow c (h : ∀ g x, L.ρ g x = χ g ^ c • x := by simp) :
  InClass F ⊥ (fun _ ↦ {-c}) L := ⟨isAdmissible_of_cyclotomicGp_zpow c
  h, by simp [hasJumps_of_cyclotomicGp_zpow c h _, Multiset.mem_replicate]⟩
```

## `jump_tateDual`

> Let j(Γ) be open and L potentially crystalline. At each embedding γ, the multiplicity of the
> jump u of the twisted dual L^∨(1) equals that of the jump −u − 1 of L.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\mathord{\text{L.ρ}}\right)$ $h$, parameter $\gamma$, $u$, $\mathord{\text{jump}}\left(\mathord{\text{L.tateDual.ρ}}, \gamma, u\right)$ equals $\mathord{\text{jump}}\left(\mathord{\text{L.ρ}}, \gamma, -u - 1\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPotCrys}}\left(\mathord{\text{L.ρ}}\right),\; \gamma, u, \\
\mathord{\text{jump}}\left(\mathord{\text{L.tateDual.ρ}}, \gamma, u\right) = \mathord{\text{jump}}\left(\mathord{\text{L.ρ}}, \gamma, -u - 1\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma jump_tateDual (h : IsPotCrys L.ρ) γ u : jump L.tateDual.ρ γ u = jump L.ρ γ (-u - 1)
```

## `InClass.of_jointly_injective`

> Let j have open image and F be coarser than the filter 'near 1'. A lattice Y with jointly
> injective equivariant O-linear maps to finitely many lattices of the class `Lift.InClass` (F,
> K, U) belongs to that class.

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $M$, parameter of type $\forall\, a,\quad \mathord{\text{InClass}}\left(F, K, U, M\left(a\right)\right)$ $h$, parameter of type $\forall\, \mathord{\text{\_}},\quad Y \mathbin{\text{→ₗ}_{O}} \mathord{\text{\_}}$ $f$, assuming $\iota$ is a finite type and For any parameter $a$, $g$, $x$, $f\left(a, \mathord{\text{Y.ρ}}\left(g, x\right)\right)$ equals $M\left(a\right).\rho\left(g, f\left(a, x\right)\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $x$, if (For any parameter $a$, $f\left(a, x\right)$ equals $0$), then $x$ equals $0$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{InClass}}\left(F, K, U, Y\right)$ holds.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; M : \iota \to \mathord{\text{\_}},\; h : \forall\, a,\quad \mathord{\text{InClass}}\left(F, K, U, M\left(a\right)\right),\; f : \forall\, \mathord{\text{\_}},\quad Y \mathbin{\text{→ₗ}_{O}} \mathord{\text{\_}},\; \mathord{\text{hf}} : \forall\, a, g, x,\quad f\left(a, \mathord{\text{Y.ρ}}\left(g, x\right)\right) = M\left(a\right).\rho\left(g, f\left(a, x\right)\right),\; \mathord{\text{hi}} : \forall\, x,\quad \left(\forall\, a,\quad f\left(a, x\right) = 0\right) \Longrightarrow x = 0, \\
\mathord{\text{InClass}}\left(F, K, U, Y\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma InClass.of_jointly_injective {ι} [Fintype ι] {M : ι → _} (h : ∀ a, InClass F K U (M a)) (f :
  ∀ _, Y →ₗ[O] _)
  (hf : ∀ a g x, f a (Y.ρ g x) = (M a).ρ g (f a x)) (hi : ∀ x, (∀ a, f a x = 0) → x = 0) :
  InClass F K U Y
```

## `InClass.dual`

**Lemma**

$\mathord{\text{InClass}}\left(F, \left(K\left(\mathord{\cdot}^{-1}\right)\right), \left(U\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.image}}\left(\left(-\mathord{\cdot} - 1\right)\right)\right), \mathord{\text{Y.tateDual}}\right)$ holds.

$$
\mathord{\text{InClass}}\left(F, \left(K\left(\mathord{\cdot}^{-1}\right)\right), \left(U\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.image}}\left(\left(-\mathord{\cdot} - 1\right)\right)\right), \mathord{\text{Y.tateDual}}\right)
$$

**Lean declaration (line 43)**

```lean
lemma InClass.dual : InClass F (K ·⁻¹) (U · |>.image (-· - 1)) Y.tateDual
```

## `InClass.tensor`

> Let j(Γ) be open, and let every set of F contain all g with j(g) near 1. If Y, L are
> admissible along F with jumps in U, U' at each embedding (`Lift.InClass`), so is Y ⊗ L with
> jumps in U + U', without killing condition.

**Lemma**

$\mathord{\text{InClass}}\left(F, \bot, \left(g \mapsto \mathord{\text{.image₂}}\left(\left(\mathord{\cdot} + \mathord{\cdot}\right), U\left(g\right), U'\left(g\right)\right)\right), \mathord{\text{Y.tensor}}\left(L\right)\right)$ holds.

$$
\mathord{\text{InClass}}\left(F, \bot, \left(g \mapsto \mathord{\text{.image₂}}\left(\left(\mathord{\cdot} + \mathord{\cdot}\right), U\left(g\right), U'\left(g\right)\right)\right), \mathord{\text{Y.tensor}}\left(L\right)\right)
$$

**Lean declaration (line 50)**

```lean
lemma InClass.tensor : InClass F ⊥ (fun g ↦ .image₂ (· + ·) (U g) (U' g)) (Y.tensor L)
```

## `exists_isKilledBy_tateDual_tensor`

> Let j(s) lie in inertia, Y and L be potentially crystalline, and monic q, r in Z_p[X] kill (s,0)
> on Y and L. Then a monic e in Z_p[X] of degree ≤ deg q · deg r kills (s⁻¹,0) on Hom(Y ⊗ L, O(1)).

**Lemma**

For any parameter $s$, $q$, $r$, parameter of type $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ $\mathord{\text{hs}}$, parameter of type $\mathord{\text{Monic}}\left(q\right)$ $m$, parameter of type $\mathord{\text{Monic}}\left(r\right)$ $m'$, parameter of type $K\left(s, \mathord{\text{q.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)$ $k$, parameter of type $K'\left(s, \mathord{\text{r.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)$ $k'$, There exists parameter $e$ such that $\mathord{\text{Monic}}\left(e\right)$ holds and ($\mathord{\text{e.natDegree}}$ is less than or equal to $\mathord{\text{q.natDegree}} \cdot \mathord{\text{r.natDegree}}$ and $\mathord{\text{IsKilledBy}}\left(\mathord{\text{tateDual}}\left(\mathord{\text{Y.tensor}}\left(L\right)\right).\rho, s^{-1}, 0, \mathord{\text{e.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, s, q, r,\; \mathord{\text{hs}} : \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right),\; m : \mathord{\text{Monic}}\left(q\right),\; m' : \mathord{\text{Monic}}\left(r\right),\; k : K\left(s, \mathord{\text{q.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right),\; k' : K'\left(s, \mathord{\text{r.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right), \\
\exists\, e,\quad \mathord{\text{Monic}}\left(e\right) \land \mathord{\text{e.natDegree}} \le \mathord{\text{q.natDegree}} \cdot \mathord{\text{r.natDegree}} \land \mathord{\text{IsKilledBy}}\left(\mathord{\text{tateDual}}\left(\mathord{\text{Y.tensor}}\left(L\right)\right).\rho, s^{-1}, 0, \mathord{\text{e.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma exists_isKilledBy_tateDual_tensor {s q r} (hs : IsWeilPair (toGp s) 0) (m : Monic q) (m' :
  Monic r) (k : K s (q.map (algebraMap ℤ_[p] _))) (k' : K' s (r.map (algebraMap ℤ_[p] _))) : ∃ e,
  Monic e ∧ e.natDegree ≤ q.natDegree * r.natDegree ∧
  IsKilledBy (tateDual (Y.tensor L)).ρ s⁻¹ 0 (e.map (algebraMap ℤ_[p] _))
```

## Lean context

```lean
noncomputable section

namespace Lift

variable {p} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

open Module Submodule GalLattice TensorProduct Polynomial AdjoinRoot IsWeilPair

variable {O Γ} [OverGp Γ p] (F) (K : Γ → _ → Prop) (U : _ → Finset ℤ) (Y L : GalLattice O Γ)

variable {Y L} (P : Pairing Y L)

attribute [-simp] nsmul_eq_mul

attribute [local simp] Pairing.CupBounds Units.smul_def

variable [Module.Finite ℤ_[p] O] {F K U K' U'} (h : InClass F K U Y) (h' :
  InClass F K' U' L)

variable [IsDomain O]

include h h'

omit h' [IsDomain O] in
```
