# Mathematical notes on `GaloisLattices.lean`

Source file `src/Lib/PadicHodge/Herr/GaloisLattices.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Artin–Schreier–Witt resolution over the tilt (known result; see
> Lib.PadicHodge.WachGamma.KisinModuleDefs).
> 
> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
> result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> Set-up used by: Artin–Schreier–Witt resolution over the tilt.

## `GalLattice`

> A finite free O-module, with compatible Z_p-module structure, together with an O-linear
> representation of the group Γ on it.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 19)**

```lean
structure GalLattice where
  (Carrier) [addCommGroup : AddCommGroup Carrier] [moduleO : Module O Carrier] [moduleZp :
    Module ℤ_[p] Carrier]
  [isScalarTower : IsScalarTower ℤ_[p] O Carrier] [free : Module.Free O Carrier] [module_finite :
    Module.Finite O Carrier]
  ρ : Representation O Γ Carrier
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeSort}}\left(\mathord{\text{GalLattice}}\left(O, \Gamma\right), \mathord{\text{Type}}\right)$.

$$
\mathord{\text{CoeSort}}\left(\mathord{\text{GalLattice}}\left(O, \Gamma\right), \mathord{\text{Type}}\right)
$$

**Lean declaration (line 31)**

```lean
instance : CoeSort (GalLattice O Γ) Type
```

## `GalLattice.tateDual`

> The twisted dual L^∨(1) = Hom_O(L, O(1)) of a lattice L, with Γ acting on O(1) through the
> cyclotomic character.

**Abbreviation**

define $\mathord{\text{GalLattice.tateDual}}$ as $\mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{L.ρ.linHom}}\left(\mathord{\text{actionRep}}\left(O, O, \chi\right)\right)\right)$.

$$
\mathord{\text{GalLattice.tateDual}} = \mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{L.ρ.linHom}}\left(\mathord{\text{actionRep}}\left(O, O, \chi\right)\right)\right)
$$

**Lean declaration (line 37)**

```lean
abbrev GalLattice.tateDual := mk _ (L.ρ.linHom (actionRep O O χ))
```

## `InClass`

> Y is admissible for periods fixed both near 1 and F-almost everywhere, has jumps in U(g) at
> each embedding g, and Q kills (s, 0) whenever K(s, Q) and j(s) is in inertia.

**Definition of the proposition**

$\mathord{\text{IsAdmissible}}\left(\mathord{\text{Y.ρ}}, \mathord{\text{nearOne}}\left(\Gamma\right) \sqcup F\right)$ holds and ((For any parameter $g$, $u$, if $\mathord{\text{jump}}\left(\mathord{\text{Y.ρ}}, g, u\right)$ does not equal $0$, then $u$ belongs to $U\left(g\right)$) and (For any parameter $s$, $Q$, if $K\left(s, Q\right)$ holds and $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ holds, then $\mathord{\text{IsKilledBy}}\left(\mathord{\text{Y.ρ}}, s, 0, Q\right)$ holds)).

$$
\mathord{\text{IsAdmissible}}\left(\mathord{\text{Y.ρ}}, \mathord{\text{nearOne}}\left(\Gamma\right) \sqcup F\right) \land \left(\forall\, g, u,\quad \mathord{\text{jump}}\left(\mathord{\text{Y.ρ}}, g, u\right) \ne 0 \Longrightarrow u \in U\left(g\right)\right) \land \left(\forall\, s, Q,\quad K\left(s, Q\right) \Longrightarrow \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right) \Longrightarrow \mathord{\text{IsKilledBy}}\left(\mathord{\text{Y.ρ}}, s, 0, Q\right)\right)
$$

**Lean declaration (line 41)**

```lean
def InClass := IsAdmissible Y.ρ (nearOne Γ ⊔ F) ∧ (∀ g u, jump Y.ρ g u ≠ 0 → u ∈ U g) ∧
  ∀ s Q, K s Q → IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 Q
```

## `InClass.isPotCrys`

**Lemma**

For any parameter of type $\mathord{\text{InClass}}\left(F, K, U, Y\right)$ $h$, $\mathord{\text{IsPotCrys}}\left(\mathord{\text{Y.ρ}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{InClass}}\left(F, K, U, Y\right), \\
\mathord{\text{IsPotCrys}}\left(\mathord{\text{Y.ρ}}\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma InClass.isPotCrys (h : InClass F K U Y) : IsPotCrys Y.ρ
```

## `GalLattice.tensor`

> The tensor product Y ⊗_O L of two lattices, with the diagonal action of Γ.

**Abbreviation**

define $\mathord{\text{GalLattice.tensor}}$ as $\mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{Y.ρ.tprod}}\left(\mathord{\text{L.ρ}}\right)\right)$.

$$
\mathord{\text{GalLattice.tensor}} = \mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{Y.ρ.tprod}}\left(\mathord{\text{L.ρ}}\right)\right)
$$

**Lean declaration (line 47)**

```lean
abbrev GalLattice.tensor := mk _ (Y.ρ.tprod L.ρ)
```

## `Pairing`

> A pairing of Y and L modulo p^m: an O-linear ψ: Y ⊗ L → O(1) with gψ − ψ = p^m c(g) for a
> crystalline cocycle c, and a Z_p-linear f: O → Z_p.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 51)**

```lean
structure Pairing where
  (m) (integralForm) (toZp : Dual ℤ_[p] O) (thirdClass : crysCocycles (Y.tensor L).tateDual.ρ)
  pow_smul_thirdClass g : p ^ m • thirdClass.1 g = ρ _ g integralForm - integralForm
```

## `Pairing.modPairing`

> The Z_p-bilinear pairing Y × L → Z_p/p^m sending (y, l) to f(ψ(y ⊗ l)) modulo p^m, for the
> form ψ and the functional f: O → Z_p of P.

**Definition**

define $\mathord{\text{Pairing.modPairing}}$ as $\mathord{\text{curry}}\left(\mathord{\text{P.integralForm}}\right).\mathord{\text{restrictScalars₁₂}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{ℤ\_}}\left[p\right]\right).\mathord{\text{compr₂}}\left(\left(\mathord{\text{Qₗ}} := \mathord{\text{QuotSpan}}\left(\left(p^{\mathord{\text{P.m}}} : \mathord{\text{ℤ\_}}\left[p\right]\right)\right)\right), \mathord{\text{mkQ}}\left(\mathord{\text{\_}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{P.toZp}}\right)\right)$.

$$
\mathord{\text{Pairing.modPairing}} = \mathord{\text{curry}}\left(\mathord{\text{P.integralForm}}\right).\mathord{\text{restrictScalars₁₂}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{ℤ\_}}\left[p\right]\right).\mathord{\text{compr₂}}\left(\left(\mathord{\text{Qₗ}} := \mathord{\text{QuotSpan}}\left(\left(p^{\mathord{\text{P.m}}} : \mathord{\text{ℤ\_}}\left[p\right]\right)\right)\right), \mathord{\text{mkQ}}\left(\mathord{\text{\_}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{P.toZp}}\right)\right)
$$

**Lean declaration (line 59)**

```lean
def Pairing.modPairing := ((curry P.integralForm).restrictScalars₁₂ ℤ_[p] ℤ_[p]).compr₂ (Qₗ :=
  QuotSpan (p ^ P.m : ℤ_[p])) (mkQ _ ∘ₗ P.toZp)
```

## `Pairing.CupBounds`

> The cup product (g, h) ↦ b(a(g), g·c(h)), with b the `modPairing` of P and Z/p^m(1) ⊂ Q̄_p^×,
> is the coboundary of a continuous cochain Γ → Q̄_p^×.

**Definition of the proposition**

For any parameter of type $\Gamma \to \mathord{\text{\_}}$ $a$, $c$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available, $q \mapsto \mathord{\text{zmodPowToUnits}}\left(\mathord{\text{\_}}, \mathord{\text{P.modPairing}}\left(a\left(\mathord{\text{q.1}}\right), \mathord{\text{L.ρ}}\left(\mathord{\text{q.1}}, c\left(\mathord{\text{q.2}}\right)\right)\right)\right)$ belongs to $\mathord{\text{B2}}\left(\mathord{\text{unitsRep.comp}}\left(\mathord{\text{toGp}}\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(\Gamma\right)\right],\; a, c : \Gamma \to \mathord{\text{\_}}, \\
\left(q \mapsto \mathord{\text{zmodPowToUnits}}\left(\mathord{\text{\_}}, \mathord{\text{P.modPairing}}\left(a\left(\mathord{\text{q.1}}\right), \mathord{\text{L.ρ}}\left(\mathord{\text{q.1}}, c\left(\mathord{\text{q.2}}\right)\right)\right)\right)\right) \in \mathord{\text{B2}}\left(\mathord{\text{unitsRep.comp}}\left(\mathord{\text{toGp}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
def Pairing.CupBounds [TopologicalSpace Γ] (a c : Γ → _) :=
  (fun q ↦ zmodPowToUnits _ (P.modPairing (a q.1) (L.ρ q.1 (c q.2)))) ∈ B2 (unitsRep.comp toGp)
```

## `cupOrthogonal`

> The O-module L^{⊥𝒬} of functions c: Γ → L whose cup product with every a in Z_f(Y) bounds
> (`Lift.Pairing.CupBounds`), for all Y in 𝒬, m and pairings `Lift.Pairing` of Y and L.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 72)**

```lean
def cupOrthogonal [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) L :=
  Submodule.mk ⟨⟨{c | ∀ Y (P : Pairing Y L), 𝒬 Y → ∀ a ∈ crysCocycles Y.ρ,
  P.CupBounds a c}, by simp_all [← Pi.add_def, add_mem]⟩, by simp [← Pi.zero_def]⟩ fun (o : O) ↦
  (fun _ ↦ by simpa [Pairing.modPairing] using · · · · _ ∘ smul_mem _ o)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Free}}\left(\mathord{\text{ℤ\_}}\left[p\right], L\right)$.

$$
\mathord{\text{Free}}\left(\mathord{\text{ℤ\_}}\left[p\right], L\right)
$$

**Lean declaration (line 77)**

```lean
instance : Free ℤ_[p] L
```

## `Pairing.thirdPairing`

> The O-valued pairing ((λ, o), t) ↦ (p^m λ + oψ)(t) of Y ⊗ L with the extension of O by (Y ⊗
> L)^∨(1) along the cocycle c of P.

**Definition**

define $\mathord{\text{Pairing.thirdPairing}}$ as $\mathord{\text{LinearMap.coprod}}\left(p^{\mathord{\text{P.m}}} \cdot \mathord{\text{.id}}, \mathord{\text{.toSpanSingleton}}\left(O, \mathord{\text{\_}}, \mathord{\text{P.integralForm}}\right)\right)$.

$$
\mathord{\text{Pairing.thirdPairing}} = \mathord{\text{LinearMap.coprod}}\left(p^{\mathord{\text{P.m}}} \cdot \mathord{\text{.id}}, \mathord{\text{.toSpanSingleton}}\left(O, \mathord{\text{\_}}, \mathord{\text{P.integralForm}}\right)\right)
$$

**Lean declaration (line 81)**

```lean
def Pairing.thirdPairing := LinearMap.coprod (p ^ P.m • .id) (.toSpanSingleton O _ P.integralForm)
```

## `Pairing.thirdPairing_equivariant`

> The O-valued pairing β of Y ⊗ L with the extension of O by (Y ⊗ L)^∨(1) attached to P is
> equivariant into the Tate twist: β(gx, gt) = χ(j(g))·β(x, t) for g in Γ, with χ the
> cyclotomic character.

**Lemma**

For any parameter $g$, $x$, $t$, $\mathord{\text{P.thirdPairing}}\left(\mathord{\text{extensionRep}}\left(\mathord{\text{.toSpanSingleton}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{P.thirdClass}}\right), g, x\right), \rho\left(\mathord{\text{\_}}, g, t\right)\right)$ equals $\chi\left(g\right) \cdot \mathord{\text{P.thirdPairing}}\left(x, t\right)$.

$$
\begin{gathered}
\forall\, g, x, t, \\
\mathord{\text{P.thirdPairing}}\left(\mathord{\text{extensionRep}}\left(\mathord{\text{.toSpanSingleton}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{P.thirdClass}}\right), g, x\right), \rho\left(\mathord{\text{\_}}, g, t\right)\right) = \chi\left(g\right) \cdot \mathord{\text{P.thirdPairing}}\left(x, t\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma Pairing.thirdPairing_equivariant g x t : P.thirdPairing (extensionRep (.toSpanSingleton _ _
  P.thirdClass) g x) (ρ _ g t) = χ g • P.thirdPairing x t
```

## `Pairing.modPairing_rho`

**Lemma**

For any parameter $g$, $y$, $l$, $\mathord{\text{P.modPairing}}\left(\mathord{\text{Y.ρ}}\left(g, y\right), \mathord{\text{L.ρ}}\left(g, l\right)\right)$ equals $\chi\left(g\right) \cdot \mathord{\text{P.modPairing}}\left(y, l\right)$.

$$
\begin{gathered}
\forall\, g, y, l, \\
\mathord{\text{P.modPairing}}\left(\mathord{\text{Y.ρ}}\left(g, y\right), \mathord{\text{L.ρ}}\left(g, l\right)\right) = \chi\left(g\right) \cdot \mathord{\text{P.modPairing}}\left(y, l\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma Pairing.modPairing_rho g y l : P.modPairing (Y.ρ g y) (L.ρ g l) =
  χ g • P.modPairing y l
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], L\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], L\right)
$$

**Lean declaration (line 97)**

```lean
instance : Module.Finite ℤ_[p] L
```

## Lean context

```lean
noncomputable section

namespace Lift

variable {p} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

open Module Submodule GalLattice TensorProduct Polynomial AdjoinRoot

attribute [instance] GalLattice.addCommGroup moduleO moduleZp GalLattice.isScalarTower free
  module_finite

variable {O Γ} [OverGp Γ p] (F) (K : Γ → _ → Prop) (U : _ → Finset ℤ) (Y L : GalLattice O Γ)

variable {Y L} (P : Pairing Y L) [Free ℤ_[p] O]

attribute [-simp] nsmul_eq_mul

attribute [local simp] Pairing.CupBounds extensionRep Units.smul_def

variable [Module.Finite ℤ_[p] O] [IsDomain O] {F K U K' U'} (h : InClass F K U Y) (h' :
  InClass F K' U' L)
```
