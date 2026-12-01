# Mathematical notes on `CupProductBound.lean`

Source file `src/New/Lift/CupProductBound.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).
> 
> This file: a cup product of crystalline cocycles is a coboundary if they have lifts to
> W(C^♭)-coefficients whose Galois and Frobenius differences pair into W(𝔪^♭).

## `KummerChart.PairingSide`

> One side of a pairing: a lattice datum Y (`Lift.KummerChart.JumpLattice`) with 0 in every jump
> set U_i, a lattice C, and an O-linear map α: C → Z_f(Y), the crystalline cocycles.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 17)**

```lean
structure KummerChart.PairingSide (O : Coeffs) extends kerLattice :
  JumpLattice O where (C : GalLattice O Γ) (α : C →ₗ[O] crysCocycles ρ) zero_mem i : 0 ∈ U i
```

## `KummerChart.PairingSide.extLattice`

> For a side S, the lattice datum formed by the extension of the trivial lattice C by Y given
> by the cocycles of S, with ζ and the jump sets of S.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 24)**

```lean
abbrev KummerChart.PairingSide.extLattice := JumpLattice.mk ⟨_,
  extensionRep S.α⟩ S.U _ ⟨isAdmissible_extensionRep _ S.inClass.1, fun _ _ n ↦ by
  simpa [or_iff_not_imp_left] using S.inClass.2.1 _ _ ∘ ne_bot_of_le_ne_bot n ∘ jump_extension_le
    _, nofun⟩ (insert_subset (S.zero_mem _) <| S.embJumps_subset ·)
```

## `KummerChart.PairingSide.trivLattice`

> For a side S, the lattice datum formed by C with trivial action of Γ, with ζ and jump set
> {0} at every letter.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 31)**

```lean
abbrev KummerChart.PairingSide.trivLattice : JumpLattice O :=
  ⟨⟨S.C, 1⟩, fun _ ↦ {0}, _, .of_cyclotomic_pow 0, by simp⟩
```

## `KummerChart.PairingSide.projTriv`

> The projection from the extension of C by Y onto the trivial lattice C, as an equivariant
> map of lattice data.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 36)**

```lean
abbrev KummerChart.PairingSide.projTriv : S.extLattice.Hom S.trivLattice := ⟨.snd .., by tauto⟩
```

## `KummerChart.PairingSide.wittFst`

> For a side S with extension Ỹ = Y ⊕ C, the W(C^♭)-linear map W(C^♭) ⊗ Ỹ → W(C^♭) ⊗ Y induced
> by the projection to the first summand.

**Abbreviation**

define $\mathord{\text{KummerChart.PairingSide.wittFst}}$ as $\mathord{\text{S.extLattice.wittMap}}\left(\mathord{\text{S.kerLattice}}, \mathord{\text{.fst}}\,\ldots\right)$.

$$
\mathord{\text{KummerChart.PairingSide.wittFst}} = \mathord{\text{S.extLattice.wittMap}}\left(\mathord{\text{S.kerLattice}}, \mathord{\text{.fst}}\,\ldots\right)
$$

**Lean declaration (line 40)**

```lean
abbrev KummerChart.PairingSide.wittFst := S.extLattice.wittMap S.kerLattice (.fst ..)
```

## `KummerChart.PairingSide.tensorLattice`

> For two sides S, S', the lattice datum Y ⊗_O Y' with the element ζ and, at each letter i,
> the sumset U(i) + U'(i) of their integer sets.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 44)**

```lean
abbrev KummerChart.PairingSide.tensorLattice := JumpLattice.mk _ (fun i ↦ (S.U i).image₂ (· + ·)
  (S'.U i)) _ (S.inClass.tensor S'.inClass) (by grw [S.embJumps_subset ·, S'.embJumps_subset ‹_›])
```

## `Pairing.thirdSide`

> The side defined by a pairing P of Y and L: the lattice (Y ⊗ L)^∨(1), C = O with trivial
> action, α(o) = o·c for the cocycle c of P, and jump sets holding 0 and the −u − u' − 1.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 51)**

```lean
abbrev Pairing.thirdSide : PairingSide O := let T := S.tensorLattice S'; ⟨⟨_, fun i ↦
    insert 0 ((T.U i).image (-· - 1)), _, T.inClass.dual, (by grind [T.embJumps_subset ·])⟩, ⟨O, 1⟩,
    .toSpanSingleton _ _ P.thirdClass, by simp⟩
```

## `Pairing.wittPairing`

> The W(C^♭)-bilinear extension of the pairing Y×L→Z/p^m(1) to a pairing of W(C^♭)⊗Y and
> W(C^♭)⊗L with values in W(C^♭)⊗Z/p^m(1).

**Abbreviation**

define $\mathord{\text{Pairing.wittPairing}}$ as $\left(\mathord{\text{DiagTensor.pair}}\left(\mathord{\text{P.modPairing}}\right) : \mathord{\text{S.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{\_}}}} \mathord{\text{S'.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{\_}}}} \mathord{\text{DiagTensor}}\left(\mathord{\text{.of}}\left(\mathord{\text{charRep}}\left(\mathord{\text{\_}}, \chi\right)\right)\right)\right)$.

$$
\mathord{\text{Pairing.wittPairing}} = \left(\mathord{\text{DiagTensor.pair}}\left(\mathord{\text{P.modPairing}}\right) : \mathord{\text{S.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{\_}}}} \mathord{\text{S'.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{\_}}}} \mathord{\text{DiagTensor}}\left(\mathord{\text{.of}}\left(\mathord{\text{charRep}}\left(\mathord{\text{\_}}, \chi\right)\right)\right)\right)
$$

**Lean declaration (line 57)**

```lean
abbrev Pairing.wittPairing :=
  (DiagTensor.pair P.modPairing : S.Ambient →ₗ[_] S'.Ambient →ₗ[_] DiagTensor (.of (charRep _ χ)))
```

## `Pairing.IsSafe`

> The pair (w, y) is safe: p^e times the pairing of the components of w, y in W(C^♭) ⊗ Y,
> W(C^♭) ⊗ L lies in the image of W(𝔪^♭).

**Definition of the proposition**

For any parameter $e$, $w$, $y$, $p^{e} \cdot \mathord{\text{P.wittPairing}}\left(\mathord{\text{S.wittFst}}\left(w\right), \mathord{\text{S'.wittFst}}\left(y\right)\right)$ belongs to $\mathord{\text{smallPart}}\left(\mathord{\text{\_}}\right)$.

$$
\begin{gathered}
\forall\, e, w, y, \\
p^{e} \cdot \mathord{\text{P.wittPairing}}\left(\mathord{\text{S.wittFst}}\left(w\right), \mathord{\text{S'.wittFst}}\left(y\right)\right) \in \mathord{\text{smallPart}}\left(\mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
def Pairing.IsSafe e w y := p ^ e • P.wittPairing (S.wittFst w) (S'.wittFst y) ∈ smallPart _
```

## `Pairing.ScaledCupBounds`

> The cup product under P of α(c) and p^e α'(c') is a continuous coboundary
> (`Lift.Pairing.CupBounds`) for every topology on Γ making j = `Γ.overGp.toGp` an open embedding.

**Definition**

Given parameter $e$, $c$, $c'$, define $\mathord{\text{Pairing.ScaledCupBounds}}\left(e, c, c'\right)$ as $\forall\, \mathord{\text{\_}} : \mathord{\text{TopologicalSpace}}\left(\Gamma\right),\quad \mathord{\text{IsOpenEmbedding}}\left(\mathord{\text{Γ.overGp.toGp}}\right) \Longrightarrow \mathord{\text{P.CupBounds}}\left(\mathord{\text{S.α}}\left(c\right), p^{e} \cdot \mathord{\text{S'.α}}\left(c'\right)\right)$.

$$
\mathord{\text{Pairing.ScaledCupBounds}}\left(e, c, c'\right) = \forall\, \mathord{\text{\_}} : \mathord{\text{TopologicalSpace}}\left(\Gamma\right),\quad \mathord{\text{IsOpenEmbedding}}\left(\mathord{\text{Γ.overGp.toGp}}\right) \Longrightarrow \mathord{\text{P.CupBounds}}\left(\mathord{\text{S.α}}\left(c\right), p^{e} \cdot \mathord{\text{S'.α}}\left(c'\right)\right)
$$

**Lean declaration (line 66)**

```lean
def Pairing.ScaledCupBounds e c c' := ∀ ⦃_ : TopologicalSpace Γ⦄, IsOpenEmbedding Γ.overGp.toGp →
  P.CupBounds (S.α c) (p ^ e • S'.α c')
```

## `wittFst_smul`

**Lemma**

For any parameter $x$, $\mathord{\text{S.wittFst}}\left(n \cdot x\right)$ equals $n \cdot \mathord{\text{S.wittFst}}\left(x\right) + \mathord{\text{S.trivLattice.wittMap}}\left(\mathord{\text{S.kerLattice}}, \mathord{\text{.fst}}\,\ldots \circ \mathord{\text{ₗ}}\left(\mathord{\text{extensionRep}}, \mathord{\text{S.α}}, \mathord{\text{snd}}\left(n\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.inr}}\,\ldots\right), n \cdot \mathord{\text{S.projTriv.wittMap}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{S.wittFst}}\left(n \cdot x\right) = n \cdot \mathord{\text{S.wittFst}}\left(x\right) + \mathord{\text{S.trivLattice.wittMap}}\left(\mathord{\text{S.kerLattice}}, \mathord{\text{.fst}}\,\ldots \circ \mathord{\text{ₗ}}\left(\mathord{\text{extensionRep}}, \mathord{\text{S.α}}, \mathord{\text{snd}}\left(n\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.inr}}\,\ldots\right), n \cdot \mathord{\text{S.projTriv.wittMap}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma wittFst_smul : ∀ x, S.wittFst (n • x) =
  n • S.wittFst x + S.trivLattice.wittMap S.kerLattice (.fst .. ∘ₗ extensionRep S.α (snd n) ∘ₗ
  .inr ..) (n • S.projTriv.wittMap x)
```

## `Pairing.smul_wittPairing`

**Lemma**

For any parameter $x$, $y$, $n \cdot \mathord{\text{P.wittPairing}}\left(x, y\right)$ equals $\mathord{\text{P.wittPairing}}\left(n \cdot x, n \cdot y\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
n \cdot \mathord{\text{P.wittPairing}}\left(x, y\right) = \mathord{\text{P.wittPairing}}\left(n \cdot x, n \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma Pairing.smul_wittPairing x y : n • P.wittPairing x y = P.wittPairing (n • x) (n • y)
```

## `Pairing.ScaledCupBounds.of_isSafe`

> Let e₁ + e₂ + e₃ ≤ e, let x, w lie over p^{e₁}c and x' over p^{e₂}c'. If ((g−1)x, g(h−1)x'),
> (w−x, (g−1)x'), ((g−1)w, g(φ−1)x'), (φx−w, (g−1)φx') satisfy `Lift.Pairing.IsSafe` e₃ for all g,
> h in Γ', then `Lift.Pairing.ScaledCupBounds` holds for e, c, c'.

**Lemma**

For any parameter $\mathord{\text{e₁}}$, $\mathord{\text{e₂}}$, $\mathord{\text{e₃}}$, $c$, $c'$, parameter $x$, $w$, $x'$, assuming $\mathord{\text{e₁}} + \mathord{\text{e₂}} + \mathord{\text{e₃}}$ is less than or equal to $e$ (denoted by $\mathord{\text{he}}$) and $\mathord{\text{S.projTriv.wittMap}}\left(x\right)$ equals $p^{\mathord{\text{e₁}}} \cdot \mathord{\text{.mk}}\left(1, c\right)$ (denoted by $\mathord{\text{hx}}$) and $\mathord{\text{S.projTriv.wittMap}}\left(w\right)$ equals $p^{\mathord{\text{e₁}}} \cdot \mathord{\text{.mk}}\left(1, c\right)$ (denoted by $\mathord{\text{hw}}$) and $\mathord{\text{S'.projTriv.wittMap}}\left(x'\right)$ equals $p^{\mathord{\text{e₂}}} \cdot \mathord{\text{.mk}}\left(1, c'\right)$ (denoted by $\mathord{\text{hx'}}$) and For any parameter of type $\mathord{\text{k.galMonoid}}$ $g$, (For any parameter of type $\mathord{\text{k.galMonoid}}$ $h$, $\mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, g \cdot x - x, g \cdot \left(h \cdot x' - x'\right)\right)$ holds) and ($\mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, w - x, g \cdot x' - x'\right)$ holds and ($\mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, g \cdot w - w, g \cdot \left(\varphi \cdot x' - x'\right)\right)$ holds and $\mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, \varphi \cdot x - w, g \cdot \varphi \cdot x' - \varphi \cdot x'\right)$ holds)) (denoted by $H$), $\mathord{\text{P.ScaledCupBounds}}\left(e, c, c'\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{e₁}}, \mathord{\text{e₂}}, \mathord{\text{e₃}}, c, c',\; x, w, x',\; \mathord{\text{he}} : \mathord{\text{e₁}} + \mathord{\text{e₂}} + \mathord{\text{e₃}} \le e,\; \mathord{\text{hx}} : \mathord{\text{S.projTriv.wittMap}}\left(x\right) = p^{\mathord{\text{e₁}}} \cdot \mathord{\text{.mk}}\left(1, c\right),\; \mathord{\text{hw}} : \mathord{\text{S.projTriv.wittMap}}\left(w\right) = p^{\mathord{\text{e₁}}} \cdot \mathord{\text{.mk}}\left(1, c\right),\; \mathord{\text{hx'}} : \mathord{\text{S'.projTriv.wittMap}}\left(x'\right) = p^{\mathord{\text{e₂}}} \cdot \mathord{\text{.mk}}\left(1, c'\right),\; H : \forall\, g : \mathord{\text{k.galMonoid}},\quad \left(\forall\, h : \mathord{\text{k.galMonoid}},\quad \mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, g \cdot x - x, g \cdot \left(h \cdot x' - x'\right)\right)\right) \land \mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, w - x, g \cdot x' - x'\right) \land \mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, g \cdot w - w, g \cdot \left(\varphi \cdot x' - x'\right)\right) \land \mathord{\text{P.IsSafe}}\left(\mathord{\text{e₃}}, \varphi \cdot x - w, g \cdot \varphi \cdot x' - \varphi \cdot x'\right), \\
\mathord{\text{P.ScaledCupBounds}}\left(e, c, c'\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma Pairing.ScaledCupBounds.of_isSafe {e₁ e₂ e₃ c c'} x w x' (he : e₁ + e₂ + e₃ ≤ e) (hx :
  S.projTriv.wittMap x = p ^ e₁ • .mk 1 c) (hw : S.projTriv.wittMap w = p ^ e₁ • .mk 1 c) (hx' :
  S'.projTriv.wittMap x' = p ^ e₂ • .mk 1 c') (H : ∀ g : k.galMonoid, (∀ h :
  k.galMonoid, P.IsSafe e₃ (g • x - x) (g • (h • x' - x'))) ∧ P.IsSafe e₃ (w - x) (g • x' - x') ∧
  P.IsSafe e₃ (g • w - w) (g • (φ • x' - x')) ∧ P.IsSafe e₃ (φ • x - w) (g • φ • x' - φ • x')) :
  P.ScaledCupBounds e c c'
```

## Lean context

```lean
noncomputable section

namespace Lift

open KummerChart Topology crysCocycles FrobGroup Submodule IsLocallyConstant Finset

variable {p} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] {O}

variable {k} (S S' : PairingSide O)

variable {S S' e} (P : Pairing S.toGalLattice S'.toGalLattice) (n : FrobGroup Γ)

attribute [local simp] smul_sub smul_smul MonoidHom.map_one Pairing.smul_wittPairing wittFst_smul
  extensionRep

attribute [-simp] _root_.map_smul LinearMap.map_smul_of_tower map_one nsmul_eq_mul
```
