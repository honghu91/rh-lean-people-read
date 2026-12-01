# Mathematical notes on `CupProduct.lean`

Source file `src/Lib/ClassField/GaloisCohomology/CupProduct.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
> quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles (known
> result; see Lib.ClassField.LocalDuality.CrystallineDuality).
> 
> This file: Cup product on cocycles, Cartier dual module, annihilators and their orders.

## `unitsModule`

> The multiplicative group Ω^×, written additively, as a discrete module with its continuous
> action of Γ.

**Abbreviation**

Given an instance of $\mathord{\text{IsProGalois}}\left(\Gamma, K, \Omega\right)$ is available, define $\mathord{\text{unitsModule}}$ as $\mathord{\text{of}}\left(\mathord{@}\mathord{\text{unitsRep}}\left(\Gamma\,\ldots\right), \left(\mathord{\text{continuous\_prod\_of\_discrete\_right.2}}\left(x \mapsto \left(\mathord{\text{isLocallyConstant\_smul}}\left(\mathord{\text{\_}}\right).\mathord{\text{desc}}\left(\left(\mathord{\text{unitsRep}}\left(\mathord{\cdot}, x\right)\right), \mathord{\text{\_}}, \mathord{\text{Units.val\_injective}}\right)\right).\mathord{\text{continuous}}\right)\right)\right)$.

$$
\mathord{\text{unitsModule}} = \mathord{\text{of}}\left(\mathord{@}\mathord{\text{unitsRep}}\left(\Gamma\,\ldots\right), \left(\mathord{\text{continuous\_prod\_of\_discrete\_right.2}}\left(x \mapsto \left(\mathord{\text{isLocallyConstant\_smul}}\left(\mathord{\text{\_}}\right).\mathord{\text{desc}}\left(\left(\mathord{\text{unitsRep}}\left(\mathord{\cdot}, x\right)\right), \mathord{\text{\_}}, \mathord{\text{Units.val\_injective}}\right)\right).\mathord{\text{continuous}}\right)\right)\right)
$$

**Lean declaration (line 21)**

```lean
abbrev unitsModule [IsProGalois Γ K Ω] := of (@unitsRep Γ ..) (continuous_prod_of_discrete_right.2
  fun x ↦ ((isLocallyConstant_smul _).desc (unitsRep · x) _ Units.val_injective).continuous)
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{Finite}}\left(A\right)$ is available, provide an instance of $\mathord{\text{Finite}}\left(A \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)$.

$$
\mathord{\text{Finite}}\left(A \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\Omega\right)\right)
$$

**Lean declaration (line 24)**

```lean
instance [Finite A] : Finite (A →+ DiscreteUnits Ω)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{DivisibleBy}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right), \mathbb{Z}\right)$.

$$
\mathord{\text{DivisibleBy}}\left(\mathord{\text{DiscreteUnits}}\left(\Omega\right), \mathbb{Z}\right)
$$

**Lean declaration (line 26)**

```lean
instance : DivisibleBy (DiscreteUnits Ω) ℤ
```

## `pairingAnnihilator`

> For a biadditive pairing b : A × B → C and a subgroup L of A, the subgroup of y in B with
> b(x, y) = 0 for all x in L.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 34)**

```lean
def pairingAnnihilator L :=
  (b.comp (AddSubgroup.subtype L)).flip.ker.copy {y | ∀ x ∈ L, b x y = 0} (by aesop)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{TopologicalSpace}}\left(A \mathbin{\text{→+}} B\right)$.

$$
\mathord{\text{TopologicalSpace}}\left(A \mathbin{\text{→+}} B\right)
$$

**Lean declaration (line 37)**

```lean
instance : TopologicalSpace (A →+ B)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(A \mathbin{\text{→+}} B\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(A \mathbin{\text{→+}} B\right)
$$

**Lean declaration (line 39)**

```lean
instance : DiscreteTopology (A →+ B)
```

## `card_pairingAnnihilator_mul_card`

> Let b : A × B → C be biadditive with C isomorphic to ℚ/ℤ. For a subgroup L of A with
> annihilator L^⊥ in B, #L^⊥·#L = #B·#(L ∩ left kernel of b), infinite orders being read as 0.

This declaration is shown in the original Lean. Unsupported symbol ↥.

**Lean declaration (line 43)**

```lean
lemma card_pairingAnnihilator_mul_card (e : QZ ≃+ C) L : .card (pairingAnnihilator b L) * .card L =
  .card B * Nat.card ↥(b.ker ⊓ L) := let β := b.comp L.subtype
  by erw [pairingAnnihilator, β.flip.ker.copy_eq, ← addSubgroupOf_map_subtype, card_subtype _ β.ker]
     grind [show β.flip.ker.index = β.ker.index by apply dvd_antisymm <;> exact (by_cases (⟨0, ·⟩)
       fun h ↦ (index_dvd_of_le (by simp)).trans (@card_hom_QZ _ _ (finite_of_card_ne_zero h) ▸
       card_dvd_of_injective _ (kerLift_injective ((kerLift _).flip.compr₂ e.symm)))),
       card_mul_index]
```

## `cupProduct`

> The cup product Z¹(M) × Z¹(N) → H²(W) of an equivariant pairing b : M × N → W: the class of
> (g, h) ↦ b(x(g), g y(h)).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 58)**

```lean
def cupProduct : Z1 M.ρ →+ Z1 N.ρ →+ W.H2 := (mk' (fun x ↦ mk' (fun y ↦ (⟨fun p ↦ b (x.1 p.1)
    (N.ρ p.1 (y.1 p.2)), y.2.rec fun _ _ ↦ x.2.imp (by fun_prop) (by aesop)⟩ : Z2 W.ρ)) (by simp))
    (by simp)).compr₂ (mk' _)
```

## `cupProduct_flip`

> The cup product of 1-cocycles is anticommutative: y ∪ x for the flipped pairing equals −(x ∪
> y) in H²(W).

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 66)**

```lean
lemma cupProduct_flip : ∀ x y, cupProduct _ _ _ b.flip (swap <| e ·) y x = -cupProduct W M N b e x y
  | ⟨x, _, _⟩, ⟨y, _, _⟩ => eq_iff_sub_mem.2 ⟨fun g ↦ -b (x g) (y g), by fun_prop, by
    simp_all; intros; abel⟩
```

## `DiscreteModule.cartierDual`

> For finite M, the dual M^* = Hom(M, Ω^×): the discrete Γ-module over ℤ of additive maps from
> M to Ω^× (written additively), with (gf)(m) = g f(g⁻¹m).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 76)**

```lean
abbrev DiscreteModule.cartierDual [Finite M] := let W := unitsModule Γ; of ⟨⟨fun g ↦ toIntLinearMap
    (mk' (comp (W.ρ g) <| comp · (M.ρ g⁻¹) : _ → M →+ W) (by simp)), by simp⟩, by simp⟩ (.congr (by
                     simp; fun_prop) (leftInverse_invFun coe_injective ∘' _))
```

## `DiscreteModule.evalCup`

> For finite M with dual M^* = Hom(M, Ω^×), the cup product Z¹(M^*) × Z¹(M) → H²(Γ, Ω^×) for
> the evaluation pairing (f, m) ↦ f(m).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 82)**

```lean
abbrev DiscreteModule.evalCup [Finite M] := cupProduct _ M.cartierDual M (.id _) (by simp)
```

## `DiscreteModule.Hom.cartierDualMap`

> The dual of an equivariant map u : M → N of finite modules: the equivariant map Hom(N, Ω^×)
> → Hom(M, Ω^×) sending f to f ∘ u.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 88)**

```lean
abbrev DiscreteModule.Hom.cartierDualMap (u : M.Hom N) : N.cartierDual.Hom M.cartierDual :=
  ⟨(compHom' u).toIntLinearMap, by simp [u.isIntertwining]⟩
```

## Lean context

```lean
noncomputable section

open Function AddSubgroup QuotientAddGroup AddMonoidHom DFunLike Nat DiscreteModule

variable {R R' S} (Γ) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable {Γ} (b : A →+ B →+ C)

attribute [local simp] ext_iff LE.le forall_mk funext_iff continuous_prod_of_discrete_right

section

variable (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N :
  DiscreteModule R' Γ) (b : M →+ N →+ W) (e : ∀ g x y, b (M.ρ g x) (N.ρ g y) = W.ρ g (b x y))

variable {W M N}

end

variable [IsProGalois Γ K Ω] (M : DiscreteModule R Γ)

variable {M} {N : DiscreteModule R Γ} [Finite M] [Finite N]
```
