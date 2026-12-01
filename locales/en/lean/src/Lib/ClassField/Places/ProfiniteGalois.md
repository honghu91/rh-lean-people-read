# Mathematical notes on `ProfiniteGalois.lean`

Source file `src/Lib/ClassField/Places/ProfiniteGalois.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Infinite Galois theory for an abstract profinite group: fixed fields, restriction,
> continuity.

## `Instance 1`

**Typeclass instance**

Given type $K$, $K$ is a field, an instance of $\mathord{\text{CharZero}}\left(K\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available, provide an instance of $\mathord{\text{IsAlgClosure}}\left(K, \Omega\right)$.

$$
\mathord{\text{IsAlgClosure}}\left(K, \Omega\right)
$$

**Lean declaration (line 13)**

```lean
instance {K : Type*} [Field K] [CharZero K] [Algebra K Ω] : IsAlgClosure K Ω
```

## `Ω.fieldEmb`

> A chosen embedding of the number field K into Ω.

**Definition**

Given parameter $K$, $K$ is a field, an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available, define $\mathord{\text{Ω.fieldEmb}}\left(K\right)$ as $\mathord{\text{Classical.ofNonempty}}$ with values of type $K \mathbin{\text{→+*}} \Omega$.

$$
\mathord{\text{Ω.fieldEmb}}\left(K\right) = \mathord{\text{Classical.ofNonempty}}
$$

**Lean declaration (line 17)**

```lean
noncomputable def Ω.fieldEmb K [Field K] [NumberField K] : K →+* Ω := Classical.ofNonempty
```

## `Instance 2`

**Typeclass instance**

Given parameter of type $\mathord{\text{OpenSubgroup}}\left(\Gamma\right)$ $U$, provide an instance of $\mathord{\text{Fact}}\left(\mathord{@}\mathord{\text{IsOpen}}\left(\Gamma, \mathord{\text{\_}}, \mathord{\text{U.1}}\right)\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{@}\mathord{\text{IsOpen}}\left(\Gamma, \mathord{\text{\_}}, \mathord{\text{U.1}}\right)\right)
$$

**Lean declaration (line 25)**

```lean
instance (U : OpenSubgroup Γ) : Fact (@IsOpen Γ _ U.1)
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{IsGalois}}\left(K, \Omega\right)$ is available, provide an instance of $\mathord{\text{IsProGalois}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}, K, \Omega\right)$.

$$
\mathord{\text{IsProGalois}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}, K, \Omega\right)
$$

**Lean declaration (line 27)**

```lean
instance [IsGalois K Ω] : IsProGalois Gal(Ω/K) K Ω
```

## `Instance 4`

**Typeclass instance**

Given an instance of $\mathord{\text{ContinuousMul}}\left(\Gamma\right)$ is available, provide an instance of $\mathord{@}\mathord{\text{IsClosed}}\left(\Gamma, \mathord{\text{\_}}, U\right)$.

$$
\mathord{@}\mathord{\text{IsClosed}}\left(\Gamma, \mathord{\text{\_}}, U\right)
$$

**Lean declaration (line 29)**

```lean
instance [ContinuousMul Γ] : @IsClosed Γ _ U
```

## `Instance 5`

**Typeclass instance**

Given an instance of $\mathord{\text{CompactSpace}}\left(\Gamma\right)$ is available, provide an instance of $\mathord{\text{CompactSpace}}\left(H\right)$.

$$
\mathord{\text{CompactSpace}}\left(H\right)
$$

**Lean declaration (line 31)**

```lean
instance [CompactSpace Γ] : CompactSpace H
```

## `Instance 6`

> A closed subgroup is the Galois group over its fixed field.

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsProGalois}}\left(H, \mathord{\text{fixedFieldOf}}\left(H\right), \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{inferInstance}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)$.

$$
\mathord{@}\mathord{\text{IsProGalois}}\left(H, \mathord{\text{fixedFieldOf}}\left(H\right), \Omega, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{inferInstance}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 39)**

```lean
instance : @IsProGalois H (fixedFieldOf H) Ω _ _ _ inferInstance _ _
```

## `isLocallyConstant_smul`

**Lemma**

For any parameter $x$, $\mathord{\text{IsLocallyConstant}}\left(\left(\left(\mathord{\cdot} \cdot x : \Gamma \to \Omega\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{IsLocallyConstant}}\left(\left(\left(\mathord{\cdot} \cdot x : \Gamma \to \Omega\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma isLocallyConstant_smul x : IsLocallyConstant (· • x : Γ → Ω)
```

## `isClosed_setOf_smul`

> For x in Ω and any property P, the set of g in Γ such that gx has P is closed.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 47)**

```lean
lemma isClosed_setOf_smul x (P : Ω → _) : IsClosed {g : Γ | P (g • x)} :=
  ⟨isLocallyConstant_smul x Pᶜ⟩
```

## `continuous_of_equivariant_emb`

> Let Γ = Gal(Ω/K), Γ' = Gal(Ω'/L) and j : Ω → Ω' be a field embedding. Every map φ : Γ' → Γ
> with j(φ(g)x) = g·j(x) for all g, x is continuous.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 55)**

```lean
lemma continuous_of_equivariant_emb [IsProGalois Γ' L Ω'] {φ : Γ' → Γ} (e : ∀ g x, j (φ g • x) =
  g • j x := by tauto) : Continuous φ := let : UniformSpace Ω := ⊥
  ((continuous_pi (isLocallyConstant_smul · |>.continuous)).isClosedEmbedding
    fun _ _ ↦ G.faithful.1 ∘ congrFun).continuous_iff.2 (continuous_pi fun x ↦
    ((funext (e · x) ▸ isLocallyConstant_smul _).desc _ j j.injective).continuous)
```

## `toAlgAut_surjective`

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{toAlgAut}}\left(\Gamma, K, \Omega\right)\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{toAlgAut}}\left(\Gamma, K, \Omega\right)\right)
$$

**Lean declaration (line 63)**

```lean
lemma toAlgAut_surjective : Surjective (toAlgAut Γ K Ω)
```

## `DiscreteUnits.ofBase_bijective`

**Lemma**

$\mathord{\text{Bijective}}\left(\mathord{\text{ofBase}}\left(\Gamma, \Omega, \left(K := K\right)\right)\right)$ holds.

$$
\mathord{\text{Bijective}}\left(\mathord{\text{ofBase}}\left(\Gamma, \Omega, \left(K := K\right)\right)\right)
$$

**Lean declaration (line 67)**

```lean
lemma DiscreteUnits.ofBase_bijective : Bijective (ofBase Γ Ω (K := K))
```

## `exists_smul_emb_eq`

> Two embeddings j, j' of Ω in a field Ω' that agree on K differ by an element of Γ =
> Gal(Ω/K): j'(x) = j(gx) for some g and all x.

**Lemma**

For any parameter $j'$, assuming $\mathord{\text{j.comp}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right)$ equals $\mathord{\text{.comp}}\left(j', \mathord{\text{algebraMap}}\,\ldots\right)$ (denoted by $h$), There exists parameter of type $\Gamma$ $g$ such that For any parameter $x$, $j\left(g \cdot x\right)$ equals $j'\left(x\right)$.

$$
\begin{gathered}
\forall\, j',\; h : \mathord{\text{j.comp}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right) = \mathord{\text{.comp}}\left(j', \mathord{\text{algebraMap}}\,\ldots\right), \\
\exists\, g : \Gamma,\quad \forall\, x,\quad j\left(g \cdot x\right) = j'\left(x\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma exists_smul_emb_eq j' (h : j.comp (algebraMap K Ω) = .comp j' (algebraMap ..)) :
    ∃ g : Γ, ∀ x, j (g • x) = j' x
```

## `exists_galois_restrict`

> Let Γ = Gal(Ω/K), Γ' = Gal(Ω'/L), and j : Ω → Ω' a ring homomorphism such that Γ' fixes j(K)
> pointwise. Then there is a continuous homomorphism φ : Γ' → Γ with j(φ(g)x) = g·j(x) for all g,
> x.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 82)**

```lean
lemma exists_galois_restrict [IsProGalois Γ' L Ω'] (h : ∀ (g : Γ') (x : K), g • j x =
  j x := by aesop) : ∃ φ : Γ' →ₜ* Γ, ∀ g x, j (φ g • x) = g • j x := by
  choose f h using fun g ↦ exists_smul_emb_eq Γ j (.comp (toRingHom ..) j) (RingHom.ext (h g)).symm
  use ⟨.mk' f fun _ _ ↦ G.faithful.1 (by simp [← j.injective.eq_iff, h, mul_smul]),
    continuous_of_equivariant_emb j h⟩, h
```

## `isClosedEmbedding_galois_restrict`

> For K ⊂ L ⊂ Ω with Galois groups Γ and Γ', a homomorphism φ : Γ' → Γ compatible with the
> actions on Ω is a closed embedding onto the subgroup fixing L, of index [L:K] (both 0 if
> infinite).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 94)**

```lean
lemma isClosedEmbedding_galois_restrict (e : ∀ g (x : Ω), φ g • x = g • x := by tauto) :
  IsClosedEmbedding φ ∧ φ.range = fixingSubgroup Γ (.range (algebraMap L Ω)) ∧ φ.range.index =
  finrank K L := by refine ⟨(continuous_of_equivariant_emb 1 e).isClosedEmbedding fun _ _ _ ↦
  J.faithful.1 (by simp_all [← e]),
  (and_iff_left_of_imp (by rw [·, (toAlgHom K L Ω).equivFieldRange.toLinearEquiv.finrank_eq,
  finrank_eq_fixingSubgroup_index, ← index_comap_of_surjective _ (toAlgAut_surjective Γ)]; rfl)).2
  (le_antisymm ?_ fun g _ ↦ (exists_smul_emb_eq _ 1 (toRingHom _ Ω g) ?_).imp fun _ _ ↦
  G.faithful.1 ?_)⟩ <;> simp_all [LE.le, mem_fixingSubgroup_iff, ext_iff]
```

## `isOpenEmbedding_galois_restrict`

> For K ⊂ L ⊂ Ω with L/K finite and Galois groups Γ and Γ', a homomorphism Γ' → Γ compatible
> with the actions on Ω is an open embedding.

**Lemma**

assuming For any parameter $g$, parameter of type $\Omega$ $x$, $\varphi\left(g\right) \cdot x$ equals $g \cdot x$ (denoted by $e$) and an instance of $\mathord{\text{Module.Finite}}\left(K, L\right)$ is available, $\mathord{\text{IsOpenEmbedding}}\left(\varphi\right)$ holds.

$$
\begin{gathered}
\forall\, e : \forall\, g,\;x : \Omega,\quad \varphi\left(g\right) \cdot x = g \cdot x,\; \left[\mathord{\text{Module.Finite}}\left(K, L\right)\right], \\
\mathord{\text{IsOpenEmbedding}}\left(\varphi\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma isOpenEmbedding_galois_restrict (e : ∀ g (x : Ω), φ g • x = g • x) [Module.Finite K L] :
    IsOpenEmbedding φ
```

## `fixedFieldOf_fixingSubgroup`

**Lemma**

For any parameter $L$, $\mathord{\text{fixedFieldOf}}\left(\mathord{\text{fixingSubgroup}}\left(\Gamma, \mathord{\text{SetLike.coe}}\left(L\right)\right)\right)$ equals $L$.

$$
\begin{gathered}
\forall\, L, \\
\mathord{\text{fixedFieldOf}}\left(\mathord{\text{fixingSubgroup}}\left(\Gamma, \mathord{\text{SetLike.coe}}\left(L\right)\right)\right) = L
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma fixedFieldOf_fixingSubgroup L : fixedFieldOf (fixingSubgroup Γ (SetLike.coe L)) = L
```

## `eq_fixingSubgroup_of_isProGalois`

> Let Γ = Gal(Ω/K) and K ⊆ L ⊆ Ω. A subgroup V of Γ that acts as the Galois group of Ω/L is
> the subgroup fixing L pointwise, and its index is [L : K] (both read as 0 if infinite).

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(\Gamma\right)$ $V$, assuming an instance of $\mathord{\text{IsProGalois}}\left(V, L, \Omega\right)$ is available, $V$ equals $\mathord{\text{fixingSubgroup}}\left(\Gamma, \mathord{\text{.range}}\left(\mathord{\text{algebraMap}}\left(L, \Omega\right)\right)\right)$ and $\mathord{\text{V.index}}$ equals $\mathord{\text{finrank}}\left(K, L\right)$.

$$
\begin{gathered}
\forall\, V : \mathord{\text{Subgroup}}\left(\Gamma\right),\; \left[J : \mathord{\text{IsProGalois}}\left(V, L, \Omega\right)\right], \\
V = \mathord{\text{fixingSubgroup}}\left(\Gamma, \mathord{\text{.range}}\left(\mathord{\text{algebraMap}}\left(L, \Omega\right)\right)\right) \land \mathord{\text{V.index}} = \mathord{\text{finrank}}\left(K, L\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma eq_fixingSubgroup_of_isProGalois {V : Subgroup Γ} [J : IsProGalois V L Ω] : V =
  fixingSubgroup Γ (.range (algebraMap L Ω))
  ∧ V.index = finrank K L
```

## `fixingSubgroup_fixedFieldOf`

> Galois correspondence: a closed subgroup H of the Galois group Γ of Ω/K is the subgroup
> fixing the fixed field of H.

**Lemma**

$\mathord{\text{fixingSubgroup}}\left(\Gamma, \mathord{\text{SetLike.coe}}\left(\mathord{\text{fixedFieldOf}}\left(H\right)\right)\right)$ equals $H$.

$$
\mathord{\text{fixingSubgroup}}\left(\Gamma, \mathord{\text{SetLike.coe}}\left(\mathord{\text{fixedFieldOf}}\left(H\right)\right)\right) = H
$$

**Lean declaration (line 121)**

```lean
lemma fixingSubgroup_fixedFieldOf : fixingSubgroup Γ (SetLike.coe (fixedFieldOf H)) = H
```

## `finrank_fixedFieldOf`

**Lemma**

$\mathord{\text{finrank}}\left(K, \mathord{\text{fixedFieldOf}}\left(H\right)\right)$ equals $\mathord{\text{H.index}}$.

$$
\mathord{\text{finrank}}\left(K, \mathord{\text{fixedFieldOf}}\left(H\right)\right) = \mathord{\text{H.index}}
$$

**Lean declaration (line 124)**

```lean
lemma finrank_fixedFieldOf : finrank K (fixedFieldOf H) = H.index
```

## `finiteDimensional_fixedFieldOf`

**Typeclass instance**

provide an instance of $\mathord{\text{FiniteDimensional}}\left(K, \mathord{\text{fixedFieldOf}}\left(U\right)\right)$.

$$
\mathord{\text{FiniteDimensional}}\left(K, \mathord{\text{fixedFieldOf}}\left(U\right)\right)
$$

**Lean declaration (line 127)**

```lean
instance finiteDimensional_fixedFieldOf : FiniteDimensional K (fixedFieldOf U)
```

## `Instance 7`

**Typeclass instance**

Given an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available, provide an instance of $\mathord{\text{NumberField}}\left(\mathord{\text{fixedFieldOf}}\left(U\right)\right)$.

$$
\mathord{\text{NumberField}}\left(\mathord{\text{fixedFieldOf}}\left(U\right)\right)
$$

**Lean declaration (line 130)**

```lean
instance [NumberField K] : NumberField (fixedFieldOf U)
```

## Lean context

```lean
open Function MulSemiringAction InfiniteGalois Subgroup Units IntermediateField IsScalarTower Module
  Fact Subtype DFunLike MulAction Topology algebraMap

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]

section

variable (H U : Subgroup Γ) [h : @IsClosed Γ _ H] [Fact (@IsOpen Γ _ U)]

end

variable [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] (H U : Subgroup Γ) [h : @IsClosed Γ _ H]
  [Fact (@IsOpen Γ _ U)]

include G

variable {Γ' L Ω'} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Field Ω'] [Algebra L Ω']
  [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')

variable (Γ Γ')

variable {Γ Γ'} [Algebra K L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [IsScalarTower K L Ω]
  [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)
```
