# Mathematical notes on `CrystallineRank.lean`

Source file `src/New/Selmer/CrystallineRank.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).
> 
> Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known result;
> see Lib.PadicHodge.BlochKato.BlochKato).
> 
> This file: the rank of the crystalline cocycles Z_f(L) is rk L plus the number of negative
> Hodge–Tate weights; so a power of ℓ that maps Z_f(L) into a submodule bounds the quotient in
> length.

## `matrixLattice`

> The Γ-lattice over R given by the module R^n with Γ acting through the matrix representation
> ρ.

**Abbreviation**

Given parameter of type $\Gamma \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, R\right)$ $\rho$, define $\mathord{\text{matrixLattice}}\left(\rho\right)$ as $\left\langle n \to R, \mathord{\text{actionRep}}\left(R, \mathord{\text{\_}}, \rho\right) \right\rangle$ with values of type $\mathord{\text{GalLattice}}\left(R, \Gamma\right)$.

$$
\mathord{\text{matrixLattice}}\left(\rho\right) = \left\langle n \to R, \mathord{\text{actionRep}}\left(R, \mathord{\text{\_}}, \rho\right) \right\rangle
$$

**Lean declaration (line 22)**

```lean
noncomputable abbrev matrixLattice (ρ : Γ →* Matrix n n R) : GalLattice R Γ :=
  ⟨n → R, actionRep R _ ρ⟩
```

## `finrank_crysCocycles_eq_add_neg_jumps`

> Let j identify Γ with the local Galois group of E at e, and L be potentially crystalline
> with jumps J(ι⁻¹g⁻¹e) at each coefficient embedding g. Then rk Z_f(L) is rk L plus the
> number of negative jumps, summed over the embeddings ι⁻¹g⁻¹e.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 28)**

```lean
lemma finrank_crysCocycles_eq_add_neg_jumps [TopologicalSpace Γ] {E} [Field E] [UnramCMField E] {e :
  E →+* _} [PadicIso ℓ] (hj : IsCompletionGroup e 𝒥.toGp) (h : IsPotCrys L.ρ) {J : _ → _} (hJ : ∀ g,
  HasJumps L.ρ (coeffEmb O g) (J (complexEmbOf e g))) : finrank O (crysCocycles L.ρ) =
  finrank O L + ∑ σ with ∃ g, complexEmbOf e g = σ, (J σ).countP (· < 0) := have := fg h
  Nat.mul_left_cancel (card_pos_iff.2 ⟨coeffEmb O 1⟩) (by
    choose s _ using @coeffEmb_surjective _ _ O
    choose K _ hK using h.exists_hasJumps
    simpa [(finrank_eq h (J := univ.sum K) (by simp [h.sum_jump_eq_jump_overZp, count_sum',
      ← hK _ ·])).2, hj.index_eq_card_range, mul_add, finrank_mul_finrank, ← coe_countPAddMonoidHom,
      sum_set_coe, ← filter_mem_univ_eq_toFinset, (Multiset.ext' fun u ↦ hK .. ▸ hJ · u), fun g ↦
      (by simp [Function.Injective, Subtype.ext_iff, ← apply_rangeSplitting,
      hj.complexEmbOf_eq_iff] : ((⟨_, ·, rfl⟩) <| rangeSplitting (complexEmbOf e) · *
      g).Injective).bijective_of_finite.sum_comp (J ·)] using congrArg (countP _)
      (congr(∑ y, $((by intro; simp_all [coeffEmb, ext_iff]; grind : (coeffEmb O <| rangeSplitting
      (complexEmbOf e) y * s ·).Injective).bijective_of_finite.sum_comp K)).symm.trans sum_comm))
```

## `normLength_defect_le`

> Let L be potentially crystalline, ℓ^k Z_f(L) ⊆ S for a submodule S, and 2k·rank L ≤ y. Then
> Z_f(L) modulo Z_f(L) ∩ S has normalised length at most y times the index of j(Γ) in the
> absolute Galois group of ℚ_ℓ.

**Lemma**

For any natural number $k$, parameter of type $\mathord{\text{IsPotCrys}}\left(\mathord{\text{L.ρ}}\right)$ $\mathord{\text{hT}}$, parameter $S$, parameter of type $\mathord{\text{NNReal}}$ $y$, assuming $\mathord{\text{finrank}}\left(O, L\right) \cdot \left(2 \cdot k\right)$ is less than or equal to $y$ (denoted by $\mathord{\text{hk}}$) and For any parameter $c$, if $c$ belongs to $\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right)$, then $\left(\mathord{\text{ℓ}} : \uparrow O\right)^{k} \cdot c$ belongs to $S$ (denoted by $h$), $\mathord{\text{O.normLength}}\left(\mathord{\text{relLength}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right), S\right)\right)$ is less than or equal to $\mathord{\text{𝒥.toGp.range.index}} \cdot y$.

$$
\begin{gathered}
\forall\, k\in \mathbb{N},\; \mathord{\text{hT}} : \mathord{\text{IsPotCrys}}\left(\mathord{\text{L.ρ}}\right),\; S,\; y : \mathord{\text{NNReal}},\; \mathord{\text{hk}} : \mathord{\text{finrank}}\left(O, L\right) \cdot \left(2 \cdot k\right) \le y,\; h : \forall\, c,\quad c \in \mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right) \Longrightarrow \left(\mathord{\text{ℓ}} : \uparrow O\right)^{k} \cdot c \in S, \\
\mathord{\text{O.normLength}}\left(\mathord{\text{relLength}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right), S\right)\right) \le \mathord{\text{𝒥.toGp.range.index}} \cdot y
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma normLength_defect_le {k : ℕ} (hT : IsPotCrys L.ρ) {S} {y : NNReal} (hk :
  finrank O L * (2 * k) ≤ y) (h : ∀ c ∈ crysCocycles L.ρ, (ℓ : ↑O) ^ k • c ∈ S) :
  O.normLength (relLength (crysCocycles L.ρ) S) ≤ 𝒥.toGp.range.index * y
```

## Lean context

```lean
open Lift crysCocycles Module Set Multiset Finset DFunLike Submodule Finite TensorProduct

variable {ℓ} [ThePrime ℓ] {O : CoeffRing ℓ} {Γ n} [Group Γ] [Fintype n] [𝒥 : OverGp Γ
  ℓ] {R} [CommRing R] [Algebra ℤ_[ℓ] R] {L : GalLattice O Γ}
```
