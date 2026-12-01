# Mathematical notes on `ExtendCharacter.lean`

Source file `src/Lib/ClassField/GreenbergWiles/ExtendCharacter.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
> Lib.ClassField.GreenbergWiles.GreenbergWilesBound).
> 
> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
> (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> This file: Herbrand-type index; counting equivariant maps from a lattice to a projective module.
> Tate's index formula for the Herbrand quotient of a prime-order action.

## `cokerKerIndex`

> For a linear map f : A → B, the rational number #coker f / #ker f; it is 0 if either group
> is infinite.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 24)**

```lean
noncomputable def cokerKerIndex : ℚ := Nat.card (B ⧸ f.range) / Nat.card f.ker
```

## `cokerKerIndex_comp`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 26)**

```lean
lemma cokerKerIndex_comp : cokerKerIndex (g ∘ₗ f) = g.range.cardQuot * ((f.range ⊔ g.ker).cardQuot /
  Nat.card (f.range ⊓ g.ker :)) / Nat.card f.ker ∧ (cokerKerIndex f ≠ 0 ∨ cokerKerIndex g ≠ 0 →
  cokerKerIndex (g ∘ₗ f) = cokerKerIndex f * cokerKerIndex g) := by
  rcases (relIndex_inf_mul_relIndex ⊥ f.range.toAddSubgroup g.ker.toAddSubgroup).symm,
    (relIndex_mul_relIndex ⊥ _ _ bot_le ((f : A →+ B).ker_le_comap (g : B →+ C).ker)).symm
  simp_all [cokerKerIndex, ← cardQuot_apply, cardQuot, SubmoduleElem, range_comp, sup_toAddSubgroup,
    relIndex_ker, index_map, map_toAddSubgroup, AddSubgroup.map_comap_eq,
    ← relIndex_mul_index (toAddSubgroup_mono (@le_sup_left _ _ _ g.ker))]; ring!; aesop
```

## `cokerKerIndex_mul_of_exact`

**Lemma**

For any parameter of type $\mathord{\text{Injective}}\left(f\right)$ $\mathord{\text{hf}}$, parameter of type $\mathord{\text{Exact}}\left(f, g\right)$ $h$, parameter of type $\mathord{\text{Surjective}}\left(g\right)$ $\mathord{\text{hg}}$, if $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right)$ does not equal $0$, then $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, B\right)\right)\right)$ equals $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right) \cdot \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, C\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{Injective}}\left(f\right),\; h : \mathord{\text{Exact}}\left(f, g\right),\; \mathord{\text{hg}} : \mathord{\text{Surjective}}\left(g\right), \\
\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right) \ne 0\;\Longrightarrow \\
\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, B\right)\right)\right) = \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right) \cdot \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, C\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma cokerKerIndex_mul_of_exact (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    cokerKerIndex (l : End ℤ A) ≠ 0 → cokerKerIndex (l : End ℤ B) =
  cokerKerIndex (l : End ℤ A) * cokerKerIndex (l : End ℤ C)
```

## `cokerKerIndex_natCast_eq_of_ne_zero`

> If f : A → B has finite kernel and cokernel, then #(A/lA) / #A[l] = #(B/lB) / #B[l], each
> side read as 0 when one of its groups is infinite.

**Lemma**

assuming $\mathord{\text{cokerKerIndex}}\left(f\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right)$ equals $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, B\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{cokerKerIndex}}\left(f\right) \ne 0, \\
\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right) = \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, B\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma cokerKerIndex_natCast_eq_of_ne_zero (h : cokerKerIndex f ≠ 0) : cokerKerIndex (l : End ℤ A) =
  cokerKerIndex (l : End ℤ B)
```

## `cokerKerIndex_eq_pow_finrank`

**Lemma**

$\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right)$ does not equal $0$ and $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right)$ equals $l^{\mathord{\text{finrank}}\left(\mathbb{Z}, A\right)}$.

$$
\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right) \ne 0 \land \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, A\right)\right)\right) = l^{\mathord{\text{finrank}}\left(\mathbb{Z}, A\right)}
$$

**Lean declaration (line 56)**

```lean
lemma cokerKerIndex_eq_pow_finrank : cokerKerIndex (l : End ℤ A) ≠ 0 ∧ cokerKerIndex (l : End ℤ A) =
  l ^ finrank ℤ A
```

## `card_hom_lattice_eq_card_equivariant`

> Let a finite group Δ act on a finite set Z, a finitely generated abelian group C and a finite
> projective 𝔽_l[Δ]-module B (∑ gτg⁻¹ = 1). If an equivariant C → ℝ^Z has full rank and rank C ≤ #Z,
> then #Hom_Δ(C/torsion, B) = #Map_Δ(Z, B).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 64)**

```lean
lemma card_hom_lattice_eq_card_equivariant (l : ℕ) [NeZero l] [Module.Finite ℤ C] {Δ Z : Type}
  [Group Δ] [Fintype Δ] [Finite
  B] [MulAction Δ Z] [Fact l.Prime] {σ : Representation ℤ Δ B} {τ : B →+ B} (hτ : ∀ a, ∑ g, σ g (τ
  (σ g⁻¹ a)) = a) [Module (ZMod l) B] {ρ} {Λ : Z → C →ₗ[ℤ] ℝ} (h : ∀ g z y, Λ z (ρ g⁻¹ y) = Λ (g •
  z) y) (hi : LinearIndependent ℝ Λ) (hr : finrank ℤ C ≤ .card Z) : Nat.card {f : IntertwiningMap
  ρ σ // torsion ℤ C ≤ ker f.1} = .card {F : Z → B // ∀ g z, F (g • z) = σ g (F z)} := by
  let c := finBasis (ZMod l) B
  let N g i j : ℤ := (c.repr (σ g (τ (c j))) i).val
  let ρ' := ρ.quotient (torsion ..) fun g _ ↦ .imp (by simp_all [← map_smul])
  have i := hi.of_comp (lcomp ℝ ℝ (mkQ _)) (v := fun z ↦ liftQ (torsion ℤ C) _ fun _ ⟨_, h⟩ ↦ by
    simpa [Submonoid.smul_def] using congr(Λ z $h))
  have := i.finite
  have k {L ι} [AddCommGroup L] [Free ℤ L] [Module.Finite ℤ L] [Finite ι] (b :
    Basis ι ℤ L) ρ : Nat.card (linHom ρ σ).invariants = .card _ ^ ((∑ g, (toMatrix b b (ρ
    g⁻¹))ᵀ.kronecker (of (N g))).charpoly.map (algebraMap _ (ZMod l))).rootMultiplicity 1 := (by
  let π := ((∑ g, ρ.linHom σ g) ∘ₗ .compRight ℤ τ.toIntLinearMap).toAddMonoidHom.toZModLinearMap l
  rw [← charpoly_map, (?_ : map _ _ = _), π.charpoly_toMatrix (((Pi.basis fun _ ↦ c).reindex
   (.sigmaEquivProd ..)).map (b.constr _)), ← finrank_maxGenEigenspace_eq, ← natCard_eq_pow_finrank]
  congr! 3 with x; simp [-mem_invariants]; use (fun _ ↦ ⟨1, by ext; simp_all [π,
    isIntertwiningMap_iff]⟩), (·.rec (·.rec (by bound) (fun _ I _ ↦ (sub_mem_iff_right
    (invariants _) (self_norm_apply _ · _)).1 ∘ I _) x))
  aesop)
  let γ := basisOfLinearIndependentOfCardEqFinrank' _ i (i.fintype_card_le_finrank.antisymm (by
    simp_all [finrank_linearMap]))
  rw [card_congr (.trans (.mk (fun ⟨f, h⟩ ↦ ⟨liftQ _ _ h, (linearMap_qext _ <| f.2 ·)⟩) (⟨·.comp ⟨_,
    fun _ ↦ rfl⟩, le_comap_mkQ _ (ker _)⟩)) (invariantsEquivIntertwiningMap ρ' _).symm.toEquiv),
    k (finBasis ..), ← (k (basis ..) (ofMulAction ..)).symm.trans (card_congr (((basis ..).constr
    ℕ).symm.subtypeEquiv fun _ ↦ inv_surjective.forall.trans (by simp [MonoidAlgebra.lhom_ext'_iff,
    LinearMap.ext_ring_iff, inv_apply_eq_iff])))]
  congr 3
  simp [← (Polynomial.map_injective _ (algebraMap _ ℝ).injective_int).eq_iff, ← charpoly_map]
  convert ((∑ g, TensorProduct.map (lcomp ℝ ℝ (ρ' g⁻¹)) (toLin' (of (N g · ·)))).charpoly_toMatrix
    (.tensorProduct (.ofEquivFun ((finBasis ..).constr ℝ).symm) (Pi.basisFun ..))).trans
    (charpoly_toMatrix _ (γ.tensorProduct (Pi.basisFun ..))).symm <;> ext ⟨⟩ ⟨⟩ <;> simp [mul_comm,
    basis, Finsupp.single_apply, eq_inv_smul_iff, eq_comm, show ∀ g z, (ρ' g⁻¹).lcomp ℝ ℝ (γ z) = γ
    (g • z) by clear * - h; aesop]
```

## `Tate.index_formula`

> Tate's index formula: let σ^l = 1 on B, l prime, C → B → B → C (j, σ − 1, s) exact, j
> injective, sj = l. With q_A = #(A/lA)/#A[l] and q_C ≠ 0, [C : sB]^{l−1}
> q_B = q_C^l.

**Lemma**

For any parameter $B$, $C$, parameter of type $B \mathbin{\text{→ₗ}_{\mathbb{Z}}} C$ $s$, parameter of type $C \mathbin{\text{→ₗ}_{\mathbb{Z}}} B$ $j$, natural number $l$, parameter of type $\mathord{\text{End}}\left(\mathbb{Z}, B\right)$ $\sigma$, parameter of type $\mathord{\text{Injective}}\left(j\right)$ $\mathord{\text{hj}}$, parameter of type $\mathord{\text{Exact}}\left(j, \Uparrow \left(\sigma - 1\right)\right)$ $\mathord{\text{h0}}$, parameter of type $\mathord{\text{Exact}}\left(\Uparrow \left(\sigma - 1\right), s\right)$ $\mathord{\text{h1}}$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(B\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(C\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, C\right)\right)\right)$ does not equal $0$ (denoted by $\mathord{\text{iV}}$) and $\sigma^{l}$ equals $1$ (denoted by $\mathord{\text{hσ}}$) and $s \circ \mathord{\text{ₗ}}\left(j\right)$ equals $l$ (denoted by $e$), $\mathord{\text{s.range.cardQuot}}^{l - 1} \cdot \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, B\right)\right)\right)$ equals $\mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, C\right)\right)\right)^{l}$.

$$
\begin{gathered}
\forall\, B, C,\; \left[\mathord{\text{AddCommGroup}}\left(B\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(C\right)\right],\; s : B \mathbin{\text{→ₗ}_{\mathbb{Z}}} C,\; j : C \mathbin{\text{→ₗ}_{\mathbb{Z}}} B,\; l\in \mathbb{N},\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \sigma : \mathord{\text{End}}\left(\mathbb{Z}, B\right),\; \mathord{\text{iV}} : \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, C\right)\right)\right) \ne 0,\; \mathord{\text{hσ}} : \sigma^{l} = 1,\; \mathord{\text{hj}} : \mathord{\text{Injective}}\left(j\right),\; \mathord{\text{h0}} : \mathord{\text{Exact}}\left(j, \Uparrow \left(\sigma - 1\right)\right),\; \mathord{\text{h1}} : \mathord{\text{Exact}}\left(\Uparrow \left(\sigma - 1\right), s\right),\; e : s \circ \mathord{\text{ₗ}}\left(j\right) = l, \\
\mathord{\text{s.range.cardQuot}}^{l - 1} \cdot \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, B\right)\right)\right) = \mathord{\text{cokerKerIndex}}\left(\left(l : \mathord{\text{End}}\left(\mathbb{Z}, C\right)\right)\right)^{l}
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma Tate.index_formula {B C} [AddCommGroup B] [AddCommGroup C] (s : B →ₗ[ℤ] C)
  (j : C →ₗ[ℤ] B) {l : ℕ} [Fact l.Prime] (σ : End ℤ B) (iV : cokerKerIndex (l : End ℤ C) ≠ 0) (hσ :
  σ ^ l = 1) (hj : Injective j) (h0 : Exact j ⇑(σ - 1)) (h1 : Exact ⇑(σ - 1) s) (e : s ∘ₗ j = l) :
  s.range.cardQuot ^ (l - 1) * cokerKerIndex (l : End ℤ B) = cokerKerIndex (l : End ℤ C) ^ l
```

## `exists_monoidHom_extend`

> Let f : A → G and θ : A → C be homomorphisms of abelian groups, C divisible, H a subgroup of
> G. If θ is trivial on f⁻¹(H), some homomorphism χ : G → C kills H and has χ∘f = θ.

**Lemma**

For any parameter $A$, $G$, $C$, parameter of type $A \mathbin{\text{→*}} G$ $f$, parameter of type $A \mathbin{\text{→*}} C$ $\theta$, parameter $H$, assuming $A$ is a commutative group and $G$ is a commutative group and $C$ is a commutative group and an instance of $\mathord{\text{DivisibleBy}}\left(\mathord{\text{Additive}}\left(C\right), \mathbb{Z}\right)$ is available and For any parameter $a$, if $f\left(a\right)$ belongs to $H$, then $\theta\left(a\right)$ equals $1$ (denoted by $h$), There exists parameter of type $G \mathbin{\text{→*}} C$ $\chi$ such that $H$ is less than or equal to $\mathord{\text{χ.ker}}$ and (For any parameter $a$, $\chi\left(f\left(a\right)\right)$ equals $\theta\left(a\right)$).

$$
\begin{gathered}
\forall\, A, G, C,\; \left[\mathord{\text{CommGroup}}\left(A\right)\right],\; \left[\mathord{\text{CommGroup}}\left(G\right)\right],\; \left[\mathord{\text{CommGroup}}\left(C\right)\right],\; \left[d : \mathord{\text{DivisibleBy}}\left(\mathord{\text{Additive}}\left(C\right), \mathbb{Z}\right)\right],\; f : A \mathbin{\text{→*}} G,\; \theta : A \mathbin{\text{→*}} C,\; H,\; h : \forall\, a,\quad f\left(a\right) \in H \Longrightarrow \theta\left(a\right) = 1, \\
\exists\, \chi : G \mathbin{\text{→*}} C,\quad H \le \mathord{\text{χ.ker}} \land \left(\forall\, a,\quad \chi\left(f\left(a\right)\right) = \theta\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma exists_monoidHom_extend {A G C} [CommGroup A] [CommGroup G] [CommGroup C] [d : DivisibleBy
  (Additive C) ℤ] (f : A →* G) (θ : A →* C) H (h : ∀ a, f a ∈ H → θ a = 1) : ∃ χ : G →* C, H ≤
  χ.ker ∧ ∀ a, χ (f a) = θ a
```

## Lean context

```lean
open Module Nat Submodule AddSubgroup Fint Function LinearMap Matrix MonoidAlgebra Representation

attribute [-simp] map_inv

attribute [local simp] toMatrix_apply Matrix.sum_apply bot_inf_eq finrank_quotient_eq_of_le_torsion

variable {l : ℕ} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →ₗ[ℤ] B)
  (g : B →ₗ[ℤ] C)

variable [NeZero l] [Module.Finite ℤ A]

open End Polynomial GeneralLinearGroup IsCyclotomicExtension QuotientGroup

set_option synthInstance.maxHeartbeats 200000 in
```
