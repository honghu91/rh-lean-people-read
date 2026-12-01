# Mathematical notes on `CocycleContinuity.lean`

Source file `src/Lib/PadicHodge/BlochKato/CocycleContinuity.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known
> result; see Lib.PadicHodge.BlochKato.BlochKato).
> 
> This file: Filtered de Rham frame; extensions by crystalline cocycles are admissible; such cocycles
> are continuous.

## `IsPotCrys.exists_hodge_basis`

> Hodge decomposition: for j of open image, T potentially crystalline with finite Z_p-basis e,
> there are integers k_i, the jumps of T over Z_p, and a Z_p-linear automorphism of B_dR^ι
> turning `coordAction` into the coordinatewise action and mapping (B_dR^+)^ι onto ∏
> t^(−k_i)B_dR^+.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 19)**

```lean
lemma IsPotCrys.exists_hodge_basis {ι} [Fintype ι] (h : IsPotCrys ρ) e : ∃ k, ∃ N : (ι → BdR)
  ≃ₗ[ℤ_[p]] ι → BdR, HasJumps (overZp ρ) (ofId ..) (univ.1.map k) ∧ (∀ g y, N (coordAction ρ e g
  y) = toGp g • N y) ∧ (∀ b, (∃ x : ι → BdRPlus, N ((↑) ∘ x) = b) ↔ ∀ i, b i ∈ hodgeFil (-k i)) ∧
  ∃ W : _ˣ, ∀ g, (repMatrix ρ e g).map (↑) * toGp g • hodgeMatrix W.1 k = hodgeMatrix W k := by
  choose U u using exists_GL_col_mem_of_span _ ((top_le_span_fixed (ρ :=
    overZp ..) e h (ofId ..)).trans (span_le.2 fun v ⟨_, u, w⟩ ↦
    (is_nonarchimedean _ u).rec fun U M ↦ (span_subset_span ..) (mem_span_fixed toGp (coordAction
    (B := BdR) ρ e) (by simp [coordAction, funext_iff, mulVec_eq_sum, mul_sum, mul_left_comm,
    Algebra.smul_def]) (by simp [comp_def, ← algebraMap_apply] at w; tauto)
    (InfiniteGalois.fixingSubgroup_fixedField ⟨_, U.isClosed⟩).le)))
  choose Y W k P _ E H _ using _root_.exists_hodge_frame Γ le_top U.isUnit fun g ↦ ext_col (u · g)
  have M : IsUnit _ := ⟨U * Y.toGL.map _, E⟩
  refine let L := DistribMulAction.toLinearEquiv _ _ M.unit; ⟨k, L.symm,
      And.left (hasJumps_of_rows e (.map _ P.unit)⁻¹ _ (.of_forall
      (inv_mul_apply_of_isHodgeTateFrame <| isHodgeTateFrame_of_hodgeMatrix <| H ·))), fun g ↦
    L.surjective.forall.2 fun b ↦ ?_, fun b ↦ P.smul_bijective.2.exists.trans ?_, P.unit, H⟩ <;>
    simp [L.symm_apply_eq, mem_hodgeFil, skolem, ← funext_iff, ← M.smul_left_cancel (y := b)]
  simpa [L, funext_iff, coordAction, ↓← mulVec_mulVec, mulVec_apply_eq_sum, smul_sum]
    using congr($(H g) *ᵥ toGp g • b)
  simp [L, funext_iff, hodgeMatrix, mulVec_apply_eq_sum]; field_simp
```

## `extensionRep`

> The extension of the trivial module C by T along an R-linear map a: C → Z_f(T): the
> representation on T × C with g(x, e) = (gx + a(e)(g), e).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 45)**

```lean
@[local simp] noncomputable def extensionRep : Representation R Γ (T × C) := ⟨⟨fun g ↦
  ((ρ g).coprod (proj g ∘ₗ (crysCocycles ρ).subtype ∘ₗ a)).prod (snd ..), by
  ext <;> simp; simpa using apply_mul (a _).2 1 1⟩, by
  intros; ext <;> simp [apply_mul (a _).2, add_comm]⟩
```

## `isAdmissible_extensionRep`

> If `IsAdmissible` holds for ρ and F, it holds, with the same F, for the extension of the
> trivial module C by T defined by an R-linear family a of crystalline cocycles.

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ $h$, assuming an instance of $\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], C\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], R, C\right)$ is available, $\mathord{\text{IsAdmissible}}\left(\mathord{\text{extensionRep}}\left(a\right), F\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], C\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], R, C\right)\right],\; F,\; h : \mathord{\text{IsAdmissible}}\left(\rho, F\right), \\
\mathord{\text{IsAdmissible}}\left(\mathord{\text{extensionRep}}\left(a\right), F\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma isAdmissible_extensionRep [Module ℤ_[p] C] [IsScalarTower ℤ_[p] R C]
    {F} (h : IsAdmissible ρ F) : IsAdmissible (extensionRep a) F
```

## `jump_extension_le`

> Let T be finite over R and free over Z_p, and a: C → Z_f(T) be R-linear. For u ≠ 0, the
> multiplicity of the jump u at γ in the extension `extensionRep` a is at most that in T.

**Lemma**

For any parameter $\gamma$, $u$, assuming an instance of $\mathord{\text{Module.Finite}}\left(R, T\right)$ is available and $u$ does not equal $0$ (denoted by $\mathord{\text{hu}}$), $\mathord{\text{jump}}\left(\mathord{\text{extensionRep}}\left(a\right), \gamma, u\right)$ is less than or equal to $\mathord{\text{jump}}\left(\rho, \gamma, u\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module.Finite}}\left(R, T\right)\right],\; \gamma, u,\; \mathord{\text{hu}} : u \ne 0, \\
\mathord{\text{jump}}\left(\mathord{\text{extensionRep}}\left(a\right), \gamma, u\right) \le \mathord{\text{jump}}\left(\rho, \gamma, u\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma jump_extension_le [Module.Finite R T] {γ u} (hu : u ≠ 0) : jump (extensionRep a) γ u ≤ jump ρ
  γ u
```

## `crysCocycles.eventually_eq_pow_smul`

> Let T be finite free over Z_p and potentially crystalline. For c in Z_f(T) and every m, the
> value c(g) lies in p^m T for all g with j(g) near 1.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, parameter $c$, parameter $m$, assuming an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)$ is available and $c$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$ (denoted by $\mathord{\text{hc}}$), For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, There exists parameter $y$ such that $c\left(g\right)$ equals $p^{m} \cdot y$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)\right],\; h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; c,\; \mathord{\text{hc}} : c \in \mathord{\text{crysCocycles}}\left(\rho\right),\; m, \\
\forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma, \\
\exists\, y,\quad c\left(g\right) = p^{m} \cdot y
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma crysCocycles.eventually_eq_pow_smul [Module.Finite ℤ_[p] T] (h : IsPotCrys ρ)
    {c} (hc : c ∈ crysCocycles ρ) m : ∀ᶠ g in nearOne Γ, ∃ y, c g = p ^ m • y
```

## Lean context

```lean
variable {p} [ThePrime p] {Γ R T C : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T]
  [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup C] [Module R C]
  [OverGp Γ p] {ρ : Representation R Γ T}

open Algebra Submodule Classical Matrix IsScalarTower Finset Function NonarchimedeanGroup algebraMap

open Filter Module LinearMap PadicInt crysCocycles

variable (a : C →ₗ[R] crysCocycles ρ) [Free ℤ_[p] T]
```
