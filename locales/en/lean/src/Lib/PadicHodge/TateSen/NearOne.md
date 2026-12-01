# Mathematical notes on `NearOne.lean`

Source file `src/Lib/PadicHodge/TateSen/NearOne.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i). Ax's theorem
> is given for any subgroup, without the constant, and Tate's for H⁰ only, on any open subgroup, from
> the boundedness of the normalised trace to Q_p. As a consequence, invariants of B_dR modulo a
> submodule come from the base field. Source: J. Ax, Zeros of polynomials over local fields: the
> Galois action, J. Algebra 15 (1970); J. Tate, p-divisible groups (1967), §3; see also
> Fontaine–Ouyang 3.3-3.5 and Brinon–Conrad §14.
> 
> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
> result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> This file: Tate: normalised trace bounded on cyclotomic tower; H^0 of C_p(i) vanishes. Filter near
> 1, fixed field, embeddings of Q̄_p into C_p are Galois elements.

## `exists_norm_normalizedTrace_le`

> Tate: there is a constant C, depending only on p, such that every z in Q̄_p fixed by the
> kernel of the cyclotomic character, that is z in Q_p(μ_{p^∞}), has normalised trace to Q_p
> of absolute value at most C·|z|.

**Lemma**

For any parameter $p$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, There exists parameter $C$ such that For any parameter $z$, if $z$ belongs to $\mathord{\text{fixedField}}\left(\mathord{\text{cyclotomicGp.ker}}\right)$, then $\left\lVert \mathord{\text{normalizedTrace}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{\_}}, z\right) \right\rVert$ is less than or equal to $C \cdot \left\lVert z \right\rVert$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right], \\
\exists\, C,\quad \forall\, z,\quad z \in \mathord{\text{fixedField}}\left(\mathord{\text{cyclotomicGp.ker}}\right) \Longrightarrow \left\lVert \mathord{\text{normalizedTrace}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{\_}}, z\right) \right\rVert \le C \cdot \left\lVert z \right\rVert
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma exists_norm_normalizedTrace_le p [ThePrime p] : ∃ C, ∀ z ∈ fixedField cyclotomicGp.ker,
    ‖normalizedTrace ℚ_[p] _ z‖ ≤ C * ‖z‖
```

## `tate_eq_zero_of_chi_twist`

> Tate's theorem: if x ∈ C_p, u ≠ v are integers and χ(g)^u·g(x) = χ(g)^v·x for all g near 1
> in G_p, χ the cyclotomic character, then x = 0.
> 
> Known result: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 57)**

```lean
lemma tate_eq_zero_of_chi_twist {p} [ThePrime p] {x : ℂ_[p]} {u v : ℤ} (hu : u ≠ v) (h : ∀ᶠ g in
  nhds 1, (cyclotomicGp g ^ u).1 • g • x = (cyclotomicGp g ^ v).1 • x) : x = 0 := (is_nonarchimedean
  _ h).rec fun U _ ↦ mem_span.1 (mem_span_fixed (.id _) (smulMonoidHom.comp ((cyclotomicGp ^ (-u +
  v))⁻¹.prod (actionRep ℤ_[p] _ (.id _)))) (by simp [smul_def', ← coe_eq, mul_smul_comm]) (by simpa
  [inv_smul_eq_iff, zpow_add, mul_smul]) (fixingSubgroup_fixedFieldOf _).le) ⊥ fun y h ↦ by
  simp_all [inv_smul_eq_iff]; choose C H using exists_norm_normalizedTrace_le p
  have A x hx (f : C(_, ℂ_[p])) h : 1 ≤ C * ‖f x‖ := (mapsTo_image_iff.2 h).closure_left
    (f.2.norm.const_mul _) isClosed_Ici (ax_exists_near_fixed cyclotomicGp.ker hx)
  apply Function.mtr (by aesop) (A y⁻¹ (by aesop) (1 - y • .id _) fun w hw ↦ ?_)
  let ⟨γ, k, c⟩ : ∃ γ, γ w = w ∧ (cyclotomicGp γ ^ (-u + v)).1.1 ≠ 1 :=
    (exists_inertia_cyclotomicGp_eq p.succ (by
   simp)).rec fun γ c ↦ (exists_pow_mem_of_index_ne_zero (quotient_finite_of_isOpen _
    (isLocalGalois_padic.1.6 w)).card_pos.ne' γ).rec fun N k ↦ ⟨_, k.2.2, (val_eq_one.2
    ∘ pow_natAbs_eq_one.2 ∘ ext ∘ PadicInt.ext).mt (by simp [c]; norm_cast; simp [ne]; lia)⟩
  convert A ((mk0 _ (sub_ne_zero.2 c))⁻¹ • y * w) ?_ (1 - (γ • .id _ - .id _)) fun z hz ↦ ?_ <;>
    simp +contextual [*, by simpa using hw, smul_comm _ _⁻¹, Units.smul_def]
  congr! 3; match_scalars <;> simp [field]
  norm_cast; simpa [map_sub, normalizedTrace_minpoly, ← C_1, -map_one] using
    H _ (sub_mem (one_mem _) (sub_mem (smul_mem_fixedPoints_of_normal γ hz) hz))
```

## `le_of_echelon`

> Elimination in a free module. Suppose that for each nonzero v in W proportional to all y in W
> supported within its support, some u in W∩W' supported there has a coordinate equal to 1. Then
> W ⊂ W'.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 84)**

```lean
lemma le_of_echelon {A V ι} [CommRing A] [AddCommGroup V] [Module A V] (b :
    V ≃ₗ[A] ι →₀ A) {W W' : Submodule A _} (hP : ∀ v ∈ W, v ≠ 0 → (∀ y ∈ W, (∀ i, b v i = 0 →
    b y i = 0) → ∀ k, b v k • y = b y k • v) → ∃ u ∈ W ⊓ W', (∃ k, b u k = 1) ∧ ∀ i, b v i = 0 →
    b u i = 0) : W ≤ W' := ((InvImage.wf (b · |>.1) wellFounded_lt).fix (C := (· ∈ _ → _ ∧ _))
  (fun w ih hw ↦ by refine have h := (by_cases id fun _ ↦ hP w hw · fun y _ _ k ↦ ?_); ⟨by_cases
  (by bound) (h · |>.rec fun y ⟨_, ⟨k, _⟩, _⟩ ↦ ?_), h⟩ <;> (
  have := by simpa [mul_comm, LT.lt, LE.le, InvImage] using ih (b y k • w - b w k • y)
  grind [sub_mem_iff_left, smul_mem, one_smul, mem_inf, smul_eq_zero_of_left])) · · |>.1)
```

## `le_of_hodgeTate_stable`

> F a filter of neighbourhoods of 1 in G_p, ι finite; each a ∈ W ⊂ C_p^ι has (χ(g)^u_i·g a_i)
> ∈ W for F-almost all g. Then W ⊂ W' once W' contains each integral a ∈ W over Q̄_p, F-almost
> fixed, with some a_k = 1, a_i = 0 if u_i ≠ u_k.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 96)**

```lean
lemma le_of_hodgeTate_stable {p} [ThePrime p] {ι} [_root_.Finite ι] {F} (hF : nhds 1 ≤ F) (u :
  ι → ℤ) (W W' : Submodule ℂ_[p] (ι → ℂ_[p])) (hW : ∀ a ∈ W, ∀ᶠ g in F, (fun i ↦
  (cyclotomicGp g ^ u i).1 • g • a i) ∈ W)
  (H : ∀ a k, (↑) ∘ a ∈ W → (∀ i, ‖a i‖ ≤ 1) → (∀ i, u i = u k ∨ a i = 0) → a k = 1 → (∀ i, ∀ᶠ g in
  F, g (a i) = a i) → (↑) ∘ a ∈ W') : W ≤ W' := le_of_echelon (Pi.basisFun ..).1 fun v hv n h ↦ by
  obtain ⟨k, z, _⟩ := by simpa [n] using v.support.toFinite.exists_maximalFor (‖v ·‖)
  have M := W.smul_mem (v k)⁻¹ hv
  have e i := by simpa [*, -smul_mul'] using (hW _ M).mono fun _ ↦
    (congr((v k)⁻¹ * $(h _ · (by simp +contextual) k) i))
  have h₂ i := (tate_eq_zero_of_chi_twist · (hF (e i)))
  have f i := (e i).mono fun g h ↦ by_cases (isSMulRegular _ _ <| · ▸ h) (h₂ i · ▸ smul_zero g)
  choose a ha using (exists_algebraic_of_fixed_near_one <| hF <| f ·)
  simp [*, Pi.smul_def] at M h₂ f
  refine ⟨_, ⟨M, H a k M ?_ ?_ (coe_inj.1 ?_) f⟩, ?_⟩ <;>
    simp [← norm_coe (a _), ← ha, field, coe_one] <;> grind [norm_zero]
```

## `flat_padicInt_of_algebra_padic`

**Typeclass instance**

Given parameter $B$, $B$ is a commutative ring, an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ℤ\_}}\left[p\right], B\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ℚ\_}}\left[p\right], B\right)$ is available, an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{ℚ\_}}\left[p\right], B\right)$ is available, provide an instance of $\mathord{\text{Flat}}\left(\mathord{\text{ℤ\_}}\left[p\right], B\right)$.

$$
\mathord{\text{Flat}}\left(\mathord{\text{ℤ\_}}\left[p\right], B\right)
$$

**Lean declaration (line 114)**

```lean
instance flat_padicInt_of_algebra_padic {B} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B]
    [IsScalarTower ℤ_[p] ℚ_[p] B] : Flat ℤ_[p] B
```

## `nearOne_eq_nhds_one`

**Lemma**

For any parameter of type $\mathord{\text{IsOpenEmbedding}}\left(\mathord{\text{𝒥.toGp}}\right)$ $\mathord{\text{hj}}$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available, $\mathord{\text{nearOne}}\left(\Gamma\right)$ equals $\mathord{\text{𝓝}}\left(1\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(\Gamma\right)\right],\; \mathord{\text{hj}} : \mathord{\text{IsOpenEmbedding}}\left(\mathord{\text{𝒥.toGp}}\right), \\
\mathord{\text{nearOne}}\left(\Gamma\right) = \mathord{\text{𝓝}}\left(1\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma nearOne_eq_nhds_one [TopologicalSpace Γ] (hj : IsOpenEmbedding 𝒥.toGp) : nearOne Γ = 𝓝 1
```

## `localFieldOf`

> The local field cut out by `toGp`.

**Abbreviation**

define $\mathord{\text{localFieldOf}}$ as $\mathord{\text{fixedFieldOf}}\left(\mathord{\text{𝒥.toGp.range}}\right)$.

$$
\mathord{\text{localFieldOf}} = \mathord{\text{fixedFieldOf}}\left(\mathord{\text{𝒥.toGp.range}}\right)
$$

**Lean declaration (line 121)**

```lean
noncomputable abbrev localFieldOf := fixedFieldOf 𝒥.toGp.range
```

## `mem_localFieldOf`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{localFieldOf}}\left(\Gamma\right)$ if and only if (For any parameter $g$, $\mathord{\text{𝒥.toGp}}\left(g, x\right)$ equals $x$).

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{localFieldOf}}\left(\Gamma\right) \iff \left(\forall\, g,\quad \mathord{\text{𝒥.toGp}}\left(g, x\right) = x\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma mem_localFieldOf {x} : x ∈ localFieldOf Γ ↔ ∀ g, 𝒥.toGp g x = x
```

## `exists_gp_eq_algHom`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right]$ $\gamma$, There exists parameter of type $\mathord{\text{Gp}}\left(p\right)$ $s$ such that For any parameter $x$, $\gamma\left(x\right)$ equals $s\left(x\right)$.

$$
\begin{gathered}
\forall\, \gamma : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right], \\
\exists\, s : \mathord{\text{Gp}}\left(p\right),\quad \forall\, x,\quad \gamma\left(x\right) = s\left(x\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma exists_gp_eq_algHom (γ : _ →ₐ[ℤ_[p]] ℂ_[p]) : ∃ s : Gp p, ∀ x, γ x = s x
```

## Lean context

```lean
section

open Algebra Finset Polynomial IntermediateField Submodule Units NeZero Set
  IsUltrametricDist InfiniteGalois AdjoinSimple NonarchimedeanGroup PadicComplex Subgroup

end

open UniformSpace.Completion Submodule Units Module Filter Topology nonZeroDivisors AlgHom

variable {p} [ThePrime p] {Γ} [Group Γ] [𝒥 : OverGp Γ p]

variable (Γ) in

variable (Γ) in lemma nhds_one_le_map_nearOne : 𝓝 1 ≤ Filter.map toGp (nearOne Γ) :=
  (map_comap_of_mem (𝒥.2.1.mem_nhds (one_mem _))).ge
```
