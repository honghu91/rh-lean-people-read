# Mathematical notes on `CasimirGrowth.lean`

Source file `src/Lib/DiscreteSeries/Rigidity/CasimirGrowth.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
> vectors. The statement here is for U(p,q) and parameters with large gaps, assumes no irreducibility,
> and concludes with the matrix coefficient of the highest vector. The proof is a growth estimate for
> the compact Casimir operator along the filtration, with explicit norm bounds. Source: R.
> Parthasarathy, Classification of discrete series by minimal K-type, Represent. Theory 19 (2015)
> 167-185, Thm 1.1; earlier Hotta-Parthasarathy, Invent. Math. 26 (1974) 133-178; Schmid, Ann. of
> Math. 102 (1975) 535-564; Vogan-Zuckerman, Compositio 53 (1984) Prop 6.1; Nelson, Analytic vectors,
> Ann. of Math. 70 (1959) 572-615.
> 
> This file: Casimir bounds and linear growth of the Lie algebra action along the filtration. Compact
> Casimir grows along the filtration, so the lowest K-type occurs once.

## `IsKInvariantForm`

> For finitely many endomorphisms J_i of H: some operator D commuting with all E_cd, ε_c =
> ε_d, has Σ_i⟨J_i u, J_i v⟩ = ⟨u, Dv⟩ for all u, v.

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 23)**

```lean
def IsKInvariantForm := ∃ D, (∀ c d, ε c = ε d → Commute (ρ.E c d) D) ∧ ∀ u v, ∑ i, ⟪J i u,
  J i v⟫_ℂ = ⟪u, D v⟫_ℂ
```

## `IsKInvariantForm.mul_E`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 28)**

```lean
lemma IsKInvariantForm.mul_E (h : IsUnitaryCasimirGe l ρ) : IsKInvariantForm ε ρ J →
  IsKInvariantForm ε ρ fun (p, q, i) ↦ J i * ρ.E q p := fun ⟨_, k, i⟩ ↦ ⟨_,
  (ρ.commute_E_sum_E_mul_mul_E (· * ·) ‹_› <| k · · ·), by simp_all [sum_prod_type, h.1, mul_comm]⟩
```

## `IsKInvariantForm.sum_inner_casimirK`

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 32)**

```lean
lemma IsKInvariantForm.sum_inner_casimirK (h : IsUnitaryCasimirGe l ρ) : IsKInvariantForm ε ρ J →
  ∀ u v, ∑ i, ⟪J i u, J i (ρ.casimirK ε v)⟫_ℂ = ∑ i, ∑ c, ∑ d with
  ε c = ε d, ⟪J i (ρ.E d c u), J i (ρ.E d c v)⟫_ℂ := fun ⟨D, k, i⟩ ↦ by
  simp [@sum_comm _ _ I, GlModule.casimir]; congr! 2; simp_all [h.1, ← (k ..).eq, ← D.mul_apply]
```

## `HCParam.IsKHighest.casimirK_bound_of_highest`

> Assume a gap, `IsUnitaryCasimirGe`, `IsKInvariantForm`, x K-highest, U ⊆ M_s finite-dimensional,
> 𝔨-stable. If β ≤ α·`HCParam.casimirKValue`(weight of wx) for words w of length ≤ s with wx not
> orthogonal to some K-highest z ∈ U of that weight, then βΣ‖J_i y‖² ≤ α·ReΣ⟨J_i y, J_iΩ_K y⟩ on U.

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 40)**

```lean
lemma HCParam.IsKHighest.casimirK_bound_of_highest {J : I → End ℂ H} (hx : l.IsKHighest ρ ν x) (h :
  IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (α β : ℝ) {U} (hs : U ≤ ρ.filtration ε x s)
  [Module.Finite ℂ U] (hU : ∀ a b, ε a = ε b → U ∈ (ρ.E a b).invtSubmodule) (hJ :
  IsKInvariantForm ε ρ J) (hy : y ∈ U) (H : ∀ w, (∃ z ∈ U, l.IsKHighest ρ (wordWeight ν w)
  z ∧ ⟪ρ.word w x, z⟫_ℂ ≠ 0) → w.length ≤ s → β ≤ α * l.casimirKValue (wordWeight ν w)) :
  β * ∑ i, ‖J i y‖ ^ 2 ≤ α * re (∑ i, ⟪J i y, J i (ρ.casimirK ε y)⟫_ℂ) := hJ.elim fun D ⟨k, i⟩ ↦ by
  let A := α • D * ρ.casimirK ε - β • D
  let B := U.orthogonalProjectionOnto.1 ∘ₗ A.domRestrict U
  have S : B.IsSymmetric :=
    fun _ ↦ by simp [B, A, ← inner_conj_symm (D _), ← i, hJ.sum_inner_casimirK h]
  suffices B.IsPositive by simpa [B, A, ← i, sq] using this.re_inner_nonneg_right ⟨_, hy⟩
  simp [← B.posSemidef_toMatrix_iff (S.eigenvectorBasis rfl), S.toMatrix_eigenvectorBasis]; intro t
  obtain ⟨μ, z, ⟨u, f⟩, o, _, T⟩ := l.exists_highest_vector (U ⊓ Uᗮ.comap (A - ofReal _ • 1))
    ((S.hasEigenvalue_eigenvalues rfl t).imp bot_unique fun u ↦ by
    simpa [B, ← orthogonalProjectionOnto_eq_zero_iff] using ·.le (x := u))
    fun a b f y ↦ .imp (by tauto) fun t u v ↦ by simpa [A, h.1, ← End.mul_apply, (k ..).eq,
    f, ((k ..).mul_right (commute_E_casimirK ..)).eq] using t _ (hU b a f.symm v)
  have ⟨w, hw, e⟩ := not_forall₂.1 (inner_self_ne_zero.2 o <| hx.filtration_le_of_word_mem
    (innerSLFlip ℂ z).ker (by simp_all [h.1]) · (hs u))
  have p : l.IsKHighest ρ (wordWeight ν w) z := ⟨fun a ↦ by
    have := h.1 a a (ρ.word w x) z; simp_all [field, hx.E_word_eq_wordWeight_smul], T⟩
  nlinarith [H w (by tauto) hw, pow_pos (norm_pos_iff.2 o) 2, univ.sum_nonneg'
    (mul_self_nonneg ‖J · z‖), by simpa [A, p.casimirK_eq_smul, sq, ← i] using congr(re $(f z u))]
```

## `HCParam.IsKHighest.norm_apply_le_of_mem_filtration`

> Let l have some gap, `IsUnitaryCasimirGe` hold, x be K-highest of weight ν, |ν_a| ≤ L. For y in
> M_s (`GlModule.filtration`) and any matrix X: Xy ∈ M_{s+1} and ‖Xy‖ ≤ (n+1)⁴(L+1+s)‖X‖‖y‖, with ‖X‖
> the operator norm.

**Lemma**

For any natural number $L$, parameter of type $\mathord{\text{l.IsKHighest}}\left(\rho, \nu, x\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right)$ $h$, parameter $X$, assuming an instance of $\mathord{\text{l.HasGap}}\left(A\right)$ is available and For any parameter $a$, $\left\lvert \nu\left(a\right) \right\rvert$ is less than or equal to $L$ (denoted by $\mathord{\text{hR}}$) and $y$ belongs to $\mathord{\text{ρ.filtration}}\left(\varepsilon, x, s\right)$ (denoted by $\mathord{\text{hy}}$), $\rho\left(X, y\right)$ belongs to $\mathord{\text{ρ.filtration}}\left(\varepsilon, x, s + 1\right)$ and $\left\lVert \rho\left(X, y\right) \right\rVert$ is less than or equal to $\left(\mathord{\text{card}}\left(n\right) + 1\right)^{4} \cdot \left(L + 1 + s\right) \cdot \left\lVert X \right\rVert \cdot \left\lVert y \right\rVert$.

$$
\begin{gathered}
\forall\, L\in \mathbb{N},\; \mathord{\text{hx}} : \mathord{\text{l.IsKHighest}}\left(\rho, \nu, x\right),\; h : \mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right),\; \left[\mathord{\text{hg}} : \mathord{\text{l.HasGap}}\left(A\right)\right],\; \mathord{\text{hR}} : \forall\, a,\quad \left\lvert \nu\left(a\right) \right\rvert \le L,\; \mathord{\text{hy}} : y \in \mathord{\text{ρ.filtration}}\left(\varepsilon, x, s\right),\; X, \\
\rho\left(X, y\right) \in \mathord{\text{ρ.filtration}}\left(\varepsilon, x, s + 1\right) \land \left\lVert \rho\left(X, y\right) \right\rVert \le \left(\mathord{\text{card}}\left(n\right) + 1\right)^{4} \cdot \left(L + 1 + s\right) \cdot \left\lVert X \right\rVert \cdot \left\lVert y \right\rVert
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma HCParam.IsKHighest.norm_apply_le_of_mem_filtration {L : ℕ} (hx : l.IsKHighest ρ ν x) (h :
  IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (hR : ∀ a, |ν a| ≤ L) (hy : y ∈ ρ.filtration ε x s) X :
  ρ X y ∈ ρ.filtration ε x (s + 1) ∧ ‖ρ X y‖ ≤ (card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖
```

## `mem_orthogonal_filtration_of_casimirK`

> Let λ have gap 500n³+A, `IsUnitaryCasimirGe` hold, x be K-highest of weight Λ, M_s =
> `GlModule.filtration`. If Ω_K a = θa with real θ ≤ |Λ+ρ_c|²−|ρ_c|²+s and a is orthogonal to M_s,
> then a is orthogonal to every M_t.

**Lemma**

For any parameter $n$, parameter $H$, parameter $\varepsilon$, $A$, parameter of type $\mathord{\text{HCParam}}\left(\varepsilon\right)$ $l$, parameter of type $\mathord{\text{GlModule}}\left(n, H\right)$ $\rho$, parameter $x$, $\theta$, natural number $s$, parameter of type $\mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right)$ $h$, parameter of type $\mathord{\text{l.IsKHighest}}\left(\rho, \mathord{\text{l.lowestKType}}, x\right)$ $\mathord{\text{hx}}$, parameter $a$, parameter $t$, assuming $n$ is a finite type and an instance of $\mathord{\text{NormedAddCommGroup}}\left(H\right)$ is available and an instance of $\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, H\right)$ is available and an instance of $\mathord{\text{l.HasLargeGap}}\left(A\right)$ is available and $\mathord{\text{ρ.casimirK}}\left(\varepsilon, a\right)$ equals $\mathord{\text{ofReal}}\left(\theta\right) \cdot a$ (denoted by $\mathord{\text{ha}}$) and $\theta - \mathord{\text{l.casimirKValue}}\left(\mathord{\text{l.lowestKType}}\right)$ is less than or equal to $s$ (denoted by $\mathord{\text{hs}}$) and $a$ belongs to $\mathord{\text{ρ.filtration}}\left(\varepsilon, x, s, \mathord{\text{ᗮ}}\right)$ (denoted by $\mathord{\text{h0}}$), $a$ belongs to $\mathord{\text{ρ.filtration}}\left(\varepsilon, x, t, \mathord{\text{ᗮ}}\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; H,\; \left[\mathord{\text{NormedAddCommGroup}}\left(H\right)\right],\; \left[\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, H\right)\right],\; \varepsilon, A,\; l : \mathord{\text{HCParam}}\left(\varepsilon\right),\; \rho : \mathord{\text{GlModule}}\left(n, H\right),\; x, \theta,\; s\in \mathbb{N},\; \left[\mathord{\text{hg}} : \mathord{\text{l.HasLargeGap}}\left(A\right)\right],\; h : \mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right),\; \mathord{\text{hx}} : \mathord{\text{l.IsKHighest}}\left(\rho, \mathord{\text{l.lowestKType}}, x\right),\; a,\; \mathord{\text{ha}} : \mathord{\text{ρ.casimirK}}\left(\varepsilon, a\right) = \mathord{\text{ofReal}}\left(\theta\right) \cdot a,\; \mathord{\text{hs}} : \theta - \mathord{\text{l.casimirKValue}}\left(\mathord{\text{l.lowestKType}}\right) \le s,\; \mathord{\text{h0}} : a \in \mathord{\text{ρ.filtration}}\left(\varepsilon, x, s, \mathord{\text{ᗮ}}\right),\; t, \\
a \in \mathord{\text{ρ.filtration}}\left(\varepsilon, x, t, \mathord{\text{ᗮ}}\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma mem_orthogonal_filtration_of_casimirK {n} [Fintype n] {H} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {ε A} {l : HCParam ε} {ρ : GlModule n H} {x θ} (s : ℕ) [hg :
  l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ) (hx : l.IsKHighest ρ l.lowestKType x) a
  (ha : ρ.casimirK ε a = ofReal θ • a) (hs : θ - l.casimirKValue l.lowestKType ≤ s) (h0 :
  a ∈ (ρ.filtration ε x s)ᗮ) t : a ∈ (ρ.filtration ε x t)ᗮ
```

## Lean context

```lean
open Int Calc Complex ComplexOrder Finset Fintype GlModule InnerProductSpace Module Sgn Submodule

variable {n} [Fintype n] {H I} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] (ε : n →
  ℤˣ) (ρ : GlModule n H) (J : I → End ℂ H) {ν : n → ℤ} {l : HCParam ε} {x : H} {y s A} [hg :
  l.HasGap A]

variable {ε} {ρ : GlModule n H} {J : I → End ℂ H} {x : H} {y : _} {s : ℕ} {A : ℝ}

open Matrix.Norms.L2Operator in

attribute [-simp] Module.End.ofNat_apply

attribute [local simp ←] ofReal_pow mul_sum

attribute [local simp] sum_prod_type E_mem_filtration Ring.lie_def add_mul mul_add mul_sub
```
