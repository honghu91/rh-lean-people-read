# Mathematical notes on `PadicDecomposition.lean`

Source file `src/Lib/ClassField/Places/PadicDecomposition.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> Part of: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i) (known result; see
> Lib.PadicHodge.TateSen.NearOne).
> 
> This file: Ax-Sen-Tate: fixed points in C_p are limits of fixed algebraic numbers. Decomposition
> group identified with Galois group of the p-adic completion (Krasner).

## `norm_pow_sub_one_le_norm_sub_one`

**Lemma**

For any parameter $a$, assuming $\left\lVert \zeta \right\rVert$ is less than or equal to $1$ (denoted by $h$), $\left\lVert \zeta^{a} - 1 \right\rVert$ is less than or equal to $\left\lVert \zeta - 1 \right\rVert$.

$$
\begin{gathered}
\forall\, h : \left\lVert \zeta \right\rVert \le 1,\; a, \\
\left\lVert \zeta^{a} - 1 \right\rVert \le \left\lVert \zeta - 1 \right\rVert
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma norm_pow_sub_one_le_norm_sub_one (h : ‖ζ‖ ≤ 1) a : ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖
```

## `norm_zeta_sub_one_pow`

> If ζ is a primitive p^(m+1)-th root of unity in an ultrametric normed field, then ‖ζ −
> 1‖^(p^m(p−1)) = ‖p‖.

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(\zeta, p^{m + 1}\right)$ $h$, $\left\lVert \zeta - 1 \right\rVert^{\varphi\left(p^{m + 1}\right)}$ equals $\left\lVert \left(p : F\right) \right\rVert$.

$$
\begin{gathered}
\forall\, m,\; h : \mathord{\text{IsPrimitiveRoot}}\left(\zeta, p^{m + 1}\right), \\
\left\lVert \zeta - 1 \right\rVert^{\varphi\left(p^{m + 1}\right)} = \left\lVert \left(p : F\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma norm_zeta_sub_one_pow {m} (h : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖(p : F)‖
```

## `pow_le_norm_aeval`

> Let K be algebraically closed, L a normed field over K, f in K[X] with leading coefficient
> a, x in L, r ≥ 0. If ‖x − w‖ ≥ r for every root w of f, then ‖f(x)‖ ≥ ‖a‖ r^(deg f).

**Lemma**

For any parameter $K$, $L$, parameter of type $K\left[X\right]$ $f$, parameter $x$, parameter $r$, assuming $K$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available and an instance of $\mathord{\text{NormedField}}\left(L\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available and $0$ is less than or equal to $r$ (denoted by $\mathord{\text{hr}}$) and For any parameter $w$, if $w$ belongs to $\mathord{\text{f.roots}}$, then $r$ is less than or equal to $\left\lVert x - \mathord{\text{algebraMap}}\left(K, L, w\right) \right\rVert$ (denoted by $h$), $\left\lVert \mathord{\text{algebraMap}}\left(K, L, \mathord{\text{f.leadingCoeff}}\right) \right\rVert \cdot r^{\mathord{\text{f.natDegree}}}$ is less than or equal to $\left\lVert \mathord{\text{aeval}}\left(x, f\right) \right\rVert$.

$$
\begin{gathered}
\forall\, K, L,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\; \left[\mathord{\text{NormedField}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, L\right)\right],\; f : K\left[X\right],\; x,\; r,\; \mathord{\text{hr}} : 0 \le r,\; h : \forall\, w,\quad w \in \mathord{\text{f.roots}} \Longrightarrow r \le \left\lVert x - \mathord{\text{algebraMap}}\left(K, L, w\right) \right\rVert, \\
\left\lVert \mathord{\text{algebraMap}}\left(K, L, \mathord{\text{f.leadingCoeff}}\right) \right\rVert \cdot r^{\mathord{\text{f.natDegree}}} \le \left\lVert \mathord{\text{aeval}}\left(x, f\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma pow_le_norm_aeval {K L} [Field K] [IsAlgClosed K] [NormedField L] [Algebra K L] (f : K[X]) x
    {r} (hr : 0 ≤ r) (h : ∀ w ∈ f.roots, r ≤ ‖x - algebraMap K L w‖) :
    ‖algebraMap K L f.leadingCoeff‖ * r ^ f.natDegree ≤ ‖aeval x f‖
```

## `ax_exists_near_fixed`

> Ax's theorem: for a subgroup J of G_p, every x in C_p fixed by J is within any distance ε > 0 of
> an element of Q̄_p fixed by J.
> 
> Known result: Ax's approximation step of the Ax–Sen–Tate theorem.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 40)**

```lean
lemma ax_exists_near_fixed (J : Subgroup (Gp p)) {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) : x ∈ closure
    (coe' '' fixedField J) := SeminormedAddCommGroup.mem_closure_iff.2 fun ε _ ↦ by_contra fun _ ↦
  have H {k} : ∀ S, #(toFinset S) ≤ 2 ^ k → (∀ g ∈ J, ∀ z, z ∈ S ↔ g z ∈ S) → ∀ z ∈ S, ε / 16 *
    2 ^ ((2 * k.cast + 4) / 2 ^ k : ℝ) ≤ ‖x - z‖ := k.rec (by simp_all [card_le_one]; grind)
    fun k ih S h _ z _ ↦ le_of_pow_le_pow_left₀ k.two_pow_pos.ne' (by simp) (by
    let T := S.toFinset.filter (‖x - coe' ·‖ = ‖x - z‖); let f := ∑ t ∈ T, (X - C t) ^ 2 ^ k
    have hf : f.coeff (2 ^ k) = (#T : ℚ_[p]) := by
      simp [f, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]
    have hT : T.Nonempty := ⟨z, by grind⟩; have := natDegree_eq_of_le_of_coeff_ne_zero (by
      simp [f, natDegree_sum_le_of_forall_le]) (hf.trans_ne (by aesop))
    apply ((pow_le_norm_aeval f _ (by bound) (ih _ (by grind [toFinset_card_le, card_roots']) (by
      simp [f, eval_finsetSum]; introv _ _; rw [← map_eq_zero g, map_sum, sum_equiv g.1]
      <;> simp; grind [smul_coe_Cp, dist_smul, =_ dist_eq_norm]))).trans (by simp_all [f, T,
      ← coe_eq, norm_sum_le_of_forall_le_of_nonneg])).trans'; simp_all [hT.ne_empty,
      leadingCoeff, -map_natCast, norm_eq_zpow_neg_valuation, le_inv_mul_iff₀', NeZero.pos]
    nth_grw 1 [← cast_pow, le_of_dvd hT.card_pos pow_padicValNat_dvd, card_filter_le, h]
    simp [mul_pow, ← rpow_mul_natCast, ← rpow_add_natCast, field]; ring; rfl)
  (denseRange_coe.exists_dist_lt x (by bound : 0 < ε / 16)).rec fun z ↦ by
   grw [dist_eq_norm, ← H ((minpoly ℚ_[p] z).aroots _) lt_log2_self.le] <;> simp (disch :=
    bound) [one_le_rpow, aeval_algEquiv, minpoly.ne_zero_iff, IsGalois.integral]
```

## `exists_algebraic_of_fixed_near_one`

> If x in ℂ_p is fixed by every g in some neighbourhood of the identity of G_p, then x lies in
> the image of Q̄_p in ℂ_p.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 63)**

```lean
lemma exists_algebraic_of_fixed_near_one {x : ℂ_[p]} (hx : ∀ᶠ g : Gp p in nhds 1, g • x = x) :
    ∃ y, x = coe' y := ((krullTopology_mem_nhds_one_iff ..).1 hx).elim fun E ⟨_, h⟩ ↦
    ((E.toSubmodule.map toComplL.1).closed_of_finiteDimensional.closure_subset
    (fixedField_fixingSubgroup E ▸ ax_exists_near_fixed _ h)).imp (by tauto)
```

## `valuation_comap_intQpBar_lt_one`

**Lemma**

$\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(\iota, p\right)$ is less than $1$.

$$
\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(\iota, p\right) < 1
$$

**Lean declaration (line 72)**

```lean
lemma valuation_comap_intQpBar_lt_one :
  ((intQpBar p).comap ι) p < 1
```

## `residueCard_padic`

**Lemma**

$\mathord{\text{residueCard}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{intQpBar}}\left(p\right)\right)$ equals $p$.

$$
\mathord{\text{residueCard}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{intQpBar}}\left(p\right)\right) = p
$$

**Lean declaration (line 75)**

```lean
lemma residueCard_padic : residueCard ℚ_[p] (intQpBar p) = p
```

## `isLocalGalois_padic`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLocalGalois}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{intQpBar}}\left(p\right)\right)$.

$$
\mathord{\text{IsLocalGalois}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{intQpBar}}\left(p\right)\right)
$$

**Lean declaration (line 79)**

```lean
instance isLocalGalois_padic : IsLocalGalois (Gp p) ℚ_[p] (intQpBar p)
```

## `padic_mem_topologicalClosure`

> In a normed field F over ℚ_p, the topological closure of any subfield contains the image of
> ℚ_p.

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{Subfield}}\left(F\right)$ $S$, parameter $x$, assuming an instance of $\mathord{\text{NormedField}}\left(F\right)$ is available and an instance of $\mathord{\text{PadicField}}\left(F, p\right)$ is available, $\mathord{\text{algebraMap}}\left(\mathord{\text{ℚ\_}}\left[p\right], F, x\right)$ belongs to $\mathord{\text{S.topologicalClosure}}$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{NormedField}}\left(F\right)\right],\; \left[\mathord{\text{PadicField}}\left(F, p\right)\right],\; S : \mathord{\text{Subfield}}\left(F\right),\; x, \\
\mathord{\text{algebraMap}}\left(\mathord{\text{ℚ\_}}\left[p\right], F, x\right) \in \mathord{\text{S.topologicalClosure}}
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma padic_mem_topologicalClosure {F} [NormedField F] [PadicField F p] (S : Subfield F) x :
  algebraMap ℚ_[p] F x ∈
  S.topologicalClosure
```

## `denseRange_emb_padicAlgCl`

> Every embedding of Ω, the algebraic closure of ℚ, into ℚ̄_p has dense image.

**Lemma**

$\mathord{\text{DenseRange}}\left(\iota\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\iota\right)
$$

**Lean declaration (line 91)**

```lean
lemma denseRange_emb_padicAlgCl : DenseRange ι
```

## `IsCompletionGroup`

> The homomorphism j : Γ → Gal(Q̄_p over ℚ_p) is an open embedding whose image consists of the
> elements fixing e(K) pointwise.

**Definition of the proposition**

$\mathord{\text{IsOpenEmbedding}}\left(j\right)$ holds and (For any parameter $g$, $g$ belongs to $\mathord{\text{j.range}}$ if and only if (For any parameter $x$, $g\left(e\left(x\right)\right)$ equals $e\left(x\right)$)).

$$
\mathord{\text{IsOpenEmbedding}}\left(j\right) \land \left(\forall\, g,\quad g \in \mathord{\text{j.range}} \iff \left(\forall\, x,\quad g\left(e\left(x\right)\right) = e\left(x\right)\right)\right)
$$

**Lean declaration (line 100)**

```lean
def IsCompletionGroup := IsOpenEmbedding j ∧ ∀ g, g ∈ j.range ↔ ∀ x, g (e x) = e x
```

## `isLocalGalois_localFieldOf`

> If j is an open embedding of the topological group Γ into G_p, then Γ, acting on Q̄_p
> through j, is the absolute Galois group of the fixed field of j(Γ), in the sense of
> `IsLocalGalois` for the integers of Q̄_p.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 105)**

```lean
lemma isLocalGalois_localFieldOf {j : Γ →* Gp p} (hj :
  IsOpenEmbedding j) : let := compHom (PadicAlgCl p) j
  IsLocalGalois Γ (fixedFieldOf j.range) (intQpBar p) := by intro; exact
  { IsClosedEmbedding.compactSpace ⟨hj.1, j.range.isClosed_of_isOpen hj.2⟩, hj.topologicalGroup,
  hj.toHomeomorph.symm.totallyDisconnectedSpace, IsGaloisGroup.of_mulEquiv (j.ofInjective
  hj.1.2) (by tauto), (isLocalGalois_padic.of_finite (id ⟨j.range, hj.2⟩)).1 with
                                mem_decompGroup g := isLocalGalois_padic.4 _, isOpen_stabilizer x :=
                                  hj.continuous.1 _ (isLocalGalois_padic.1.6 x) }
```

## `InducesPlace`

> e : Ω → ℚ̄_p induces A, and j embeds the decomposition group of A openly in Gal(ℚ̄_p over
> ℚ_p), compatibly with e, onto the elements fixing e(K) pointwise.

**Definition of the proposition**

For any parameter $K$, parameter of type $\mathord{\text{ClosurePlace}}$ $A$, parameter $e$, parameter of type $\mathord{\text{decompGroup}}\left(\Gamma, A\right) \mathbin{\text{→*}} \mathord{\text{Gp}}\left(p\right)$ $j$, assuming an instance of $\mathord{\text{MulSemiringAction}}\left(\Gamma, \Omega\right)$ is available and $K$ is a field and an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available, ($\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(e\right)$ equals $A$ and (For any parameter $g$, $x$, $j\left(g, e\left(x\right)\right)$ equals $e\left(\mathord{\text{g.1}} \cdot x\right)$)) and $\mathord{\text{IsCompletionGroup}}\left(\mathord{\text{e.comp}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right), j\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{MulSemiringAction}}\left(\Gamma, \Omega\right)\right],\; K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, \Omega\right)\right],\; A : \mathord{\text{ClosurePlace}},\; e,\; j : \mathord{\text{decompGroup}}\left(\Gamma, A\right) \mathbin{\text{→*}} \mathord{\text{Gp}}\left(p\right), \\
\left(\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(e\right) = A \land \left(\forall\, g, x,\quad j\left(g, e\left(x\right)\right) = e\left(\mathord{\text{g.1}} \cdot x\right)\right)\right) \land \mathord{\text{IsCompletionGroup}}\left(\mathord{\text{e.comp}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right), j\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
def InducesPlace [MulSemiringAction Γ Ω] K [Field K] [Algebra K Ω] (A : ClosurePlace) e (j :
  decompGroup Γ A →* Gp p) := ((intQpBar p).comap e = A ∧ ∀ g x, j g (e x) = e (g.1 • x)) ∧
  IsCompletionGroup (e.comp (algebraMap K Ω)) j
```

## `exists_inducesPlace`

> An embedding ι : Ω → Q̄_p pulling the integers back to A induces an open embedding j of the
> decomposition group of A in Gal(Q̄_p/ℚ_p), with j(g)(ιx) = ι(gx), whose image consists of
> the automorphisms fixing ι(K) pointwise.

**Lemma**

For any parameter $\iota$, $A$, assuming an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available and $\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(\iota\right)$ equals $A$ (denoted by $h$), There exists parameter $j$ such that $\mathord{\text{InducesPlace}}\left(\left(\Gamma := \Gamma\right), K, A, \iota, j\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField}}\left(K\right)\right],\; \iota, A,\; h : \mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(\iota\right) = A, \\
\exists\, j,\quad \mathord{\text{InducesPlace}}\left(\left(\Gamma := \Gamma\right), K, A, \iota, j\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma exists_inducesPlace [NumberField K] {ι A} (h : (intQpBar p).comap ι = A) :
    ∃ j, InducesPlace (Γ := Γ) K A ι j
```

## Lean context

```lean
open Nat Polynomial Finset InfiniteGalois IntermediateField IsAlgClosed IsPrimitiveRoot
  IsUltrametricDist Multiset Padic PadicComplex Real UniformSpace.Completion

variable {F} [NormedField F] [IsUltrametricDist F] {ζ : F} {p : ℕ} [Fact p.Prime]

open Subtype decompGroup MulSemiringAction PadicInt Set Topology

variable {p : _} [Fact (Nat.Prime p)] (ι : Ω →+* PadicAlgCl p) {K} [Field K] {Γ} [Group Γ]
  [TopologicalSpace Γ] (e : K →+* PadicAlgCl p) (j : Γ →* Gp p)

variable (K Γ) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
```
