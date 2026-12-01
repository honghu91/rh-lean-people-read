# Mathematical notes on `PartialDerivComm.lean`

Source file `src/Lib/General/LinearAlgebra/PartialDerivComm.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Known result: Amitsur's formula for the characteristic polynomial of a sum (integrality
> consequence). Only the integrality consequence is treated, namely that if an algebra is spanned by
> elements whose characteristic polynomials have coefficients in a smaller ring, then all its elements
> have this property. This also holds for square matrices over the algebra, read as block matrices.
> Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices, Linear and Multilinear
> Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of pseudocharacters, 2014,
> (1.5).
> 
> Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
> result; see Lib.Adelic.Hecke.ClassMean).
> 
> This file: Characteristic polynomials over a subring pass from spanning elements to the whole
> algebra. Abstract Hecke operators, level eigenspaces, weighted class sums, indices of compact open
> subgroups. Jacobi's formula: derivative of the determinant at the identity is the trace.

## `exists_adjugate_of_charpoly_mem`

**Lemma**

For any parameter of type $\Lambda \mathbin{\text{→ₐ}_{B}} \mathord{\text{Matrix}}\left(n, n, A\right)$ $\rho$, parameter $w$, assuming For any parameter $w$, $k$, $\rho\left(w\right).\mathord{\text{charpoly.coeff}}\left(k\right)$ belongs to $\mathord{\text{algebraMap}}\left(B, A\right).\mathord{\text{range}}$ (denoted by $c$), There exists parameter $v$, $F$ such that $\rho\left(w\right).\mathord{\text{det}}$ equals $\mathord{\text{algebraMap}}\left(B, A, F\right)$ and ($\rho\left(v \cdot w\right)$ equals $\rho\left(F \cdot 1\right)$ and $\rho\left(w\right) \cdot \rho\left(v\right)$ equals $F \cdot 1$).

$$
\begin{gathered}
\forall\, \rho : \Lambda \mathbin{\text{→ₐ}_{B}} \mathord{\text{Matrix}}\left(n, n, A\right),\; c : \forall\, w, k,\quad \rho\left(w\right).\mathord{\text{charpoly.coeff}}\left(k\right) \in \mathord{\text{algebraMap}}\left(B, A\right).\mathord{\text{range}},\; w, \\
\exists\, v, F,\quad \rho\left(w\right).\mathord{\text{det}} = \mathord{\text{algebraMap}}\left(B, A, F\right) \land \rho\left(v \cdot w\right) = \rho\left(F \cdot 1\right) \land \rho\left(w\right) \cdot \rho\left(v\right) = F \cdot 1
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma exists_adjugate_of_charpoly_mem (ρ : Λ →ₐ[B] Matrix n n A)
    (c : ∀ w k, (ρ w).charpoly.coeff k ∈ (algebraMap B A).range) w :
    ∃ v F, (ρ w).det = algebraMap B A F ∧ ρ (v * w) = ρ (F • 1) ∧ ρ w * ρ v = F • 1
```

## `amitsur_charpoly_mem_of_span`

> From Amitsur's formula: let ρ be a B-algebra map from Λ to square matrices over a commutative
> B-algebra A. If Λ is spanned over B by elements s with char ρ(s) defined over the image of
> B, then every ρ(w) has this property.
> 
> Known result: Amitsur's formula for the characteristic polynomial of a sum (integrality
> consequence).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 38)**

```lean
lemma amitsur_charpoly_mem_of_span (ρ : Λ →ₐ[B] Matrix n n A) (hρ :
  span B {s | ∀ k, (ρ s).charpoly.coeff k
  ∈ (algebraMap B A).range} = ⊤) w k : (ρ w).charpoly.coeff k ∈ (algebraMap B A).range := by
  let e := revAt (ρ w).charpoly.natDegree k + 1
  let R := (aeval (R := B) (root (@X A _ ^ e))).range
  let t : R := ⟨_, X, rfl⟩
  let f := ((ofAlgHom B (X ^ e)).mapMatrix.comp ρ).liftEquiv B R _ _
  have H s (c : R) : (1 - c • f (1 ⊗ₜ s)).det = (ρ s).charpoly.reverse.aeval c.1 := by simp [f,
    reverse_charpoly, charpolyRev, AlgHom.map_det, R.smul_def, map_sub, Matrix.map_smul', comp_def]
  cases (Nat.decreasingInduction (fun j _ Q γ ↦ closure_induction (x := γ) (by simp) (by simp_all
    [← add_assoc, -map_add]) (fun c x ⟨s, hs, e⟩ β h ↦ let ⟨_, b⟩ := (lifts_iff_coeff_lifts _).2 hs
    sub_add_cancel (β + _) _ ▸ Q (β * c • x) _ (by
    convert (det_mul ..).symm.subst (mul_mem h ((H s (t ^ j.succ * c)).substr
      (by simp [reverse, ← b, reflect_map, -MulMemClass.coe_mul])))
    simp [← e, mul_sub, sub_mul]; module)) ((hρ ▸ baseChange_span R _ :).le
    (by simp))) (by simp [R.smul_def, t, ← mk_X, ← map_pow]) e.zero_le : ∀ γ β,
    (1 - t • f β).det ∈ R → (1 - t • f (β + t ^ 0 • γ)).det ∈ R) (1 ⊗ₜ w) 0 (by simp)
  simp_all [aeval_eq_of_algebra, t, X_pow_dvd_iff, coeff_reverse]
  grind [revAt_invol]
```

## `charpoly_smul_coeff`

> For an n × n matrix M over a commutative ring and a scalar a, the coefficient of X^k in the
> characteristic polynomial of aM is a^(n−k) times that for M, with n − k truncated at 0.

**Lemma**

For any parameter $a$, parameter of type $\mathord{\text{Matrix}}\left(n, n, A\right)$ $M$, parameter $k$, $\left(a \cdot M\right).\mathord{\text{charpoly.coeff}}\left(k\right)$ equals $a^{\mathord{\text{card}}\left(n\right) - k} \cdot \mathord{\text{M.charpoly.coeff}}\left(k\right)$.

$$
\begin{gathered}
\forall\, a,\; M : \mathord{\text{Matrix}}\left(n, n, A\right),\; k, \\
\left(a \cdot M\right).\mathord{\text{charpoly.coeff}}\left(k\right) = a^{\mathord{\text{card}}\left(n\right) - k} \cdot \mathord{\text{M.charpoly.coeff}}\left(k\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma charpoly_smul_coeff a (M : Matrix n n A) k :
    (a • M).charpoly.coeff k = a ^ (card n - k) * M.charpoly.coeff k
```

## `herm_represents_one`

> A Hermitian form that is not negative semidefinite on a subspace `S` represents `1` on `S`.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 71)**

```lean
lemma herm_represents_one {m} [Fintype m] {β : Matrix m m ℂ} (h : β.IsHermitian) (S : Submodule ℂ _)
    (n : ¬∀ v ∈ S, star v ⬝ᵥ β *ᵥ v ≤ 0) : ∃ v ∈ S, star v ⬝ᵥ β *ᵥ v = 1 := by
  obtain ⟨⟨v, k, n⟩, _⟩ := not_forall₂.1 n, h.im_star_dotProduct_mulVec_self
  exists _, S.smul_mem (√(star v ⬝ᵥ β *ᵥ v).re)⁻¹ k
  simp_all [Complex.le_def, Complex.ext_iff]; grind
```

## `HasLargeSplit`

> The exponent D is a sum of k exponents α_b with r ≤ ∏_b N(α_b).

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 78)**

```lean
def HasLargeSplit {X : Type} (N : (X →₀ ℕ) → NNReal) k D (r : ℝ) := ∃ α :
    Fin k → _, ∑ b, α b = D ∧ r ≤ ∏ b, N (α b)
```

## `Instance 1`

> A representation is applied to a group element.

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{Rep}}\left(A, G\right), \left(G \to \mathord{\text{Module.End}}\left(A, \mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{Rep}}\left(A, G\right), \left(G \to \mathord{\text{Module.End}}\left(A, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 84)**

```lean
instance : CoeFun (Rep A G) (G → Module.End A ·)
```

## `rightRegular`

> The right regular representation of G on functions G → W: (g·F)(x) = F(xg).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 87)**

```lean
@[simps! apply_apply] def rightRegular : Representation A G (G → W) := by
  use! fun g ↦ .funLeft A W (· * g) <;> aesop (add simp mul_assoc)
```

## `levelSpace`

> For a representation π of G, a subgroup K and a character χ of K, the submodule of vectors v
> with π(k)v = χ(k)v for all k in K.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 94)**

```lean
def levelSpace (χ : K →* A := 1) : Submodule A W := by
  use! {v | ∀ k, π k.1 v = χ k • v} <;> simp_all [smul_comm (χ _)]
```

## `heckeFun`

> For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives g of G/K
> (zero if infinitely many terms are nonzero): the action of f for vol K = 1.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 99)**

```lean
noncomputable def heckeFun (f : G → A) : Module.End A W := ∑ᶠ q : G ⧸ K, f q.out • π q.out
```

## `heckeCoset`

> The Hecke operator of the double coset KgK: the sum of π(h) over chosen representatives h of
> the cosets hK in KgK.

**Definition**

Given parameter $g$, define $\mathord{\text{heckeCoset}}\left(g\right)$ as $\mathord{\text{heckeFun}}\left(\pi, K, \mathord{\text{doubleCoset}}\left(g, K, K\right).\mathord{\text{indicator}}\left(1\right)\right)$.

$$
\mathord{\text{heckeCoset}}\left(g\right) = \mathord{\text{heckeFun}}\left(\pi, K, \mathord{\text{doubleCoset}}\left(g, K, K\right).\mathord{\text{indicator}}\left(1\right)\right)
$$

**Lean declaration (line 103)**

```lean
noncomputable def heckeCoset g := heckeFun π K ((doubleCoset g K K).indicator 1)
```

## `classAut`

> The subgroup Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK.

**Definition**

Given parameter $g$, define $\mathord{\text{classAut}}\left(g\right)$ as $\Gamma \sqcap \mathord{\text{K'.comap}}\left(\mathord{\text{MulAut.conj}}\left(g^{-1}\right).\mathord{\text{toMonoidHom}}\right)$.

$$
\mathord{\text{classAut}}\left(g\right) = \Gamma \sqcap \mathord{\text{K'.comap}}\left(\mathord{\text{MulAut.conj}}\left(g^{-1}\right).\mathord{\text{toMonoidHom}}\right)
$$

**Lean declaration (line 106)**

```lean
def classAut g := Γ ⊓ K'.comap (MulAut.conj g⁻¹).toMonoidHom
```

## `DoubleCosets`

> The set Γ\G/K of double cosets of a group G with respect to subgroups Γ and K.

**Abbreviation**

define $\mathord{\text{DoubleCosets}}$ as $\mathord{@}\mathord{\text{Quotient}}\left(G, \mathord{\text{\_}}, \Gamma, K'\right)$.

$$
\mathord{\text{DoubleCosets}} = \mathord{@}\mathord{\text{Quotient}}\left(G, \mathord{\text{\_}}, \Gamma, K'\right)
$$

**Lean declaration (line 109)**

```lean
abbrev DoubleCosets := @Quotient G _ Γ K'
```

## `mem_levelSpace`

**Lemma**

For any parameter $\chi$, $v$, $v$ belongs to $\mathord{\text{levelSpace}}\left(\pi, K, \chi\right)$ if and only if (For any parameter $k$, $\pi\left(\mathord{\text{k.1}}, v\right)$ equals $\chi\left(k\right) \cdot v$).

$$
\begin{gathered}
\forall\, \chi, v, \\
v \in \mathord{\text{levelSpace}}\left(\pi, K, \chi\right) \iff \left(\forall\, k,\quad \pi\left(\mathord{\text{k.1}}, v\right) = \chi\left(k\right) \cdot v\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
@[simp] lemma mem_levelSpace {χ v} : v ∈ levelSpace π K χ ↔ ∀ k, π k.1 v = χ k • v
```

## `map_mem_levelSpace_of_commute`

**Lemma**

For any parameter $\chi$, $v$, $a$, if $v$ belongs to $\mathord{\text{levelSpace}}\left(\pi, K, \chi\right)$ and (For any parameter of type $K$ $k$, $\mathord{\text{Commute}}\left(\pi\left(k\right), a\right)$ holds), then $a\left(v\right)$ belongs to $\mathord{\text{levelSpace}}\left(\pi, K, \chi\right)$.

$$
\begin{gathered}
\forall\, \chi, v, a, \\
v \in \mathord{\text{levelSpace}}\left(\pi, K, \chi\right)\;\Longrightarrow \\
\left(\forall\, k : K,\quad \mathord{\text{Commute}}\left(\pi\left(k\right), a\right)\right)\;\Longrightarrow \\
a\left(v\right) \in \mathord{\text{levelSpace}}\left(\pi, K, \chi\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma map_mem_levelSpace_of_commute {χ v a} : v ∈ levelSpace π K χ → (∀ k : K, Commute (π k) a) →
  a v ∈ levelSpace π K χ
```

## `mem_classAut`

**Lemma**

For any parameter $g$, $\gamma$, $\gamma$ belongs to $\mathord{\text{classAut}}\left(H, K, g\right)$ if and only if ($\gamma$ belongs to $H$ and $g^{-1} \cdot \gamma \cdot g$ belongs to $K$).

$$
\begin{gathered}
\forall\, g, \gamma, \\
\gamma \in \mathord{\text{classAut}}\left(H, K, g\right) \iff \gamma \in H \land g^{-1} \cdot \gamma \cdot g \in K
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
@[simp] lemma mem_classAut {g γ} : γ ∈ classAut H K g ↔ γ ∈ H ∧
  g⁻¹ * γ * g ∈ K
```

## `exists_eq_map_mul_rep_mul`

> Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K. Then every g
> in G is e(γ) r(c) k for some class c, γ ∈ Δ, k ∈ K.

**Lemma**

For any parameter of type $\Delta \mathbin{\text{→*}} G$ $e$, parameter $K$, parameter of type $\mathord{\text{\_}} \to G$ $r$, parameter $g$, assuming For any parameter $c$, $\mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{e.range}}, K, r\left(c\right)\right)$ equals $c$ (denoted by $\mathord{\text{hr}}$), There exists parameter $c$, $\gamma$ such that There exists parameter of type $K$ $k$ such that $g$ equals $e\left(\gamma\right) \cdot r\left(c\right) \cdot k$.

$$
\begin{gathered}
\forall\, e : \Delta \mathbin{\text{→*}} G,\; K,\; r : \mathord{\text{\_}} \to G,\; \mathord{\text{hr}} : \forall\, c,\quad \mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{e.range}}, K, r\left(c\right)\right) = c,\; g, \\
\exists\, c, \gamma,\quad \exists\, k : K,\quad g = e\left(\gamma\right) \cdot r\left(c\right) \cdot k
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma exists_eq_map_mul_rep_mul (e : Δ →* G) K {r : _ → G} (hr : ∀ c, DoubleCoset.mk e.range K
  (r c) = c) g : ∃ c γ, ∃ k : K, g = e γ * r c * k
```

## `eq_and_eq_one_of_doubleCoset_rep`

> Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K, and let Δ act
> freely at the point r(d)K of G/K. Then e(γ) r(d)K = r(c)K only for c = d and γ = 1.

**Lemma**

For any parameter of type $\Delta \mathbin{\text{→*}} G$ $e$, parameter of type $\mathord{\text{\_}} \to G$ $r$, parameter $c$, $d$, parameter $\gamma$, assuming For any parameter $c$, $\mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{e.range}}, K, r\left(c\right)\right)$ equals $c$ (denoted by $\mathord{\text{hr}}$) and For any parameter $\gamma$, if $r\left(d\right)^{-1} \cdot e\left(\gamma\right) \cdot r\left(d\right)$ belongs to $K$, then $\gamma$ equals $1$ (denoted by $h$) and $r\left(c\right)^{-1} \cdot e\left(\gamma\right) \cdot r\left(d\right)$ belongs to $K$ (denoted by $H$), $c$ equals $d$ and $\gamma$ equals $1$.

$$
\begin{gathered}
\forall\, e : \Delta \mathbin{\text{→*}} G,\; r : \mathord{\text{\_}} \to G,\; \mathord{\text{hr}} : \forall\, c,\quad \mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{e.range}}, K, r\left(c\right)\right) = c,\; c, d,\; h : \forall\, \gamma,\quad r\left(d\right)^{-1} \cdot e\left(\gamma\right) \cdot r\left(d\right) \in K \Longrightarrow \gamma = 1,\; \gamma,\; H : r\left(c\right)^{-1} \cdot e\left(\gamma\right) \cdot r\left(d\right) \in K, \\
c = d \land \gamma = 1
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma eq_and_eq_one_of_doubleCoset_rep {e : Δ →* G} {r : _ → G} (hr : ∀ c, DoubleCoset.mk e.range K
  (r c) = c) {c d} (h : ∀ γ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1) γ (H : (r c)⁻¹ * e γ * r d ∈ K) : c =
  d ∧ γ = 1
```

## `classSum`

> The class sum of f: the sum over the double cosets c in Γ\G/K of f(g_c)/#(Γ ∩ g_c K g_c⁻¹),
> g_c a chosen representative.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 135)**

```lean
noncomputable def classSum [Module ℚ W] Γ K (f : G → W) := ∑ᶠ c,
    (Nat.card (classAut Γ K (c : Quotient Γ K).out) : ℚ)⁻¹ • f c.out
```

## `isLocallyConstant_of_eventually_mul`

> A function on a topological group that is invariant under right translation by all elements
> of a neighbourhood of 1 is locally constant.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 142)**

```lean
@[to_additive] lemma isLocallyConstant_of_eventually_mul {X}
  {f : G → X} (e : ∀ᶠ k in nhds 1, ∀ x, f (x * k) = f x) :
  IsLocallyConstant f := (iff_eventually_eq f).2 (map_mul_left_nhds_one · ▸ e.mono (by tauto))
```

## `finite_quotient_image_of_isCompact`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 148)**

```lean
lemma finite_quotient_image_of_isCompact {C} (h : @IsCompact G _ C) :
  ((↑) '' C : Set (G ⧸ H)).Finite :=
  (@isCompact_iff_finite _ _ _ (QuotientGroup.discreteTopology hH)).1 (h.image (by tauto))
```

## `IsCompact.relIndex_ne_zero`

**Lemma**

$\mathord{\text{H.relIndex}}\left(K\right)$ does not equal $0$.

$$
\mathord{\text{H.relIndex}}\left(K\right) \ne 0
$$

**Lean declaration (line 154)**

```lean
@[to_additive relIndex_ne_zero_add] lemma IsCompact.relIndex_ne_zero : H.relIndex K ≠ 0
```

## `relIndex_mul_measure_inf`

> For a left invariant Borel measure μ on a Hausdorff topological group, a compact subgroup K
> and an open subgroup H, one has [K : H ∩ K]·μ(H ∩ K) = μ(K).

**Lemma**

$\mathord{\text{H.relIndex}}\left(K\right) \cdot \mu\left(\uparrow \left(H \sqcap K\right)\right)$ equals $\mu\left(K\right)$.

$$
\mathord{\text{H.relIndex}}\left(K\right) \cdot \mu\left(\uparrow \left(H \sqcap K\right)\right) = \mu\left(K\right)
$$

**Lean declaration (line 162)**

```lean
@[to_additive] lemma relIndex_mul_measure_inf : H.relIndex K * μ ↑(H ⊓ K) = μ K
```

## `measure_inter_eq_inv_relIndex`

**Lemma**

assuming $\mu\left(K\right)$ equals $1$ (denoted by $h$), $\mu\left(H \cap K\right)$ equals $\left(\uparrow \mathord{\text{H.relIndex}}\left(K\right)\right)^{-1}$.

$$
\begin{gathered}
\forall\, h : \mu\left(K\right) = 1, \\
\mu\left(H \cap K\right) = \left(\uparrow \mathord{\text{H.relIndex}}\left(K\right)\right)^{-1}
\end{gathered}
$$

**Lean declaration (line 167)**

```lean
@[to_additive measure_inter_eq_inv_relIndex_add] lemma measure_inter_eq_inv_relIndex (h : μ K = 1) :
  μ (H ∩ K) = (↑(H.relIndex K))⁻¹
```

## `hasDerivAt_det`

> Jacobi's formula at the identity: if a curve γ of complex n×n matrices has γ(s) = 1 and
> derivative Y at s, then t ↦ det γ(t) has derivative tr Y at s.

**Lemma**

For any parameter of type $\mathbb{R} \to \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $\gamma$, parameter $Y$, $s$, parameter of type $\mathord{\text{HasDerivAt}}\left(\gamma, Y, s\right)$ $h$, assuming $\gamma\left(s\right)$ equals $1$ (denoted by $e$), $\mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.det}}\right), \mathord{\text{Y.trace}}, s\right)$ holds.

$$
\begin{gathered}
\forall\, \gamma : \mathbb{R} \to \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right),\; Y, s,\; e : \gamma\left(s\right) = 1,\; h : \mathord{\text{HasDerivAt}}\left(\gamma, Y, s\right), \\
\mathord{\text{HasDerivAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.det}}\right), \mathord{\text{Y.trace}}, s\right)
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma hasDerivAt_det {γ : ℝ → Matrix n n ℂ} {Y s} (e : γ s = 1) (h : HasDerivAt γ Y s) :
    HasDerivAt (γ · |>.det) Y.trace s
```

## `pderiv_comm`

**Lemma**

For any parameter $\sigma$, parameter $a$, $b$, parameter of type $\mathord{\text{MvPolynomial}}\left(\sigma, B\right)$ $p$, $\mathord{\text{p.pderiv}}\left(b\right).\mathord{\text{pderiv}}\left(a\right)$ equals $\mathord{\text{p.pderiv}}\left(a\right).\mathord{\text{pderiv}}\left(b\right)$.

$$
\begin{gathered}
\forall\, \sigma,\; a, b,\; p : \mathord{\text{MvPolynomial}}\left(\sigma, B\right), \\
\mathord{\text{p.pderiv}}\left(b\right).\mathord{\text{pderiv}}\left(a\right) = \mathord{\text{p.pderiv}}\left(a\right).\mathord{\text{pderiv}}\left(b\right)
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma pderiv_comm {σ} a b (p : MvPolynomial σ B) : (p.pderiv b).pderiv a = (p.pderiv a).pderiv
    b
```

## Lean context

```lean
open Polynomial AdjoinRoot ComplexOrder DoubleCoset Fintype Function IsLocallyConstant Matrix
  MeasureTheory Submodule

variable {B A n Λ} [CommRing B] [CommRing A] [Fintype n] [Algebra B A] [Ring Λ] [Algebra B Λ]

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

attribute [simp↓ low] finsum_eq_sum_of_fintype

variable {A G W} (π : Representation A G W) (K Γ K' : Subgroup G)

variable {K H : Subgroup G} {Δ} [Group Δ] {π : Representation A G W}

variable [TopologicalSpace G] [IsTopologicalGroup G] (hK : @IsCompact G _ K) (hH : @IsOpen G _ H)

include hH

include hK

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]

omit hK hH
```
