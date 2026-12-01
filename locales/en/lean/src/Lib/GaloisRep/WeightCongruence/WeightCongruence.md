# Mathematical notes on `WeightCongruence.lean`

Source file `src/Lib/GaloisRep/WeightCongruence/WeightCongruence.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
> eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
> different weight gaps at some embeddings and a prescribed character on the level, such as a wild
> type. There is no completed cohomology here, and there are no congruences modulo powers of l.
> Source: M. Emerton, V. Paškūnas, On the density of supercuspidal points of fixed regular weight, J.
> Éc. polytech. Math. 7 (2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and
> supercuspidal representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).
> 
> Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The form
> here is for scalar-valued functions on a compact space over an ultrametric normed field. A
> continuous function that agrees with some member of a subspace on each level set of the subspace's
> multipliers lies in the closure of the subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass
> theorem in fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued
> Functions (1977) and Topics in Functional Analysis over Valued Division Rings (1982).
> 
> This file: Ultrametric Stone-Weierstrass for modules; density of matrix coefficients of lacunary
> weights. The l-adic model of an algebraic modular form: weight moved to l. Chebotarev uniqueness: a
> Hecke system determines the trace of attached representations. A form is an l-adic uniform limit of
> typed forms with free weights.

## `stoneWeierstrass_ultrametric`

> Ultrametric Stone–Weierstrass for a module (multipliers and patching): X compact; if for every
> point a some element of N agrees with φ wherever all multipliers of N take their values at a, then φ
> lies in the closure of N.
> 
> Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form).

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(k, C, \left(X, k\right)\right)$ $N$, parameter $\varphi$, assuming For any parameter $a$, There exists parameter $d$ such that $d$ belongs to $N$ and (For any parameter $x$, if (For any parameter $u$, if $u$ belongs to $\frac{N}{N}$, then $u\left(x\right)$ equals $u\left(a\right)$), then $\varphi\left(x\right)$ equals $d\left(x\right)$) (denoted by $h$), For any parameter $\varepsilon$, if $\varepsilon$ is greater than $0$, then There exists parameter $g$ such that $g$ belongs to $N$ and $\left\lVert \varphi - g \right\rVert$ is less than or equal to $\varepsilon$.

$$
\begin{gathered}
\forall\, N : \mathord{\text{Submodule}}\left(k, C, \left(X, k\right)\right),\; \varphi,\; h : \forall\, a,\quad \exists\, d,\quad d \in N \land \left(\forall\, x,\quad \left(\forall\, u,\quad u \in \frac{N}{N} \Longrightarrow u\left(x\right) = u\left(a\right)\right) \Longrightarrow \varphi\left(x\right) = d\left(x\right)\right), \\
\forall\, \varepsilon, \\
\varepsilon > 0\;\Longrightarrow \\
\exists\, g,\quad g \in N \land \left\lVert \varphi - g \right\rVert \le \varepsilon
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma stoneWeierstrass_ultrametric (N : Submodule k C(X, k)) φ (h : ∀ a, ∃ d ∈ N, ∀ x,
    (∀ u ∈ N / N, u x = u a) → φ x = d x) : ∀ ε > 0, ∃ g ∈ N, ‖φ - g‖ ≤ ε
```

## `mem_uniformClosure_weylRep_coeff`

> Let k ⊃ ℚ_l be algebraically closed and ultrametric, X compact, z: X → ∏_τ GL_N(k)
> continuous with entries in one finite extension L of ℚ_l. Every continuous φ factoring
> through z is a uniform limit of combinations of matrix coefficients of `weylRep` at z, for
> weights with λ_{τ,j} + N − j free at each τ.
> 
> Known result: Density of algebraic vectors, congruences to supercuspidal types; limits of
> eigensystems.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 80)**

```lean
lemma mem_uniformClosure_weylRep_coeff {l N Φ} [Fact l.Prime] [Algebra ℚ_[l] k] [a : IsAlgClosed k]
    [Fintype Φ] (z : C(X, Φ → GL _ k)) (L : IntermediateField ℚ_[l] k) [Module.Finite ℚ_[l] L] (hL :
  ∀ γ τ i j, z γ τ i j ∈ L) {φ} (hφ : Continuous φ) (hi : φ.FactorsThrough z) :
  φ ∈ uniformClosure {ψ | ∃ κ e, ∃ β ξ : WeylIndex (Fin N) κ → k, (∀ τ, FreeInts fun j : Fin
  N ↦ -∑ h ∈ Ioo ↑j N, (κ τ h + 1)) ∧ ψ = fun γ ↦ β ⬝ᵥ weylRep κ e (z γ) *ᵥ ξ} := by
  have f (y : Fin N → ℕ) (l : ∀ i, ∀ j > i, y j < y i / (N + 1) ^ 2) : FreeInts (-y ·) := fun d o ↦
    StrictAntiOn.injOn (α := Lex _) (by
    rintro (α : _ →₀ ℕ) rfl (β : _ →₀ ℕ) (_ : _ = _) (⟨j, H⟩ : α.Lex _ _ β)
    have := sum_mono fun i ↦ show α i * y i + α i + ite (i = j) (y j + 1) 0 ≤ β i * y i + β i + α i
      * (y j / (N + 1) ^ 2) by
      grind [mt (Nat.mul_le_mul_left (α i) ∘ l j i), mul_le_mul_left H.2 (y j)]
    simp [← sum_mul] at *; grw [o, Nat.mul_div_le] at this; bound)
  have ⟨v, hv⟩ := @exists_linearIndependent_of_le_rank L k _ _ _ N (not_lt.1 fun h ↦ by
    obtain := rank_lt_aleph0_iff.1 (h.trans (by simp)), @Finite.trans ℚ_[l] L k
    grind [finrank_pos, Int.eq_zero_of_abs_lt_dvd ⟨_, by simpa [Algebra.norm_natCast] using
      congr((Algebra.norm ℚ_[l] $((a.exists_pow_nat_eq l
      (finrank ℚ_[l] k).succ_pos).choose_spec.symm)).valuation)⟩])
  let y (x : (Σ _ : Φ, Fin N) × ℕ) := ite (x.2 ≤ x.1.2) (v x.1.2) 0
  let κ (d : Φ → ℕ) τ h := (N + 1) ^ (4 * (N - h)) + ite (h = 1) (d τ) 0
  let E F : C(X, k) := ⟨fun γ ↦
    (rowSubst (z γ ·|>.1) F).eval y, by simp [rowSubst, eval₂_eq]; fun_prop⟩
  let w := ∏ τ, @tableauPoly _ _ k _ (N + 1) (κ 0 τ) (Sigma.mk τ) fun h _ ↦ Fin.castLE h.is_le
  refine mem_uniformClosure.2 fun ε o ↦ (stoneWeierstrass_ultrametric (span k {E F | (d) (F ∈ nabla
    k _ (diagramWeight _ (κ d)))}) ⟨φ, hφ⟩ (fun γ ↦ ⟨_, subset_span ⟨0, _,
    smul_mem _ (φ γ / w.eval y) (rowSubst_mem_nabla (z γ ·)⁻¹ (prod_tableauPoly_mem_nabla : w ∈ _)),
    rfl⟩, fun δ h ↦ fun t ↦ by simp +zetaDelta [t, hi t, rowSubst_rowSubst, tableauPoly,
    prod_eq_zero_iff, BlockTriangular, hv.ne_zero, det_of_isLowerTriangular] (funext fun τ ↦
    Units.ext (ext fun a b ↦ congr($(linearIndependent_iffₛ.1 hv (⟨_, hL δ τ a ·⟩)
    (⟨_, hL γ τ a ·⟩) (h (E (.X (⟨τ, a⟩, 0))) (mapsTo_span (f := .mulLeft ..) ?_) |> (by simpa [E,
    rowSubst] using! ·)) b).1)))⟩) ε o).imp' _ fun _ ↦ .imp (mapsTo_span (f :=
    coeFnLinearMap _) ?_ ·) (norm_le _ o.le).1 <;> rintro _ ⟨d, F, c, rfl⟩
  · use d + Pi.single τ 1, minor _ ![⟨τ, a⟩] * F, ?_, ext (by simp [E])
    convert SetLike.mul_mem_graded (minor_mem_nabla (Fin.forall_fin_one.2 rfl)) c; ext ⟨⟩
    simp [diagramWeight_apply, κ]; grind [a.2]
  exact (nabla_le_span_nablaBasis_mul_detPow _ (by simpa [diagramWeight, sum_range_succ] using
    c)).elim fun β h ↦ ⟨_, (κ d · N), β,
    (eval y <| nablaBasis k _ _ · * detPow k _ (κ d · N)), fun τ ↦ f _ fun i j h ↦ by
    grw [← single_le_sum (a := j.1), add_assoc, ← le_self_add, Nat.pow_div, ← mul_pow_sub_one,
      sum_le_card_nsmul, smul_eq_mul, mul_lt_mul_iff_left₀]
    any_goals grind [Nat.card_Ioo]
    simp +contextual (disch := grind) [κ, ite_eq_right, pow_lt_pow_right₀],
    funext (by simp [E, ← h, weylRep,
    mulVec, dotProduct, mul_sum, Units.smul_def, sum_mul, mul_assoc, linearCombination_apply])⟩
```

## `padicComponents`

> The homomorphism sending g to the family, over infinite places v, of its component at the
> place induced by x ↦ ιΦ_v(x̄), read in GL_n(Q̄_l).

**Definition**

define $\mathord{\text{padicComponents}}$ as $\left(\left\langle \mathord{\text{.pi}}\left(v \mapsto \mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{exists\_placeOfEmb\_extension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{toRingHom}}\left(\mathord{\text{ιℓ}}\right), v\right)\right).\mathord{\text{choose}}\right).\mathord{\text{comp}}\left(\mathord{\text{Gf.atPlace}}\left(\mathord{\text{\_}}\right)\right)\right), \mathord{\text{continuous\_pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{continuous\_adeleExtension}}\left(\mathord{\text{\_}}\right).\mathord{\text{generalLinearGroup\_map.continuousOn.domRestrict}}\right) \right\rangle : \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{ₜ}} \cdot \mathord{\text{\_}}\right)$.

$$
\mathord{\text{padicComponents}} = \left(\left\langle \mathord{\text{.pi}}\left(v \mapsto \mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{exists\_placeOfEmb\_extension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{toRingHom}}\left(\mathord{\text{ιℓ}}\right), v\right)\right).\mathord{\text{choose}}\right).\mathord{\text{comp}}\left(\mathord{\text{Gf.atPlace}}\left(\mathord{\text{\_}}\right)\right)\right), \mathord{\text{continuous\_pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{continuous\_adeleExtension}}\left(\mathord{\text{\_}}\right).\mathord{\text{generalLinearGroup\_map.continuousOn.domRestrict}}\right) \right\rangle : \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{ₜ}} \cdot \mathord{\text{\_}}\right)
$$

**Lean declaration (line 130)**

```lean
@[simps! -isSimp toFun] def padicComponents := (⟨.pi fun v ↦ (GeneralLinearGroup.map
  (exists_placeOfEmb_extension (weightEmbedding (toRingHom ιℓ) v)).choose).comp (Gf.atPlace _),
  continuous_pi fun _ ↦
  (continuous_adeleExtension _).generalLinearGroup_map.continuousOn.domRestrict⟩ : Gf E n →ₜ* _)
```

## `padicModel`

> The ι-semilinear map sending f to the l-adic function g ↦ M ρ_{κ'}(z(g))⁻¹ ι(f(g)), with z =
> `padicComponents`, viewed as a function of g and a coordinate.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 137)**

```lean
def padicModel M := (⟨⟨fun f x ↦ (M *ᵥ weylRep κ'.1 κ'.2 (padicComponents x.1)⁻¹ *ᵥ ιℓ ∘ f x.1)
  x.2, by aesop⟩, by simp [_root_.funext_iff, entrywise, Finset.mul_sum, mul_left_comm]⟩ :
  (Gf E n → _) →ₛₗ[toRingHom ιℓ] _ × WeylIndex n κ.1 → _)
```

## `padicComponents_embFin`

**Lemma**

For any parameter $\gamma$, $x$, $\mathord{\text{ιℓ}} \circ \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\mathord{\text{κ.1}}, \mathord{\text{κ.2}}, \gamma, x\right)$ equals $\mathord{\text{weylRep}}\left(\mathord{\text{\_}}, \mathord{\text{κ.2}}, \mathord{\text{padicComponents}}\left(\mathord{\text{stdEmbFin}}\left(\gamma\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{ιℓ}}\right) \circ x$.

$$
\begin{gathered}
\forall\, \gamma, x, \\
\mathord{\text{ιℓ}} \circ \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\mathord{\text{κ.1}}, \mathord{\text{κ.2}}, \gamma, x\right) = \mathord{\text{weylRep}}\left(\mathord{\text{\_}}, \mathord{\text{κ.2}}, \mathord{\text{padicComponents}}\left(\mathord{\text{stdEmbFin}}\left(\gamma\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{ιℓ}}\right) \circ x
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma padicComponents_embFin γ x : ιℓ ∘ (stdSpace E n).weightRep κ.1 κ.2 γ x =
  weylRep _ κ.2 (padicComponents (stdEmbFin γ)) *ᵥ ιℓ ∘ x
```

## `exists_padic_field_of_form_values`

**Lemma**

For any parameter $\kappa$, $f$, assuming $f$ belongs to $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{forms}}\left(\kappa\right)$ (denoted by $\mathord{\text{hf}}$), There exists parameter of type $\mathord{\text{IntermediateField}}\left(\mathord{\text{ℚ\_}}\left[l\right], \mathord{\text{\_}}\right)$ $L$ such that $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℚ\_}}\left[l\right], L\right)$ holds and (For any parameter $g$, $i$, $\mathord{\text{ιℓ}}\left(f\left(g, i\right)\right)$ belongs to $L$).

$$
\begin{gathered}
\forall\, \kappa, f,\; \mathord{\text{hf}} : f \in \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{forms}}\left(\kappa\right), \\
\exists\, L : \mathord{\text{IntermediateField}}\left(\mathord{\text{ℚ\_}}\left[l\right], \mathord{\text{\_}}\right),\quad \mathord{\text{Module.Finite}}\left(\mathord{\text{ℚ\_}}\left[l\right], L\right) \land \left(\forall\, g, i,\quad \mathord{\text{ιℓ}}\left(f\left(g, i\right)\right) \in L\right)
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma exists_padic_field_of_form_values {κ f} (hf : f ∈ (stdSpace E n).forms κ) : ∃ L :
  IntermediateField ℚ_[l] _, Module.Finite ℚ_[l] L ∧ ∀ g i, ιℓ (f g i) ∈ L
```

## `norm_eq_one_of_continuous`

**Lemma**

For any parameter of type $H \mathbin{\text{→*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}, \mathord{\text{ˣ}}\right)$ $\psi$, parameter of type $\mathord{\text{Continuous}}\left(\psi\right)$ $h$, parameter $g$, assuming an instance of $\mathord{\text{CompactSpace}}\left(H\right)$ is available, $\left\lVert \psi\left(g\right).1 \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CompactSpace}}\left(H\right)\right],\; \psi : H \mathbin{\text{→*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}, \mathord{\text{ˣ}}\right),\; h : \mathord{\text{Continuous}}\left(\psi\right),\; g, \\
\left\lVert \psi\left(g\right).1 \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
lemma norm_eq_one_of_continuous [CompactSpace H] {ψ : H →* (PadicAlgCl ℓ)ˣ} (h : Continuous ψ)
    g : ‖(ψ g).1‖ = 1
```

## `norm_coeff_le_of_mul_monic`

> For polynomials D, R over the algebraic closure of ℚ_ℓ with R monic, if all coefficients of
> DR have absolute value at most η, then so do all coefficients of D.

**Lemma**

For any parameter of type $\mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\left[X\right]$ $D$, $R$, parameter $\eta$, parameter of type $\mathord{\text{R.Monic}}$ $\mathord{\text{hR}}$, parameter $i$, assuming For any parameter $i$, $\left\lVert \left(D \cdot R\right).\mathord{\text{coeff}}\left(i\right) \right\rVert$ is less than or equal to $\eta$ (denoted by $h$), $\left\lVert \mathord{\text{D.coeff}}\left(i\right) \right\rVert$ is less than or equal to $\eta$.

$$
\begin{gathered}
\forall\, D, R : \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\left[X\right],\; \eta,\; \mathord{\text{hR}} : \mathord{\text{R.Monic}},\; h : \forall\, i,\quad \left\lVert \left(D \cdot R\right).\mathord{\text{coeff}}\left(i\right) \right\rVert \le \eta,\; i, \\
\left\lVert \mathord{\text{D.coeff}}\left(i\right) \right\rVert \le \eta
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma norm_coeff_le_of_mul_monic {D R : (PadicAlgCl ℓ)[X]} {η} (hR : R.Monic) (h :
  ∀ i, ‖(D * R).coeff i‖ ≤ η)
  i : ‖D.coeff i‖ ≤ η
```

## `Attached.tendsto_charpoly_coeff`

> If ρ is attached to the family of polynomials P_w, then for every x, ιP_w converges
> coefficientwise to det(X − ρ(x)) along most Frobenii (w, A, s) with s tending to j(x).

**Lemma**

For any parameter of type $\mathord{\text{Attached}}\left(P, \rho, j\right)$ $h$, parameter $x$, $i$, assuming an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available, $\mathord{\text{Tendsto}}\left(\left(\mathord{\text{ιℓ}} \mathbin{<\!|} P\left(\mathord{\cdot}.w\right) \mathbin{|\!>} \mathord{\text{.coeff}}\left(i\right)\right), \mathord{\text{mostFrobeniiAt}}\left(E, j\left(x\right)\right), \mathord{\text{𝓝}}\left(\rho\left(x\right).1.\mathord{\text{charpoly.coeff}}\left(i\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; h : \mathord{\text{Attached}}\left(P, \rho, j\right),\; x, i, \\
\mathord{\text{Tendsto}}\left(\left(\mathord{\text{ιℓ}} \mathbin{<\!|} P\left(\mathord{\cdot}.w\right) \mathbin{|\!>} \mathord{\text{.coeff}}\left(i\right)\right), \mathord{\text{mostFrobeniiAt}}\left(E, j\left(x\right)\right), \mathord{\text{𝓝}}\left(\rho\left(x\right).1.\mathord{\text{charpoly.coeff}}\left(i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma Attached.tendsto_charpoly_coeff [PadicIso ℓ] (h : Attached P ρ j) x i :
  Tendsto (ιℓ <| P ·.w |>.coeff i) (mostFrobeniiAt E (j x)) (𝓝 ((ρ x).1.charpoly.coeff i))
```

## `Attached.trace_eq`

> Two representations of the same size attached to the same system P, of groups mapping to the
> Galois group by j and j', have equal traces at x and y whenever j(x) = j'(y).

**Lemma**

For any parameter $G$, parameter $j'$, parameter of type $G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $\sigma$, parameter of type $\mathord{\text{Attached}}\left(P, \rho, j\right)$ $h$, parameter of type $\mathord{\text{Attached}}\left(P, \sigma, j'\right)$ $h'$, parameter $x$, parameter $y$, assuming an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $G$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and $j\left(x\right)$ equals $j'\left(y\right)$ (denoted by $e$), $\rho\left(x\right).1.\mathord{\text{trace}}$ equals $\sigma\left(y\right).1.\mathord{\text{trace}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; G,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; j',\; \sigma : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right),\; h : \mathord{\text{Attached}}\left(P, \rho, j\right),\; h' : \mathord{\text{Attached}}\left(P, \sigma, j'\right),\; x,\; y,\; e : j\left(x\right) = j'\left(y\right), \\
\rho\left(x\right).1.\mathord{\text{trace}} = \sigma\left(y\right).1.\mathord{\text{trace}}
\end{gathered}
$$

**Lean declaration (line 186)**

```lean
lemma Attached.trace_eq [PadicIso ℓ] {G} [Group G] [TopologicalSpace G] {j'} {σ : G →* GL n
    _} (h : Attached P ρ j) (h' : Attached P σ j') x {y} (e : j x = j' y) : (ρ x).1.trace =
  (σ y).1.trace
```

## `InducesPlacePair`

> Says that the place of E induced by the l-adic embedding x ↦ ιΦ_v(x̄) is w or w̄.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 196)**

```lean
def InducesPlacePair v := let u := placeOfEmb (weightEmbedding ιℓ.toRingHom v); u = star w ∨ u = w
```

## `inducesPlacePair_mk`

**Lemma**

For any parameter $\sigma$, assuming $\mathord{\text{inducedPrime}}\left(\sigma\right)$ equals $w$ (denoted by $h$), $\mathord{\text{InducesPlacePair}}\left(w, \mathord{\text{.mk}}\left(\sigma\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \sigma,\; h : \mathord{\text{inducedPrime}}\left(\sigma\right) = w, \\
\mathord{\text{InducesPlacePair}}\left(w, \mathord{\text{.mk}}\left(\sigma\right)\right)
\end{gathered}
$$

**Lean declaration (line 198)**

```lean
lemma inducesPlacePair_mk σ (h : inducedPrime σ = w) : InducesPlacePair w (.mk σ)
```

## `padicComponents_atSplit`

**Lemma**

For any parameter $\tau$, assuming if $\uparrow l$ belongs to $\mathord{\text{w.1}}$, then it is not the case that $\mathord{\text{InducesPlacePair}}\left(w, \tau\right)$ holds (denoted by $h$), $\mathord{\text{padicComponents}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right), \tau\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \tau,\; h : \uparrow l \in \mathord{\text{w.1}} \to \neg \mathord{\text{InducesPlacePair}}\left(w, \tau\right), \\
\mathord{\text{padicComponents}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right), \tau\right) = 1
\end{gathered}
$$

**Lean declaration (line 202)**

```lean
lemma padicComponents_atSplit {τ} (h : ↑l ∈ w.1 → ¬InducesPlacePair w τ) :
  padicComponents (atSplit hw g) τ = 1
```

## `InducesPlacePair.atPlace_eq_one`

**Lemma**

For any parameter $v$, $g$, parameter of type $\mathord{\text{InducesPlacePair}}\left(w, v\right)$ $h$, assuming $\mathord{\text{padicComponents}}\left(\left(n := \mathord{\text{Fin}}\left(N\right)\right), g, v\right)$ equals $1$ (denoted by $e$), $\mathord{\text{g.atPlace}}\left(w\right)$ equals $1$.

$$
\begin{gathered}
\forall\, v, g,\; h : \mathord{\text{InducesPlacePair}}\left(w, v\right),\; e : \mathord{\text{padicComponents}}\left(\left(n := \mathord{\text{Fin}}\left(N\right)\right), g, v\right) = 1, \\
\mathord{\text{g.atPlace}}\left(w\right) = 1
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma InducesPlacePair.atPlace_eq_one {v g} (h : InducesPlacePair w v) (e :
  padicComponents (n := Fin N) g v = 1) : g.atPlace w = 1
```

## `exists_padicModel_hecke_contraction`

> For w split there are a ≠ 0 (−1 if w ∤ l) and a linear T not increasing sup norms with
> TF = a·ι(P.coeff j)·F, F = `padicModel` κ κ' M f, whenever f has Hecke polynomial P at w and M
> intertwines the weights on GL_N(E_w).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 214)**

```lean
lemma exists_padicModel_hecke_contraction j : ∃ a ≠ 0, (↑l ∉ w.1 → a = -1) ∧ ∃ T :
  _ →ₗ[PadicAlgCl l] _ → _, (∀ φ r, (∀ z, ‖φ z‖ ≤ r) → ∀ z, ‖T φ z‖ ≤ r) ∧
  ∀ {κ' f} M P, let F := padicModel (n := Fin N) κ κ' M f
  HasHeckePolyAt f w hw P → (∀ g : GL (Fin N) _, let z := padicComponents (atSplit hw g)
    weylRep κ.1 κ.2 z * M * weylRep κ'.1 κ'.2 z⁻¹ = M) → T F = (a * ιℓ (P.coeff j)) • F :=
  let s U : Gf E (Fin N) := atSplit hw (transposeGL (basicCosetRep U))
  let Y := Option.elim' 1 fun (U, a, b) ↦ weylRep κ.1 κ.2 (padicComponents (s U)) a b
  have ⟨y, hT⟩ := Finite.exists_max (‖Y ·‖)
  have := (Units.norm_pos 1).trans_le (hT none)
  ⟨-(Y y)⁻¹, by aesop, by cases y <;> aesop (add simp [weylRep, padicComponents_atSplit]),
    (_ : ℤ) • -(Y y)⁻¹ • ∑ U ∈ _, .pi fun (g, i) ↦ ∑ b, Y (U, i, b) • .proj (g * s U, b),
    fun φ r H z ↦ (IsUltrametricDist.norm_zsmul_le ..).trans (by
    simp [field, ← sum_product', (exists_norm_finsetSum_le ..).elim
    fun _ ↦ (·.2.trans (norm_mul_le_of_le (hT _) (H _)))]), fun M P ⟨k, t, p, e⟩ hL ↦ by
    simp [p, _root_.funext_iff, mul_assoc, ← mul_sum, -Int.cast_ite, -mul_eq_mul_left_iff,
   ← by simpa [heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff _).1 k)] using
      (congr(padicModel _ _ M $(e (N - j)) ·))]
    congr!
    simpa [padicModel, ← mulVec_mulVec] using! congr($(hL _).mulVec ..)⟩
```

## `padicModel_mem_uniformClosure`

> Let K ≤ K_0 be open, θ a smooth character of K, and let d ∈ K with z_τ(d) = 1 on T fix f,
> θ(d) = 1. Then the l-adic model of f is a uniform limit from any span containing the
> equivariant images of models of θ-eigenforms of weight free on T, κ elsewhere.
> 
> Known result: Density of algebraic vectors, congruences to supercuspidal types; limits of
> eigensystems.

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{IsLevel}}\left(\left(n := \mathord{\text{Fin}}\left(N\right)\right), K\right)$ $\mathord{\text{hK}}$, parameter of type $K \mathbin{\text{→*}} \mathbb{C}$ $\theta$, parameter of type $\mathord{\text{Set}}\left(\mathord{\text{\_}}\right)$ $T$, parameter of type $\mathord{\text{stdSpace}}\left(E, \mathord{\text{\_}}\right).\mathord{\text{forms}}\left(\kappa\right)$ $f$, parameter $D$, assuming $\theta$ equals $\mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)$ (denoted by $n$) and For any parameter $d$, if (For any parameter $\tau$, if $\tau$ belongs to $T$, then $\mathord{\text{padicComponents}}\left(\mathord{\text{d.1}}, \tau\right)$ equals $1$), then $\mathord{\text{d.1}}$ belongs to $\mathord{\text{rightStab}}\left(\mathord{\text{f.1}}\right)$ and $\theta\left(d\right)$ equals $1$ (denoted by $t$) and For any parameter $\nu$, For any parameter $\varphi$, if $\varphi$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{formTranslation}}\left(\nu\right), K, \theta\right)$ and (For any parameter $\tau$, if $\tau$ does not belong to $T$, then $\mathord{\text{ν.1}}\left(\tau\right)$ equals $\mathord{\text{κ.1}}\left(\tau\right)$ and $\mathord{\text{ν.2}}\left(\tau\right)$ equals $\mathord{\text{κ.2}}\left(\tau\right)$) and (For any parameter $\tau$, if $\tau$ belongs to $T$, then $\mathord{\text{FreeInts}}\left(j : \mathord{\text{Fin}}\left(N\right) \mapsto -\left(\sum_{h \in \mathord{\text{.Ioo}}\left(\uparrow j, N\right)} \left(\mathord{\text{ν.1}}\left(\tau, h\right) + 1\right)\right)\right)$ holds), then For any parameter $M$, if (For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), \mathord{\text{PadicAlgCl}}\left(l\right)\right)$ $z$, if (For any parameter $\tau$, if $\tau$ belongs to $T$, then $z\left(\tau\right)$ equals $1$), then $\mathord{\text{weylRep}}\left(\mathord{\text{κ.1}}, \mathord{\text{κ.2}}, z\right) \cdot M \cdot \mathord{\text{weylRep}}\left(\mathord{\text{ν.1}}, \mathord{\text{ν.2}}, z^{-1}\right)$ equals $M$), then $\mathord{\text{padicModel}}\left(\kappa, \nu, M, \varphi\right)$ belongs to $\mathord{\text{span}}\left(\mathord{\text{PadicAlgCl}}\left(l\right), D\right)$ (denoted by $\mathord{\text{hD}}$), $\mathord{\text{padicModel}}\left(\kappa, \kappa, 1, \mathord{\text{f.1}}\right)$ belongs to $\mathord{\text{uniformClosure}}\left(D\right)$.

$$
\begin{gathered}
\forall\, K,\; \mathord{\text{hK}} : \mathord{\text{IsLevel}}\left(\left(n := \mathord{\text{Fin}}\left(N\right)\right), K\right),\; \theta : K \mathbin{\text{→*}} \mathbb{C},\; n : \theta = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right),\; T : \mathord{\text{Set}}\left(\mathord{\text{\_}}\right),\; f : \mathord{\text{stdSpace}}\left(E, \mathord{\text{\_}}\right).\mathord{\text{forms}}\left(\kappa\right),\; t : \forall\, d,\quad \left(\forall\, \tau,\quad \tau \in T \Longrightarrow \mathord{\text{padicComponents}}\left(\mathord{\text{d.1}}, \tau\right) = 1\right) \Longrightarrow \mathord{\text{d.1}} \in \mathord{\text{rightStab}}\left(\mathord{\text{f.1}}\right) \land \theta\left(d\right) = 1,\; D,\; \mathord{\text{hD}} : \forall\, \nu,\quad \forall\, \varphi,\quad \varphi \in \mathord{\text{levelSpace}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{formTranslation}}\left(\nu\right), K, \theta\right) \Longrightarrow \left(\forall\, \tau,\quad \tau \notin T \Longrightarrow \mathord{\text{ν.1}}\left(\tau\right) = \mathord{\text{κ.1}}\left(\tau\right) \land \mathord{\text{ν.2}}\left(\tau\right) = \mathord{\text{κ.2}}\left(\tau\right)\right) \Longrightarrow \left(\forall\, \tau,\quad \tau \in T \Longrightarrow \mathord{\text{FreeInts}}\left(j : \mathord{\text{Fin}}\left(N\right) \mapsto -\left(\sum_{h \in \mathord{\text{.Ioo}}\left(\uparrow j, N\right)} \left(\mathord{\text{ν.1}}\left(\tau, h\right) + 1\right)\right)\right)\right) \Longrightarrow \left(\forall\, M,\quad \left(\forall\, z : \mathord{\text{\_}} \to \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), \mathord{\text{PadicAlgCl}}\left(l\right)\right),\quad \left(\forall\, \tau,\quad \tau \in T \Longrightarrow z\left(\tau\right) = 1\right) \Longrightarrow \mathord{\text{weylRep}}\left(\mathord{\text{κ.1}}, \mathord{\text{κ.2}}, z\right) \cdot M \cdot \mathord{\text{weylRep}}\left(\mathord{\text{ν.1}}, \mathord{\text{ν.2}}, z^{-1}\right) = M\right) \Longrightarrow \mathord{\text{padicModel}}\left(\kappa, \nu, M, \varphi\right) \in \mathord{\text{span}}\left(\mathord{\text{PadicAlgCl}}\left(l\right), D\right)\right), \\
\mathord{\text{padicModel}}\left(\kappa, \kappa, 1, \mathord{\text{f.1}}\right) \in \mathord{\text{uniformClosure}}\left(D\right)
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
lemma padicModel_mem_uniformClosure {K} (hK : IsLevel (n := Fin N) K) {θ : K →* ℂ} (n : θ =ᶠ[nhds
    1] 1) (T : Set _) (f : (stdSpace E _).forms κ) (t : ∀ d, (∀ τ ∈ T, padicComponents d.1 τ = 1) →
  d.1 ∈ rightStab f.1 ∧ θ d = 1) {D} (hD : ∀ ν,
  ∀ φ ∈ levelSpace ((stdSpace ..).formTranslation ν) K θ, (∀ τ ∉ T, ν.1 τ = κ.1 τ ∧ ν.2 τ =
  κ.2 τ) → (∀ τ ∈ T, FreeInts fun j : Fin N ↦ -∑ h ∈ .Ioo ↑j N, (ν.1 τ h + 1)) → ∀ M, (∀ z : _ →
  GL (Fin N) (PadicAlgCl l), (∀ τ ∈ T, z τ = 1) → weylRep κ.1 κ.2 z * M * weylRep ν.1 ν.2 z⁻¹ = M) →
  padicModel κ ν M φ ∈ span (PadicAlgCl l) D) : padicModel κ κ 1 f.1 ∈ uniformClosure D
```

## Lean context

```lean
noncomputable section

attribute [-instance] Finite.of_subsingleton

open Module Finset IsUltrametricDist Matrix MvPolynomial Submodule Fintype ContinuousMap Classical

variable {X k : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [NormedField k]
  [IsUltrametricDist k]

attribute [local simp] hom_bind₁ RingHom.map_det Finsupp.weight_eq_sum Finsupp.degree_eq_sum
  closedBall_openAddSubgroup minor

open RingHomClass IntermediateField Polynomial Filter Topology Metric Units

variable {E n : Type} [Field E] [CMType E] [Fintype n] {l} [Fact l.Prime] [PadicIso l] (κ κ' :
  Weight E)

variable {ℓ} [ThePrime ℓ] {E n : _} {H} [Field E] [EmbeddedNumberField E] [Fintype n] [Group H]
  [TopologicalSpace H] {P : FinPlace E → _} {j} {ρ : H →* GL n (PadicAlgCl ℓ)}

open NumberField IsCMField Kronecker Set RingHom

variable {E : Type} [Field E] [CMType E] {N} {l : _} [Fact l.Prime] [PadicIso l] (κ : _) (w :
  FinPlace E) (hw : _ ≠ w) (g : GL (Fin N) (LocField w))

attribute [local fun_prop] Continuous.if_const

attribute [local simp] mulIndicator
```
