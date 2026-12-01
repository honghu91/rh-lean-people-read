# Mathematical notes on `DeltaForms.lean`

Source file `src/Lib/Adelic/CuspForms/DeltaForms.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n).
> Here the form is inverse to the Fischer product up to one positive integer, which is bounded
> crudely, and operator norms are bounded by singular values. Irreducibility is Schur's lemma for
> U(n), which says that what commutes with the action is scalar. Source: Jantzen, Representations of
> Algebraic Groups, 2nd ed. 2003; Goodman, Wallach, Symmetry, Representations, and Invariants, 2009,
> ch. 5; Howe, Perspectives on invariant theory, 1995.
> 
> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
> result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Smooth vector-valued forms for a group pair and their right translation. Operator norm of
> a Schur functor bounded by powers of singular values. Algebraic modular forms: delta forms, values
> at class representatives, dimension at neat level.

## `SmoothForm`

> Smooth forms: functions φ : G → W with φ(e(γ)g) = ρ(γ)φ(g) whose stabiliser under right
> translation is open.

**Definition**

Given parameter of type $\Gamma \mathbin{\text{→*}} G$ $e$, parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, \Gamma, W\right)$ $\rho$, define $\mathord{\text{SmoothForm}}\left(e, \rho\right)$ as $\mathord{\text{smoothFunctions}}\left(\mathbb{C}\right).1 \sqcap \mathord{\text{ρ.coindV}}\left(e\right)$.

$$
\mathord{\text{SmoothForm}}\left(e, \rho\right) = \mathord{\text{smoothFunctions}}\left(\mathbb{C}\right).1 \sqcap \mathord{\text{ρ.coindV}}\left(e\right)
$$

**Lean declaration (line 26)**

```lean
def SmoothForm (e : Γ →* G) (ρ : Representation ℂ Γ W) := (smoothFunctions ℂ).1 ⊓ ρ.coindV e
```

## `smoothFormRep`

> The representation of G on smooth forms by right translation.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 29)**

```lean
@[simps! -fullyApplied apply_apply_coe] def smoothFormRep (e : Γ →* G) (ρ : Representation ℂ Γ W) :=
  (rightRegular ..).subrepresentation (SmoothForm e ρ) fun a _ ↦
  .imp ((smoothFunctions ℂ).2 a ·) (by simp [mul_assoc, · _])
```

## `PolyRep.schur_conjTranspose_weylGram_schur`

> If the sizes fit κ (`FitsRanks`), then for complex n'_τ×n_τ matrices w_τ, z_τ: S_κ(w)* G'
> S_κ(z) = ∏_τ det(w_τ* z_τ)^{d_τ} · G S_κ(w*z), with G', G the Gram matrices for n', n and
> d_τ given by `schurDetExp`.

**Lemma**

For any parameter of type $\mathord{\text{FitsRanks}}\left(n, n', \kappa\right)$ $\mathord{\text{hF}}$, parameter of type $\forall\, \tau,\quad \mathord{\text{Matrix}}\left(n'\left(\tau\right), n\left(\tau\right), \mathbb{C}\right)$ $w$, $z$, $\mathord{\text{schur}}\left(\kappa, w, \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{weylGram}}\left(n', \kappa\right).\mathord{\text{map}}\left(\mathord{@}\mathord{\text{Int.cast}}\left(\mathbb{C}, \mathord{\text{\_}}\right)\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)\right)$ equals $\left(\prod_{\tau} \left(w\left(\tau, \mathord{\text{ᴴ}}\right) \cdot z\left(\tau\right)\right).\mathord{\text{det}}^{\mathord{\text{schurDetExp}}\left(n, n', \kappa, \tau\right)}\right) \cdot \left(\mathord{\text{weylGramOver}} \cdot \mathord{\text{schur}}\left(\kappa, \tau \mapsto w\left(\tau, \mathord{\text{ᴴ}}\right) \cdot z\left(\tau\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{FitsRanks}}\left(n, n', \kappa\right),\; w, z : \forall\, \tau,\quad \mathord{\text{Matrix}}\left(n'\left(\tau\right), n\left(\tau\right), \mathbb{C}\right), \\
\mathord{\text{schur}}\left(\kappa, w, \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{weylGram}}\left(n', \kappa\right).\mathord{\text{map}}\left(\mathord{@}\mathord{\text{Int.cast}}\left(\mathbb{C}, \mathord{\text{\_}}\right)\right) \cdot \mathord{\text{schur}}\left(\kappa, z\right)\right) = \left(\prod_{\tau} \left(w\left(\tau, \mathord{\text{ᴴ}}\right) \cdot z\left(\tau\right)\right).\mathord{\text{det}}^{\mathord{\text{schurDetExp}}\left(n, n', \kappa, \tau\right)}\right) \cdot \left(\mathord{\text{weylGramOver}} \cdot \mathord{\text{schur}}\left(\kappa, \tau \mapsto w\left(\tau, \mathord{\text{ᴴ}}\right) \cdot z\left(\tau\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma PolyRep.schur_conjTranspose_weylGram_schur (hF : FitsRanks n n' κ) (w z : ∀ τ,
  Matrix (n' τ) (n τ) ℂ) : (schur κ w)ᴴ * ((weylGram n' κ).map (@Int.cast ℂ _) * schur κ z) = (∏ τ,
  ((w τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ) • (weylGramOver * schur κ fun τ ↦ (w τ)ᴴ * z τ)
```

## `weylNormSq_schur_le`

> If the sizes fit κ (`FitsRanks`), there are reals ρ_{τ,i} ≥ 0 with ∑_{i<|n_τ|} ρ_{τ,i} ≤
> ∑_{a,b}|z_τ(a,b)|² and ‖S_κ(z)ξ‖² ≤ ∏_τ∏_{i<|n_τ|} ρ_{τ,i}^{λ(τ,i)}·‖ξ‖² for all ξ, where
> λ(τ,i) = ∑_{i<h<|n'_τ|} κ_τ(h) and the norms come from the Gram matrices.

**Lemma**

For any parameter of type $\mathord{\text{FitsRanks}}\left(n, n', \kappa\right)$ $\mathord{\text{hF}}$, parameter of type $\forall\, \tau,\quad \mathord{\text{Matrix}}\left(n'\left(\tau\right), n\left(\tau\right), \mathbb{C}\right)$ $z$, There exists parameter of type $\Phi \to \mathbb{N} \to \mathord{\text{NNReal}}$ $\rho$ such that (For any parameter $\tau$, $\mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right).\mathord{\text{sum}}\left(\rho\left(\tau\right)\right)$ is less than or equal to $\sum_{a} \sum_{b} \left\lVert z\left(\tau, a, b\right) \right\rVert^{2}$) and (For any parameter $\xi$, $\mathord{\text{weylNormSq}}\left(\mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\xi\right)\right)$ is less than or equal to $\left(\prod_{\tau} \prod_{i \in \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right)} \rho\left(\tau, i\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n'\right), \kappa, \left(\tau, i\right)\right)}\right) \cdot \mathord{\text{weylNormSq}}\left(\xi\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{FitsRanks}}\left(n, n', \kappa\right),\; z : \forall\, \tau,\quad \mathord{\text{Matrix}}\left(n'\left(\tau\right), n\left(\tau\right), \mathbb{C}\right), \\
\exists\, \rho : \Phi \to \mathbb{N} \to \mathord{\text{NNReal}},\quad \left(\forall\, \tau,\quad \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right).\mathord{\text{sum}}\left(\rho\left(\tau\right)\right) \le \sum_{a} \sum_{b} \left\lVert z\left(\tau, a, b\right) \right\rVert^{2}\right) \land \left(\forall\, \xi,\quad \mathord{\text{weylNormSq}}\left(\mathord{\text{schur}}\left(\kappa, z\right) \cdot \mathord{\text{ᵥ}}\left(\xi\right)\right) \le \left(\prod_{\tau} \prod_{i \in \mathord{\text{range}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right)} \rho\left(\tau, i\right)^{\mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n'\right), \kappa, \left(\tau, i\right)\right)}\right) \cdot \mathord{\text{weylNormSq}}\left(\xi\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma weylNormSq_schur_le (hF : FitsRanks n n' κ) (z : ∀ τ, Matrix (n' τ) (n τ) ℂ) : ∃ ρ :
  Φ → ℕ → NNReal, (∀ τ, (range (rankAt n τ)).sum (ρ τ) ≤ ∑ a, ∑ b, ‖z τ a b‖ ^ 2) ∧ ∀ ξ, weylNormSq
    (schur κ z *ᵥ ξ) ≤
  (∏ τ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i)) * weylNormSq ξ
```

## `levelSpace_smoothFormRep_apply`

**Lemma**

For any parameter $\varphi$, parameter $\gamma$, $g$, parameter of type $K$ $k$, assuming $\varphi$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)$ (denoted by $h$), $\mathord{\text{φ.1}}\left(e\left(\gamma\right) \cdot g \cdot k\right)$ equals $\chi\left(k\right) \cdot \rho\left(\gamma, \mathord{\text{φ.1}}\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, \varphi,\; h : \varphi \in \mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right),\; \gamma, g,\; k : K, \\
\mathord{\text{φ.1}}\left(e\left(\gamma\right) \cdot g \cdot k\right) = \chi\left(k\right) \cdot \rho\left(\gamma, \mathord{\text{φ.1}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma levelSpace_smoothFormRep_apply {φ} (h : φ ∈ levelSpace (smoothFormRep e ρ) K χ) γ g (k : K) :
    φ.1 (e γ * g * k) = χ k • ρ γ (φ.1 g)
```

## `eq_of_eq_on_class_reps`

> Two algebraic forms G → W for (Γ, ρ) of level (K, χ) that agree on a system of
> representatives r of the double cosets e(Γ)\G/K are equal.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to G$ $r$, assuming For any parameter $c$, $\mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{e.range}}, K, r\left(c\right)\right)$ equals $c$ (denoted by $\mathord{\text{hr}}$), $\mathord{\text{Injective}}\left(\mathord{\text{LinearMap.funLeft}}\left(\mathbb{C}, W, r\right).\mathord{\text{domRestrict}}\left(\mathord{\text{\_}}\right).\mathord{\text{domRestrict}}\left(\mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, r : \mathord{\text{\_}} \to G,\; \mathord{\text{hr}} : \forall\, c,\quad \mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{e.range}}, K, r\left(c\right)\right) = c, \\
\mathord{\text{Injective}}\left(\mathord{\text{LinearMap.funLeft}}\left(\mathbb{C}, W, r\right).\mathord{\text{domRestrict}}\left(\mathord{\text{\_}}\right).\mathord{\text{domRestrict}}\left(\mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma eq_of_eq_on_class_reps {r : _ → G} (hr : ∀ c, DoubleCoset.mk e.range K (r c) = c) : Injective
  (((LinearMap.funLeft ℂ W r).domRestrict _).domRestrict (levelSpace (smoothFormRep e ρ) K χ))
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\left(1 : K \mathbin{\text{→*}} \mathbb{C}\right) = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)\right)$.

$$
\mathord{\text{Fact}}\left(\left(1 : K \mathbin{\text{→*}} \mathbb{C}\right) = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)\right)
$$

**Lean declaration (line 87)**

```lean
instance : Fact ((1 : K →* ℂ) =ᶠ[nhds 1] 1)
```

## `mem_smoothFunctions_of_eigen`

> Let K be an open subgroup of G and χ : K → ℂ multiplicative and equal to 1 near the
> identity. A function f : G → W with f(xk) = χ(k)f(x) for k in K is smooth.

**Lemma**

For any parameter of type $K \mathbin{\text{→*}} \mathbb{C}$ $\chi$, parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, K\right)$ $\mathord{\text{hK}}$, parameter $f$, assuming an instance of $\mathord{\text{Fact}}\left(\chi = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)\right)$ is available and For any parameter of type $K$ $k$, $\mathord{\text{rightRegular}}\left(\mathbb{C}, G, W, k, f\right)$ equals $\chi\left(k\right) \cdot f$ (denoted by $h$), $f$ belongs to $\mathord{\text{smoothFunctions}}\left(\mathbb{C}\right).1$.

$$
\begin{gathered}
\forall\, \chi : K \mathbin{\text{→*}} \mathbb{C},\; \left[o : \mathord{\text{Fact}}\left(\chi = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)\right)\right],\; \mathord{\text{hK}} : \mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, K\right),\; f,\; h : \forall\, k : K,\quad \mathord{\text{rightRegular}}\left(\mathbb{C}, G, W, k, f\right) = \chi\left(k\right) \cdot f, \\
f \in \mathord{\text{smoothFunctions}}\left(\mathbb{C}\right).1
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma mem_smoothFunctions_of_eigen (χ : K →* ℂ) [o : Fact (χ =ᶠ[nhds 1] 1)] (hK : @IsOpen G _ K) {f}
    (h : ∀ k : K, rightRegular ℂ G W k f = χ k • f) : f ∈ (smoothFunctions ℂ).1
```

## `deltaForm`

> The linear map sending v to the form y ↦ ∑ χ(x⁻¹e(γ)⁻¹y) ρ(γ)v of level (K, χ), summed over
> γ with x⁻¹e(γ)⁻¹y in K; it vanishes off e(Γ)xK.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 99)**

```lean
@[local simp] noncomputable def deltaForm (x : G) : W →ₗ[ℂ] levelSpace (smoothFormRep e ρ) K χ := by
  choose s h using exists_transporter e.range i.1 .rfl K x
  refine have t v k := ?_; .codRestrict _ (.codRestrict _ (.pi fun y ↦ ∑ γ ∈ s y, dite _ (χ ⟨x⁻¹ *
    e γ * y, ·⟩ • ρ γ⁻¹) fun _ ↦ 0) fun v ↦ ⟨mem_smoothFunctions_of_eigen χ H.3 (t v), by
    simp_intro γ _; apply sum_equiv (.mulRight γ) <;> simp_all⟩) (Subtype.ext <| t · ·)
  ext; simp [smul_sum]; apply sum_equiv 1 <;> simp_all [mul_mem_cancel_right, smul_smul,
    ← mul_assoc, mul_comm (χ k), ← map_mul, K.mul_def]
```

## `freeLevelEquiv`

> If all stabilisers are trivial, evaluation at representatives r is a linear isomorphism from
> forms of level (K, χ) to W-valued functions on the double cosets e(Γ)\G/K.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 109)**

```lean
noncomputable def freeLevelEquiv (h : ∀ g, classAut e.range K g = ⊥) {r : _ → G} (hr : ∀ c,
  DoubleCoset.mk e.range K (r c) = c := by exact (·.out_eq)) :
  levelSpace (smoothFormRep e ρ) K χ ≃ₗ[ℂ] DoubleCosets e.range K → W := by
  refine ⟨_, fun f ↦ ∑ c, deltaForm e ρ χ (r c) (f c), fun _ ↦ eq_of_eq_on_class_reps hr (?t _), ?t⟩
  intro; ext d; simp [h]
  rw [sum_eq_single d, sum_eq_single 1]; simp [← K.one_def]
  repeat grind [card_le_one, sum_eq_zero, e.map_one, one_mem, inv_mul_cancel]
```

## `classSum_deltaForm`

> Let e be injective and `HasFiniteType` hold. If additive maps L(g): W → ℂ satisfy
> L(e(γ)xk)(χ(k)ρ(γ)v) = L(x)(v) for all γ, k, the class sum of g ↦ L(g)(δ(g)) is L(x)(v),
> where δ is `deltaForm` at x, v.

**Lemma**

For any parameter of type $G \to W \mathbin{\text{→+}} \mathbb{C}$ $L$, parameter $x$, $v$, assuming For any parameter $\gamma$, parameter of type $K$ $k$, $L\left(e\left(\gamma\right) \cdot x \cdot k, \chi\left(k\right) \cdot \rho\left(\gamma, v\right)\right)$ equals $L\left(x, v\right)$ (denoted by $\mathord{\text{hL}}$), $\mathord{\text{classSum}}\left(\mathord{\text{e.range}}, K, g \mapsto L\left(g, \mathord{\text{deltaForm}}\left(e, \rho, \chi, x, v\right).1.1\left(g\right)\right)\right)$ equals $L\left(x, v\right)$.

$$
\begin{gathered}
\forall\, L : G \to W \mathbin{\text{→+}} \mathbb{C},\; x, v,\; \mathord{\text{hL}} : \forall\, \gamma,\;k : K,\quad L\left(e\left(\gamma\right) \cdot x \cdot k, \chi\left(k\right) \cdot \rho\left(\gamma, v\right)\right) = L\left(x, v\right), \\
\mathord{\text{classSum}}\left(\mathord{\text{e.range}}, K, g \mapsto L\left(g, \mathord{\text{deltaForm}}\left(e, \rho, \chi, x, v\right).1.1\left(g\right)\right)\right) = L\left(x, v\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma classSum_deltaForm (L : G → W →+ ℂ) {x v} (hL : ∀ γ (k : K), L (e γ * x * k) (χ k • ρ γ v) =
  L x v) : classSum e.range K (fun g ↦ L g ((deltaForm e ρ χ x v).1.1 g)) = L x v
```

## `finite_levelSpace_smoothFormRep`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)\right)
$$

**Lean declaration (line 131)**

```lean
instance finite_levelSpace_smoothFormRep : Module.Finite ℂ (levelSpace (smoothFormRep e ρ) K χ)
```

## `finrank_levelSpace_smoothFormRep`

**Lemma**

assuming For any parameter $g$, $\mathord{\text{classAut}}\left(\mathord{\text{e.range}}, K, g\right)$ equals $\bot$ (denoted by $h$), $\mathord{\text{Module.finrank}}\left(\mathbb{C}, \mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)\right)$ equals $\mathord{\text{.card}}\left(\mathord{\text{DoubleCosets}}\left(\mathord{\text{e.range}}, K\right)\right) \cdot \mathord{\text{Module.finrank}}\left(\mathbb{C}, W\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, g,\quad \mathord{\text{classAut}}\left(\mathord{\text{e.range}}, K, g\right) = \bot, \\
\mathord{\text{Module.finrank}}\left(\mathbb{C}, \mathord{\text{levelSpace}}\left(\mathord{\text{smoothFormRep}}\left(e, \rho\right), K, \chi\right)\right) = \mathord{\text{.card}}\left(\mathord{\text{DoubleCosets}}\left(\mathord{\text{e.range}}, K\right)\right) \cdot \mathord{\text{Module.finrank}}\left(\mathbb{C}, W\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma finrank_levelSpace_smoothFormRep (h : ∀ g, classAut e.range K g = ⊥) :
  Module.finrank ℂ (levelSpace (smoothFormRep e ρ) K χ) = .card (DoubleCosets e.range K) *
  Module.finrank ℂ W
```

## Lean context

```lean
open Complex HasFiniteType ComplexOrder Finset Function PolyRep Matrix MatrixOrder

variable {G Γ W : Type*} [Group G] [Group Γ] {K : Subgroup G} [AddCommGroup W] [Module ℂ W] {e : Γ
  →* G} {ρ : Representation ℂ Γ W} {χ : K →* ℂ} [TopologicalSpace G] [IsTopologicalGroup G] {Φ :
  Type} [Fintype Φ] {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ, Fintype (n' τ)] {κ : Φ → ℕ → ℕ}

attribute [-simp] MonoidHom.coe_range mem_classAut

attribute [local simp] DFunLike.dite_apply classSum mul_assoc

variable (e ρ χ) [o : Fact (χ =ᶠ[nhds 1] 1)] [H : HasFiniteType e.range K] [i : Fact (Injective e)]

variable {e ρ χ}

variable [Module.Finite ℂ W]
```
