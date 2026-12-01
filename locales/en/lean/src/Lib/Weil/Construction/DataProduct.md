# Mathematical notes on `DataProduct.lean`

Source file `src/Lib/Weil/Construction/DataProduct.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
> Lib.Adelic.Reduction.MinkowskiSecond).
> 
> This file: Standard spaces, Taylor series of theta functions, jets along Schur matrix entries. Weil
> representation of an orthogonal sum restricts to the tensor product on block elements.

## `Space.IsStd`

> V is standard: all its signs are 1 and its adelic point x is the identity.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 22)**

```lean
class Space.IsStd where
  signs_eq_one : s = 1
  point_eq_one : V.x = 1
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{IsStd}}$.

$$
\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{IsStd}}
$$

**Lean declaration (line 26)**

```lean
instance : (stdSpace E n).IsStd
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{hom}}\left(\mathord{\text{stdSpace}}\left(E, n'\right)\right).\mathord{\text{IsStd}}$.

$$
\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{hom}}\left(\mathord{\text{stdSpace}}\left(E, n'\right)\right).\mathord{\text{IsStd}}
$$

**Lean declaration (line 28)**

```lean
instance : ((stdSpace E n).hom (stdSpace E n')).IsStd
```

## `Space.jetSeries`

> The scaled Taylor series T_a f: its coefficient at z^α is a^{|α|}/α! times the theta
> functional of v_α ⊗ f, v_α the Fock vector of the monomial z^α.

**Definition**

Given complex number $a$, define $\mathord{\text{Space.jetSeries}}\left(a\right)$ as $\mathord{\text{.pi}}\left(\alpha \mapsto \left(\frac{a^{\mathord{\text{α.degree}}}}{\mathord{\text{α.prod}}\left(\mathord{\text{\_}} \mapsto \left(\uparrow \mathord{\cdot}!\right)\right)}\right) \cdot \left(\mathord{\text{V.θ}} \circ L\left(\mathord{\text{V.integrated}}, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{monomial}}\left(\alpha, 1\right)\right)\right)\right).1\right)$ with values of type $\mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{MvPowerSeries}}\left(\mathord{\text{InfinitePlace}}\left(E\right) \times n, \mathbb{C}\right)$.

$$
\mathord{\text{Space.jetSeries}}\left(a\right) = \mathord{\text{.pi}}\left(\alpha \mapsto \left(\frac{a^{\mathord{\text{α.degree}}}}{\mathord{\text{α.prod}}\left(\mathord{\text{\_}} \mapsto \left(\uparrow \mathord{\cdot}!\right)\right)}\right) \cdot \left(\mathord{\text{V.θ}} \circ L\left(\mathord{\text{V.integrated}}, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{monomial}}\left(\alpha, 1\right)\right)\right)\right).1\right)
$$

**Lean declaration (line 32)**

```lean
@[simps! -isSimp apply] def Space.jetSeries (a : ℂ) :
  𝒮 V →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ := .pi fun α ↦ (a ^ α.degree / α.prod fun _ ↦
  (↑·!)) • (V.θ ∘L V.integrated (polyVector _ (monomial α 1))).1
```

## `Space.jet_jetSeries_eq_theta`

**Lemma**

For any parameter $f$, $P$, $a$, $\mathord{\text{jet}}\left(\mathbb{C}, P, \mathord{\text{V.jetSeries}}\left(a, f\right)\right)$ equals $\mathord{\text{V.θ}}\left(\left(\mathord{\text{V.integrated}}\left(\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \left(\mathord{\text{aeval}}\left(\left(a \cdot X\left(\mathord{\cdot}\right)\right), P\right)\right)\right)\right), f\right)\right)\right)$.

$$
\begin{gathered}
\forall\, f, P, a, \\
\mathord{\text{jet}}\left(\mathbb{C}, P, \mathord{\text{V.jetSeries}}\left(a, f\right)\right) = \mathord{\text{V.θ}}\left(\left(\mathord{\text{V.integrated}}\left(\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \left(\mathord{\text{aeval}}\left(\left(a \cdot X\left(\mathord{\cdot}\right)\right), P\right)\right)\right)\right), f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
@[simp] lemma Space.jet_jetSeries_eq_theta f P a : jet ℂ P (V.jetSeries a f) =
  V.θ (V.integrated (polyVector _ (aeval (a • X ·) P)) f)
```

## `boxes`

> The number ∑_τ ∑_{h<N} h·κ_τ(h) of boxes in columns of height below N, where κ_τ(h) counts
> the columns of height h at τ.

**Abbreviation**

Given type $\Phi$, $\Phi$ is a finite type, parameter of type $\Phi \to \mathbb{N} \to \mathbb{N}$ $\kappa$, parameter $N$, define $\mathord{\text{boxes}}\left(\Phi, \kappa, N\right)$ as $\sum_{\tau} \sum_{h \in \mathord{\text{.range}}\left(N\right)} h \cdot \kappa\left(\tau, h\right)$.

$$
\mathord{\text{boxes}}\left(\Phi, \kappa, N\right) = \sum_{\tau} \sum_{h \in \mathord{\text{.range}}\left(N\right)} h \cdot \kappa\left(\tau, h\right)
$$

**Lean declaration (line 43)**

```lean
abbrev boxes {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) N := ∑ τ, ∑ h ∈ .range N, h * κ τ h
```

## `schurJet`

> The linear map sending a power series F in matrix variables z_τ to the matrix of its jets
> along the entries of the Schur matrix S_κ(z) (`schur`).

**Definition**

Given parameter $\Phi$, $R$, $\Phi$ is a finite type, $R$ is a commutative ring, parameter $\kappa$, define $\mathord{\text{schurJet}}\left(\Phi, R, \kappa\right)$ as $\left(\mathord{\text{.mapMatrixLinear}}\left(R\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{jet}}\left(R\right).\mathord{\text{flip}}\right)\right).\mathord{\text{flip}}\left(\mathord{\text{schur}}\left(\kappa, \tau : \Phi \mapsto \mathord{\text{.of}}\left(b : n',\;c : n \mapsto X\left(\left(\tau, b, c\right)\right)\right)\right)\right)$.

$$
\mathord{\text{schurJet}}\left(\Phi, R, \kappa\right) = \left(\mathord{\text{.mapMatrixLinear}}\left(R\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{jet}}\left(R\right).\mathord{\text{flip}}\right)\right).\mathord{\text{flip}}\left(\mathord{\text{schur}}\left(\kappa, \tau : \Phi \mapsto \mathord{\text{.of}}\left(b : n',\;c : n \mapsto X\left(\left(\tau, b, c\right)\right)\right)\right)\right)
$$

**Lean declaration (line 47)**

```lean
def schurJet {Φ R} [Fintype Φ] [CommRing R] κ := (.mapMatrixLinear R ∘ₗ (jet R).flip).flip
  (schur κ fun τ : Φ ↦ .of fun (b : n') (c : n) ↦ X (τ, b, c))
```

## `G.blockEmb`

> The homomorphism sending a pair of elements of the adelic unitary groups of signs s₁, s₂ to
> their block-diagonal matrix, reindexed into the unitary group of signs s.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 57)**

```lean
def G.blockEmb {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] {n : Type*}
    [Fintype n] {s : n → ℤˣ} {n₂ : Type*} [Fintype n₂] {s₂ : n₂ → ℤˣ} {n₁ : Type*} [Fintype n₁]
    {s₁ : n₁ → ℤˣ} {e : _ ⊕ _ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) :
    G E s₁ × G E s₂ →* G E s := (reindex e (hs ▸ by grind)).toMonoidHom.comp sum
```

## `blockEmb_mem_Gamma_iff`

**Lemma**

For any parameter $\mathord{\text{hs}}$, parameter $g$, $\mathord{\text{blockEmb}}\left(\left(e := e\right), \mathord{\text{hs}}, g\right)$ belongs to $\mathord{\text{stdSpace}}\left(E, n\right).\Gamma$ if and only if ($\mathord{\text{g.1}}$ belongs to $\mathord{\text{stdSpace}}\left(E, \mathord{\text{\_}}\right).\Gamma$ and $\mathord{\text{g.2}}$ belongs to $\mathord{\text{stdSpace}}\left(E, \mathord{\text{\_}}\right).\Gamma$).

$$
\begin{gathered}
\forall\, \mathord{\text{hs}},\; g, \\
\mathord{\text{blockEmb}}\left(\left(e := e\right), \mathord{\text{hs}}, g\right) \in \mathord{\text{stdSpace}}\left(E, n\right).\Gamma \iff \mathord{\text{g.1}} \in \mathord{\text{stdSpace}}\left(E, \mathord{\text{\_}}\right).\Gamma \land \mathord{\text{g.2}} \in \mathord{\text{stdSpace}}\left(E, \mathord{\text{\_}}\right).\Gamma
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma blockEmb_mem_Gamma_iff hs {g} : blockEmb (e := e) hs g ∈ (stdSpace E n).Γ ↔
  g.1 ∈ (stdSpace E _).Γ ∧ g.2 ∈
  (stdSpace E _).Γ
```

## `G.isClosedEmbedding_blockEmb`

**Lemma**

$\mathord{\text{Topology.IsClosedEmbedding}}\left(\mathord{\text{blockEmb}}\left(\left(E := E\right), \mathord{\text{hs}}\right)\right)$ holds.

$$
\mathord{\text{Topology.IsClosedEmbedding}}\left(\mathord{\text{blockEmb}}\left(\left(E := E\right), \mathord{\text{hs}}\right)\right)
$$

**Lean declaration (line 66)**

```lean
@[fun_prop] lemma G.isClosedEmbedding_blockEmb :
    Topology.IsClosedEmbedding (blockEmb (E := E) hs)
```

## `realSigns_comp_split`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 71)**

```lean
lemma realSigns_comp_split (hs : s ∘ e = s₁ ⊕ᵥ s₂) [WeilData E] :
  realSigns E s ∘ (Equiv.prodSumDistrib ..).symm.trans
  (.prodCongr (.refl _) e) = realSigns E s₁ ⊕ᵥ realSigns E s₂ := by simp_all [_root_.funext_iff]
```

## `Space.boxProd`

> For a sign-compatible splitting of the coordinates, the bounded bilinear map 𝒮(V₁) × 𝒮(V₂) →
> 𝒮(V), c₁ ⊠ c₂ = ∬ c₁(y₁)c₂(y₂) ϱ(y₁,0)ϱ(0,y₂)vac dy₁dy₂, where ϱ(y)c(x) = β(y,x)c(x−y).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 77)**

```lean
def Space.boxProd [WeilData E] : 𝒮 V₁ →L[ℂ] 𝒮 V₂ →L[ℂ] 𝒮 V := tmul (by
  use .trans (.symm (.mk' .sumArrowHomeomorphProdArrow ?_)) (.mk (by use! (· ∘ e.symm), (· ∘ e) <;>
    cat_disch)) <;> simp +singlePass [adelicHeis_beta_eq_prod,
    vacuumFn_eq_prod] <;> simp_all [funext_iff, reindex_equiv e] <;> tauto)
```

## `Space.rho_boxProd`

**Lemma**

For any parameter $x$, $\mathord{\text{f₁}}$, $\mathord{\text{f₂}}$, $\mathord{\text{V.ϱ}}\left(x, \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right)$ equals $\mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.ϱ}}\left(x \circ e \circ \mathord{\text{inl}}, \mathord{\text{f₁}}\right), \mathord{\text{V₂.ϱ}}\left(x \circ e \circ \mathord{\text{inr}}, \mathord{\text{f₂}}\right)\right)$.

$$
\begin{gathered}
\forall\, x, \mathord{\text{f₁}}, \mathord{\text{f₂}}, \\
\mathord{\text{V.ϱ}}\left(x, \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right) = \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.ϱ}}\left(x \circ e \circ \mathord{\text{inl}}, \mathord{\text{f₁}}\right), \mathord{\text{V₂.ϱ}}\left(x \circ e \circ \mathord{\text{inr}}, \mathord{\text{f₂}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma Space.rho_boxProd x f₁ f₂ : V.ϱ x (boxProd hs f₁ f₂) =
  boxProd hs (V₁.ϱ (x ∘ e ∘ inl) f₁) (V₂.ϱ (x ∘ e ∘ inr) f₂)
```

## `Space.boxProd_rho`

> When the coordinates and signs of V split into those of V₁ and V₂, ϱ(y₁)f₁ ⊠ ϱ(y₂)f₂ =
> ϱ(y)(f₁ ⊠ f₂), where y is the vector with parts y₁ and y₂.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 90)**

```lean
lemma Space.boxProd_rho y₁ y₂ f₁ f₂ : boxProd hs (V₁.ϱ y₁ f₁) (V₂.ϱ y₂ f₂) =
  V.ϱ ((y₁ ⊕ᵥ y₂) ∘ e.symm) (boxProd hs f₁ f₂) := by simp [rho_boxProd, comp_def]
```

## `Space.boxProd_vacElem`

> For a splitting of the coordinates of V into those of V₁ and V₂ compatible with the signs,
> the product of the vacua of V₁ and V₂ is the vacuum of V.

**Lemma**

$\mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.vacElem}}, \mathord{\text{V₂.vacElem}}\right)$ equals $\mathord{\text{V.vacElem}}$.

$$
\mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.vacElem}}, \mathord{\text{V₂.vacElem}}\right) = \mathord{\text{V.vacElem}}
$$

**Lean declaration (line 95)**

```lean
@[simp] lemma Space.boxProd_vacElem : boxProd hs V₁.vacElem V₂.vacElem = V.vacElem
```

## `Space.boxProd_integrated`

**Lemma**

For any parameter $\mathord{\text{v₁}}$, $\mathord{\text{v₂}}$, $\mathord{\text{f₁}}$, $\mathord{\text{f₂}}$, $\mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.integrated}}\left(\mathord{\text{v₁}}, \mathord{\text{f₁}}\right), \mathord{\text{V₂.integrated}}\left(\mathord{\text{v₂}}, \mathord{\text{f₂}}\right)\right)$ equals $\mathord{\text{V.integrated}}\left(\mathord{\text{realBoxProd}}\left(\mathord{\text{realSigns\_comp\_split}}\left(\mathord{\text{hs}}\right), \mathord{\text{v₁}}, \mathord{\text{v₂}}\right), \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{v₁}}, \mathord{\text{v₂}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}, \\
\mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.integrated}}\left(\mathord{\text{v₁}}, \mathord{\text{f₁}}\right), \mathord{\text{V₂.integrated}}\left(\mathord{\text{v₂}}, \mathord{\text{f₂}}\right)\right) = \mathord{\text{V.integrated}}\left(\mathord{\text{realBoxProd}}\left(\mathord{\text{realSigns\_comp\_split}}\left(\mathord{\text{hs}}\right), \mathord{\text{v₁}}, \mathord{\text{v₂}}\right), \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma Space.boxProd_integrated v₁ v₂ f₁ f₂ : boxProd hs (V₁.integrated v₁ f₁)
  (V₂.integrated v₂ f₂) = V.integrated (realBoxProd (realSigns_comp_split hs) v₁ v₂)
  (boxProd hs f₁ f₂)
```

## `weilMultiplier_fromBlocks`

> The multiplier Δ is multiplicative on blocks: if the coordinates split compatibly with the
> signs and g is block diagonal with blocks g₁, g₂ in the adelic unitary groups of the parts,
> then Δ(g) = Δ(g₁)Δ(g₂).

**Lemma**

$\mathord{\text{weilMultiplier}}\left(g\right)$ equals $\mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right) \cdot \mathord{\text{weilMultiplier}}\left(\mathord{\text{g₂}}\right)$.

$$
\mathord{\text{weilMultiplier}}\left(g\right) = \mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right) \cdot \mathord{\text{weilMultiplier}}\left(\mathord{\text{g₂}}\right)
$$

**Lean declaration (line 109)**

```lean
lemma weilMultiplier_fromBlocks : weilMultiplier g = weilMultiplier g₁ * weilMultiplier g₂
```

## `Space.omega_boxProd`

> If the matrix of g is block diagonal with blocks g₁, g₂ for a sign-compatible splitting of
> the coordinates, then ω(g)(f₁ ⊠ f₂) = ω(g₁)f₁ ⊠ ω(g₂)f₂.

**Lemma**

For any parameter $\mathord{\text{f₁}}$, $\mathord{\text{f₂}}$, $\mathord{\text{V.ω}}\left(g, \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right)$ equals $\mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.ω}}\left(\mathord{\text{g₁}}, \mathord{\text{f₁}}\right), \mathord{\text{V₂.ω}}\left(\mathord{\text{g₂}}, \mathord{\text{f₂}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{f₁}}, \mathord{\text{f₂}}, \\
\mathord{\text{V.ω}}\left(g, \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right) = \mathord{\text{boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.ω}}\left(\mathord{\text{g₁}}, \mathord{\text{f₁}}\right), \mathord{\text{V₂.ω}}\left(\mathord{\text{g₂}}, \mathord{\text{f₂}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma Space.omega_boxProd f₁ f₂ : V.ω g (boxProd hs f₁ f₂) =
  boxProd hs (V₁.ω g₁ f₁) (V₂.ω g₂ f₂)
```

## Lean context

```lean
noncomputable section

open NumberField MvPolynomial Nat Finsupp Finset Function G Matrix Sum Heisenberg.Rep
  Heisenberg.OrthogonalSum

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' : Type}
  [Fintype n] [Fintype n'] {s : n → ℤˣ} (V : Space E n s)

variable {E : Type*} [Field E] [CMType E] {n : Type*}
  [Fintype n] {s : n → ℤˣ} {n₂ : Type*} [Fintype n₂] {s₂ : n₂ → ℤˣ} {n₁ : Type*} [Fintype n₁]
  {s₁ : n₁ → ℤˣ} {e : _ ⊕ _ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂}

omit [Fintype n] [Fintype n₂] [Fintype n₁] in

variable [WeilData E] {g : G E s} {g₁ : G E s₁} {g₂ : G E s₂}
  (h : g.mat.submatrix e e = fromBlocks g₁.mat 0 0 g₂.mat)

include hs h
```
