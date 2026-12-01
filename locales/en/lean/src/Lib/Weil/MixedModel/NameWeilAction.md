# Mathematical notes on `NameWeilAction.lean`

Source file `src/Lib/Weil/MixedModel/NameWeilAction.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Coordinate changes keeping the vacuum intertwine Heisenberg and Weil operators (negation,
> conjugation). Schrödinger data are compatible with direct sums and changes of space. Weil action in
> the Schrödinger model at split finite places; products over disjoint places.

## `Std`

> A change of adelic coordinates φ = A × B keeping β up to σ, where the real part A keeps the
> Gaussian and the finite part B keeps Ô^n and turns x*x into −x*x.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 24)**

```lean
structure Std (σ : ℂ →+* ℂ) s₁ s where
  φ : (n → 𝔸 E) ≃ₜ+ (n₁ → 𝔸 E)
  realEquiv : (_ → ℂ) ≃ₜ+ (_ → ℂ)
  finEquiv : (n → 𝔸f E) ≃ₜ+ (_ → 𝔸f E)
  apply_adelicSum y : φ ((adelicSum E s).equiv y) =
    (adelicSum E s₁).equiv (realEquiv y.1, finEquiv y.2)
  beta_realEquiv x y : σ ((realHeis (realSigns E s₁)).β (realEquiv x) (realEquiv y)) =
    (realHeis (realSigns E s)).β x y
  vac_realEquiv x : realVac (realEquiv x) = realVac x
  psi₀_finEquiv x y : σ (psi₀ E (half * star (finEquiv y) ⬝ᵥ finEquiv x)) =
    psi₀ E (half * star y ⬝ᵥ x)
  dot_finEquiv x : star (finEquiv x) ⬝ᵥ finEquiv x = -star x ⬝ᵥ x
  finEquiv_mem x : finEquiv x ∈ stdLattice .. ↔ x ∈ stdLattice ..
```

## `Std.beta_phi`

> A change of adelic coordinates φ as in `Std` keeps the bicharacter up to σ: σ(β₁(φx,
> φy)) = β(x,y) for all x, y.

**Lemma**

For any parameter $x$, $y$, $\sigma\left(\mathord{\text{adelicHeis}}\left(E, \mathord{\text{s₁}}\right).\beta\left(\mathord{\text{D.φ}}\left(x\right), \mathord{\text{D.φ}}\left(y\right)\right)\right)$ equals $\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
\sigma\left(\mathord{\text{adelicHeis}}\left(E, \mathord{\text{s₁}}\right).\beta\left(\mathord{\text{D.φ}}\left(x\right), \mathord{\text{D.φ}}\left(y\right)\right)\right) = \mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma Std.beta_phi : ∀ x y, σ ((adelicHeis E s₁).β (D.φ x) (D.φ y)) = (adelicHeis E s).β x y
```

## `Std.vacuumFn_apply`

> A change of adelic coordinates φ as in `Std` keeps the vacuum function e = `vacuumFn`:
> e(φx) = e(x) for all x.

**Lemma**

For any parameter $x$, $\mathord{\text{vacuumFn}}\left(\mathord{\text{D.φ}}\left(x\right)\right)$ equals $\mathord{\text{vacuumFn}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{vacuumFn}}\left(\mathord{\text{D.φ}}\left(x\right)\right) = \mathord{\text{vacuumFn}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma Std.vacuumFn_apply : ∀ x, vacuumFn (D.φ x) = vacuumFn x
```

## `Std.apply_finVec`

**Lemma**

For any parameter $x$, $\mathord{\text{D.φ}}\left(\mathord{\text{finVec}}\left(x\right)\right)$ equals $\mathord{\text{finVec}}\left(\mathord{\text{D.finEquiv}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{D.φ}}\left(\mathord{\text{finVec}}\left(x\right)\right) = \mathord{\text{finVec}}\left(\mathord{\text{D.finEquiv}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Std.apply_finVec x : D.φ (finVec x) =
  finVec (D.finEquiv x)
```

## `Std.map`

> For a change of coordinates φ with twist σ, the continuous σ-semilinear map from 𝒮(V₁) to
> 𝒮(V) sending the coefficient function c to σ∘c∘φ.

**Definition**

define $\mathord{\text{Std.map}}$ as $\mathord{\text{transport}}\left(\mathord{\text{D.beta\_phi}}, \mathord{\text{D.vacuumFn\_apply}}\right)$ with values of type $\mathord{\text{𝒮}}\left(\mathord{\text{V₁}}\right) \to \mathord{\text{SL}}\left[\sigma\right]\left(\mathord{\text{𝒮}}, V\right)$.

$$
\mathord{\text{Std.map}} = \mathord{\text{transport}}\left(\mathord{\text{D.beta\_phi}}, \mathord{\text{D.vacuumFn\_apply}}\right)
$$

**Lean declaration (line 64)**

```lean
noncomputable def Std.map : 𝒮 V₁ →SL[σ] 𝒮 V := transport D.beta_phi D.vacuumFn_apply
```

## `Std.map_ϱ`

> For a vacuum-preserving change of coordinates D with underlying map φ, the induced map from
> 𝒮(V₁) to 𝒮(V) intertwines the Heisenberg operators: it sends ϱ(φx)f to ϱ(x) applied to the
> image of f, for all x and f.

**Lemma**

For any parameter $x$, $f$, $\mathord{\text{D.map}}\left(\mathord{\text{V₁.ϱ}}\left(\mathord{\text{D.φ}}\left(x\right), f\right)\right)$ equals $\mathord{\text{V.ϱ}}\left(x, \mathord{\text{D.map}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, x, f, \\
\mathord{\text{D.map}}\left(\mathord{\text{V₁.ϱ}}\left(\mathord{\text{D.φ}}\left(x\right), f\right)\right) = \mathord{\text{V.ϱ}}\left(x, \mathord{\text{D.map}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma Std.map_ϱ x f : D.map (V₁.ϱ (D.φ x) f) = V.ϱ x (D.map f)
```

## `Std.map_vacElem`

> The transport c ↦ c^φ from 𝒮(V₁) to 𝒮(V) attached to a change of coordinates D sends the
> vacuum of V₁ to the vacuum of V.

**Lemma**

$\mathord{\text{D.map}}\left(\mathord{\text{V₁.vacElem}}\right)$ equals $\mathord{\text{V.vacElem}}$.

$$
\mathord{\text{D.map}}\left(\mathord{\text{V₁.vacElem}}\right) = \mathord{\text{V.vacElem}}
$$

**Lean declaration (line 75)**

```lean
@[simp] lemma Std.map_vacElem : D.map V₁.vacElem = V.vacElem
```

## `Std.ω_map`

> Let φ be a vacuum-preserving change of coordinates with twist σ. If φ(gx) = g₁φ(x) for all x
> and σ(Δ(g₁)) = c·Δ(g), then (ω(g₁)f)^φ = c·ω(g)(f^φ) for all f in 𝒮(V₁).

**Lemma**

For any parameter $g$, $\mathord{\text{g₁}}$, parameter $c$, parameter $f$, assuming For any parameter $x$, $\mathord{\text{D.φ}}\left(\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(x\right)\right)$ equals $\mathord{\text{g₁.mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{D.φ}}, x\right)$ (denoted by $h$) and $\sigma\left(\mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right)\right)$ equals $c \cdot \mathord{\text{weilMultiplier}}\left(g\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{D.map}}\left(\mathord{\text{V₁.ω}}\left(\mathord{\text{g₁}}, f\right)\right)$ equals $c \cdot \mathord{\text{V.ω}}\left(g, \mathord{\text{D.map}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, g, \mathord{\text{g₁}},\; h : \forall\, x,\quad \mathord{\text{D.φ}}\left(\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(x\right)\right) = \mathord{\text{g₁.mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{D.φ}}, x\right),\; c,\; \mathord{\text{hc}} : \sigma\left(\mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right)\right) = c \cdot \mathord{\text{weilMultiplier}}\left(g\right),\; f, \\
\mathord{\text{D.map}}\left(\mathord{\text{V₁.ω}}\left(\mathord{\text{g₁}}, f\right)\right) = c \cdot \mathord{\text{V.ω}}\left(g, \mathord{\text{D.map}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma Std.ω_map {g g₁} (h : ∀ x, D.φ (g.mat *ᵥ x) = g₁.mat *ᵥ D.φ x) {c} (hc : σ (weilMultiplier
  g₁) = c * weilMultiplier g) f : D.map (V₁.ω g₁ f) = c • V.ω g (D.map f)
```

## `Std.realMap`

> For a change of coordinates with archimedean part A and twist σ, the continuous σ-semilinear
> map of Fock spaces sending v to σ∘v∘A.

**Definition**

define $\mathord{\text{Std.realMap}}$ as $\mathord{\text{transport}}\left(\mathord{\text{D.beta\_realEquiv}}, \mathord{\text{D.vac\_realEquiv}}\right)$.

$$
\mathord{\text{Std.realMap}} = \mathord{\text{transport}}\left(\mathord{\text{D.beta\_realEquiv}}, \mathord{\text{D.vac\_realEquiv}}\right)
$$

**Lean declaration (line 89)**

```lean
noncomputable def Std.realMap := transport D.beta_realEquiv D.vac_realEquiv
```

## `Std.map_integrated`

**Lemma**

For any parameter $v$, $f$, $\mathord{\text{D.map}}\left(\mathord{\text{V₁.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V.integrated}}\left(\mathord{\text{D.realMap}}\left(v\right), \mathord{\text{D.map}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, v, f, \\
\mathord{\text{D.map}}\left(\mathord{\text{V₁.integrated}}\left(v, f\right)\right) = \mathord{\text{V.integrated}}\left(\mathord{\text{D.realMap}}\left(v\right), \mathord{\text{D.map}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma Std.map_integrated v f : D.map (V₁.integrated v f) = V.integrated (D.realMap v) (D.map f)
```

## `Std.starCoordEquiv`

> For a bijection e, units u_i of a topological ring R and a continuous involution τ, the
> topological additive isomorphism sending x to (u_i τ(x_{e(i)}))_i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 100)**

```lean
def Std.starCoordEquiv {ι κ R} [Ring R] [TopologicalSpace R] [ContinuousMul R] [StarRing R]
  [ContinuousStar R] (e : κ ≃ ι) (u : κ → Rˣ) : (ι → R) ≃ₜ+ (κ → R) := .mk (by
  use! fun x i ↦ u i * star x (e i), fun x ↦ star (fun i ↦ (u i)⁻¹ * x i) ∘ e.symm <;> cat_disch)
```

## `finVec_zero`

**Lemma**

$\mathord{\text{finVec}}\left(\left(0 : n \to \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ equals $0$.

$$
\mathord{\text{finVec}}\left(\left(0 : n \to \mathord{\text{𝔸f}}\left(E\right)\right)\right) = 0
$$

**Lean declaration (line 112)**

```lean
@[simp] lemma finVec_zero : finVec (0 : n → 𝔸f E) = 0
```

## `Std.map_name`

> Let S ∩ S̄ = S' ∩ S̄' = ∅, and let the finite part B of D carry S'-parts to S-parts and (S'
> ∪ S̄')-parts to (S ∪ S̄)-parts. For Ψ Schwartz–Bruhat above S, D sends Ψ⊗vac, named at S, to
> (σ∘Ψ∘B)⊗vac, named at S'.

**Lemma**

For any parameter $\sigma$, parameter of type $\mathord{\text{Std}}\left(E, \sigma, \mathord{\text{\_}}, s\right)$ $D$, parameter $S'$, parameter of type $\mathord{\text{S.IsConjDisjoint}}$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{S'.IsConjDisjoint}}$ $\mathord{\text{hS'}}$, assuming an instance of $\mathord{\text{RingHomIsometric}}\left(\sigma\right)$ is available and For any parameter $x$, $\mathord{\text{D.finEquiv}}\left(\mathord{\text{idem}}\left(S'\right) \cdot x\right)$ equals $\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{D.finEquiv}}\left(x\right)$ (denoted by $h$) and For any parameter $x$, $\mathord{\text{D.finEquiv}}\left(\mathord{\text{idem}}\left(\mathord{\text{S'.conjClosure}}\right) \cdot x\right)$ equals $\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{D.finEquiv}}\left(x\right)$ (denoted by $h'$) and an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \Psi\right)$ is available, $\mathord{\text{D.map}}\left(\mathord{\text{V₁.name}}\left(S, \Psi, \mathord{\text{V₁.vacElem}}\right)\right)$ equals $\mathord{\text{V.name}}\left(S', \left(\sigma \mathbin{<\!|} \Psi \mathbin{<\!|} \mathord{\text{D.finEquiv}}\left(\mathord{\cdot}\right)\right), \mathord{\text{V.vacElem}}\right)$.

$$
\begin{gathered}
\forall\, \sigma,\; \left[\mathord{\text{RingHomIsometric}}\left(\sigma\right)\right],\; D : \mathord{\text{Std}}\left(E, \sigma, \mathord{\text{\_}}, s\right),\; S',\; h : \forall\, x,\quad \mathord{\text{D.finEquiv}}\left(\mathord{\text{idem}}\left(S'\right) \cdot x\right) = \mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{D.finEquiv}}\left(x\right),\; h' : \forall\, x,\quad \mathord{\text{D.finEquiv}}\left(\mathord{\text{idem}}\left(\mathord{\text{S'.conjClosure}}\right) \cdot x\right) = \mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{D.finEquiv}}\left(x\right),\; \mathord{\text{hS}} : \mathord{\text{S.IsConjDisjoint}},\; \mathord{\text{hS'}} : \mathord{\text{S'.IsConjDisjoint}},\; \left[\mathord{\text{hΨ}} : \mathord{\text{IsSchwartzBruhat}}\left(S, \Psi\right)\right], \\
\mathord{\text{D.map}}\left(\mathord{\text{V₁.name}}\left(S, \Psi, \mathord{\text{V₁.vacElem}}\right)\right) = \mathord{\text{V.name}}\left(S', \left(\sigma \mathbin{<\!|} \Psi \mathbin{<\!|} \mathord{\text{D.finEquiv}}\left(\mathord{\cdot}\right)\right), \mathord{\text{V.vacElem}}\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma Std.map_name {σ} [RingHomIsometric σ] (D : Std E σ _ s) {S'} (h : ∀ x, D.finEquiv (idem S' •
  x) = idem S • D.finEquiv x) (h' : ∀ x, D.finEquiv (idem S'.conjClosure • x) = idem S.conjClosure •
  D.finEquiv x) (hS : S.IsConjDisjoint) (hS' : S'.IsConjDisjoint) [hΨ : IsSchwartzBruhat S Ψ] :
  D.map (V₁.name S Ψ V₁.vacElem) = V.name S' (σ <| Ψ <| D.finEquiv ·) V.vacElem
```

## `Space.boxProd_projOn`

> Along a splitting of the coordinates, the product of data respects the vacuum projections above
> S at the base point: P^S f₁ ⊠ P^S f₂ = P^S (f₁ ⊠ f₂).

**Lemma**

For any parameter $\mathord{\text{f₁}}$, $\mathord{\text{f₂}}$, $\mathord{\text{V.boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.projOn}}\left(S, \mathord{\text{f₁}}\right), \mathord{\text{V₂.projOn}}\left(S, \mathord{\text{f₂}}\right)\right)$ equals $\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{f₁}}, \mathord{\text{f₂}}, \\
\mathord{\text{V.boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.projOn}}\left(S, \mathord{\text{f₁}}\right), \mathord{\text{V₂.projOn}}\left(S, \mathord{\text{f₂}}\right)\right) = \mathord{\text{V.projOn}}\left(S, \mathord{\text{V.boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{f₁}}, \mathord{\text{f₂}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma Space.boxProd_projOn f₁ f₂ : V.boxProd hs (V₁.projOn S f₁) (V₂.projOn S f₂) =
  V.projOn S (V.boxProd hs f₁ f₂)
```

## `Space.name_mem_finitePart`

> For any set S of finite places and any function Ψ on finite adelic vectors, the operator Ψ⊗
> named by Ψ at S (`Space.name`) maps the finite part 𝒲_f of 𝒮(V) into itself.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 136)**

```lean
lemma Space.name_mem_finitePart S Ψ {f} (h : f ∈ V.finitePart := by simp) :
  V.name S Ψ f ∈ V.finitePart := by
  simp [name, heisenbergComb, sum_smul_mem, rho_finVec_mem_finitePart, projOn_mem_finitePart h]
```

## `Space.boxProd_name`

> Names multiply on vacua: for S disjoint from S̄ and Ψ, Ψ′ Schwartz–Bruhat above S, (Ψ⊗vac) ⊠
> (Ψ′⊗vac) = Θ⊗vac, where Θ(x) = Ψ(x₁)Ψ′(x₂) for the two blocks x₁, x₂ of coordinates.

**Lemma**

For any parameter $\Theta$, parameter of type $\mathord{\text{S.IsConjDisjoint}}$ $\mathord{\text{hS}}$, assuming an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \Psi\right)$ is available and an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{Ψ'}}\right)$ is available and $\Theta$ equals $x \mapsto \Psi\left(x \circ e \circ \mathord{\text{.inl}}\right) \cdot \mathord{\text{Ψ'}}\left(x \circ e \circ \mathord{\text{.inr}}\right)$ (denoted by $h$), $\mathord{\text{V.boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.name}}\left(S, \Psi, \mathord{\text{V₁.vacElem}}\right), \mathord{\text{V₂.name}}\left(S, \mathord{\text{Ψ'}}, \mathord{\text{V₂.vacElem}}\right)\right)$ equals $\mathord{\text{V.name}}\left(S, \Theta, \mathord{\text{V.vacElem}}\right)$.

$$
\begin{gathered}
\forall\, \Theta,\; \mathord{\text{hS}} : \mathord{\text{S.IsConjDisjoint}},\; \left[\mathord{\text{hΨ}} : \mathord{\text{IsSchwartzBruhat}}\left(S, \Psi\right)\right],\; \left[\mathord{\text{hΨ'}} : \mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{Ψ'}}\right)\right],\; h : \Theta = \left(x \mapsto \Psi\left(x \circ e \circ \mathord{\text{.inl}}\right) \cdot \mathord{\text{Ψ'}}\left(x \circ e \circ \mathord{\text{.inr}}\right)\right), \\
\mathord{\text{V.boxProd}}\left(\mathord{\text{hs}}, \mathord{\text{V₁.name}}\left(S, \Psi, \mathord{\text{V₁.vacElem}}\right), \mathord{\text{V₂.name}}\left(S, \mathord{\text{Ψ'}}, \mathord{\text{V₂.vacElem}}\right)\right) = \mathord{\text{V.name}}\left(S, \Theta, \mathord{\text{V.vacElem}}\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma Space.boxProd_name {Θ} (hS : S.IsConjDisjoint) [hΨ : IsSchwartzBruhat S Ψ] [hΨ' :
  IsSchwartzBruhat S Ψ'] (h : Θ = fun x ↦ Ψ (x ∘ e ∘ .inl) * Ψ' (x ∘ e ∘ .inr)) :
  V.boxProd hs (V₁.name S Ψ V₁.vacElem) (V₂.name S Ψ' V₂.vacElem) = V.name S Θ V.vacElem
```

## `Space.name_union`

> Let S, T be disjoint, with S ∪ T disjoint from its conjugate, and let Ψ, Ψ' be
> Schwartz–Bruhat on S, T respectively. Then naming ΨΨ' at S ∪ T is naming Ψ' at T followed by
> Ψ at S: (ΨΨ')⊗f = Ψ⊗(Ψ'⊗f).

**Lemma**

For any parameter $\mathord{\text{Ψ'}}$, $T$, parameter of type $\left(S \cup T\right).\mathord{\text{IsConjDisjoint}}$ $h$, parameter of type $\mathord{\text{Disjoint}}\left(S, T\right)$ $d$, parameter $f$, assuming an instance of $\mathord{\text{IsSchwartzBruhat}}\left(T, \mathord{\text{Ψ'}}\right)$ is available, $\mathord{\text{V.name}}\left(S \cup T, \Psi \cdot \mathord{\text{Ψ'}}, f\right)$ equals $\mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.name}}\left(T, \mathord{\text{Ψ'}}, f\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{Ψ'}}, T,\; h : \left(S \cup T\right).\mathord{\text{IsConjDisjoint}},\; d : \mathord{\text{Disjoint}}\left(S, T\right),\; \left[b : \mathord{\text{IsSchwartzBruhat}}\left(T, \mathord{\text{Ψ'}}\right)\right],\; f, \\
\mathord{\text{V.name}}\left(S \cup T, \Psi \cdot \mathord{\text{Ψ'}}, f\right) = \mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.name}}\left(T, \mathord{\text{Ψ'}}, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 164)**

```lean
lemma Space.name_union {Ψ' T} (h : (S ∪ T).IsConjDisjoint) (d : Disjoint S T) [b :
  IsSchwartzBruhat T Ψ'] f : V.name (S ∪ T) (Ψ * Ψ') f = V.name S Ψ (V.name T Ψ' f)
```

## `Space.omega_name`

> Let S be disjoint from its conjugate, Ψ Schwartz–Bruhat above S, and u = ω(g)(𝟙(g·)⊗f), 𝟙
> the indicator of vectors integral at S. Then P^S u = u and ω(g)(Ψ⊗f) = Ψ(g⁻¹·)⊗u, g acting
> on functions through its finite part.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 180)**

```lean
lemma Space.omega_name g f : let u := V.ω g (V.name S (boxIndicator n S <| g.2 *ᵥ ·) f)
  V.projOn S u = u ∧ V.ω g (V.name S Ψ f) = V.name S (Ψ <| ↑g.2⁻¹ *ᵥ ·) u := by
  let T := (V.ω g ∘L .apply ℂ _ f).1 ∘ₗ V.name S ∘ₗ .funLeft ℂ ℂ g.2.1.1.mulVec
  intro u
  have A y : T (schrodingerAct S y (boxIndicator n S)) = V.ϱ (finVec (idem S.conjClosure • y))
    u := by erw [← (mulVec_surjective_of_invertible g.2 y).choose_spec, ← mulVec_smul,
    ← mulVec_finVec g.mat, ← ω_ϱ, ϱ_name hS]; simp [T, schrodingerAct, LinearMap.pi]
  exact (exists_schrodingerComb_eq hS (.comp_mulVec _)).rec fun _ e ↦
    (iff_self_and.2 fun _ ↦ .trans (by simp [T]) <| congr(T $e).symm.trans <|
    e ▸ by simp [*, name_schrodingerAct_boxIndicator]).1 (V.map_projOn_eq_const 1 fun y h ↦ by
    simpa [A] using! congr(T $(schrodingerAct_boxIndicator hS (integralBox_compl_inter.ge h).2)))
```

## `Space.ω_name_on`

> Let S be disjoint from its conjugate and Ψ Schwartz–Bruhat on S. For a finite unitary g
> supported on S ∪ S̄, ω(g)(Ψ⊗f) = υ(det g_S)⁻¹ |det g_S|^(−1/2) Ψ(g⁻¹·)⊗f.

**Lemma**

For any parameter $g$, parameter $f$, assuming $g$ belongs to $\mathord{\text{Gf.supportedOn}}\left(n, S\right)$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{V.ω}}\left(g, \mathord{\text{V.name}}\left(S, \Psi, f\right)\right)$ equals $\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{chiAdelic}}\left(\mathord{\text{detOn}}\left(S, \mathord{\text{g.1}}\right)\right)\right) \cdot \mathord{\text{V.name}}\left(S, \left(\Psi \mathbin{<\!|} \uparrow g^{-1} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right), f\right)$.

$$
\begin{gathered}
\forall\, g,\; \mathord{\text{hg}} : g \in \mathord{\text{Gf.supportedOn}}\left(n, S\right),\; f, \\
\mathord{\text{V.ω}}\left(g, \mathord{\text{V.name}}\left(S, \Psi, f\right)\right) = \mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{chiAdelic}}\left(\mathord{\text{detOn}}\left(S, \mathord{\text{g.1}}\right)\right)\right) \cdot \mathord{\text{V.name}}\left(S, \left(\Psi \mathbin{<\!|} \uparrow g^{-1} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right), f\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma Space.ω_name_on {g} (hg : g ∈ Gf.supportedOn n S) f : V.ω g (V.name S Ψ f) = starRingEnd ℂ
    (chiAdelic (detOn S g.1)) • V.name S (Ψ <| ↑g⁻¹ *ᵥ ·) f
```

## Lean context

```lean
open Heisenberg stdLattice Matrix IsVacuum NumberField Finset Submodule Space

section

variable {E} [Field E] [CMType E] [WeilData E] {n : Type*}
  [Fintype n] {s} {n₁ : Type*} [Fintype n₁]

variable (E) in

variable {s₁ σ} [RingHomIsometric σ] (D : Std E σ s₁ s) {V : Space E n s} {V₁ : Space E n₁ s₁}

section

omit [RingHomIsometric σ]

end

variable {E : _} [Field E] [CMType E] [WeilData E] {n : _} [Fintype n]
  {s n₁ : _} {n₂} [Fintype n₁] [Fintype n₂] {s₁ : _} {s₂} {V : Space E n s} {V₁ : Space E n₁ s₁} {V₂
  : Space E n₂ s₂} {S Ψ Ψ'} {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)

attribute [local simp] funext_iff mem_integralBox finVec name_schrodingerAct_boxIndicator
  Finsupp.sum

omit [Fintype n] in

end

attribute [local simp ↓] Finsupp.lift_apply Finsupp.sum Function.comp_def LinearMap.funLeft
  Space.name_projOn idem_apply

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n}
  [Fintype n] {s} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s) {Ψ} [hΨ :
  IsSchwartzBruhat (n := n) S Ψ]

include hS
```
