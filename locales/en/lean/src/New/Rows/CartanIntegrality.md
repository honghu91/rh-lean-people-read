# Mathematical notes on `CartanIntegrality.lean`

Source file `src/New/Rows/CartanIntegrality.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Integral comparison forms seeing the twist through one number (see
> New.Rows.ComparisonForms).
> 
> This file: Denominator lost by the Cartan product at the glued lattice.

## `loss`

> The exponent ∑_τ (|a|·∑_{h<|N|} k⁺(τ, h) + |m|·∑_{h<|m|} k⁻(τ, h)), for the index sets a, N,
> m of the splitting and the weights k⁺, k⁻ of O.

**Definition**

define $\mathord{\text{loss}}$ as $\sum_{\tau} \left(\#\mathord{\text{univ.map}}\left(\mathord{\text{V.dividedEmb}}\right) \cdot \mathord{\text{range}}\left(\mathord{\text{card}}\left(N\right)\right).\mathord{\text{sum}}\left(\mathord{\text{O.colsPlus}}\left(\tau\right)\right) + \mathord{\text{card}}\left(m\right) \cdot \mathord{\text{range}}\left(\mathord{\text{card}}\left(m\right)\right).\mathord{\text{sum}}\left(\left(\mathord{\text{O.colsMinus}}\left(\tau, \mathord{\cdot}\right)\right)\right)\right)$.

$$
\mathord{\text{loss}} = \sum_{\tau} \left(\#\mathord{\text{univ.map}}\left(\mathord{\text{V.dividedEmb}}\right) \cdot \mathord{\text{range}}\left(\mathord{\text{card}}\left(N\right)\right).\mathord{\text{sum}}\left(\mathord{\text{O.colsPlus}}\left(\tau\right)\right) + \mathord{\text{card}}\left(m\right) \cdot \mathord{\text{range}}\left(\mathord{\text{card}}\left(m\right)\right).\mathord{\text{sum}}\left(\left(\mathord{\text{O.colsMinus}}\left(\tau, \mathord{\cdot}\right)\right)\right)\right)
$$

**Lean declaration (line 19)**

```lean
noncomputable def loss := ∑ τ, (#(univ.map V.dividedEmb) * (range (card N)).sum (O.colsPlus τ) +
  card m * (range (card m)).sum (O.colsMinus τ ·))
```

## `norm_schur_inv_cols_le_weylGauge`

> Let 0 ≠ M ∈ 𝔐, the modulus at the places `O.chosenPlace`, `HasColumnsBelow` n l κ, g⁻¹·inc
> f = inc f·h⁻¹, and ϖ·(f-columns of `L.reducedInverse`)·K vanish off columns S for some
> K ∈ GL_l(O/𝔐²). Then ‖S_κ(f-columns of (gγ_L)⁻¹)ιv‖ ≤ |M|_p^{−ν}·`weylGauge`(h, v),
> ν = |S|∑_τ∑_{i<|l|} κ(τ, i).

**Lemma**

For any parameter of type $\mathord{\text{DividedLattice}}\left(O\right)$ $L$, parameter $\kappa$, $h$, $v$, $g$, $S$, parameter of type $l \to n$ $f$, parameter of type $\mathord{\text{HasColumnsBelow}}\left(n, l, \kappa\right)$ $\mathord{\text{hl}}$, assuming There exists parameter of type $\mathord{\text{GL}}\left(l, \mathord{\text{O.chosenModulusSq.ResRing}}\right)$ $K$ such that For any parameter $i$, For any parameter $j$, if $j$ does not belong to $S$, then $\mathord{\text{V.genResidue}} \cdot \left(\mathord{\text{L.reducedInverse.submatrix}}\left(\mathord{\text{id}}, f\right) \cdot \mathord{\text{K.1}}\right)\left(i, j\right)$ equals $0$ (denoted by $\mathord{\text{hS}}$) and $g^{-1}.1.1.\mathord{\text{submatrix}}\left(\mathord{\text{id}}, f\right)$ equals $\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, f\right) \cdot h^{-1}.1.1$ (denoted by $e$), $\left\lVert \mathord{\text{schur}}\left(\kappa, \tau \mapsto \left(g \cdot \mathord{\text{L.γ}}\right)^{-1}.1.1.\mathord{\text{submatrix}}\left(\mathord{\text{id}}, f\right).\mathord{\text{map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{ιₚ}}\right) \circ v \right\rVert$ is less than or equal to $\left(\left\lVert \left(M : \mathord{\text{ℂ\_}}\left[p\right]\right) \right\rVert^{-1}\right)^{\sum_{\tau} \#S \cdot \mathord{\text{range}}\left(\mathord{\text{card}}\left(l\right)\right).\mathord{\text{sum}}\left(\kappa\left(\tau\right)\right)} \cdot \mathord{\text{weylGauge}}\left(\kappa, 0, h, v\right)$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{DividedLattice}}\left(O\right),\; \kappa, h, v, g, S,\; f : l \to n,\; \mathord{\text{hl}} : \mathord{\text{HasColumnsBelow}}\left(n, l, \kappa\right),\; \mathord{\text{hS}} : \exists\, K : \mathord{\text{GL}}\left(l, \mathord{\text{O.chosenModulusSq.ResRing}}\right),\quad \forall\, i,\quad \forall\, j,\quad j \notin S \Longrightarrow \mathord{\text{V.genResidue}} \cdot \left(\mathord{\text{L.reducedInverse.submatrix}}\left(\mathord{\text{id}}, f\right) \cdot \mathord{\text{K.1}}\right)\left(i, j\right) = 0,\; e : g^{-1}.1.1.\mathord{\text{submatrix}}\left(\mathord{\text{id}}, f\right) = \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, f\right) \cdot h^{-1}.1.1, \\
\left\lVert \mathord{\text{schur}}\left(\kappa, \tau \mapsto \left(g \cdot \mathord{\text{L.γ}}\right)^{-1}.1.1.\mathord{\text{submatrix}}\left(\mathord{\text{id}}, f\right).\mathord{\text{map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{ιₚ}}\right) \circ v \right\rVert \le \left(\left\lVert \left(M : \mathord{\text{ℂ\_}}\left[p\right]\right) \right\rVert^{-1}\right)^{\sum_{\tau} \#S \cdot \mathord{\text{range}}\left(\mathord{\text{card}}\left(l\right)\right).\mathord{\text{sum}}\left(\kappa\left(\tau\right)\right)} \cdot \mathord{\text{weylGauge}}\left(\kappa, 0, h, v\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma norm_schur_inv_cols_le_weylGauge (L : DividedLattice O) {κ h v g S} {f : l → n} (hl :
  HasColumnsBelow n l κ) (hS : ∃ K : GL l O.chosenModulusSq.ResRing, ∀ i,
  ∀ j ∉ S, V.genResidue * (L.reducedInverse.submatrix id f * K.1) i j = 0) (e :
  g⁻¹.1.1.submatrix id f = inclMatrix _ f * h⁻¹.1.1) : ‖schur κ (fun τ ↦
  ((g * L.γ)⁻¹.1.1.submatrix id f).map (adeleExtension (weightEmbedding ιₚ τ))) *ᵥ
  ιₚ ∘ v‖ ≤ ‖(M : ℂ_[p])‖⁻¹ ^ (∑ τ, #S * (range (card l)).sum (κ τ)) * weylGauge κ 0 h v
```

## `weylGauge_cartanProduct_le`

> Let L be glued for s and M ≠ 0 an integer in the ideal of the chosen places. The p-adic
> gauge of y·η at (h₁, h₂)γ is at most |M|_p^(−loss) times the gauges of y at h₁ and of η̄ at
> h₂, the latter for the conjugate embedding.

**Lemma**

For any parameter $s$, $L$, parameter of type $\mathord{\text{V.IsGlued}}\left(s, L\right)$ $H$, parameter $h$, $y$, $\eta$, $\mathord{\text{weylGauge}}\left(\mathord{\text{O.κ}}, \mathord{\text{O.detExp}}, \mathord{\text{U.block}}\left(\mathord{\text{V.ε}}, h\right) \cdot \mathord{\text{L.γ}}, \mathord{\text{cartanProduct}}\left(\mathord{\text{V.ε}}, 1, y, \eta\right)\right)$ is less than or equal to $\left(\left\lVert \left(M : \mathord{\text{ℂ\_}}\left[p\right]\right) \right\rVert^{-1}\right)^{\mathord{\text{V.loss}}} \cdot \left(\mathord{\text{weylGauge}}\left(\mathord{\text{\_}}, 0, \mathord{\text{h.1}}, y\right) \cdot \mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{h.2}}, \mathord{\text{star}}\left(\eta\right)\right)\right)$.

$$
\begin{gathered}
\forall\, s, L,\; H : \mathord{\text{V.IsGlued}}\left(s, L\right),\; h, y, \eta, \\
\mathord{\text{weylGauge}}\left(\mathord{\text{O.κ}}, \mathord{\text{O.detExp}}, \mathord{\text{U.block}}\left(\mathord{\text{V.ε}}, h\right) \cdot \mathord{\text{L.γ}}, \mathord{\text{cartanProduct}}\left(\mathord{\text{V.ε}}, 1, y, \eta\right)\right) \le \left(\left\lVert \left(M : \mathord{\text{ℂ\_}}\left[p\right]\right) \right\rVert^{-1}\right)^{\mathord{\text{V.loss}}} \cdot \left(\mathord{\text{weylGauge}}\left(\mathord{\text{\_}}, 0, \mathord{\text{h.1}}, y\right) \cdot \mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{h.2}}, \mathord{\text{star}}\left(\eta\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma weylGauge_cartanProduct_le {s L} (H : V.IsGlued s L) h y η :
  weylGauge O.κ O.detExp (U.block V.ε h * L.γ) (cartanProduct V.ε 1 y η) ≤ ‖(M : ℂ_[p])‖⁻¹ ^
  V.loss * (weylGauge _ 0 h.1 y * weylGauge (ι := ⟨ιₚ.comp conj⟩) _ 0 h.2 (star η))
```

## Lean context

```lean
namespace DividedSplitting

open Matrix ComplexConjugate Finset Fintype IsUltrametricDist Ideal Modulus

attribute [local simp ←] map_inv coe_units_inv

variable {E r n N m a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m]
  [Fintype a] [Fintype l] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) {p}
  [Fact p.Prime] [ι : PadicPlace p] {M : ℕ} [NeZero M] (hM : ↑M ∈ (O.levelModulus 1 false).ideal)

include hM

omit [Fintype a] in
```
