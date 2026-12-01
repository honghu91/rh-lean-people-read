# Mathematical notes on `EichlerFlag.lean`

Source file `src/New/Filling/EichlerFlag.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> Part of: Positive kernels and a sieve losing almost nothing (see New.Filling.GlobalSieve).
> 
> This file: Link of two frames, Gram discriminant g(γ); basis of the marked unimodular lattice.
> Abstract systems of positive kernels: products, semicontinuity, floor-by-floor sieve bound. Eichler
> maps along a frame vector lie in the Bessel unipotent group; character value.

## `latMiddleGram`

> The Gram matrix of X₀ ⊕ Ez in the basis x_i (i ≠ k₀), v, z, where v = x_{k₀}/π̄ + z/N is
> isotropic (N = ππ̄), h(v, z) = −1 and h(z, z) = −N.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 17)**

```lean
def latMiddleGram {R} [CommRing R] (𝔰 : Shape) (N : R)
    : 𝔰.Form R := let c := of fun i _ ↦ ite (i = 𝔰.k₀) (-1) 0
  (scaleAt 0 𝔰.k₀).fromBlocks c cᵀ (of fun _ _ ↦ -N)
```

## `middleBaseChange`

> The matrix whose columns are the orthonormal vectors x_i of X₀ in the basis x_i (i ≠ k₀), v,
> z, where v = x_{k₀}/p̄ + z/(p p̄).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 29)**

```lean
def middleBaseChange := (scaleAt (star p.1) 𝔰.k₀).fromRows (of fun () j ↦ ite (j = 𝔰.k₀) (-p⁻¹) 0)
```

## `besselLatticeBasis`

> The invertible matrix whose columns are the basis e_a; x_i (i ≠ k₀), v, z; e*_a in standard
> coordinates, where v = x_{k₀}/p̄ + z/(p p̄).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 33)**

```lean
def besselLatticeBasis : GL 𝔰.BesselIndex
  R := by use fromBlocks 1 0 0 (((scaleAt (star p⁻¹.1) 𝔰.k₀).fromBlocks 0 (of fun _ j ↦ ite (j =
  𝔰.k₀) ↑(p * star p)⁻¹ 0) 1).fromBlocks 0 0 1), fromBlocks 1 0 0 (((middleBaseChange 𝔰 p).fromCols
  (fromRows 0 1)).fromBlocks 0 0 1) <;> simp [middleBaseChange, ← star_mul,
  mul_right_comm _ p⁻¹.1] <;> grind
```

## `frameDisc`

> For Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|², where |x|²
> means x x̄.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 43)**

```lean
def frameDisc Z := let d := leadingMinor Z 𝔰.top.castSucc; Z.det * star Z.det - N ^ 2 * (d * star d)
```

## `gram_besselLatticeBasis`

**Lemma**

if $p \cdot \mathord{\text{star}}\left(\uparrow p\right)$ equals $N$, then $\mathord{\text{besselLatticeBasis}}\left(\mathord{\text{𝔰}}, p\right).1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{𝔰.middleGram}}\left(N\right).\mathord{\text{splitGram}} \cdot \mathord{\text{besselLatticeBasis}}\left(\mathord{\text{𝔰}}, p\right)$ equals $\mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right).\mathord{\text{splitGram}}$.

$$
\begin{gathered}
p \cdot \mathord{\text{star}}\left(\uparrow p\right) = N\;\Longrightarrow \\
\mathord{\text{besselLatticeBasis}}\left(\mathord{\text{𝔰}}, p\right).1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{𝔰.middleGram}}\left(N\right).\mathord{\text{splitGram}} \cdot \mathord{\text{besselLatticeBasis}}\left(\mathord{\text{𝔰}}, p\right) = \mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right).\mathord{\text{splitGram}}
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma gram_besselLatticeBasis : p * star ↑p = N → (besselLatticeBasis 𝔰 p).1ᴴ *
  (𝔰.middleGram N).splitGram * besselLatticeBasis 𝔰 p = (latMiddleGram 𝔰 N).splitGram
```

## `framePair`

> For k in the unitary group, the matrix (f | kf) of the frame f and its image under k, side
> by side.

**Abbreviation**

define $\mathord{\text{framePair}}$ as $\mathord{\text{frameImage}}\left(1\right).\mathord{\text{fromCols}}\left(\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right)\right)$.

$$
\mathord{\text{framePair}} = \mathord{\text{frameImage}}\left(1\right).\mathord{\text{fromCols}}\left(\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right)\right)
$$

**Lean declaration (line 52)**

```lean
abbrev framePair := (frameImage 1).fromCols (frameImage γ.1.1)
```

## `isotropicFramePair`

> The matrix with columns e₁, …, e_ϱ, ke₁, …, ke_ϱ.

**Abbreviation**

define $\mathord{\text{isotropicFramePair}}$ as $\mathord{\text{framePair}}\left(\gamma\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, \mathord{\text{.map}}\left(\mathord{\text{castSucc}}, \mathord{\text{castSucc}}\right)\right)$.

$$
\mathord{\text{isotropicFramePair}} = \mathord{\text{framePair}}\left(\gamma\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, \mathord{\text{.map}}\left(\mathord{\text{castSucc}}, \mathord{\text{castSucc}}\right)\right)
$$

**Lean declaration (line 55)**

```lean
abbrev isotropicFramePair := (framePair γ).submatrix id (.map castSucc castSucc)
```

## `linkMatrix`

> For γ in the unitary group of the whole space, the matrix of the map sending t to the pair
> of middle blocks (coordinates on V_ϱ) of t and of γ⁻¹t.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 59)**

```lean
def linkMatrix := let m (x : T.G) := x.1.1.toRows₂.toRows₁; (m 1).fromRows (m γ⁻¹)
```

## `link`

> The link of γ: the module of pairs (class of y, class of γ⁻¹y) in (X^⊥/X)², for y orthogonal
> to X and γX, where X is spanned by e₁, …, e_ϱ.

**Definition**

define $\mathord{\text{link}}$ as $\left(\mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}}\right).\mathord{\text{mulVecLin.ker.map}}\left(\mathord{\text{linkMatrix}}\left(\gamma\right).\mathord{\text{mulVecLin}}\right)$.

$$
\mathord{\text{link}} = \left(\mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}}\right).\mathord{\text{mulVecLin.ker.map}}\left(\mathord{\text{linkMatrix}}\left(\gamma\right).\mathord{\text{mulVecLin}}\right)
$$

**Lean declaration (line 63)**

```lean
def link := ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker.map (linkMatrix γ).mulVecLin
```

## `dampedPower`

> The real number ℓ_k(r) = r^k·min(1, r)⁶.

**Definition**

Given parameter $k$, real number $r$, define $\mathord{\text{dampedPower}}\left(k, r\right)$ as $r^{k} \cdot \mathord{\text{min}}\left(1, r\right)^{6}$.

$$
\mathord{\text{dampedPower}}\left(k, r\right) = r^{k} \cdot \mathord{\text{min}}\left(1, r\right)^{6}
$$

**Lean declaration (line 68)**

```lean
def dampedPower k (r : ℝ) := r ^ k * min 1 r ^ 6
```

## `headWeight`

> The product over l of `dampedPower` K at |p₀p₁⋯p_l|⁻¹, the inverse absolute values of the
> partial products of the coordinates of p.

This declaration is shown in the original Lean. Unsupported symbol ‖.

**Lean declaration (line 72)**

```lean
def headWeight K i (p : ℕ → ℂˣ) := ∏ l ∈ range i, dampedPower K ‖∏ a ∈ range (l + 1), (p a).1‖⁻¹
```

## `SieveSystem`

> A system of forms J_i(p, q), i ≤ n + 1, over a measured ring C: J_i integrates J_{i+1} over
> a common entry; J_{n+1} is continuous, positive on equal entries n; |J_0| ≤ En; βΛΛ bounds
> unit frequencies and unequal entries.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 81)**

```lean
structure SieveSystem (u : C → U) (ι : U → C) (n : ℕ) (J : ℕ → _ → _ → ℂ) (ψ : C → ℂ) (En : ℝ)
    (Λ : ℕ → _ → ℝ) (β : C → ℝ) where
  psi_zero : ψ 0 = 1
  step i p q ξ : i ≤ n → let f c := ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))
    Integrable f ∧ (ξ = 0 → ∫ c, f c = J i p q) ∧ (IsUnit ξ → ‖∫ c, f c‖ ≤ β ξ * (Λ i p * Λ i q))
  posSemidef {κ : Type} [Fintype κ] (a : κ → ℕ → U) t : (∀ i, a i n = t) →
    (of fun i j ↦ J (n + 1) (a i) (a j)).PosSemidef
  continuous : Continuous (J (n + 1)).uncurry
  norm_bot_le p q : ‖J 0 p q‖ ≤ En
  off_diagonal i p q : i < n → let ξ := ι (p i) - ι (q i)
              IsUnit ξ → ‖J (i + 1) p q‖ ≤ β ξ * (Λ (i + 1) p * Λ (i + 1) q)
```

## `SieveSystem.pi`

> Finitely many systems on ℂ for `unitOrOne` and `wave`, sharing ι' and the head bounds Λ',
> and a system on C of the same length give a system on ℂ^τ × C: forms, characters and bounds
> are multiplied, u and ι taken factorwise.

**Lemma**

For any parameter of type $\mathord{\text{SieveSystem}}\left(u, \iota, n, J, \psi, \mathord{\text{En}}, \Lambda, \beta\right)$ $K$, parameter $\mathord{\text{ι'}}$, $\mathord{\text{Λ'}}$, parameter of type $\tau \to \mathord{\text{\_}}$ $J'$, $\mathord{\text{En'}}$, $\gamma$, parameter of type $\forall\, v,\quad \mathord{\text{SieveSystem}}\left(\mathord{\text{unitOrOne}}, \mathord{\text{ι'}}, n, J'\left(v\right), \mathord{\text{wave}}, \mathord{\text{En'}}\left(v\right), \mathord{\text{Λ'}}, \gamma\left(v\right)\right)$ $H$, assuming an instance of $\mathord{\text{SFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(C, \mathord{\text{\_}}\right)\right)$ is available, $\mathord{\text{SieveSystem}}\left(\left(\mathord{\text{Prod.map}}\left(\left(\mathord{\text{unitOrOne}} \circ \mathord{\cdot}\right), u\right)\right), \left(\mathord{\text{.map}}\left(\left(\mathord{\text{ι'}} \circ \mathord{\cdot}\right), \iota\right)\right), n, \left(i, p, q \mapsto \left(\prod_{v} J'\left(v, i, \left(\left(\mathord{\cdot}.1\left(v\right)\right) \circ p\right), \left(\left(\mathord{\cdot}.1\left(v\right)\right) \circ q\right)\right)\right) \cdot J\left(i, \left(\left(\mathord{\cdot}.2\right) \circ p\right), \left(\left(\mathord{\cdot}.2\right) \circ q\right)\right)\right), x \mapsto \left(\prod_{v} \mathord{\text{wave}}\left(\mathord{\text{x.1}}\left(v\right)\right)\right) \cdot \psi\left(\mathord{\text{x.2}}\right), \left(\prod_{v} \mathord{\text{En'}}\left(v\right)\right) \cdot \mathord{\text{En}}, \left(i, p \mapsto \left(\prod_{v} \mathord{\text{Λ'}}\left(i, \left(\left(\mathord{\cdot}.1\left(v\right)\right) \circ p\right)\right)\right) \cdot \Lambda\left(i, \left(\left(\mathord{\cdot}.2\right) \circ p\right)\right)\right), x \mapsto \left(\prod_{v} \gamma\left(v, \mathord{\text{x.1}}\left(v\right)\right)\right) \cdot \beta\left(\mathord{\text{x.2}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, K : \mathord{\text{SieveSystem}}\left(u, \iota, n, J, \psi, \mathord{\text{En}}, \Lambda, \beta\right),\; \left[\mathord{\text{SFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(C, \mathord{\text{\_}}\right)\right)\right],\; \mathord{\text{ι'}}, \mathord{\text{Λ'}},\; J', \mathord{\text{En'}}, \gamma : \tau \to \mathord{\text{\_}},\; H : \forall\, v,\quad \mathord{\text{SieveSystem}}\left(\mathord{\text{unitOrOne}}, \mathord{\text{ι'}}, n, J'\left(v\right), \mathord{\text{wave}}, \mathord{\text{En'}}\left(v\right), \mathord{\text{Λ'}}, \gamma\left(v\right)\right), \\
\mathord{\text{SieveSystem}}\left(\left(\mathord{\text{Prod.map}}\left(\left(\mathord{\text{unitOrOne}} \circ \mathord{\cdot}\right), u\right)\right), \left(\mathord{\text{.map}}\left(\left(\mathord{\text{ι'}} \circ \mathord{\cdot}\right), \iota\right)\right), n, \left(i, p, q \mapsto \left(\prod_{v} J'\left(v, i, \left(\left(\mathord{\cdot}.1\left(v\right)\right) \circ p\right), \left(\left(\mathord{\cdot}.1\left(v\right)\right) \circ q\right)\right)\right) \cdot J\left(i, \left(\left(\mathord{\cdot}.2\right) \circ p\right), \left(\left(\mathord{\cdot}.2\right) \circ q\right)\right)\right), x \mapsto \left(\prod_{v} \mathord{\text{wave}}\left(\mathord{\text{x.1}}\left(v\right)\right)\right) \cdot \psi\left(\mathord{\text{x.2}}\right), \left(\prod_{v} \mathord{\text{En'}}\left(v\right)\right) \cdot \mathord{\text{En}}, \left(i, p \mapsto \left(\prod_{v} \mathord{\text{Λ'}}\left(i, \left(\left(\mathord{\cdot}.1\left(v\right)\right) \circ p\right)\right)\right) \cdot \Lambda\left(i, \left(\left(\mathord{\cdot}.2\right) \circ p\right)\right)\right), x \mapsto \left(\prod_{v} \gamma\left(v, \mathord{\text{x.1}}\left(v\right)\right)\right) \cdot \beta\left(\mathord{\text{x.2}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma SieveSystem.pi (K : SieveSystem u ι n J ψ En Λ β) [SFinite (@volume C _)] {ι' Λ'} {J' En' γ :
  τ → _} (H : ∀ v, SieveSystem unitOrOne ι' n (J' v) wave (En' v) Λ' (γ v)) : SieveSystem (Prod.map
  (unitOrOne ∘ ·) u) (.map (ι' ∘ ·) ι) n (fun i p q ↦ (∏ v, J' v i ((·.1 v) ∘ p) ((·.1 v) ∘ q)) * J
  i ((·.2) ∘ p) ((·.2) ∘ q)) (fun x ↦ (∏ v, wave (x.1 v)) * ψ x.2) ((∏ v, En' v) * En)
  (fun i p ↦ (∏ v, Λ' i ((·.1 v) ∘ p)) * Λ i ((·.2) ∘ p)) fun x ↦ (∏ v, γ v (x.1 v)) * β x.2
```

## `SieveSystem.step_sum`

> For i ≤ n and a finite family a_p, F(c) = ∑_{p,q} J_{i+1}((a_p, c), (a_q, c)) is integrable,
> ∫F = ∑ J_i(a_p, a_q), and |∫ψ(ξc)F(c) dc| ≤ β(ξ)(∑_p Λ_i(a_p))² for units ξ.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 116)**

```lean
lemma SieveSystem.step_sum (K : SieveSystem u ι n J ψ En Λ β) {i} (hi : i ≤ n) (a : τ → _) :
  let F c := ∑ p, ∑ q, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c))
  Integrable F ∧ ∫ c, F c = ∑ p, ∑ q, J i (a p) (a q) ∧ ∀ ξ, IsUnit ξ → ‖∫ c, ψ (ξ * c) * F c‖ ≤
    β ξ * (∑ p, Λ i (a p)) ^ 2 := by obtain ⟨⟨⟩⟩ := K, K.2 (ξ := 0); simp_all [integrable_finsetSum,
  integral_finsetSum, sq, mul_sum, ↓sum_mul, ← sum_product', norm_sum_le_of_le]
```

## `SieveSystem.nonneg_and_lowerSemicontinuous`

> If finitely many sequences b_p(x) share their entry i ≤ n at each x, then F(x) = ∑_{p,q}
> J_{i+1}(b_p(x), b_q(x)) is real and nonnegative, and lower semicontinuous wherever all b_p
> are continuous.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 125)**

```lean
lemma SieveSystem.nonneg_and_lowerSemicontinuous [TopologicalSpace C] [FirstCountableTopology C]
    (K : SieveSystem u ι n J ψ En Λ β) {i} (h : i ≤
  n) (b : C → τ → ℕ → U) {c : C → U}
  (e : ∀ x p, b x p i = c x) : let F x := ∑ p, ∑ q, J (i + 1) (b x p) (b x q); 0 ≤ F ∧ ∀ x, (∀ p,
    ContinuousAt (b · p) x) → LowerSemicontinuousAt (ENNReal.ofReal <| RCLike.re <| F ·) x := by
  induction' h using Nat.decreasingInduction with i hi ih generalizing b c
  choose N L using fun z ↦ ih _ (update_self _ _ <| b · ·)
  choose I e _ using (K.step_sum hi <| b ·)
  simp_rw [← e, ← integral_re (I _), lowerSemicontinuousAt_iff_le_liminf,
    ofReal_integral_eq_lintegral_ofReal (I _).re (.of_forall (N · _ |>.1))] at *
  use (integral_nonneg <| Function.swap N ·), fun x _ ↦ by
    grw [← lintegral_liminf_le' (I · |>.re.aemeasurable.ennreal_ofReal), L]; fun_prop
  use by simpa [entrywise] using! (e · |> K.3 _ _ |>.dotProduct_mulVec_nonneg 1),
    fun x _ ↦ ContinuousAt.lowerSemicontinuousAt (ENNReal.continuous_ofReal.continuousAt.comp
      (by cases K; fun_prop))
```

## `finHeadWeight`

> The product over l < i of [R : D_l R]^(K/2), D_l = p_0⋯p_l, which is taken to be 0 as soon
> as some D_l is not in R.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 145)**

```lean
def finHeadWeight {A} [SemilocalField A] K i (p : ℕ → Aˣ) := ∏ l ∈ .range i,
  let D := ∏ a ∈ .range (l + 1), (p a).1; if D ∈ SemilocalField.O then √(genIndex D) ^ K else 0
```

## `isUnimodular_latMiddleGram`

**Lemma**

For any parameter $\mathord{\text{𝔰}}$, parameter of type $A$ $N$, assuming an instance of $\mathord{\text{StarRing}}\left(A\right)$ is available and $N$ belongs to $R$ and $\mathord{\text{star}}\left(N\right)$ equals $N$ (denoted by $h$), $\mathord{\text{IsUnimodular}}\left(R, \mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StarRing}}\left(A\right)\right],\; \mathord{\text{𝔰}},\; N : A,\; h : N \in R \land \mathord{\text{star}}\left(N\right) = N, \\
\mathord{\text{IsUnimodular}}\left(R, \mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, N\right)\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma isUnimodular_latMiddleGram [StarRing A] 𝔰 {N : A} (h : N ∈ R ∧ star N = N) : IsUnimodular R
  (latMiddleGram 𝔰 N)
```

## `frameImage_one_mulVec`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 152)**

```lean
lemma frameImage_one_mulVec : @frameImage A 𝔰 1 *ᵥ i' = init i' ⊕ᵥ ((0 ⊕ᵥ fun _ ↦ i' 𝔰.top) ⊕ᵥ 0) :=
  funext (by simp [init, mulVec_eq_sum, sum_univ_castSucc])
```

## `frameImage_mulVec`

**Lemma**

For any parameter $\gamma$, $x$, $\mathord{@}\mathord{\text{frameImage}}\left(A, \mathord{\text{𝔰}}, \gamma\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\gamma \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{frameImage}}, 1\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$.

$$
\begin{gathered}
\forall\, \gamma, x, \\
\mathord{@}\mathord{\text{frameImage}}\left(A, \mathord{\text{𝔰}}, \gamma\right) \cdot \mathord{\text{ᵥ}}\left(x\right) = \gamma \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{frameImage}}, 1\right) \cdot \mathord{\text{ᵥ}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma frameImage_mulVec γ x : @frameImage A 𝔰 γ *ᵥ x =
  γ *ᵥ frameImage 1 *ᵥ x
```

## `exists_star_vecMul_eq`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{\_}}, A\right)$ $J$, parameter $l$, assuming an instance of $\mathord{\text{StarRing}}\left(A\right)$ is available and an instance of $\mathord{\text{IsHermUnit}}\left(J\right)$ is available, There exists parameter $v$ such that $\mathord{\text{star}}\left(v, \mathord{\text{ᵥ}}\right) \cdot J$ equals $l$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StarRing}}\left(A\right)\right],\; J : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{\_}}, A\right),\; \left[h : \mathord{\text{IsHermUnit}}\left(J\right)\right],\; l, \\
\exists\, v,\quad \mathord{\text{star}}\left(v, \mathord{\text{ᵥ}}\right) \cdot J = l
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma exists_star_vecMul_eq [StarRing A] (J : Matrix 𝔰.BesselIndex _ A) [h : IsHermUnit J] l :
    ∃ v, star v ᵥ* J = l
```

## `exists_mem_besselU_eq_eichlerMap`

> Let x = r∑_b j_b f_b with j_b = 0 for b ≥ a, and m = h(v, ·) vanish at f_b for b < a. The
> Eichler map 1 + x h(v, ·) − (v + τh(v,v)x) h(x, ·) is an element u of 𝖴 with σ(u) = r∑_b j_b
> m(f_{b+1}); f is the frame, σ = `simpleRootSum`, τ = `TraceOne.τ` has trace 1.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 165)**

```lean
lemma exists_mem_besselU_eq_eichlerMap [h : IsHermUnit T.splitGram] [TraceOne A] a j r {m} (Z :
  star v ᵥ* T.splitGram = m) (l : ∀ b ≥ a, j b = 0) (H : ∀ b < a, m (𝔰.besselFrame b) = 0) :
  ∃ u ∈ T.besselU, simpleRootSum u = r * m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init j) ∧ u.1.1 =
  eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v (TraceOne.τ * star v ⬝ᵥ T.splitGram *ᵥ v) := by
  refine (exists_unitary_eq_eichlerMap h.1 ?_ ?_ (by simp [star_form h.1, ← add_mul])).imp fun u e ↦
    ⟨?_, ?_, e⟩ <;> simp_all [← Z, eichlerMap, frameImage_one_mulVec, le_last, simpleRootSum,
    vecMulVec, FI.level, mem_besselU, init, splitGram, vecMul,
    entrywise, forall_fin_succ', sum_univ_succ, mul_sum]
  iterate 2 grind [sum_eq_zero, star_zero]
  congr with x
  cases h : x.succ using lastCases <;> simp <;> grind
```

## Lean context

```lean
noncomputable section

open Fin ComplexOrder Filling Finset Function Matrix MeasureTheory Sum

section

attribute [local simp] diagonal entrywise latMiddleGram

variable {R} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ)

variable {𝔰} (N : R) {T : 𝔰.Form R} (γ : T.G)

end

variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U]
  [Fintype τ] {u : C → U} {ι : U → C} {n J} {ψ : C → ℂ} {En Λ}
  {β : C → ℝ} {A} [CommRing A] {R} {𝔰 : Shape} {i'}

attribute [-simp] Finset.sum_sub_distrib

variable {A : Type} [CommRing A] [StarRing A] {T : Shape.Form 𝔰 A} {v} in
```
