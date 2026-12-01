# Mathematical notes on `ClassSum.lean`

Source file `src/Lib/GLn/Dual/ClassSum.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
> see Lib.GLn.Branching.Branching).
> 
> Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
> result; see Lib.Adelic.Hecke.ClassMean).
> 
> This file: Tensors on complementary blocks lie in the Cartan component; integral, isometric,
> equivariant product. Linearity, Fubini and integrality of class sums weighted by automorphism
> groups.

## `map_intCast_mul_mulVec`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 20)**

```lean
lemma map_intCast_mul_mulVec (A : Matrix n m ℤ) (B : Matrix m N ℤ) (v : N → R) :
    (A * B).map (↑) *ᵥ v = A.map (↑) *ᵥ B.map (↑) *ᵥ v := by simp [← Int.coe_castRingHom]
```

## `leftInv_mulVec_mixedCartan`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 23)**

```lean
lemma leftInv_mulVec_mixedCartan {η} : (mixedCartan ..).2.choose.map (@Int.cast R _) *ᵥ (mixedCartan
  n kp km).1.map (↑) *ᵥ η = η := by simp [↓← map_intCast_mul_mulVec, (mixedCartan ..).2.choose_spec]
```

## `norm_schur_mulVec_le`

**Lemma**

For any parameter of type $\mathord{\text{FitsRanks}}\left(N, n, \mathord{\text{kp}}\right)$ $F$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{Matrix}}\left(n, N, L\right)$ $A$, parameter $v$, assuming For any parameter $\tau$, $i$, $j$, $\left\lVert A\left(\tau, i, j\right) \right\rVert$ is less than or equal to $1$ (denoted by $h$), $\left\lVert \mathord{\text{schur}}\left(\mathord{\text{kp}}, A\right) \cdot \mathord{\text{ᵥ}}\left(v\right) \right\rVert$ is less than or equal to $\left\lVert v \right\rVert$.

$$
\begin{gathered}
\forall\, F : \mathord{\text{FitsRanks}}\left(N, n, \mathord{\text{kp}}\right),\; A : \mathord{\text{\_}} \to \mathord{\text{Matrix}}\left(n, N, L\right),\; h : \forall\, \tau, i, j,\quad \left\lVert A\left(\tau, i, j\right) \right\rVert \le 1,\; v, \\
\left\lVert \mathord{\text{schur}}\left(\mathord{\text{kp}}, A\right) \cdot \mathord{\text{ᵥ}}\left(v\right) \right\rVert \le \left\lVert v \right\rVert
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma norm_schur_mulVec_le (F : FitsRanks N n kp) {A : _ → Matrix n N L} (h : ∀ τ i j, ‖A τ i
  j‖ ≤ 1) v : ‖schur kp A *ᵥ v‖ ≤ ‖v‖
```

## `HasColumnsBelow`

> The condition that |N| ≤ |n| and that the column multiplicities kp(τ, h) vanish for all τ
> and all heights h with |N| ≤ h < |n|.

**Definition of the proposition**

For any parameter $n$, $N$, parameter of type $\Phi \to \mathord{\text{\_}}$ $\mathord{\text{kp}}$, assuming $n$ is a finite type and $N$ is a finite type, $\mathord{\text{FitsRanks}}\left(N, n, \mathord{\text{kp}}\right)$ holds and $\mathord{\text{schurDetExp}}\left(N, n, \mathord{\text{kp}}\right)$ equals $0$.

$$
\begin{gathered}
\forall\, n, N,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(N\right)\right],\; \mathord{\text{kp}} : \Phi \to \mathord{\text{\_}}, \\
\mathord{\text{FitsRanks}}\left(N, n, \mathord{\text{kp}}\right) \land \mathord{\text{schurDetExp}}\left(N, n, \mathord{\text{kp}}\right) = 0
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
abbrev HasColumnsBelow n N [Fintype n] [Fintype N] (kp : Φ → _) := FitsRanks N n kp ∧
  schurDetExp N n kp = 0
```

## `cartanProduct`

> The bilinear product of vectors of weights kp, km: tensor their Schur images under the
> N-columns of g and the m-columns of g⁻ᵀ, then apply an integral left inverse of `mixedCartan`.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 37)**

```lean
noncomputable def cartanProduct (g : Φ → GL n R) :=
  ((vecMulVecBilin ..).compl₁₂ (schur kp (g · |>.1.submatrix
  id (ε ∘ inl))).mulVecLin (schur km fun τ ↦ (g τ)⁻¹.1ᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
  (((mixedCartan ..).2.choose.map (↑)).mulVecLin ∘ₗ .pi fun p ↦ entryLinearMap _ _ p.1 p.2)
```

## `HasColumnsBelow.schur_mul_schur`

**Lemma**

For any parameter of type $\mathord{\text{HasColumnsBelow}}\left(n, N, \mathord{\text{kp}}\right)$ $\mathord{\text{hN}}$, parameter of type $\Phi \to \mathord{\text{Matrix}}\left(n, N, R\right)$ $A$, parameter of type $\Phi \to \mathord{\text{Matrix}}\left(N, N, R\right)$ $B$, $\mathord{\text{schur}}\left(\mathord{\text{kp}}, A\right) \cdot \mathord{\text{schur}}\left(\mathord{\text{kp}}, B\right)$ equals $\mathord{\text{schur}}\left(\mathord{\text{\_}}, \tau \mapsto A\left(\tau\right) \cdot B\left(\tau\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hN}} : \mathord{\text{HasColumnsBelow}}\left(n, N, \mathord{\text{kp}}\right),\; A : \Phi \to \mathord{\text{Matrix}}\left(n, N, R\right),\; B : \Phi \to \mathord{\text{Matrix}}\left(N, N, R\right), \\
\mathord{\text{schur}}\left(\mathord{\text{kp}}, A\right) \cdot \mathord{\text{schur}}\left(\mathord{\text{kp}}, B\right) = \mathord{\text{schur}}\left(\mathord{\text{\_}}, \tau \mapsto A\left(\tau\right) \cdot B\left(\tau\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma HasColumnsBelow.schur_mul_schur (hN : HasColumnsBelow n N kp) (A : Φ → Matrix n N R) (B : Φ →
  Matrix N N R) :
  schur kp A * schur kp B = schur _ fun τ ↦ A τ * B τ
```

## `map_cartanProduct`

**Lemma**

For any parameter of type $\mathord{\text{WeylIndex}}\left(N, \mathord{\text{kp}}\right) \to \mathbb{C}$ $y$, parameter of type $\mathord{\text{WeylIndex}}\left(m, \mathord{\text{km}}\right) \to \mathbb{C}$ $\eta$, parameter of type $\mathbb{C} \mathbin{\text{→+*}} K$ $f$, $f \circ \mathord{\text{cartanProduct}}\left(\varepsilon, 1, y, \eta\right)$ equals $\mathord{\text{cartanProduct}}\left(\varepsilon, 1, f \circ y, f \circ \eta\right)$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{WeylIndex}}\left(N, \mathord{\text{kp}}\right) \to \mathbb{C},\; \eta : \mathord{\text{WeylIndex}}\left(m, \mathord{\text{km}}\right) \to \mathbb{C},\; f : \mathbb{C} \mathbin{\text{→+*}} K, \\
f \circ \mathord{\text{cartanProduct}}\left(\varepsilon, 1, y, \eta\right) = \mathord{\text{cartanProduct}}\left(\varepsilon, 1, f \circ y, f \circ \eta\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma map_cartanProduct (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ) (f : ℂ →+* K) :
  f ∘ cartanProduct ε 1 y η = cartanProduct ε 1 (f ∘ y) (f ∘ η)
```

## `mixedCartan_mulVec_cartanProduct`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 56)**

```lean
lemma mixedCartan_mulVec_cartanProduct y η : (mixedCartan n kp km).1.map (↑) *ᵥ cartanProduct ε 1 y
  η = (vecMulVec (schur _ (fun _ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y) (schur _ (fun _ ↦
  inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by exact congr($((ext_schur_weylEval (rowPos N) fun u y _ ↦
  ext_schur_weylEval (rowPos m) fun w η _ ↦ by
  let δ := (((equivFin N).sumCongr ((equivFin m).trans Fin.revPerm)).trans finSumFinEquiv).trans
    ((finCongr (by simp [← card_congr ε])).trans (equivFin n).symm)
  simp [cartanProduct, -mulVec_mulVec]; erw [(_ : LinearMap.pi _ _ = _), leftInv_mulVec_mixedCartan]
  any_goals rw [(mixedCartan ..).5 fun τ ↦ (by simp : IsUnit (reindex ε δ (fromBlocks (u τ) 0 0
    (w τ)ᵀ⁻¹))).unit, MixedCartanEmbedding.top]
  ext; simp [*, ← card_congr ε, schur_mulVec_weylEval_of_detExp_zero,
    inv_fromBlocks_zero₂₁_of_isUnit_iff', weylEval, nablaBasis, tableauPoly,
    minor, RingHom.map_det, map]
  convert mul_comm .. <;> simp [← ε.symm_apply_eq, permArray, reindex_equiv δ, δ] <;> cases ε.symm
    _ <;> simp <;> grind [Finset.univ.sum_eq_zero, Fin] : .compr₂ _ (mulVecLin _) = ((vecMulVecBilin
  ..).compl₁₂ (mulVecLin _) (mulVecLin _)).compr₂ (.pi fun _ ↦ entryLinearMap ..))) y η)
```

## `weylRep_cartanProduct`

**Lemma**

For any parameter $y$, $\eta$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{GL}}\left(n, K\right)$ $g$, $\mathord{\text{weylRep}}\left(\mathord{\text{mixedWeight}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}\right), \left(-\left(\sum_{i \in \mathord{\text{.Ico}}\left(1, \mathord{\text{card}}\left(n\right)\right)} \mathord{\text{km}}\left(\mathord{\cdot}, i\right)\right)\right), g\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{cartanProduct}}, \varepsilon, 1, y, \eta\right)$ equals $\mathord{\text{cartanProduct}}\left(\varepsilon, g, y, \eta\right)$.

$$
\begin{gathered}
\forall\, y, \eta,\; g : \mathord{\text{\_}} \to \mathord{\text{GL}}\left(n, K\right), \\
\mathord{\text{weylRep}}\left(\mathord{\text{mixedWeight}}\left(n, \mathord{\text{kp}}, \mathord{\text{km}}\right), \left(-\left(\sum_{i \in \mathord{\text{.Ico}}\left(1, \mathord{\text{card}}\left(n\right)\right)} \mathord{\text{km}}\left(\mathord{\cdot}, i\right)\right)\right), g\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{cartanProduct}}, \varepsilon, 1, y, \eta\right) = \mathord{\text{cartanProduct}}\left(\varepsilon, g, y, \eta\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma weylRep_cartanProduct y η (g : _ → GL n K) :
  weylRep (mixedWeight n kp km) (-∑ i ∈ .Ico 1 (card n), km · i) g *ᵥ cartanProduct ε 1 y η =
  cartanProduct ε g y η
```

## `weylNormSq_cartanProduct`

**Lemma**

For any parameter of type $\mathord{\text{WeylIndex}}\left(N, \mathord{\text{kp}}\right) \to \mathbb{C}$ $y$, parameter of type $\mathord{\text{WeylIndex}}\left(m, \mathord{\text{km}}\right) \to \mathbb{C}$ $\eta$, $\mathord{\text{weylNormSq}}\left(\mathord{\text{cartanProduct}}\left(\varepsilon, 1, y, \eta\right)\right)$ equals $\mathord{\text{weylNormSq}}\left(y\right) \cdot \mathord{\text{weylNormSq}}\left(\eta\right)$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{WeylIndex}}\left(N, \mathord{\text{kp}}\right) \to \mathbb{C},\; \eta : \mathord{\text{WeylIndex}}\left(m, \mathord{\text{km}}\right) \to \mathbb{C}, \\
\mathord{\text{weylNormSq}}\left(\mathord{\text{cartanProduct}}\left(\varepsilon, 1, y, \eta\right)\right) = \mathord{\text{weylNormSq}}\left(y\right) \cdot \mathord{\text{weylNormSq}}\left(\eta\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma weylNormSq_cartanProduct (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ)
    : weylNormSq (cartanProduct ε 1 y η) =
  weylNormSq y * weylNormSq η
```

## `map_classSum`

**Lemma**

For any parameter $F$, parameter of type $F$ $L$, parameter $f$, assuming an instance of $\mathord{\text{FunLike}}\left(F, W, \mathord{\text{\_}}\right)$ is available and an instance of $\mathord{\text{AddMonoidHomClass}}\left(F, W, W'\right)$ is available, $L\left(\mathord{\text{classSum}}\left(\Gamma, K, f\right)\right)$ equals $\mathord{\text{classSum}}\left(\Gamma, K, \left(L \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{FunLike}}\left(F, W, \mathord{\text{\_}}\right)\right],\; \left[\mathord{\text{AddMonoidHomClass}}\left(F, W, W'\right)\right],\; L : F,\; f, \\
L\left(\mathord{\text{classSum}}\left(\Gamma, K, f\right)\right) = \mathord{\text{classSum}}\left(\Gamma, K, \left(L \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma map_classSum {F} [FunLike F W _] [AddMonoidHomClass F W W'] (L : F) f :
    L (classSum Γ K f) = classSum Γ K (L <| f ·)
```

## `classSum_sum`

**Lemma**

For any parameter $\iota$, parameter $s$, parameter of type $\iota \to \mathord{\text{\_}} \to W$ $f$, $\mathord{\text{classSum}}\left(\Gamma, K, \left(\sum_{i \in s} f\left(i, \mathord{\cdot}\right)\right)\right)$ equals $\sum_{i \in s} \mathord{\text{classSum}}\left(\Gamma, K, f\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, \iota,\; s,\; f : \iota \to \mathord{\text{\_}} \to W, \\
\mathord{\text{classSum}}\left(\Gamma, K, \left(\sum_{i \in s} f\left(i, \mathord{\cdot}\right)\right)\right) = \sum_{i \in s} \mathord{\text{classSum}}\left(\Gamma, K, f\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma classSum_sum {ι} s (f : ι → _ → W) :
    classSum Γ K (∑ i ∈ s, f i ·) = ∑ i ∈ s, classSum Γ K (f i)
```

## `classSum_comm`

**Lemma**

For any parameter of type $G \to \mathord{\text{\_}} \to W$ $f$, $\mathord{\text{classSum}}\left(\Gamma, K, \left(\mathord{\text{classSum}}\left(\mathord{\text{Γ'}}, K'\right) \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{classSum}}\left(\mathord{\text{Γ'}}, K', g' \mapsto \mathord{\text{classSum}}\left(\Gamma, K, \left(f\left(\mathord{\cdot}, g'\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, f : G \to \mathord{\text{\_}} \to W, \\
\mathord{\text{classSum}}\left(\Gamma, K, \left(\mathord{\text{classSum}}\left(\mathord{\text{Γ'}}, K'\right) \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{classSum}}\left(\mathord{\text{Γ'}}, K', g' \mapsto \mathord{\text{classSum}}\left(\Gamma, K, \left(f\left(\mathord{\cdot}, g'\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma classSum_comm (f : G → _ → W) : classSum Γ K (classSum Γ' K' <| f ·) = classSum Γ' K' fun g' ↦
    classSum Γ K (f · g')
```

## `mul_classSum`

**Lemma**

$a \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right)$ equals $\mathord{\text{classSum}}\left(\Gamma, K, \left(a \cdot f\left(\mathord{\cdot}\right)\right)\right)$.

$$
a \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right) = \mathord{\text{classSum}}\left(\Gamma, K, \left(a \cdot f\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 104)**

```lean
lemma mul_classSum : a * classSum Γ K f = classSum Γ K (a * f ·)
```

## `classSum_mul`

**Lemma**

$\mathord{\text{classSum}}\left(\Gamma, K, f\right) \cdot a$ equals $\mathord{\text{classSum}}\left(\Gamma, K, \left(f\left(\mathord{\cdot}\right) \cdot a\right)\right)$.

$$
\mathord{\text{classSum}}\left(\Gamma, K, f\right) \cdot a = \mathord{\text{classSum}}\left(\Gamma, K, \left(f\left(\mathord{\cdot}\right) \cdot a\right)\right)
$$

**Lean declaration (line 106)**

```lean
@[simp] lemma classSum_mul : classSum Γ K f * a = classSum Γ K (f · * a)
```

## `smul_classSum_mem`

**Lemma**

For any parameter $S$, parameter of type $S$ $p$, parameter $M$, parameter $f$, assuming an instance of $\mathord{\text{SetLike}}\left(S, W\right)$ is available and an instance of $\mathord{\text{AddSubmonoidClass}}\left(S, W\right)$ is available and For any parameter $g$, $\mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, g\right)\right)$ divides $M$ (denoted by $\mathord{\text{hM}}$) and For any parameter $g$, $f\left(g\right)$ belongs to $p$ (denoted by $\mathord{\text{hf}}$), $M \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right)$ belongs to $p$.

$$
\begin{gathered}
\forall\, S,\; \left[\mathord{\text{SetLike}}\left(S, W\right)\right],\; \left[\mathord{\text{AddSubmonoidClass}}\left(S, W\right)\right],\; p : S,\; M,\; \mathord{\text{hM}} : \forall\, g,\quad \mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, g\right)\right) \mid M,\; f,\; \mathord{\text{hf}} : \forall\, g,\quad f\left(g\right) \in p, \\
M \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right) \in p
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma smul_classSum_mem {S} [SetLike S W] [AddSubmonoidClass S W] (p : S) {M} (hM : ∀ g, Nat.card
    (classAut Γ K g) ∣ M) {f} (hf : ∀ g, f g ∈ p) : M • classSum Γ K f ∈ p
```

## `classSum_le_card_mul_sq`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 112)**

```lean
lemma classSum_le_card_mul_sq {f M} (h : ∀ g, √(f g) ≤ M) : classSum Γ K f ≤ Nat.card (DoubleCosets
  Γ K) * M ^ 2 := by simp_all [Real.sqrt_le_iff]; grw [(h _).2, Nat.cast_inv_le_one]; simp
```

## Lean context

```lean
open HasFiniteType Fintype PolyRep Kronecker Matrix Sum

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [Fintype n] [Fintype N] [Fintype m]
  {kp km : Φ → _} [NormedField L] [IsUltrametricDist L] (ε : N ⊕ m ≃ n)

omit [Fintype n] in

variable (hN : HasColumnsBelow n N kp) (hm : HasColumnsBelow n m km) (ε :
  N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K]

include hN hm

omit [CharZero K] in

attribute [local simp] Finset.smul_sum classSum smul_smul

variable {G G' W W'} [Group G] [Group G'] {Γ} {K : Subgroup G} {Γ' K'} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] [TopologicalSpace G] [TopologicalSpace G'] [@HasFiniteType G _ Γ K
  _] [@HasFiniteType G' _ Γ' K' _] {A} [Ring A] [Algebra ℚ A] (a : A) (f : G → A)

omit hN hm
```
