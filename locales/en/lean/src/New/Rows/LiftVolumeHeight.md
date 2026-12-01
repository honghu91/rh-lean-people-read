# Mathematical notes on `LiftVolumeHeight.lean`

Source file `src/New/Rows/LiftVolumeHeight.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> The rows repay the cost of the idle directions. The volume of the chain of lifts on the D rows
> is a controlled factor times the volumes of m single lifts, and at the chosen twists each
> untwisted-to-twisted ratio of these has height at most D times (a small error minus the cost of k
> directions), which gives the lower bound that cancels this cost. Bounding the norm of a lift
> by an integral form and a congruence denominator is known for one eigenform. Related work:
> Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang, Special L-values
> and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of cusp forms and
> special values of their zeta functions, 1981.
> 
> This file: Height bound for untwisted over twisted volume of one lift on good forms.

## `compressedGramOp`

> The endomorphism z ↦ k·pr_L(gl(gl* z)) of the subspace L of V, where gl* is the adjoint of
> gl and pr_L the orthogonal projection to L.

**Definition**

Given parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, V\right)$ $L$, parameter of type $T \mathbin{\text{→ₗ}_{\mathbb{C}}} V$ $\mathord{\text{gl}}$, define $\mathord{\text{compressedGramOp}}\left(L, \mathord{\text{gl}}\right)$ as $k \cdot \left(\mathord{\text{L.orthogonalProjectionOnto.toLinearMap}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl}}\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl.adjoint.domRestrict}}, L\right)$ with values of type $\mathord{\text{End}}\left(\mathbb{C}, L\right)$.

$$
\mathord{\text{compressedGramOp}}\left(L, \mathord{\text{gl}}\right) = k \cdot \left(\mathord{\text{L.orthogonalProjectionOnto.toLinearMap}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl}}\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl.adjoint.domRestrict}}, L\right)
$$

**Lean declaration (line 26)**

```lean
noncomputable def compressedGramOp (L : Submodule ℂ V) (gl : T →ₗ[ℂ] V) :
    End ℂ L := k • (L.orthogonalProjectionOnto.toLinearMap ∘ₗ gl) ∘ₗ gl.adjoint.domRestrict L
```

## `adjoint_comp_eq_conj_smul`

> If u* ∘ gl = γA for linear maps of finite-dimensional complex inner product spaces, then gl*
> ∘ u = γ̄A*.

**Lemma**

assuming $\mathord{\text{u.adjoint}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl}}\right)$ equals $\gamma \cdot A$ (denoted by $h$), $\mathord{\text{gl.adjoint}} \circ \mathord{\text{ₗ}}\left(u\right)$ equals $\mathord{\text{conj}}\left(\gamma\right) \cdot \mathord{\text{A.adjoint}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{u.adjoint}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{gl}}\right) = \gamma \cdot A, \\
\mathord{\text{gl.adjoint}} \circ \mathord{\text{ₗ}}\left(u\right) = \mathord{\text{conj}}\left(\gamma\right) \cdot \mathord{\text{A.adjoint}}
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma adjoint_comp_eq_conj_smul (h : u.adjoint ∘ₗ gl = γ • A) :
  gl.adjoint ∘ₗ u = conj γ • A.adjoint
```

## `det_compressedGramOp`

> `normDet(u)² · det(compressedGramOp k (range u) gl) = k^(dim range u) · normDet(gl* ∘ u)²`.

**Lemma**

$\mathord{\text{u.normDet}}^{2} \cdot \mathord{\text{compressedGramOp}}\left(k, \mathord{\text{u.range}}, \mathord{\text{gl}}\right).\mathord{\text{det}}$ equals $k^{\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{u.range}}\right)} \cdot \left(\mathord{\text{gl.adjoint}} \circ \mathord{\text{ₗ}}\left(u\right)\right).\mathord{\text{normDet}}^{2}$.

$$
\mathord{\text{u.normDet}}^{2} \cdot \mathord{\text{compressedGramOp}}\left(k, \mathord{\text{u.range}}, \mathord{\text{gl}}\right).\mathord{\text{det}} = k^{\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{u.range}}\right)} \cdot \left(\mathord{\text{gl.adjoint}} \circ \mathord{\text{ₗ}}\left(u\right)\right).\mathord{\text{normDet}}^{2}
$$

**Lean declaration (line 35)**

```lean
lemma det_compressedGramOp : u.normDet ^ 2 * (compressedGramOp k u.range gl).det = k ^ finrank ℂ
  u.range * (gl.adjoint ∘ₗ u).normDet ^ 2
```

## `norm_det_compressedGramOp_padic_le`

> Let gl* be injective on L, gl gl*L tested (`AuxPair.IsTested`), gl ζ integral at φ: ℂ → ℂ_ℓ
> whenever ζ̄ is integral at φ∘conj, and `DenominatorLe` hold at ι. Then |ι det(𝗁·pr_L gl
> gl* on L)| ≤ exp(dim L·rβ), 𝗁 = `smallHookNumber`.

**Lemma**

For any parameter of type $\mathord{\text{PrimePadicIso}}$ $\iota$, parameter of type $\mathord{\text{DenominatorLe}}\left(\mathord{\text{ι.2}}, \mathord{\text{\_}}, \mathord{\text{D.e₀}}, L, \beta\right)$ $h$, assuming For any parameter $\zeta$, parameter of type $\mathord{\text{PadicPlace}}\left(\mathord{\text{ι.1}}\right)$ $\varphi$, if (For any parameter $a$, $\mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{φ.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{a.2.out}}, \mathord{\text{star}}\left(\zeta\left(a\right)\right)\right)$ is less than or equal to $1$), then $\mathord{\text{gl}}\left(\zeta\right)$ belongs to $\mathord{\text{integralForms}}\left(\varphi\right)$ (denoted by $\mathord{\text{int}}$), $\left\lVert \mathord{\text{ι.2}}\left(\mathord{\text{compressedGramOp}}\left(\mathord{\text{smallHookNumber}}\left(j\right), L, \mathord{\text{gl}}\right).\mathord{\text{det}}\right) \right\rVert$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, L\right) \cdot \left(\mathord{\text{D.r}} \cdot \beta\right)\right)$.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{PrimePadicIso}},\; \mathord{\text{int}} : \forall\, \zeta,\;\varphi : \mathord{\text{PadicPlace}}\left(\mathord{\text{ι.1}}\right),\quad \left(\forall\, a,\quad \mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{φ.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \mathord{\text{\_}}, 0, \mathord{\text{a.2.out}}, \mathord{\text{star}}\left(\zeta\left(a\right)\right)\right) \le 1\right) \Longrightarrow \mathord{\text{gl}}\left(\zeta\right) \in \mathord{\text{integralForms}}\left(\varphi\right),\; h : \mathord{\text{DenominatorLe}}\left(\mathord{\text{ι.2}}, \mathord{\text{\_}}, \mathord{\text{D.e₀}}, L, \beta\right), \\
\left\lVert \mathord{\text{ι.2}}\left(\mathord{\text{compressedGramOp}}\left(\mathord{\text{smallHookNumber}}\left(j\right), L, \mathord{\text{gl}}\right).\mathord{\text{det}}\right) \right\rVert \le \mathord{\text{exp}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, L\right) \cdot \left(\mathord{\text{D.r}} \cdot \beta\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma norm_det_compressedGramOp_padic_le (ι : PrimePadicIso) (int : ∀ ζ (φ : PadicPlace ι.1),
  (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0
  a.2.out (star (ζ a)) ≤ 1) → gl ζ ∈ integralForms φ) (h : DenominatorLe ι.2 _ D.e₀ L β) :
  ‖ι.2 (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * (D.r * β))
```

## `norm_det_compressedGramOp_arch_le`

> Let gl* be injective on L and gl gl*L tested (`AuxPair.IsTested`). If L is the range of the lift
> and gl has the size bound S at all σ, every conjugate of the determinant of `compressedGramOp` on L
> has absolute value at most exp(dim L · β).

**Lemma**

For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, assuming $L$ equals $\mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{range}}$ (denoted by $e$) and For any parameter $\zeta$, $\sigma$, $\mathord{\text{smallHookNumber}}\left(j\right) \cdot \mathord{\text{gl}}\left(\zeta\right).\mathord{\text{normSqAt}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(\beta\right) \cdot \left(\sum_{a} \mathord{\text{weylNormSq}}\left(\sigma \circ \zeta\left(a\right)\right)\right)$ (denoted by $S$), $\left\lVert \sigma\left(\mathord{\text{compressedGramOp}}\left(\mathord{\text{smallHookNumber}}\left(j\right), L, \mathord{\text{gl}}\right).\mathord{\text{det}}\right) \right\rVert$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, L\right) \cdot \beta\right)$.

$$
\begin{gathered}
\forall\, e : L = \mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{range}},\; S : \forall\, \zeta, \sigma,\quad \mathord{\text{smallHookNumber}}\left(j\right) \cdot \mathord{\text{gl}}\left(\zeta\right).\mathord{\text{normSqAt}}\left(\sigma\right) \le \mathord{\text{exp}}\left(\beta\right) \cdot \left(\sum_{a} \mathord{\text{weylNormSq}}\left(\sigma \circ \zeta\left(a\right)\right)\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}, \\
\left\lVert \sigma\left(\mathord{\text{compressedGramOp}}\left(\mathord{\text{smallHookNumber}}\left(j\right), L, \mathord{\text{gl}}\right).\mathord{\text{det}}\right) \right\rVert \le \mathord{\text{exp}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, L\right) \cdot \beta\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma norm_det_compressedGramOp_arch_le (e : L = (D.goodLift ϑ j).range) (S : ∀ ζ σ,
  smallHookNumber j * (gl ζ).normSqAt σ ≤ exp β * ∑ a, weylNormSq (σ ∘ ζ a)) (σ : ℂ ≃+* ℂ) : ‖σ
  (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * β)
```

## `heightLe_liftVolume_ratio`

> For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the volume ratios
> λ_j(1)/λ_j(θ(ι)^j) (`Data.liftVolume`) have height (`HeightLe`) at most d·k·(B₀·log b − 𝖴), with d
> the dimension of `Data.rows` and 𝖴 = `Data.dirCost` (size of a jet less its forced divisibility), B₀
> = fa(log b)³/(mk) = `Data.B₀`.
> 
> The rows repay the cost of the idle directions.

**Lemma**

For any parameter $\theta$, parameter of type $\mathord{\text{D.IsFitFamily}}\left(\theta\right)$ $O$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, $\mathord{\text{HeightLe}}\left(\mathord{\text{D.rowDim}} \cdot \left(\mathord{\text{D.k}} \cdot \left(\mathord{\text{D.logB}} \cdot \mathord{\text{D.B₀}} - \mathord{\text{D.dirCost}}\right)\right), \iota \mapsto \frac{\mathord{\text{D.liftVolume}}\left(1, j\right)}{\mathord{\text{D.liftVolume}}\left(\theta\left(\iota\right), j\right)}\right)$ holds.

$$
\begin{gathered}
\forall\, \theta,\; O : \mathord{\text{D.IsFitFamily}}\left(\theta\right),\; j : \mathord{\text{D.LiftIndex}}, \\
\mathord{\text{HeightLe}}\left(\mathord{\text{D.rowDim}} \cdot \left(\mathord{\text{D.k}} \cdot \left(\mathord{\text{D.logB}} \cdot \mathord{\text{D.B₀}} - \mathord{\text{D.dirCost}}\right)\right), \iota \mapsto \frac{\mathord{\text{D.liftVolume}}\left(1, j\right)}{\mathord{\text{D.liftVolume}}\left(\theta\left(\iota\right), j\right)}\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma heightLe_liftVolume_ratio {θ} (O : D.IsFitFamily θ) (j : D.LiftIndex) :
  HeightLe (D.rowDim * (D.k * (D.logB * D.B₀ - D.dirCost))) fun ι ↦
  D.liftVolume 1 j / D.liftVolume (θ ι) j
```

## Lean context

```lean
open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm

variable {T U V} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A} {γ : ℂ} (k : ℂ)

namespace Data

variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ j).FormV} {L : Submodule ℂ _} {β} (sep : ∀ z : L, gl.adjoint z = 0 → z = 0)
  (tst : ∀ (z : SubmoduleElem L), (D.auxPair ϑ.toTameChar j).IsTested D.e₀ Lᗮ (gl ((adjoint gl) z)))

include sep tst in

include sep tst in
```
