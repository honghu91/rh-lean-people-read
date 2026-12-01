# Mathematical notes on `AnalyticVectors.lean`

Source file `src/Lib/DiscreteSeries/Rigidity/AnalyticVectors.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
> vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

## `HCParam.IsKHighest.coeffMap_eq_zero`

> Analytic vectors: let λ have some gap, ρ satisfy `IsUnitaryCasimirGe` (invariant inner product,
> Ω ≥ |λ|²−|ρ|² throughout), x be K-highest, c a scalar coefficient map with |c_g(v)| ≤ D‖v‖. If c_1
> kills every M_s of `GlModule.filtration` x, then c_g(x) = 0 for all g.

**Lemma**

For any parameter $\rho$, $\nu$, parameter of type $H$ $x$, parameter $D$, $h$, parameter of type $\mathord{\text{l.IsKHighest}}\left(\rho, \nu, x\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right)$ $i$, parameter of type $\mathord{\text{USign}}\left(\varepsilon\right) \to \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $c$, parameter of type $\mathord{\text{ρ.IsCoeffMap}}\left(c\right)$ $\mathord{\text{hd}}$, parameter $g$, assuming an instance of $\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, H\right)$ is available and an instance of $\mathord{\text{l.HasGap}}\left(h\right)$ is available and For any parameter $g$, $v$, $\left\lVert c\left(g, v\right) \right\rVert$ is less than or equal to $D \cdot \left\lVert v \right\rVert$ (denoted by $\mathord{\text{hb}}$) and For any parameter $s$, For any parameter $v$, if $v$ belongs to $\mathord{\text{ρ.filtration}}\left(\varepsilon, x, s\right)$, then $c\left(1, v\right)$ equals $0$ (denoted by $\mathord{\text{hy}}$), $c\left(g, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, H\right)\right],\; \rho, \nu,\; x : H,\; D, h,\; \left[\mathord{\text{l.HasGap}}\left(h\right)\right],\; \mathord{\text{hx}} : \mathord{\text{l.IsKHighest}}\left(\rho, \nu, x\right),\; i : \mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right),\; c : \mathord{\text{USign}}\left(\varepsilon\right) \to \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C},\; \mathord{\text{hd}} : \mathord{\text{ρ.IsCoeffMap}}\left(c\right),\; \mathord{\text{hb}} : \forall\, g, v,\quad \left\lVert c\left(g, v\right) \right\rVert \le D \cdot \left\lVert v \right\rVert,\; \mathord{\text{hy}} : \forall\, s,\quad \forall\, v,\quad v \in \mathord{\text{ρ.filtration}}\left(\varepsilon, x, s\right) \Longrightarrow c\left(1, v\right) = 0,\; g, \\
c\left(g, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma HCParam.IsKHighest.coeffMap_eq_zero [InnerProductSpace ℂ H] {ρ ν} {x : H} {D h} [l.HasGap h]
    (hx : l.IsKHighest ρ ν x) (i : IsUnitaryCasimirGe l ρ) {c : USign ε → _ →ₗ[ℂ] ℂ} (hd :
  ρ.IsCoeffMap c) (hb : ∀ g v,
  ‖c g v‖ ≤ D * ‖v‖) (hy : ∀ s, ∀ v ∈ ρ.filtration ε x s, c 1 v = 0) g : c g x = 0
```

## `IsUnitaryRep.exists_innerProductSpace`

> For a representation π on X with invariant positive definite hermitian form B as in
> `IsUnitaryRep`, there are a complex inner product space H and a linear isomorphism j : X → H
> with ⟨jx, jy⟩ = B(x,y).

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 49)**

```lean
lemma IsUnitaryRep.exists_innerProductSpace : ∃ (H : type_of% X) (_ : NormedAddCommGroup H) (_ :
  InnerProductSpace ℂ H) (j : X ≃ₗ[ℂ] H), (∀ x y, ⟪j x, j y⟫_ℂ = B x y) ∧ ∀ g x, ‖j (ϖ g x)‖ = ‖j
  x‖ := by refine' ⟨X, (Core.mk (.mk ⟨(B ·)⟩ ..) _).toNormedAddCommGroup, .ofCore _, 1, _,
  (congr(√$(hp.2 · · _).re))⟩ <;> simp [inner] <;> grind [IsUnitaryRep, Complex.zero_re]
```

## `IsUnitaryRep.form_apply_eq_form_inv_apply`

**Lemma**

For any parameter $g$, $x$, $y$, $B\left(x, \mathord{\text{ϖ}}\left(g, y\right)\right)$ equals $B\left(\mathord{\text{ϖ}}\left(g^{-1}, x\right), y\right)$.

$$
\begin{gathered}
\forall\, g, x, y, \\
B\left(x, \mathord{\text{ϖ}}\left(g, y\right)\right) = B\left(\mathord{\text{ϖ}}\left(g^{-1}, x\right), y\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma IsUnitaryRep.form_apply_eq_form_inv_apply g x y : B x (ϖ g y) =
  B (ϖ g⁻¹ x) y
```

## `IsDerivedAction.form_E_eq_sign_mul`

**Lemma**

For any parameter $a$, $b$, $v$, $w$, $B\left(\iota\left(\mathord{\text{ρ.E}}\left(a, b, v\right)\right), \iota\left(w\right)\right)$ equals $\left(\varepsilon\left(a\right) \cdot \varepsilon\left(b\right)\right).1 \cdot B\left(\iota\left(v\right), \iota\left(\mathord{\text{ρ.E}}\left(b, a, w\right)\right)\right)$.

$$
\begin{gathered}
\forall\, a, b, v, w, \\
B\left(\iota\left(\mathord{\text{ρ.E}}\left(a, b, v\right)\right), \iota\left(w\right)\right) = \left(\varepsilon\left(a\right) \cdot \varepsilon\left(b\right)\right).1 \cdot B\left(\iota\left(v\right), \iota\left(\mathord{\text{ρ.E}}\left(b, a, w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma IsDerivedAction.form_E_eq_sign_mul a b v w : B (ι (ρ.E a b v)) (ι w) =
  (ε a * ε b).1 * B (ι v) (ι (ρ.E b a w))
```

## Lean context

```lean
open Matrix InnerProductSpace Fintype Norms.L2Operator Real Int

variable {n} [Fintype n] {M X H} [AddCommGroup M] [Module ℂ M] {ε} {l : @HCParam n ε} {ρ :
  GlModule n M} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H] {ϖ :
  USign ε →* X →L[ℂ] X} {ι B A} (hp : IsUnitaryRep A ϖ B) (hd : IsDerivedAction ϖ ι ρ)

include hd in lemma IsDerivedAction.isCoeffMap [NormedSpace ℂ H] (φ : X →L[ℂ] H) :
  ρ.IsCoeffMap fun g ↦ (φ ∘L ϖ g).1 ∘ₗ ι := by
  intro _ _ _ t; convert! ((sub_self t ▸ hd ..).comp_sub_const ..).map_clm (φ ∘L _)
  simp [rep_apply_apply, mul_assoc, -map_mul]; rcongr
  simp [← exp_add_of_commute, ← add_smul, commute_iff_eq, smul_comm t]

include hp

include hd
```
