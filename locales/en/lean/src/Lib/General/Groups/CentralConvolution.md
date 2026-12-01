# Mathematical notes on `CentralConvolution.lean`

Source file `src/Lib/General/Groups/CentralConvolution.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Central projections of a group algebra act as orthogonal projections; convolution
> contracts.

## `IsCentralProj.self_adjoint`

> A central idempotent e of ℂ[G] acts self-adjointly, B(ex, y) = B(x, ey), for every
> G-invariant form B on V that is linear in y and semilinear in x for σ⁻¹ ∘ conj ∘ σ, σ a
> field automorphism of ℂ.

**Lemma**

For any parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, G, V\right)$ $\rho$, parameter of type $\mathord{\text{IsCentralProj}}\left(e\right)$ $\mathord{\text{he}}$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter of type $V \mathbin{\text{→ₛₗ}_{\left(\mathord{\text{.comp}}\left(\uparrow \sigma^{-1}, \mathord{\text{starRingEnd}}\left(\mathbb{C}\right).\mathord{\text{comp}}\left(\sigma\right)\right) : \mathbb{C} \mathbin{\text{→+*}} \mathbb{C}\right)}} V \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $B$, parameter $x$, $y$, assuming For any parameter $s$, $x$, $y$, $B\left(\rho\left(s, x\right), \rho\left(s, y\right)\right)$ equals $B\left(x, y\right)$ (denoted by $\mathord{\text{hρ}}$), $B\left(\mathord{\text{ρ.asAlgebraHom}}\left(e, x\right), y\right)$ equals $B\left(x, \mathord{\text{ρ.asAlgebraHom}}\left(e, y\right)\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Representation}}\left(\mathbb{C}, G, V\right),\; \mathord{\text{he}} : \mathord{\text{IsCentralProj}}\left(e\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\; B : V \mathbin{\text{→ₛₗ}_{\left(\mathord{\text{.comp}}\left(\uparrow \sigma^{-1}, \mathord{\text{starRingEnd}}\left(\mathbb{C}\right).\mathord{\text{comp}}\left(\sigma\right)\right) : \mathbb{C} \mathbin{\text{→+*}} \mathbb{C}\right)}} V \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C},\; \mathord{\text{hρ}} : \forall\, s, x, y,\quad B\left(\rho\left(s, x\right), \rho\left(s, y\right)\right) = B\left(x, y\right),\; x, y, \\
B\left(\mathord{\text{ρ.asAlgebraHom}}\left(e, x\right), y\right) = B\left(x, \mathord{\text{ρ.asAlgebraHom}}\left(e, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma IsCentralProj.self_adjoint (ρ : Representation ℂ G V) (he : IsCentralProj e) (σ : ℂ ≃+* ℂ)
    (B : V →ₛₗ[(.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ) : ℂ →+* ℂ)] V →ₗ[ℂ] ℂ) (hρ : ∀ s x y, B (ρ s x)
    (ρ s y) = B x y) x y : B (ρ.asAlgebraHom e x) y = B x (ρ.asAlgebraHom e y)
```

## `IsCentralProj.sum_norm_conv_le`

> Convolution with a central self-adjoint idempotent e of ℂ[G], along a homomorphism φ : G → H
> of finite groups, is a contraction of ℓ²(H, V): ∑_s ‖∑_t e(t) f(φ(t)⁻¹ s)‖² ≤ ∑_s ‖f(s)‖².

**Lemma**

For any parameter of type $\mathord{\text{IsCentralProj}}\left(e\right)$ $\mathord{\text{he}}$, parameter $H$, parameter of type $G \mathbin{\text{→*}} H$ $\varphi$, parameter of type $H \to V$ $f$, assuming $H$ is a group and $H$ is a finite type, $\sum_{s} \left\lVert \sum_{t} \mathord{\text{e.coeff}}\left(t\right) \cdot f\left(\varphi\left(t\right)^{-1} \cdot s\right) \right\rVert^{2}$ is less than or equal to $\sum_{s} \left\lVert f\left(s\right) \right\rVert^{2}$.

$$
\begin{gathered}
\forall\, \mathord{\text{he}} : \mathord{\text{IsCentralProj}}\left(e\right),\; H,\; \left[\mathord{\text{Group}}\left(H\right)\right],\; \left[\mathord{\text{Fintype}}\left(H\right)\right],\; \varphi : G \mathbin{\text{→*}} H,\; f : H \to V, \\
\sum_{s} \left\lVert \sum_{t} \mathord{\text{e.coeff}}\left(t\right) \cdot f\left(\varphi\left(t\right)^{-1} \cdot s\right) \right\rVert^{2} \le \sum_{s} \left\lVert f\left(s\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma IsCentralProj.sum_norm_conv_le (he : IsCentralProj e) {H} [Group H] [Fintype H] (φ : G →* H)
    (f : H → V) : ∑ s, ‖∑ t, e.coeff t • f ((φ t)⁻¹ * s)‖ ^ 2 ≤ ∑ s, ‖f s‖ ^ 2
```

## Lean context

```lean
variable {G V} [Group G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {e : MonoidAlgebra ℂ G}
```
