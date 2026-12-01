# Mathematical notes on `ResidualIrreducibility.lean`

Source file `src/Lib/General/Groups/ResidualIrreducibility.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Tame pair with residually distinct conjugate eigenvalues spans all matrices of a
> lattice.

## `IsLatticeIn.span_eq_top_of_tame_pair`

> Let u be an O-lattice for R of rank n, R(γ^q) = R(φ⁻¹γφ), R(γ^{qⁿ}) = R(γ), and ζ ∈ O an
> eigenvalue of R(γ) with ζ^{q^i} (i < n) residually distinct. Then u(G) spans all matrices
> over O and u(φ^{−n}) is scalar.

**Lemma**

For any parameter $G$, $n$, parameter $\gamma$, $\varphi$, $q$, $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{CoeffRing}}\left(\mathord{\text{ℓ}}\right)$ $O$, parameter $R$, parameter of type $G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right)$ $u$, parameter of type $\uparrow O$ $\zeta$, parameter of type $\mathord{\text{IsLatticeIn}}\left(R, u\right)$ $h$, parameter of type $R\left(\gamma\right).1.\mathord{\text{charpoly.IsRoot}}\left(\zeta\right)$ $\mathord{\text{hζ}}$, assuming $G$ is a group and $n$ is a finite type and an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and $R\left(\gamma\right)^{q}$ equals $R\left(\varphi^{-1} \cdot \gamma \cdot \varphi\right)$ (denoted by $\mathord{\text{hφ}}$) and For any parameter $i$, if $i$ is less than $\mathord{\text{card}}\left(n\right)$, then For any parameter $j$, if $j$ is less than $\mathord{\text{card}}\left(n\right)$ and $i$ does not equal $j$, then $\left\lVert \mathord{\text{ζ.1}}^{q^{i}} - \zeta^{q^{j}} \right\rVert$ equals $1$ (denoted by $\mathord{\text{hq}}$) and $R\left(\gamma^{q^{\mathord{\text{card}}\left(n\right)}}\right)$ equals $R\left(\gamma\right)$ (denoted by $\mathord{\text{hγ}}$), $\mathord{\text{Submodule.span}}\left(O, \mathord{\text{range}}\left(u\right)\right)$ equals $\top$ and (There exists parameter of type $\uparrow O$ $\alpha$ such that $u\left(\left(\varphi^{-1}\right)^{\mathord{\text{card}}\left(n\right)}\right)$ equals $\alpha \cdot 1$).

$$
\begin{gathered}
\forall\, G, n,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \gamma, \varphi, q, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; O : \mathord{\text{CoeffRing}}\left(\mathord{\text{ℓ}}\right),\; R,\; u : G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right),\; \zeta : \uparrow O,\; h : \mathord{\text{IsLatticeIn}}\left(R, u\right),\; \mathord{\text{hφ}} : R\left(\gamma\right)^{q} = R\left(\varphi^{-1} \cdot \gamma \cdot \varphi\right),\; \mathord{\text{hq}} : \forall\, i,\quad i < \mathord{\text{card}}\left(n\right) \Longrightarrow \left(\forall\, j,\quad j < \mathord{\text{card}}\left(n\right) \Longrightarrow i \ne j \Longrightarrow \left\lVert \mathord{\text{ζ.1}}^{q^{i}} - \zeta^{q^{j}} \right\rVert = 1\right),\; \mathord{\text{hζ}} : R\left(\gamma\right).1.\mathord{\text{charpoly.IsRoot}}\left(\zeta\right),\; \mathord{\text{hγ}} : R\left(\gamma^{q^{\mathord{\text{card}}\left(n\right)}}\right) = R\left(\gamma\right), \\
\mathord{\text{Submodule.span}}\left(O, \mathord{\text{range}}\left(u\right)\right) = \top \land \left(\exists\, \alpha : \uparrow O,\quad u\left(\left(\varphi^{-1}\right)^{\mathord{\text{card}}\left(n\right)}\right) = \alpha \cdot 1\right)
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma IsLatticeIn.span_eq_top_of_tame_pair {G n} [Group G] [Fintype n] {γ φ q ℓ} [ThePrime ℓ] {O :
  CoeffRing ℓ} {R} {u : G →* Matrix n n O} {ζ : ↑O} (h : IsLatticeIn R u) (hφ : R γ ^ q =
  R (φ⁻¹ * γ * φ)) (hq : ∀ i < card n,
  ∀ j < card n, i ≠ j → ‖ζ.1 ^ q ^ i - ζ ^ q ^ j‖ = 1) (hζ : (R γ).1.charpoly.IsRoot ζ) (hγ : R (γ ^
  q ^ card n) = R γ) : Submodule.span O (range u) = ⊤ ∧ ∃ α : ↑O, u (φ⁻¹ ^ card n) = α • 1
```

## Lean context

```lean
open Matrix IsLocalRing Fintype Module Submodule Set End
```
