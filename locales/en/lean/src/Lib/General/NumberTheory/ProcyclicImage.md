# Mathematical notes on `ProcyclicImage.lean`

Source file `src/Lib/General/NumberTheory/ProcyclicImage.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Compact subgroups of l-adic units (1 mod 4) are procyclic.

## `exists_procyclic_generator`

> A continuous κ from a compact group to ℤ_ℓ^×, with values ≡ 1 mod 4 if ℓ = 2, has procyclic
> image: for some γ, every open subgroup containing γ and ker κ is the whole group.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, $\Gamma$, parameter of type $\Gamma \mathbin{\text{→*}} \mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\left(\mathord{\text{ˣ}}\right)$ $\kappa$, parameter of type $\mathord{\text{Continuous}}\left(\kappa\right)$ $\mathord{\text{hκ}}$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Prime}}\left(\mathord{\text{ℓ}}\right)\right)$ is available and $\Gamma$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{ContinuousMul}}\left(\Gamma\right)$ is available and For any parameter $g$, $4$ divides $\kappa\left(g\right).1 - 1$ (denoted by $\mathord{\text{h₂}}$), There exists parameter $\gamma$ such that For any parameter $S$, if $S$ is greater than or equal to $\mathord{\text{κ.ker}}$ and $\mathord{\text{S.IsOpen}}$ holds and $\gamma$ belongs to $S$, then For any parameter $g$, $g$ belongs to $S$.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}, \Gamma,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{Prime}}\left(\mathord{\text{ℓ}}\right)\right)\right],\; \left[\mathord{\text{Group}}\left(\Gamma\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\Gamma\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(\Gamma\right)\right],\; \left[\mathord{\text{ContinuousMul}}\left(\Gamma\right)\right],\; \kappa : \Gamma \mathbin{\text{→*}} \mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\left(\mathord{\text{ˣ}}\right),\; \mathord{\text{hκ}} : \mathord{\text{Continuous}}\left(\kappa\right),\; \mathord{\text{h₂}} : \forall\, g,\quad 4 \mid \kappa\left(g\right).1 - 1, \\
\exists\, \gamma,\quad \forall\, S,\quad S \ge \mathord{\text{κ.ker}} \Longrightarrow \mathord{\text{S.IsOpen}} \Longrightarrow \gamma \in S \Longrightarrow \left(\forall\, g,\quad g \in S\right)
\end{gathered}
$$

**Lean declaration (line 11)**

```lean
lemma exists_procyclic_generator {ℓ Γ} [Fact (Prime ℓ)] [Group Γ] [TopologicalSpace Γ] [CompactSpace
  Γ] [ContinuousMul Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ) (h₂ : ∀ g, 4 ∣ (κ g).1 - 1) :
  ∃ γ, ∀ S ≥ κ.ker, S.IsOpen → γ ∈ S → ∀ g, g ∈ S
```

## Lean context

```lean
open PadicInt Filter Subgroup ZMod Nat Units
```
