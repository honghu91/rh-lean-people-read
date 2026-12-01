# Mathematical notes on `IndexOfProduct.lean`

Source file `src/Lib/General/Groups/IndexOfProduct.lean`

Declarations identified: 1.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Index of a finite product of subgroups is the product of indices.

## `index_pi_univ`

**Lemma**

For any parameter $I$, $G$, parameter $H$, assuming $I$ is a finite type and an instance of $\forall\, i,\quad \mathord{\text{Group}}\left(G\left(i\right)\right)$ is available, $\mathord{@}\mathord{\text{Subgroup.pi}}\left(I, G, \mathord{\text{\_}}, \mathord{\text{.univ}}, H\right).\mathord{\text{index}}$ equals $\prod_{i} H\left(i\right).\mathord{\text{index}}$.

$$
\begin{gathered}
\forall\, I, G,\; \left[\mathord{\text{Fintype}}\left(I\right)\right],\; \left[\forall\, i,\quad \mathord{\text{Group}}\left(G\left(i\right)\right)\right],\; H, \\
\mathord{@}\mathord{\text{Subgroup.pi}}\left(I, G, \mathord{\text{\_}}, \mathord{\text{.univ}}, H\right).\mathord{\text{index}} = \prod_{i} H\left(i\right).\mathord{\text{index}}
\end{gathered}
$$

**Lean declaration (line 9)**

```lean
lemma index_pi_univ {I G} [Fintype I] [∀ i, Group (G i)] H :
    (@Subgroup.pi I G _ .univ H).index = ∏ i, (H i).index
```
