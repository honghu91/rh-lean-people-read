# Mathematical notes on `SchurContinuous.lean`

Source file `src/Lib/GLn/SchurModule/SchurContinuous.lean`

Declarations identified: 1.

> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
> (known result; see Lib.GLn.SchurModule.MinorBasis).
> 
> This file: Continuity of the Schur matrix in its argument.

## `continuous_schur`

> Over a topological commutative ring R, the map sending a tuple g of square matrices to its
> Schur matrix S_κ(g) is continuous.

**Lemma**

For any parameter $\Phi$, $n$, $\kappa$, $R$, assuming $\Phi$ is a finite type and an instance of $\forall\, \tau,\quad \mathord{\text{Fintype}}\left(n\left(\tau\right)\right)$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{TopologicalSpace}}\left(R\right)$ is available and an instance of $\mathord{\text{IsTopologicalRing}}\left(R\right)$ is available, $\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{schur}}\left(\Phi, R, \mathord{\text{\_}}, \mathord{\text{\_}}, n, n, \mathord{\text{\_}}, \mathord{\text{\_}}, \kappa\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \Phi, n, \kappa, R,\; \left[\mathord{\text{Fintype}}\left(\Phi\right)\right],\; \left[\forall\, \tau,\quad \mathord{\text{Fintype}}\left(n\left(\tau\right)\right)\right],\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(R\right)\right],\; \left[\mathord{\text{IsTopologicalRing}}\left(R\right)\right], \\
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{schur}}\left(\Phi, R, \mathord{\text{\_}}, \mathord{\text{\_}}, n, n, \mathord{\text{\_}}, \mathord{\text{\_}}, \kappa\right)\right)
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
@[fun_prop] lemma continuous_schur {Φ n κ R} [Fintype Φ] [∀ τ, Fintype (n τ)] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : Continuous (@schur Φ R _ _ n n _ _ κ)
```
