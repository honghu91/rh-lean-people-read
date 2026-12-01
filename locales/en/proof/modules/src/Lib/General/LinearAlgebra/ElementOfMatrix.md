# Adelic matrices preserving a form as unitary group elements

### L15 G.ofMat

Let $J$ be the standard form and suppose $m^*Jm=J$. By `isUnit_stdForm`, $J$ is invertible. Taking determinants gives $\det(m^*)\det(J)\det(m)=\det(J)$. Cancel the unit $\det(J)$ to see that $\det(m)$ is a unit and hence that $m$ is invertible. The construction `U.of` uses $m$ and the form-preserving identity to give an element of $U(J)$. Applying the inverse of `G.toUnitary` then gives an element of $G(E,s)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FElementOfMatrix.lean&view=source#L15)

### L17 G.mat_ofMat

The map `G.mat` applies `G.toUnitary` and takes the underlying matrix. In the composite with `G.ofMat`, the equivalence and its inverse cancel. The underlying matrix stored by `U.of` is $m$, so the composite equals $m$ by definition. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FElementOfMatrix.lean&view=source#L17)
