# Action of a pair of unitary groups on a matrix space

### L19 kroneckerGL

For the Kronecker product $A\otimes B$ of invertible matrices, take $A^{-1}\otimes B^{-1}$ as its inverse. The multiplication formula for Kronecker products reduces both composites to $I\otimes I=I$. This gives an element of the general linear group. [Lean source · Construct the Kronecker product and its two-sided inverse](/?file=src%2FLib%2FWeil%2FDualPair%2FKronecker.lean&view=source&end=20#L17)

### L24 U.kron

Suppose $SK=I$, and give the matrix space the Hermitian form $J=T\otimes K^{\mathsf t}$. For $g\in U(S)$ and $h\in U(T)$ the map $X\mapsto hXg^{-1}$ has matrix $h\otimes(g^{-1})^{\mathsf t}$ in the product indices. We have $h^*Th=T$, and inverting and transposing $g^*Sg=S$ gives

$$
\big((g^{-1})^{\mathsf t}\big)^*K^{\mathsf t}(g^{-1})^{\mathsf t}=K^{\mathsf t}.
$$

Kronecker multiplication combines the two identities to show preservation of $J$. Since $(g_1g_2)^{-{\mathsf t}}=g_1^{-{\mathsf t}}g_2^{-{\mathsf t}}$, multiplication on the $h$ side together with this identity gives a group homomorphism. [Lean source · Take the inverse transpose and combine the two unitarity conditions](/?file=src%2FLib%2FWeil%2FDualPair%2FKronecker.lean&view=source&end=27#L22)

### L29 map_kronecker

The entry of the Kronecker product at $((i,k),(j,l))$ is $A_{ij}B_{kl}$. A ring homomorphism preserves multiplication, so applying it entrywise gives the same result as mapping both matrices and then taking their Kronecker product. [Lean source · Compare entries in the product indices](/?file=src%2FLib%2FWeil%2FDualPair%2FKronecker.lean&view=source&end=30#L29)
