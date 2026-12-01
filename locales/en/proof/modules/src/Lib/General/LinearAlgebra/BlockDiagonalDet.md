# Determinants of block-diagonal parts of unitary matrices

### L11 norm_det_blockDiagPart

Split the indices into $\varepsilon_i=\sigma$ and its complement. Since $\mathbb Z^\times$ has only two elements, the block-diagonal determinant is the product of the two corresponding principal minors. By `U.principalMinor_compl`, the complementary minor is $\det g$ times the conjugate of the original minor. The unitary relation gives $|\det g|=1$, so the absolute value of the block-diagonal determinant is the squared modulus of the original minor. [Identity for complementary principal minors](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l173-uprincipalminor_compl) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean&view=source&end=14#L11)

### L16 U.principalMinor_sign_ne_zero

The lemma `isAccretive_blockDiagPart_inv_mul` gives a nonzero determinant of the block-diagonal part. If the principal minor were zero, L11 would make the modulus of that determinant zero, a contradiction. [Nonvanishing of the block-diagonal determinant](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l225-isaccretive_blockdiagpart_inv_mul) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean&view=source&end=17#L16)

### L19 sq_le_norm_det_blockDiagPart

Assume the index set is nonempty. By `exists_polar` write $g=kz$ with $k$ in the maximal compact subgroup and $z$ positive definite. The matrix $k$ is an ordinary unitary matrix preserving the sign blocks. Multiplication on the left by this matrix preserves the operator norm and multiplies the block-diagonal determinant by a factor of modulus $1$. We have $z^*=z$ and $z^{-1}=S z S$ with $S=\operatorname{diag}(\varepsilon)$, so the block-diagonal part is $(z+z^{-1})/2$. By the spectral theorem its determinant is a product of $(\lambda+\lambda^{-1})/2$ over the positive eigenvalues, each factor at least $1$. The largest eigenvalue is $\|z\|$ and $\|z^{-1}\|=\|z\|$, so the spectrum also contains $\|z\|^{-1}$. When $\|z\|=1$, the lower bound $1$ already suffices. Otherwise the two eigenvalues are distinct and each corresponding factor is at least $\|z\|/2$. The remaining factors are at least $1$, giving the result. [Polar decomposition in the unitary group](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l196-exists_polar) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean&view=source&end=31#L19)
