# Leading exponents and coefficients of Borel semi-invariant polynomials

Fix a row $y$ and expand $f$ in the variables $X_j$ of this row as

$$
f=\sum_\delta F_\delta X^\delta .
$$

The coefficients $F_\delta$ are polynomials in the remaining rows. Take the leading exponent $\gamma$ in lexicographic order starting from the greatest column index. Semi-invariance is a polynomial identity over every commutative coefficient algebra, so upper-triangular substitutions can use independent formal parameters. [The universal substitution criterion for Borel semi-invariance](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l22-mem_nabla)

### L21 PolyRep.degree_rowExpansion_mem_interlacing

Suppose $f$ has Borel weight $l$. Let $\lambda_i,\lambda_{i+1}$ be the weights of adjacent columns $i,i+1$ for the color of row $y$. If $f=0$, the leading exponent is defined to be zero, and the claim holds. Assume $f\ne0$. If $\gamma_i$ exceeds the difference $\lambda_i-\lambda_{i+1}$ truncated at zero, then $\lambda_{i+1}+\gamma_i>\lambda_i$.

Introduce formal parameters $a,b$ and act on these two columns for color $c(y)$ by the upper-triangular block

$$
\begin{pmatrix}a&-1\\0&b\end{pmatrix}.
$$

Take the identity on the other columns and colors. To test the semi-invariance identity, substitute $(bU,U)$ for the two entries in row $y$, where $U=X_iX_{i+1}$. In each other row of the same color replace the variables $(Y_i,Y_{i+1})$ by $(Y_i+bY_{i+1},Y_{i+1})$. Multiplication by the upper-triangular block sends the pair in row $y$ to $(abU,0)$ and the other pairs of that color to $(aY_i+abY_{i+1},-Y_i)$. [Lean source · the universal shift and triangular scaling](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=37#L23)

The left side of the semi-invariance identity evaluates $f$ on the transformed rows. Every occurrence of $b$ there comes with a factor of $a$, so coefficients at a higher power of $b$ than of $a$ vanish. In particular the parameter coefficient

$$
[a^{\lambda_i}b^{\lambda_{i+1}+\gamma_i}]
$$

on the left is zero. On the right the weight contributes $a^{\lambda_i}b^{\lambda_{i+1}}$, so we extract $b^{\gamma_i}$ from the expression before the triangular action. Also extract the exponent in the row variables $X$ having $\gamma_i+\gamma_{i+1}$ at both $i,i+1$ and agreeing with $\gamma$ at every other column.

A candidate term $\delta$ must satisfy $\delta_i+\delta_{i+1}=\gamma_i+\gamma_{i+1}$, with every other coordinate equal to that of $\gamma$. Substitution in row $y$ already contributes $b^{\delta_i}$, so a contribution to the target coefficient requires $\delta_i\le\gamma_i$. Strict inequality would give $\delta_{i+1}>\gamma_{i+1}$, hence $\delta>\gamma$ in column order, contrary to the leading exponent. Only $\delta=\gamma$ can contribute. The remaining-row coefficient is taken at $b=0$, so the right side gives $F_\gamma\ne0$, a contradiction. [Comparing exponents at the greatest differing column](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l23-polyrepcolumnorder_lt_of_eq_above)

Thus each $\gamma_i$ is bounded by the difference $\lambda_i-\lambda_{i+1}$ truncated at zero, which is the interlacing condition. The argument only compares formal coefficients and applies over any commutative ring. [Lean source · extracting the coefficients and ruling out larger exponents](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=42#L31)

[Lean source](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=42#L21)

### L44 PolyRep.HasLeadingTerm.leadingCoeff_mem_nabla

Suppose the total semi-invariant weight of $f$ is the sum of $l$ and the contribution of $\gamma$ in the color of row $y$. Substitute generic upper-triangular matrices for each color. The variable $X_j$ in row $y$ goes to $b_{jj}X_j$ plus a linear combination from smaller column indices. Thus a row monomial produces only its original exponent or smaller exponents. Its original exponent has coefficient the product of the corresponding powers of the diagonal entries.

Compare coefficients of $X^\gamma$ in the row variables on both sides of the semi-invariance identity. On the left only the original leading term contributes, giving

$$
\left(\prod_j b_{jj}^{\gamma_j}\right) F_\gamma(YB).
$$

The right side is $F_\gamma(Y)$ times the diagonal character of the total weight, which contains the same factor $\prod_j b_{jj}^{\gamma_j}$. Multiplication by this monomial in the independent triangular matrix variables is injective in the polynomial ring. Cancel it. The remaining identity says that $F_\gamma$ is semi-invariant of weight $l$ on the rows with $y$ removed. [Lean source · extracting the leading coefficient and cancelling a regular monomial](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=56#L44)
