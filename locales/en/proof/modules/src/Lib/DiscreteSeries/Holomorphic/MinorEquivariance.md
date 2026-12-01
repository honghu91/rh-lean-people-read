# Triangular equivariance of weighted principal minors

Write $m_w$ for the product of principal minors of integer weight $w$, and $\chi_w(b)=\prod_i b_{ii}^{w_i}$. Within each signature block, the weight is nonincreasing in the order $o$. [Finite threshold formula for the product of principal minors](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l35-weightminors_eq_det_zpow_mul_prod)

### L14 IsHolOfWeight.sum

Suppose finitely many functions $F_i$ have the same holomorphic weight $u$. Choose an analytic extension for each function, and take the finite linear combination with coefficients $c_i$. The resulting extension is analytic at every required point. Each summand transforms by the same weight character, which therefore factors out of the sum. Hence $\sum_i c_i F_i$ has weight $u$. [Lean source · Forming the extension of the sum from the individual extensions](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=16#L14)

### L18 IsHolOfWeight.mul

Assume that the order map $o$ is injective and that $F,G$ have holomorphic weights $u,v$ respectively. Multiply their analytic extensions pointwise to obtain an extension that is analytic at each required point. In each factor the diagonal entries of an invertible upper triangular matrix are nonzero, so integer exponents add. Taking the product over the factors gives $\chi_u(b)\chi_v(b)=\chi_{u+v}(b)$, where the characters denote products over all factors. The product function thus has weight $u+v$. [Nonzero diagonal entries for an invertible triangular matrix in an injective order](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l96-isborelmatrixdiag_ne_zero) · [Lean source · Multiplying the analytic extensions and their diagonal characters](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=20#L18)

### L26 IsKDominant.weightMinors_mul_borel

Assume that $o$ is injective, $x$ is invertible, and $b$ is block diagonal by signature and invertible upper triangular in the order $o$. For a threshold set $I_t=\{i:w_i\ge t\}$, if $k\in I_t$ and $j\notin I_t$, then $b_{jk}=0$. A nonzero entry would require $j,k$ to have the same sign and $o_j\le o_k$. The two indices are distinct, so injectivity makes this inequality strict. Dominance within the block would then give $w_j\ge w_k$, a contradiction.

Consequently $(xb)_{I_t,I_t}=x_{I_t,I_t}b_{I_t,I_t}$. Its principal minor is $\Delta_{I_t}(x)$ times $\prod_{i\in I_t}b_{ii}$. The full determinant also picks up the product of all diagonal entries. Substituting these factors in the finite threshold formula, the total exponent at coordinate $i$ is $w_i$, so

$$
m_w(xb)=m_w(x)\chi_w(b).
$$

[Lean source · Using dominance within the signature blocks to factor the threshold minors](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=32#L24)

### L34 IsKDominant.weightMinors_oppBorel_mul

Keep the assumptions that $o$ is injective, $x$ is invertible, and $b$ is block diagonal by signature. Now assume $b$ is invertible upper triangular for $-o$. Then $b^{\mathsf T}$ is invertible upper triangular for $o$ and remains block diagonal by signature. Transpose $bx$ and apply L26 to $x^{\mathsf T}b^{\mathsf T}$. Principal minors and diagonal entries are unchanged by transposition, hence $m_w(bx)=\chi_w(b)m_w(x)$. [Transposition preserves the product of principal minors](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l23-weightminors_transpose) · [Lean source · Applying right triangular equivariance after transposition](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=37#L34)
