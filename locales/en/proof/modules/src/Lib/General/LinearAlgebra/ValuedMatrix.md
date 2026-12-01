# Matrix polynomials, Sylvester's law of inertia, and valuation bounds

### L14 star_aeval

Apply the involution term by term to $q(x)=\sum_j a_jx^j$ to obtain $\sum_j(\operatorname{star}x)^j\operatorname{star}(a_j)$, with coefficients interpreted in $A$. The involution respects the scalar map and the coefficient images are central. Move them to the left to get the required polynomial evaluation. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=16#L14)

### L18 map_aeval_matrix

Use induction on Horner form. Evaluating a constant gives a scalar matrix, and entrywise mapping sends it to the scalar matrix of the image coefficient. The step combining multiplication by $X$ with a further constant follows because the matrix map preserves multiplication and addition. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=19#L18)

### L21 twistedNorm_map_eq_prod

Induct on $p$. For $p=0$ both sides are the empty product $1$. The recursion for `twistedNorm` shifts the exponents of the existing mapped factors by one and adds the factor $z$ with exponent $0$ on the iterated map. The product identity `prod_range_succ'` completes the induction. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=22#L21)

### L24 aeval_semiconj

Use Horner induction on $q$. Scalar matrices on the two sides of $c$ give the same scalar action. For the step with $X$, use $cx=yc$, associativity, and the induction hypothesis to move multiplication by $x$ across $c$ as left multiplication by $y$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=25#L24)

### L27 commute_conjTranspose_aeval

Normality of $X$ gives $X^\dagger X=XX^\dagger$. Polynomial evaluation preserves the intertwining relation, so $X^\dagger$ commutes with $w(X)$. Taking conjugate transposes makes $w(X)^\dagger$ commute with $X$. Apply the same lemma once more to obtain commutation with $z(X)$. [Polynomial evaluation preserves intertwining relations](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l24-aeval_semiconj) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=29#L27)

### L31 charpoly_dvd_charpoly_aeval_comp

Extend matrix coefficients to $R[X]$. Apply the polynomial difference divisibility `sub_dvd_eval_sub` and evaluate on matrices. This gives that $XI-Y$ divides $q(X)I-q(Y)$. The scalar matrices come from the algebra over $R[X]$, and L18 makes coefficient extension commute with evaluation. Taking determinants preserves divisibility. By `eval_charpoly` the two determinants are $\chi_Y(X)$ and $\chi_{q(Y)}(q(X))$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=33#L31)

### L37 isUnit_aeval_iff_isCoprime

Suppose $q(Y)$ is invertible. The constant coefficient of $F=\chi_{q(Y)}$ is its determinant up to sign, hence a unit. Substituting $q$ into $F=F(0)+X\,\operatorname{divX}(F)$ shows that $F(q)$ and $q$ are coprime. L31 gives that $\chi_Y$ and $q$ are coprime as well. Conversely, evaluate a Bézout identity for $\chi_Y,q$ at $Y$. Cayley–Hamilton kills $\chi_Y(Y)$, and the remaining identity gives an inverse for $q(Y)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=40#L37)

### L45 exists_gl_map_eq_of_fixed

Suppose $\psi$ is an injective ring homomorphism and every fixed point of $\sigma$ lies in the image of $\psi$. Given an invertible matrix $g$ fixed entrywise, choose preimages for its entries to form $N$. The map preserves inverses, so $g^{-1}$ is also fixed entrywise, giving a preimage matrix $M$ by the same argument. Applying $\psi$ to $NM$ gives $gg^{-1}=1$, hence $NM=1$ by injectivity. Use `mkOfMulEqOne` to obtain the invertible matrix over $R$. Its image agrees entrywise with the original matrix. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=49#L45)

### L51 twistedNorm_diagGL

Induct on $p$. Mapping, multiplication, and the identity act componentwise on diagonal matrices. In passing from $p$ to $p+1$, the recursions `twistedNorm_succ'` and `prod_range_succ'` produce the same iterated factors. This gives the stated product for diagonal entry $i$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=53#L51)

### L58 isConj_diagonal_of_isRoot_charpoly

By `hasEigenvalue_iff_isRoot_charpoly`, for each root $x_i$ choose a nonzero eigenvector $v_i$. The roots are pairwise distinct, so `eigenvectors_linearIndependent'` gives independence of the eigenvectors. The square matrix $P$ with these columns is therefore invertible. Apply $gv_i=x_i v_i$ column by column to get $P\operatorname{diag}(x)=gP$, the required conjugacy. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=63#L58)

### L67 sylvester_law_of_inertia

Write $S,T$ for the diagonal sign matrices, so $T^2=1$. From $h^\dagger S h=T$ obtain
$$
h^\dagger h+1=h^\dagger(h+S h T).
$$
The matrix on the left is positive definite, so its determinant is nonzero. Entry $(i,j)$ of the second factor on the right is $(1+s_i t_j)h_{ij}$, which vanishes whenever the signs differ. If there is no matching permutation, then for each permutation there is a $j$ with $s_{\tau(j)}\ne t_j$. Every term in the determinant expansion then has a zero factor. This gives $\det(h+S h T)=0$, and multiplicativity of determinants contradicts the nonzero determinant of the left-hand side. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=73#L67)

### L77 v_matrix_mul_le

Expand the entry as the finite sum $\sum_j A_{aj}B_{jb}$. Multiplicativity and the bounds on the two factors give valuation at most $cd$ for each product. The nonarchimedean inequality gives the same bound for the finite sum. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=78#L77)

### L82 mem_intGL_iff_det

A matrix in the image of the general linear group over the valuation ring has integral entries and determinant a unit, hence of valuation $1$. Conversely, the first condition gives a matrix over the valuation ring with these entries. Its determinant maps to the determinant of the original matrix. Valuation $1$ makes this determinant a unit. Use `GeneralLinearGroup.mk''` to obtain an invertible matrix over the valuation ring mapping to $g$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=86#L82)
