# Coordinate embeddings and two-block parabolic subgroups

For an embedding $u:r\hookrightarrow n$ of index sets, let $I_u$ be the coordinate matrix whose $j$th column is the standard basis vector indexed by $u(j)$.

### L20 map_inclMatrix

Each entry of $I_u$ is either $0$ or $1$. A ring homomorphism preserves both values. Applying it entrywise thus gives the same coordinate matrix over the target ring. This argument also applies when the index map is any function. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=21#L20)

### L24 inclMatrix_transpose_mul

In the matrix product with $I_u^{\mathsf T}$ on the left, row $i$ of the result selects just row $u(i)$ of the original matrix. The column index is unchanged, so the product is the submatrix obtained by restricting rows along $u$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source#L24)

### L27 inclMatrix_transpose_mul_self

By the row restriction formula, the $(i,j)$ entry of $I_u^{\mathsf T}I_u$ is the $(u(i),j)$ entry of $I_u$. It is $1$ if $u(i)=u(j)$ and $0$ otherwise. Since $u$ is injective, the product is the identity matrix. [Row restriction by the transpose coordinate matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean#l24-inclmatrix_transpose_mul) · [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source#L27)

### L31 residueDatum

The input is a matrix over the finite adeles. If every entry is integral at every prescribed finite place $w_i$, reduce the matrix at each such place and evaluate the given function $f$ on the resulting family. If any prescribed entry is nonintegral, assign zero. [Lean source · definition](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=32#L29)

### L36 extendGL

Define the extension matrix by $E(g)=I+I_u(g-I)I_u^{\mathsf T}$. Expand $E(g)E(h)$ and use $I_u^{\mathsf T}I_u=I$. The expression $(g-I)+(h-I)+(g-I)(h-I)$ inside the coordinate factors simplifies to $gh-I$, giving $E(gh)$. The identity is preserved, so $E(g^{-1})$ is a two-sided inverse of $E(g)$. This gives a homomorphism of general linear groups. [Left inverse of the coordinate matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean#l27-inclmatrix_transpose_mul_self) · [Lean source · definition](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=37#L34)

### L39 extendGL_mul_inclMatrix

On multiplying by $I_u$ on the right, $I_u^{\mathsf T}I_u=I$ gives $E(g)I_u=I_u+I_u(g-I)$. This equals $I_ug$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=40#L39)

### L42 extendGL_spec

Taking the submatrix along $u$ on both rows and columns turns $I_u(g-I)I_u^{\mathsf T}$ into $g-I$. Adding the restricted identity gives $g$. Outside the row set $u(r)$ the corresponding rows of $I_u$ are zero, so $E(g)$ agrees with the identity on those rows. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=43#L42)

### L45 mem_stabilizer_col_iff

The action on the column family is left multiplication of each column by $x$. All columns are fixed exactly when each column of $xT$ equals the corresponding column of $T$, which means $xT=T$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source#L45)

### L48 eq_inclMatrix_mul_iff

Restrict the rows of $T$ along $u$, then multiply on the left by $I_u$ to put those rows back in their original positions. Injectivity of $u$ ensures that each row in the image is restored, and every row outside the image becomes zero. The whole matrix $T$ is recovered exactly when the original rows outside the image all vanish. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=49#L47)

### L55 rangeParabolic

Order the two blocks with the image of $u$ first and its complement second. Take the corresponding block upper triangular subgroup and map it by inverse transpose $g\mapsto g^{-\mathsf T}$. Its image is $\mathrm{rangeParabolic}(u)$. [Lean source · definition](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=56#L53)

### L59 mem_rangeParabolic_iff

The block upper triangular subgroup is closed under inversion, so its images under inverse transpose and under transpose coincide. Transposition moves the zero block in rows outside the image and columns in the image to rows in the image and columns outside it. Membership is therefore equivalent to $x_{u(i),j}=0$ for all row indices and every $j\notin u(r)$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=60#L58)

### L62 submatrix_mul_of_mem_rangeParabolic

Take the entry of $xT$ in row $u(i)$ and column $f(j)$. By the membership criterion, the intermediate indices outside the image contribute zero to the sum. Write the remaining indices uniquely as $u(k)$. The sum is the entry of the product of the $(u,u)$ block of $x$ with the $(u,f)$ submatrix of $T$. [Membership criterion for the two-block parabolic](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean#l59-mem_rangeparabolic_iff) · [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=64#L62)

### L67 index_rangeParabolic

Inverse transpose is an automorphism of the general linear group. It induces a bijection from the cosets of the original block upper triangular subgroup to the cosets of its image, so the indices are equal. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=68#L66)
