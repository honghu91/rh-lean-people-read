# Local matching data and block matrices

For an invertible completion, take its first columns and the last rows of its inverse as the evaluation points of two data. Averaging over local basis changes and comparing the two evaluations expresses the value of a linear map on the first datum in terms of the second.

### L20 exists_common_coset_reps

Write $K=\mathrm{GL}_b(\mathcal O)$, where $\mathcal O$ is the ring of integers in the product of local fields. For each coset $q\in\mathrm{GL}_b(F)/K$, Smith normal form gives a symmetric representative $r_q$. The inverse transpose $g\mapsto(g^{\mathsf T})^{-1}$ is a group automorphism preserving $K$. Since $r_q^{-1}=(r_q^{\mathsf T})^{-1}$, the matrices inverse to the $r_q$ also give a complete system of representatives, up to reindexing.

If $y$ has a left inverse, choose a basis of its column space in which $yu$ is primitive integral, meaning its columns have an integral left inverse. Then $yv$ is primitive exactly when $u^{-1}v\in K$, because the changes of a primitive integral basis are the elements of $K$. Each of the two systems of representatives therefore gives a unique $q$. Summation is linear on finitely supported functions on the coset space and extends linearly to all functions. Restrict $f$ along $q\mapsto r_q$ and apply the extension. This defines $\ell$, which equals the stated sum whenever the restriction has finite support. [Construction of symmetric representatives](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l117-exists_invtransposegl_inv_eq) · [Lean source · The two systems of representatives and the linear extension](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=29#L17)

### L33 localSection

For a matrix $y$ and a function $\Psi$, apply $\ell$ from L20 to $g\mapsto\chi(\det g)\Psi(yg)$. When the restriction to the representatives has finite support, the result is $\sum_q\chi(\det r_q)\Psi(yr_q)$. The construction is linear in $\Psi$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=34#L31)

### L39 matchingPairs

Take two locally constant and compactly supported data. The first, $\Phi$, is supported on row matrices with a right inverse. The second, $\Psi$, is supported on column matrices with a left inverse. For an invertible completion $k$, let $x_k$ be the block of last rows of its inverse and let $y_k$ be its block of first columns. Require

$$
\breve\Phi(x_k)=\chi(\det k)\breve\Psi(y_k),
$$

The two sides use the local sections of L33, with the row datum transposed to apply the definition. All the conditions are linear, so the matching pairs form a subspace. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=41#L36)

### L44 mul_firstCols

The first columns of $gk$ are given by left multiplication by $g$ on the first columns of $k$. This follows by computing matrix multiplication one column at a time. [Lean source · The column identity](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=44#L43)

### L46 matchingPairs.translate_mem

Translate the data by an invertible $g$ using $\Phi'(x)=\chi(\det g)\Phi(xg)$ and $\Psi'(y)=\Psi(g^{-1}y)$. Invertible changes of variables preserve local constancy, compact support, and the existence of the respective one-sided inverses. We have $x_k g=x_{g^{-1}k}$ and $g^{-1}y_k=y_{g^{-1}k}$. In the local sections these substitutions turn the matching condition into its evaluation at $g^{-1}k$. Multiplication of the outside factor $\chi(\det g)$ by $\chi(\det(g^{-1}k))$ gives $\chi(\det k)$, proving matching after translation. [Lean source · Changing evaluation points and multiplying the determinant characters](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=51#L46)

### L55 localSection_of_primitive

For $y$ with a left inverse, use the unique $q$ in L20 for which $yr_q$ is primitive. Since $\Psi$ is supported on primitive matrices, this is the only possibly nonzero term in the sum of L33. With $g=r_q$ this gives $\breve\Psi(y)=\chi(\det g)\Psi(yg)$, with the same $g$ for every such $\Psi$. [Lean source · The unique possible nonzero term](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=58#L53)

### L60 TameLocalChar.isClopen_primitive

The primitive integral column matrices are precisely the first-column blocks of the integral general linear group. This group is compact, and the continuous image under extraction of the block is compact and hence closed in the Hausdorff matrix space. At every primitive matrix a standard column datum is nonzero. Its nonzero locus is open by local constancy and consists of primitive matrices. These neighborhoods show that the primitive locus is open as well. [Lean source · Compact image and open nonzero loci](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=65#L60)

### L70 matchingPairs.exists_linear_factor

Let $\Lambda$ be linear on the space of all functions and satisfy $\chi(\det g)\Lambda(\Phi(g\,\cdot))=\Lambda(\Phi)$ for Schwartz–Bruhat functions $\Phi$ supported on right-invertible row matrices. For each $x$ whose transpose is primitive, choose $k_x$ such that $x=x_{k_x}$. Given $\Psi$, define a function with value $\chi(\det k_x)\breve\Psi(y_{k_x})$ at those points and zero elsewhere. Applying $\Lambda$ defines $T(\Psi)$, linear in $\Psi$. For a matching pair $(\Phi,\Psi)$, the function is precisely $\breve\Phi$ restricted to the transpose-primitive locus and extended by zero.

Partition the nonzero locus of $\Phi$ by the unique $q$ with $x^{\mathsf T}r_q^{-1}$ primitive. Each piece is a restriction to a clopen set and remains Schwartz–Bruhat. The nonzero locus is closed by local constancy and lies in the compact support, so a finite subcover gives finitely many $\Phi_q$. Equivariance writes $\Lambda(\Phi_q)$ as $\chi(\det r_q)\Lambda(\Phi_q(r_q^{\mathsf T}\,\cdot))$. The changed support consists of matrices with primitive transpose. At such points, the weighted sum of these functions is exactly the truncated section $\breve\Phi$. Linearity gives $T(\Psi)=\Lambda(\Phi)$. [The two systems of representatives and uniqueness](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l20-exists_common_coset_reps) · [The primitive locus is clopen](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l60-tamelocalcharisclopen_primitive) · [Lean source · Finite partition and changes of variables](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=89#L67)

### L94 partner_block

Block the matrices as $x=(x_1,x_2)$ and $y=\binom{y_1}{y_2}$, with $x_2,y_1$ square. Given $f$, define

$$
\Phi(x)=\chi^{-1}(\det x_2)f(x_2^{-1}x_1),
\qquad
\Psi(y)=\chi^{-1}(\det y_1)f(-y_2y_1^{-1}).
$$

If the left-hand datum is nonzero, $x_2$ is invertible, so complete $x$ by $\begin{pmatrix}I&0\\ x_1&x_2\end{pmatrix}^{-1}$. If the right-hand datum is nonzero, $y_1$ is invertible, so complete $y$ by $\begin{pmatrix}y_1&0\\y_2&I\end{pmatrix}$.

The two blocks for a single $k$ satisfy $x_ky_k=0$. Stack the first-coordinate projection above $x_k$ and multiply on the right by $k$. Comparing determinants gives $\det(x_2)\det k=\det(y_1)$. Since the determinant of the completion is a unit, the two square blocks are simultaneously invertible. When both are singular the two character factors vanish. When both are invertible, the zero-product relation gives $x_2^{-1}x_1=-y_2y_1^{-1}$. Combining this with the determinant identity gives $\Phi(x_k)=\chi(\det k)\Psi(y_k)$, as required. [Lean source · Completing the blocks and comparing determinants](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=108#L91)
