# Row-by-row construction of a universal minor basis

The interlacing condition in the induction comes from semi-invariance for adjacent columns. When restoring a row, expand the minors along it to obtain the required leading coefficients. [Coefficient proof of the interlacing condition](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean#l21-polyrepdegree_rowexpansion_mem_interlacing) · [Minor expansion when restoring a row](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l87-polyrepexists_bordering)

### L20 PolyRep.exists_minorProduct_basis

Let the row set be finite, with a color for each row and a prescribed color and height for each tableau column. A colored tableau chooses rows of the prescribed color for each of its columns. Form the corresponding minor in the first matrix columns and take the product over tableau columns. We seek a family of tableaux whose minor products are linearly independent and span the Borel semi-invariant module of the given weight over every commutative ring. The choice of tableaux depends only on the row and column data.

**Induct on the number of rows.** For an empty row set, if all column heights are zero, the empty choices give the constant basis element $1$. A column of positive height makes a tableau impossible. The semi-invariant module is then zero, since its only possible polynomials are constants and a nonzero constant has weight zero. Now choose a row $y$ and expand each polynomial in its row variables, with coefficients in the remaining row variables. Order the exponents by comparing their entries at the largest column index where they differ.

Let $\lambda$ be the column weight for the color of $y$. The interlacing lemma forces the leading exponent $\gamma$ in row $y$ of a semi-invariant polynomial to satisfy

$$
0\le \gamma_i\le\lambda_i-\lambda_{i+1}.
$$

For each admissible $\gamma$, shorten $\gamma_i$ tableau columns of height $i+1$ and of the specified color by one. Exactly $\lambda_i-\lambda_{i+1}$ such columns are available. The resulting weight for that color is $\lambda-\gamma$, with all other color weights unchanged. Apply the induction hypothesis to the shortened column data with row $y$ deleted. In each resulting tableau append $y$ to the bottom of the columns that were shortened. Expanding their minors along $y$ gives the last allowed variable of that row as the leading term, with coefficient the minor of the shortened column. The leading term of the restored minor product is therefore $y^\gamma$ times the smaller tableau's minor product. The construction and coefficient identity work over every commutative ring. [Lean source · empty row set, interlacing indices, and restoration of basis elements](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=36#L25) · [Interlacing of leading exponents](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean#l21-polyrepdegree_rowexpansion_mem_interlacing) · [Shortening a column and restoring its extra row](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l87-polyrepexists_bordering)

**Linear independence and spanning.** Given a nonzero relation, choose the largest $\gamma$ among the groups with nonzero coefficients. Smaller groups contribute nothing at $y^\gamma$. For the largest group, this coefficient is a linear combination of the smaller-row basis elements with some nonzero coefficients. The induction hypothesis makes it nonzero, contradicting the relation. For any nonzero semi-invariant $f$, the leading coefficient belongs to the smaller-row semi-invariant module with the original weight reduced by the $\gamma$ from row $y$. Expand it in the corresponding inductive basis, then subtract the restored combination to cancel the term at $y^\gamma$. The remainder has the original weight and strictly smaller leading exponent if nonzero. Well-founded induction on the exponent order puts the remainder in the span as well. [Lean source · largest exponent and elimination of successive leading coefficients](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=52#L37) · [Semi-invariant weight of the leading coefficient](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean#l44-polyrephasleadingtermleadingcoeff_mem_nabla)

**Character identity.** In the single-color case, let $\chi_\lambda(x)$ be the sum of weight monomials of the chosen tableaux. Restoring row $y$ adds exactly $|\gamma|=\sum_i\gamma_i$ occurrences of $y$ to each corresponding tableau, so

$$
\chi_\lambda(x)=\sum_\gamma x_y^{|\gamma|}
\chi_{\lambda-\gamma}(x_{\widehat y}).
$$

If the row number of $y$ is $i$, the row recursion for the alternant gives

$$
a_\lambda(x)=(-1)^i\prod_{j\ne y}(x_j-x_y)
\sum_\gamma x_y^{|\gamma|}a_{\lambda-\gamma}(x_{\widehat y}).
$$

For $\lambda=0$, the interlacing set consists only of $0$, so $a_0(x)$ is the same prefactor times $a_0(x_{\widehat y})$. Substituting the smaller-row identity $\chi_{\lambda-\gamma}a_0=a_{\lambda-\gamma}$ into the two recursions gives $\chi_\lambda(x)a_0(x)=a_\lambda(x)$. [Lean source · applying the row recursion to both alternants](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=58#L53) · [Row recursion for the alternant](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l106-polyrepalternant_succ)

[Lean source](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=58#L20)
