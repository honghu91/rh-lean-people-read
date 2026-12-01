# Tableau weight bounds, evaluation vectors, and Fischer norms

Each standard tableau gives a product of minors. Its weight records how often each row appears. For a given set of rows the equality case of the weight bound determines which rows occur in short columns. The corresponding evaluation formula is used to compute the Gram matrix of the Weyl kernel. [Standard tableau basis and Schur expansion](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l148-sum_schur_smul_nablabasis)

### L18 tableau_col_injective

If two positions of a column choose the same row, its minor has two equal rows and is the zero polynomial. The tableau's entire product of minors would then be zero. The standard basis elements over the integers are linearly independent, so each of them is nonzero. Thus the row indices in each tableau column are distinct. [Linear independence of the standard minor products](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l42-linearindependent_nablabasis) · [Lean source · A repeated row would make a basis element zero](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=20#L18)

### L25 sum_tableauWeight

Summing the row counts at place $\tau$ counts each tableau position once. Each column of height $h$ has $h$ positions, and there are $\kappa_\tau(h)$ such columns, so the total is $\sum_{h<n_\tau}h\kappa_\tau(h)$. [Lean source · Interchanging the sums over rows and tableau positions](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=26#L22)

### L31 sum_tableauWeight_le

Take a set of rows $A$. A column of height $h$ has at most $\min(h,|A|)$ entries in $A$ by L18. Summing over columns gives the bound $\sum_{j<|A|}\lambda_\tau(j)$, since each column contributes once for each of the positions with $j<h$.

If the total attains equality, the sum of the nonnegative column deficits is zero, so every column attains its bound. In particular a column of height at most $|A|$ attains the bound $h$, placing all its entries in $A$. [Lean source · Per-column bounds and their equality case](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=38#L28)

### L41 PolyRep.eval_rowSubst

Substitute $ZY$ for the row variables of $f$ and then evaluate at the array $y$. The result is $f(Zy)$. The same finite linear combinations can be formed before or after evaluation because an algebra homomorphism preserves sums and products. [Lean source · Composing row substitution with polynomial evaluation](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=42#L40)

### L47 schur_mulVec_weylEval

Suppose the source and target ranks satisfy the rank compatibility condition. Evaluate each row of the Schur matrix's basis expansion at $y$. One side gives the corresponding component of $\operatorname{ev}_{Zy}$. The other gives the corresponding component of $S_\kappa(Z)\operatorname{ev}_y$ multiplied by the common factor $D(y)=\prod_\tau\det(y_\tau)^{d_\tau}$, where $y_\tau$ is the square source-rank block and $d_\tau$ the corresponding extra determinant exponent. Combining the coordinates gives $D(y)S_\kappa(Z)\operatorname{ev}_y=\operatorname{ev}_{Zy}$. [Schur expansion in the standard basis](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l148-sum_schur_smul_nablabasis) · [Rank compatibility condition](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l130-fitsranks) · [Lean source · Evaluating the rectangular Schur expansion](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=50#L44)

### L52 schur_mulVec_weylEval_of_detExp_zero

If all extra exponents $d_\tau$ are zero, the common determinant factor in L47 is $1$. Hence the Schur matrix sends $\operatorname{ev}_y$ directly to $\operatorname{ev}_{Zy}$. [Lean source · Removing the determinant factor when its exponents are zero](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=54#L52)

### L56 weylKernel_mem_nablaFam

The Weyl kernel $K(X,y)$ comes from a colored row substitution in the highest-weight product of minors. This product is semi-invariant of the diagram weight, and colored row substitution preserves the weight. Thus $X\mapsto K(X,y)$ is in the same semi-invariant module. [Semi-invariance of tableau products](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l25-prod_tableaupoly_mem_nabla) · [Row substitution preserves semi-invariance](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l38-rowsubst_mem_nabla) · [Lean source · Semi-invariance from principal minors and row substitution](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=57#L56)

### L59 PolyRep.eval_weylKernel_permArray

If both arrays are the permutation array $P$ for the same numbering, the kernel uses the product $P^{\mathsf T}P=I$ in its leading square blocks. Each principal minor of the highest-weight polynomial is $1$ at $I$, so the kernel evaluates to $1$. [Lean source · Evaluating both arguments at the same permutation array](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=60#L59)

### L65 map_nablaBasis_eq_mul_weylEval

Fix a row numbering $e$ and its permutation array $P$. For a standard basis element $b_i$, first suppose every column of height $h$ uses only rows numbered below $h$. By L18 those rows are exactly a permutation of the first $h$ row indices. The column's minor is then the corresponding principal minor of $P^{\mathsf T}X$ times the permutation sign. This sign is the value of the column's minor at $P$. Multiplying over all columns gives $b_i(X)=b_i(P)K(X,P)$. Apply the linear functional $\phi$ to obtain the asserted equality.

If some column uses a row outside its height range, the minor evaluated at $P$ has a zero row, hence $b_i(P)=0$. If $\phi(b_i)\ne0$, the hypothesis says every row count is at least its diagram weight in the order $e$. Sum over the first $h$ rows for the height of this column. The L31 bound is precisely the sum of those diagram weights. The bound is therefore attained, and L31 forces every column of height at most $h$ to use only the first $h$ rows, contradicting the chosen column. Thus $\phi(b_i)=0$, and again

$$
\phi(b_i)=\phi(K(\cdot,P))\,\operatorname{ev}_P(i).
$$

[Lean source · The two row-range cases and the equality condition in the weight bound](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=75#L62)

### L80 schur_one_row_eq_symPowMatrix

Suppose there is one place of rank greater than one, and all positive-height columns have height $1$, with $a$ such columns. Each minor is an entry of the first column, so each standard basis element is a monomial of degree $a$. Linear independence makes the monomials of different basis elements distinct. Conversely any first-column monomial of degree $a$ has the required Borel weight, because the upper triangular transformation scales the first column by its first diagonal entry. Expand the monomial in the standard basis and extract the coefficient of that very monomial. It is one, so one of the basis elements in the expansion must be this monomial. Using the given coordinate bijection gives a bijection of the standard tableau indices with the degree-$a$ monomial indices.

Row $i$ of the Schur matrix gives the expansion coefficients of input monomial $i$ after row substitution. The usual symmetric-power matrix puts the same coefficients in the column indexed by the input and describes row-variable substitution using the transpose of the linear substitution matrix. Under the basis bijection, the Schur matrix is therefore the transpose of $\operatorname{Sym}^a(Z^{\mathsf T})$. Scaling $Z$ by $c$ gives the factor $c^a$ from homogeneity of degree $a$, yielding the scaled identity. [Lean source · Bijection of monomial indices and comparison of substitution coefficients](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=98#L77)

### L105 hookNumber_pos

All principal minors of the highest-weight polynomial $F$ evaluate to $1$ on the standard permutation array, so $F$ is nonzero. Its coefficients are integers and are fixed by conjugation. Positivity of the Fischer pairing gives $\langle F,F\rangle>0$, so the hook number is positive. [Positivity of the Fischer pairing](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l67-fockpairing_star_self_pos) · [Lean source · A nonzero evaluation and Fischer positivity](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=107#L103)

### L109 hookNumber_ne_zero

L105 gives strict positivity of the hook number, so its integer value is nonzero. [Lean source · Nonvanishing from strict positivity](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source#L109)

### L112 hookNumber_le

Let the total number of boxes be $L_0=\sum_{\tau,h}h\kappa_\tau(h)\le L$. Expand each determinant of the highest-weight polynomial by permutations. Then $F$ is a sum of $M=\prod_{\tau,h}(h!)^{\kappa_\tau(h)}$ signed monomials of degree $L_0$, allowing repetitions.

In the expansion of $\langle F,F\rangle$, only pairs with equal exponents can contribute. The Fischer square $\alpha!$ of a single monomial is at most $L_0!$, since the corresponding multinomial coefficient $\binom{L_0}{\alpha}=L_0!/\alpha!$ is a positive integer. The sum of the sizes of all the minors is $L_0$, so their product of factorials $M$ is also at most $L_0!$. Therefore

$$
\langle F,F\rangle
\le M^2 L_0!
\le (L_0!)^3
\le (L^L)^3 .
$$

For the last step use $L_0!\le L!$ followed by the factor-by-factor bound of $L!$ by $L^L$. [Lean source · Expanding the two products of minors and bounding the pairing factorials and permutation counts](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=119#L111)
