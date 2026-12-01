# Adding a row to minor tableaux and recursing on alternants

When a row is added, its leading exponent can be prescribed within the interlacing bounds. Select eligible columns to shorten, fill the shorter columns using the old rows, and append the new row to the selected columns. Expanding along the added row gives the leading coefficient. With one color, the same interlacing exponents occur in the recursion for the alternant.

### L21 PolyRep.columnOrder

For finitely supported exponent vectors, compare first at the largest column index where they differ. The smaller exponent gives the smaller monomial. Thus the single variables satisfy $X_0\prec X_1\prec\cdots$. Lexicographic order on the reversed indices gives this well-order. [Lean source · Lexicographic monomial order on the reversed indices](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=21#L19)

### L23 PolyRep.columnOrder_lt_of_eq_above

If the two exponent vectors agree above $i$ and $\gamma_i<\delta_i$, the largest difference is at $i$. L21 gives $\gamma\prec\delta$. [Lean source · Comparing at the largest differing index](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=24#L23)

### L28 PolyRep.HasLeadingTerm

The condition specifies an upper exponent $\gamma$ and a coefficient $G$. Every exponent in the polynomial must be at most $\gamma$, and the coefficient of $X^\gamma$ must equal $G$. The value of $G$ can be zero, so this condition still applies to products over rings with zero divisors. [Lean source · Upper exponent and its coefficient](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=28#L26)

### L30 PolyRep.HasLeadingTerm.mul

Let the factors have upper exponents $\gamma,\gamma'$ and corresponding coefficients $G,G'$. The monomial order respects addition, so every product exponent is at most $\gamma+\gamma'$. If either factor has strictly smaller exponent, the sum is strictly smaller too. Hence the coefficient at $\gamma+\gamma'$ only receives the product of the two specified coefficients, giving $GG'$. [Lean source · Computing the upper coefficient of a product by additivity of the order](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=32#L30)

### L34 PolyRep.HasLeadingTerm.of_monomial

For the monomial $aX^\gamma$, the only possibly nonzero coefficient is at $\gamma$ and equals $a$. This is the condition of L28. [Lean source · Exponent and coefficient of a monomial](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=35#L34)

### L37 PolyRep.HasLeadingTerm.prod

Induct over the finite set of factors. The empty product has exponent bound zero and coefficient $1$. Adding a factor uses L30, so the exponent bounds add and their coefficients multiply. [Lean source · Iterating the product rule for upper terms](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=38#L37)

### L40 PolyRep.HasLeadingTerm.sum

Let $j$ be the specified summand with exponent bound $\delta_j$, with all other summands having strictly smaller bounds. The sum has no higher exponent, and only the specified summand can contribute at $\delta_j$. If it is absent from the index set, the hypothesis gives a zero specified coefficient, which agrees with the sum. [Lean source · Taking the coefficient at the specified exponent of the sum](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=43#L40)

### L49 PolyRep.rowExpansion

Split the variables into those in the selected row $x$ and those in the other rows. Constructing the polynomial ring in two stages gives an isomorphism with the polynomial ring in row $x$ over the ring of polynomials in the other rows. [Lean source · Reindexing variables by the selected row and its complement](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=50#L47)

### L54 PolyRep.interlacing

For a finitely supported column weight $\lambda$, an interlacing exponent is nonnegative and each $\gamma_i$ is at most the truncated difference $\lambda_i-\lambda_{i+1}$. Each coordinate is bounded and only finitely many coordinates can be nonzero, giving a finite set. [Lean source · Defining the finite interlacing set by coordinate intervals](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=54#L52)

### L58 PolyRep.columnWeight

A column of color $\tau$ and height $h$ contributes $1$ at each of $(\tau,0),\ldots,(\tau,h-1)$. Thus the weight at $(\tau,i)$ is the number of columns of color $\tau$ whose height exceeds $i$. [Lean source · Summing unit weights by color and height](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=58#L56)

### L61 PolyRep.ColouredTableau

For each column $j$, choose a sequence of row indices of length $h_j$. The chosen rows must all have the column's color $\tau_j$. [Lean source · Defining a tableau by its column choices](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=61#L60)

### L67 PolyRep.minorProduct

For column $j$, form the square matrix using its selected row sequence and the first $h_j$ columns of the variable matrix, and take its determinant. The tableau's minor product is the product of these determinants over all columns. [Lean source · Product of the minors attached to the columns](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=67#L65)

### L74 PolyRep.diagramWeight_eq_columnWeight

At each place $\tau$, take $\kappa_\tau(h)$ columns of height $h$. The count of L58 gives $\sum_{i<h<N_\tau}\kappa_\tau(h)$ at coordinate $(\tau,i)$, which is the diagram weight by definition. The weights agree coordinatewise. [Lean source · Counting by color, height, and column multiplicity](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=76#L72)

### L81 PolyRep.minorProduct_mem_nabla

The minor of a column picks up the product of the first $h$ diagonal entries of the triangular change in that color. The first $h$ columns after transformation involve only the original first $h$ columns, so determinant multiplicativity gives the factor. Taking the product over all tableau columns adds the weights coordinatewise. The total weight is the column weight in L58, so the product is semi-invariant of that weight. [Lean source · Combining the individual semi-invariants by weight addition](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=82#L78) · [Semi-invariance of a single minor](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l31-minor_mem_nabla)

### L87 PolyRep.exists_bordering

Let the added row be $x$, let the weight of its color be $\lambda$, and fix an interlacing exponent $\gamma$. By L58 the number of columns of that color of height $i+1$ is $\lambda_i-\lambda_{i+1}$. Choose $\gamma_i$ of these columns and shorten each by one. Choices at different heights are disjoint. Shortening a column removes its last weight coordinate, so the new column weight is the original weight minus $\gamma$ in color $c(x)$. [Lean source · Selecting columns by height and computing the weight difference](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=99#L84)

Take a filling of the shortened columns that avoids $x$. Append $x$ at the end of each shortened column, restore its original height, and expand its determinant along the last row. If the shortened height is $i$, the expansion only involves $X_0,\ldots,X_i$. The coefficient of the largest allowed term $X_i$ is the shortened minor, since deleting the last row and column gives a positive sign. The unchanged columns contain no variables from $x$. By L37 the product has exponent at most $\gamma$ in the new row variables, with coefficient at that exponent equal to the original tableau's minor product, including the case where this coefficient vanishes. The weight monomial picks up the factor $y_x^{|\gamma|}$ because $\sum_i\gamma_i$ entries from the new row were added. [Lean source · Expanding along the new row and multiplying the upper terms](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=104#L98)

[Lean source](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=104#L87)

### L106 PolyRep.alternant_succ

Take $N+1$ variables and a finitely supported nonincreasing weight $\lambda$. If $\lambda(N+1)>0$, the original alternant vanishes by definition. For every allowed $\gamma$, the bound $\lambda(N)-\gamma_N\ge\lambda(N+1)>0$ makes the alternants after deletion vanish too. Now suppose $\lambda(N+1)=0$.

Write $z=x_i$ for the variable of the row to be deleted. The column exponents of the determinant are $\alpha_j=\lambda(N-j)+j$ for $0\le j\le N$. Starting with the last column and working backward, subtract $z^{\alpha_j-\alpha_{j-1}}$ times original column $j-1$ from column $j$. These operations preserve the determinant. Row $i$ then has only its first-column entry $z^{\lambda(N)}$. In a remaining row $x_a$, the new entry in column $j$ is

$$
x_a^{\alpha_j}-z^{\alpha_j-\alpha_{j-1}}x_a^{\alpha_{j-1}}
=(x_a-z)\sum_{\beta=\alpha_{j-1}}^{\alpha_j-1}
x_a^\beta z^{\alpha_j-1-\beta}.
$$

Expanding along row $i$ gives the sign $(-1)^i$. Factor $x_a-z$ out of each remaining row, then expand the finite sums by multilinearity in the columns. In each column put $\beta_j=\alpha_j-1-\gamma_{N-j}$. The range of exponents becomes exactly $0\le\gamma_{N-j}\le\lambda(N-j)-\lambda(N-j+1)$. For the alternant after row deletion to have a nonzero term, we must take $\gamma_N=\lambda(N)$, and all higher coordinates are zero. The selected determinant is then the alternant for $\lambda-\gamma$, and the total exponent of $z$ is $\lambda(N)+\sum_{j=1}^N\gamma_{N-j}=|\gamma|$. This proves

$$
a_\lambda(x)=(-1)^i\prod_{a\ne i}(x_a-z)
\sum_{\gamma\text{ interlaced with }\lambda} z^{|\gamma|}
a_{\lambda-\gamma}(x_{\widehat i}).
$$

[Lean source · Adjacent-column differences, geometric sums, and reindexing the exponents](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=118#L106)
