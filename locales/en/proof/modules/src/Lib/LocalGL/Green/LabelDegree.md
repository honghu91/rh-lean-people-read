# Induction on irreducible factors and a lower bound for Green character degrees

### L18 IsLabel.induction_irreducible_mul

Use strong induction on the degree of the label polynomial. The monic polynomial of degree zero is $1$. In positive degree choose a monic irreducible factor $P$ and write $c=P c_0$. Squarefreeness and the nonzero constant term pass to both factors, and $c_0$ is monic of strictly smaller degree. The extension field is algebraically closed, so choose a root $\xi$ of $P$. Apply the induction hypothesis to $c_0$, then use the given multiplication step for an irreducible factor equipped with a root to obtain the property for $c$. [Lean source · proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=25#L17)

### L27 IsLabel.map

The coefficient map along the field extension preserves monicity, degree, and the nonzero constant term. The base field is finite, hence perfect, so squarefree polynomials are separable. Separability persists under any field extension, so the image remains squarefree and is a label of the same degree. [Lean source · proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=28#L27)

### L35 labelChar_degree_bounds

Write $q=|k|$, let $r$ be the degree of the label, and write $c=\prod_P P$ with $d_P=\deg P$. For one irreducible factor put $d=d_P$. At the identity in rank $d$, the multiplicative character has value $1$ on the sole root $1$ of the minimal polynomial of the identity scalar. Thus the Green cuspidal function is $-N'(1)$ there, with $N(X)=\prod_{j=0}^{d-1}(X-q^j)$. Multiplying by the defining sign $(-1)^d$ gives $\tau_P(1)=\prod_{j=1}^{d-1}(q^j-1)$. [Formula for the cuspidal function at a scalar](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean#l28-moebius_and_greencuspidal_lsmul)

At the identity, every subspace of dimension $d$ contributes to the Hall product. In rank $n$ the number of $d$-dimensional subspaces is $\prod_{j=1}^n(q^j-1)/(\prod_{j=1}^d(q^j-1)\prod_{j=1}^{n-d}(q^j-1))$. Count ordered independent $d$-tuples and divide by the number of ordered bases of each such subspace. Combining this count with the formula for one factor and adjoining factors by L18 gives

$$
\Xi_c(1)
=\frac{\prod_{j=1}^r(q^j-1)}{B},
\qquad
B=\prod_P(q^{d_P}-1)\le q^r.
$$

The Lean argument pairs with a class function supported at the identity. Each adjoining step produces the same factor $q^{d_P}-1$, and the pairing recovers the value at the identity. The displayed formula gives a nonnegative real character degree. [Lean source · factor induction and evaluation at the identity](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=55#L35)

Substitute $|\mathrm{GL}_r(k)|=q^{r(r-1)/2}\prod_{j=1}^r(q^j-1)$ and use $B\le q^r$ to obtain

$$
\frac{|\Xi_c(1)|^2}{|\mathrm{GL}_r(k)|}
\ge q^{-r}\prod_{j=1}^r(1-q^{-j})
\ge q^{-r}(1-r/q).
$$

For the final inequality, bound each factor below by $1-1/q$ and use Bernoulli's inequality. If $r=0$, the empty product is $1$ and the same formula holds. [Lean source · final lower bound](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=57#L53)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=57#L35)
