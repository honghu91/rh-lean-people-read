# Coefficient bounds and lowest terms of power series

### L16 HasLargeSplit.mono

Use the given decomposition into $k$ exponents. The product is at least $r$, and $r'\le r$ therefore makes it at least $r'$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=17#L16)

### L19 HasLargeSplit.mul

Concatenate the exponent lists witnessing the decompositions of $D$ and $D'$. There are $k+k'$ exponents with sum $D+D'$, and their product of $N$-values is the product of the two original products. The first product is nonnegative because every $N$-value is nonnegative. Using first the lower bound on the second product and then the bound on the first product with $r'\ge0$ gives the new lower bound $rr'$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=22#L19)

### L26 IsCarriedBy

For each exponent $\alpha$, require a decomposition into $k$ exponents whose product of $N$-values is at least the norm of the coefficient of $H$ at $\alpha$. The choice of decomposition may depend on $\alpha$. [Decomposition of exponents and the product lower bound](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l78-haslargesplit) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source#L26)

### L28 IsCarriedBy.mul

Fix $\alpha$. The product coefficient is the sum of products of coefficients over $a+b=\alpha$. The index set is finite and contains $(0,\alpha)$. By the ultrametric inequality, some summand has norm at least the norm of the sum. Use the assumptions on $H$ and $H'$ to decompose the exponents $a,b$ of that summand, then concatenate using L19. Multiplicativity of the norm and L16 allow the resulting lower bound to be taken as the norm of the product coefficient. [Concatenating two exponent decompositions](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l19-haslargesplitmul) · [Lowering the required product bound](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l16-haslargesplitmono) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=31#L28)

### L37 exists_monomial_max_norm_coeff

There are finitely many exponents of total degree at most $|\alpha|$, including the zero exponent. Choose $e$ maximizing the norm of $[z^\alpha](f^e s)$ over this set. Each $g\in S$ comes from a series $H$ with coefficients in the valuation ring. Since each $f_i$ has zero constant term, terms of $H$ of total degree beyond $|\alpha|$ make no contribution to $[z^\alpha](gs)$. The lemma `truncTotal_subst_eq_truncTotal_truncTotal_subst` allows truncation to degree $|\alpha|$ before substitution, and `coeff_truncTotal_mul_truncTotal_eq_coeff_mul` preserves the target coefficient after multiplication by $s$. Expanding the finite truncation gives the target coefficient as a sum of $[z^\alpha](f^d s)$ multiplied by the coefficient of $H$ at $d$. The scalar coefficients have norm at most $1$, so the ultrametric inequality bounds the norm of the sum by the chosen maximum. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=46#L37)

### L50 IsLowestTerm

At every exponent $d$ of weight at most $w(m)$, require the coefficient of the series to agree with that of the monomial $cz^m$. Throughout this range the coefficients outside $m$ vanish, and the coefficient at $m$ is $c$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source#L50)

### L52 IsLowestTerm.mul

For an exponent $E$ with $w(E)\le w(D)+w(D')$, compare each decomposition $a+b=E$ in the coefficient convolution. If $w(a)\le w(D)$ and $w(b)\le w(D')$, replace both series coefficients by the corresponding monomial coefficients. If the first inequality fails, additivity of the weight gives $w(b)<w(D')$, so both coefficients of the second factor vanish. If the second inequality fails, both coefficients of the first factor vanish by the same argument. Thus the convolution equals the coefficient of the product of the monomials, which is the monomial $cdz^{D+D'}$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=55#L52)

### L64 coeff_subst_linearSeries

In `jet_subst_linearSeries` use the one-row matrix $(c_x)$ and the differential monomial of exponent $D$. The jet on the left is $[z^D]g(\sum_xc_xz_x)$ times $\prod_xD_x!$. Substitution by the transpose on the right sends the differential monomial to $(\prod_xc_x^{D_x})X^{|D|}$, whose jet is $(\prod_x c_x^{D_x})|D|!\,[t^{|D|}]g$. The factorials are nonzero in a field of characteristic zero. Divide by $\prod_xD_x!$ to get the coefficient formula. [The jet formula for linear substitution](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean#l40-jet_subst_linearseries) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=68#L64)

### L70 rescale_subst_linearSeries

Compare coefficients at each exponent $D$. Rescaling on the left contributes the factor $\prod_x a^{D_x}=a^{|D|}$. The coefficient of degree $|D|$ of the univariate series on the right acquires the same factor. L64 therefore gives equality of the coefficients. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=71#L70)
