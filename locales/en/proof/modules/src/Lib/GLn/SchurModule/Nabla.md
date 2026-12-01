# Borel semi-invariants and the Fischer pairing

Group the rows of the variable matrix by color. Each block is multiplied independently on the right by an upper triangular matrix. The diagonal weights of the blocks give the transformation factor for a semi-invariant polynomial. The Fischer pairing treats polynomials as constant-coefficient differential operators, making it possible to compare row substitution with its transpose.

### L22 mem_nabla

Write $b_\tau$ for the generic upper triangular matrix of each color. Semi-invariance is the universal polynomial identity

$$
f(Yb)=\left(\prod_{\tau,i}(b_\tau)_{ii}^{l_{\tau,i}}\right)f(Y).
$$

A universal identity implies the identity for all evaluations by substituting the matrix and triangular variables in any commutative $R$-algebra. Conversely, taking the universal polynomial ring and its variables as the algebra and the evaluation recovers the defining identity. [Lean source · The universal identity and specialization to an arbitrary algebra](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=24#L19)

### L26 Graded multiplication on the semi-invariant modules

The constant $1$ has weight zero. If $f$ and $g$ have weights $l,l'$ respectively, the two diagonal characters multiply under the transformation of $fg$, so their exponents add. Thus $fg$ has weight $l+l'$, giving the weight grading on multiplication. [Lean source · Checking the unit and product by the evaluation criterion](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=27#L26)

### L31 minor_mem_nabla

Suppose the $h$ rows selected by $I$ all have color $\tau$. After an upper triangular transformation the first $h$ columns depend only on the original first $h$ columns. Thus the minor's matrix is multiplied on the right by the leading $h$-dimensional triangular block of $b_\tau$. Taking determinants gives the product of the block's diagonal entries. The weight is $1$ on the first $h$ indices of color $\tau$ and zero elsewhere. [Lean source · Applying determinant multiplicativity to the leading triangular block](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=35#L29)

### L38 rowSubst_mem_nabla

Row substitution multiplies each color block on the left by $Z_\tau$. It commutes with right multiplication by the upper triangular matrix of the same color because $Z_\tau(Y_\tau b_\tau)=(Z_\tau Y_\tau)b_\tau$. Substituting this in the semi-invariance identity for $f$ gives the same diagonal weight. Hence row substitution preserves the semi-invariant weight. [Lean source · Commuting row substitution with triangular column transformation](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=39#L37)

### L41 rowSubst_rowSubst

First write $f$ as $f(Z'Y)$. Then substitute $Y=ZY_0$ to get $f((Z'Z)Y_0)$. Composition of substitutions is therefore substitution by the matrix product at each place. [Lean source · Expanding substitution composition and interchanging finite matrix sums](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=42#L41)

### L44 rowSubst_one

Substitution by the identity matrix fixes every matrix variable and thus every polynomial. [Lean source · The identity matrix gives the identity substitution](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L44)

### L46 fockPairing_comm

For $p=\sum_\alpha p_\alpha X^\alpha$ and $q=\sum_\alpha q_\alpha X^\alpha$, the Fischer pairing is $\sum_\alpha\alpha!\,p_\alpha q_\alpha$, where $\alpha!$ is the product of the factorials of its coordinates. The coefficient ring is commutative, so every term permits interchange of $p_\alpha,q_\alpha$ and the pairing is symmetric. [Lean source · Comparing the two orders of the monomial coefficient sum](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=47#L46)

### L49 map_jet

Taking the jet of a formal series $F$ against $p$ gives the sum of $\alpha!\,p_\alpha F_\alpha$ over the finitely many exponents appearing in $p$. A ring homomorphism preserves finite sums, coefficient products, and integer factorials. Mapping the jet thus agrees with taking the jet after mapping $p,F$. [Lean source · Change of coefficients on sums and monomials](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L49)

### L51 map_fockPairing

View $q$ as a formal power series. The Fischer pairing is its jet against $p$. This inclusion commutes with changing coefficients, so L49 applies directly. [Lean source · Reducing change of coefficients for the pairing to that for the jet](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L51)

### L56 fockPairing_rowSubst

Write the pairing as $\langle p,q\rangle=p(\partial)q(0)$. Row substitution by $Z$ replaces each row variable of $p$ by the corresponding linear combination of variables. On the differential-operator side it replaces the corresponding partial derivative by that same linear combination of partial derivatives.

For $q(Z^{\mathsf T}Y)$, the formal chain rule for $Y_i$ gives

$$
\partial_{Y_i}q(Z^{\mathsf T}Y)
=\sum_a Z_{ia}\,(\partial_a q)(Z^{\mathsf T}Y),
$$

Apply this identity in each color and column separately. Repeat it for each factor of each monomial of $p$, extend by linearity, and evaluate at zero. The substitution sends zero to zero, so

$$
\langle p(ZY),q(Y)\rangle
=\langle p(Y),q(Z^{\mathsf T}Y)\rangle.
$$

[Lean source · The formal chain rule and polynomial induction](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=61#L53)

### L67 fockPairing_star_self_pos

Each summand of $\langle\bar p,p\rangle$ is $\alpha!\,\overline{p_\alpha}p_\alpha$. In a star-ordered ring these terms are nonnegative, and in a domain the product of a nonzero coefficient and its conjugate is strictly positive. Positive integer factorials are positive in this ordered coefficient ring. A nonzero polynomial has at least one nonzero coefficient, so the whole finite sum is strictly positive. [Lean source · Expanding the Fischer sum and applying positivity at a nonzero coefficient](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=71#L65)

### L75 diagramWeight_apply

The entry of the diagram weight at $(\tau,i)$ counts the columns at place $\tau$ of heights $h$ with $i<h<N_\tau$. Each contributes $1$, giving $\sum_{i<h<N_\tau}\kappa_\tau(h)$. [Lean source · Summing the contributions at a specified weight coordinate](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=76#L73)

### L80 diagramWeight_add

Combine the column multiplicities $\kappa,\kappa'$ into $\kappa+\kappa'$. The sum at each coordinate distributes over addition, giving the sum of the diagram weights. [Lean source · Interchanging addition of multiplicities and the weight sum](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=81#L78)

### L83 map_nablaBasis

Each basis element is a finite product of generic minors. A ring homomorphism on coefficients preserves the variables and the integer signs, sums, and products in the determinants. Hence mapping a basis element gives the element for the same tableau over the target ring. [Lean source · Mapping the coefficients of a product of standard minors](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L83)

### L85 map_highestPoly

The highest-weight polynomial is a product of powers of the specified principal minors. Map each determinant and the products and powers, keeping the same column heights and exponents. The result is the highest-weight polynomial over the target ring. [Lean source · Mapping powers of principal minors along the coefficient homomorphism](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L85)

### L87 map_detPow

The full-block determinant powers are universal polynomials with integer coefficients. Applying the ring homomorphism still gives the product determined by the same block variables and exponents. [Lean source · Mapping full-block determinants and their powers](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L87)

### L89 detPow_zero

When all exponents are zero, each determinant factor is raised to the zeroth power, giving $1$. Thus the whole product is $1$. [Lean source · Reducing each zero-power factor to the unit](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L89)
