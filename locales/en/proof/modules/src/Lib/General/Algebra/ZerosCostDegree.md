# Jet pairings and Weyl lattices

### L24 borelMul

For entry $(a,j)$ take the color $c(a)$ of row $a$. Multiply the coefficient in position $i$ of that row by entry $(i,j)$ of the corresponding upper triangular matrix, and sum over $0\le i\le j$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L24)

### L28 diagramWeight

Each column of color $\tau$ and height $h<N_\tau$ contributes one to each of the first $h$ positions, for a total of $\kappa_\tau(h)$ columns of that color and height. Summing these finitely supported functions gives $\sum_{i<h<N_\tau}\kappa_\tau(h)$ at $(\tau,i)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L28)

### L33 MatrixPoly

Take the multivariate polynomial ring over $R$ with variables indexed by pairs $(a,i)$ of a row $a$ and a natural-number column $i$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L33)

### L37 Tableau

For each height $h<N$ and number $j<k(h)$, specify a function from $\mathrm{Fin}(h)$ to the row set. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L37)

### L43 jet

For the monomial $X^\alpha$ prescribe the functional $F\mapsto(\prod_i\alpha_i!) [X^\alpha]F$. Extend linearly on the monomial basis to obtain a bilinear pairing of polynomials with formal power series. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=44#L43)

### L48 fockPairing

Embed the second polynomial into the power series ring and apply jet to obtain the Fischer pairing of two polynomials. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=49#L48)

### L53 minor

Use the rows of the tuple $I$ and the first $h$ columns to form a square matrix. Take its determinant in the polynomial ring. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L53)

### L57 nabla

One side substitutes the universal upper triangular matrix into $f$. The other evaluates the original variables and multiplies by the diagonal character of weight $l$. Both sides are $R$-linear and their equalizer is the submodule in question. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=58#L57)

### L62 tableauPoly

For each height and column index use $e$ to turn the entries of the column into rows, form the corresponding minor, and multiply the minors over all columns. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L62)

### L66 PolyRep.alternant

If $l(N)=0$, take the determinant of $(x_i^{l(N-1-j)+j})_{i,j}$. Otherwise the value is zero by definition. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=67#L66)

### L72 IsStdTableauSet

Require the products of minors for the chosen tableaux to be linearly independent over any commutative coefficient ring and to span all minor products. Also require that for any row enumeration the sum of their weight monomials times the zero-weight alternant equal the alternant of weight $l(j)=\sum_{j<h<N}k(h)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=76#L72)

### L80 StdTableau

Take the finite set specified by the choice in IsStdTableauSet. Its subtype of members is a finite type. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L80)

### L83 Typeclass instance L83

Send $n$ to the constant family with value $n$ at every $\tau$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L83)

### L86 rankAt

The function rankAt takes the cardinality of the finite row type $n_\tau$ at $\tau$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L86)

### L90 PolyRep.rowPos

Use equivFin to identify the finite row set at $\tau$ with the standard finite index set of its cardinality. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L90)

### L94 WeylIndexFam

At each $\tau$ take standard tableaux with row type $n_\tau$, height bound $\mathrm{rankAt}(n,\tau)$, and column counts $\kappa_\tau$. Form the dependent product over $\tau$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L94)

### L98 WeylIndex

In WeylIndexFam take the same finite row type $n$ at every place. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L98)

### L102 nablaFam

Use the dependent sum of rows $(\tau,a)$ with color $\tau$. Use the diagramWeight of the ranks and column counts as weight in nabla. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L102)

### L106 nablaBasis

For the standard tableau at $\tau$, embed its rows in block $\tau$ of the full row set and apply tableauPoly. Multiply over all $\tau$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L106)

### L110 highestPoly

At each place every column of height $h<N_\tau$ takes the first $h$ rows. Thus tableauPoly gives the corresponding leading minor to the power $\kappa_\tau(h)$. Multiply over places. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=111#L110)

### L115 detPow

At each place enumerate all rows by the inverse of equivFin, take the square minor to the power $e_\tau$, and multiply over the places. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L115)

### L119 PolyRep.genericMatrixAt

Use variable $X_{(\tau,a,b)}$ at entry $(a,b)$ of the matrix for $\tau$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L119)

### L123 hookNumber

Over the integers form highestPoly from the leading minors and pair it with itself by the Fischer pairing. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L123)

### L127 schurDetExp

If the new rank at $\tau$ exceeds the old rank, take the value of $\kappa_\tau$ at the old rank. Otherwise take zero. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L127)

### L130 FitsRanks

At each place require the old rank to be at most the new rank and require zero columns of every height strictly between the two ranks. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=131#L130)

### L137 rowSubst

Send the variable in row $b$ and column $i$ of the new block to $\sum_a z_\tau(b,a)X_{(\tau,a),i}$. By the polynomial algebra universal property this defines an $R$-algebra map. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=138#L137)

### L142 permArray

At $(\tau,a,i)$ use $1$ if $e_\tau(a)=i$ and $0$ otherwise. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L142)

### L145 Typeclass instance L145

At each place take the enumeration index of the row and then its value as a natural number. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L145)

### L149 PolyRep.nablaCombination

Take finite linear combinations of the nablaBasis family. The coefficient vector $\xi$ maps to $\sum_i\xi_i b_i$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L149)

### L153 PolyRep.evalMat

Assign the variable $(\tau,a,b)$ to matrix entry $z_\tau(a,b)$ and extend to the polynomial ring by eval. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L153)

### L156 PolyRep.genericMatrixAt_map_evalMat

On each entry, evalMat sends the variable $X_{(\tau,a,b)}$ of genericMatrixAt to $z_\tau(a,b)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=157#L156)

### L159 jet_eq_sum

Expand $f$ in monomials over its support. The basis formula for jet makes the term of exponent $\alpha$ contribute $f_\alpha(\prod_i\alpha_i!)F_\alpha$ against $F$. Add these contributions. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=160#L159)

### L162 jet_monomial

By the monomial definition of jet and linearity in its first variable, multiply the pairing of $X^\alpha$ by $a$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L162)

### L164 jet_mul_X

Expand $f$ in monomials. For $X^\alpha$, the left side multiplies the $\alpha+e_i$ coefficient of $F$ by $(\alpha+e_i)!$. The $\alpha$ coefficient of the derivative on the right is $(\alpha_i+1)F_{\alpha+e_i}$, and its factor is $\alpha!$. By $(\alpha+e_i)!=(\alpha_i+1)\alpha!$ the contributions agree. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=165#L164)

### L169 fockPairing_monomial

Embed $g$ as a power series, preserving its coefficients. Use jet_monomial and commute the factors. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=170#L169)

### L172 fockPairing_C

The constant $C(a)$ is the monomial of exponent zero, with factorial product $1$. Its pairing is $a$ times the constant term of $g$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L172)

### L174 fockPairing_mul_X

Apply jet_mul_X after the natural embedding of polynomials into power series. By MvPowerSeries.pderiv_coe, the derivative comes from the derivative of the polynomial. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=175#L174)

### L179 schur

For each new standard tableau $i$, apply the row substitution $z$ to its minor product. Use invFun to choose candidate coordinates under the linear combination map for the old minor products multiplied by detPow. These give row $i$. The later image assertion guarantees reconstruction from these coordinates. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=180#L179)

### L184 tableauWeight

For each height and column index count entries of the tableau at $\tau$ equal to row $a$, then sum the counts. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L184)

### L190 weylKernel

In highestPoly make blockwise row substitutions using the first columns of $y$. By rowSubst this evaluates the polynomial at $y^{\mathsf T}x$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L190)

### L194 weylGram

For the universal Weyl kernel use the chosen inverse of nablaCombination to take coefficients in the first variables. Take the second coordinates of these coefficients by its inverse over the integers and assemble the matrix. In both cases the coordinate identities rely on membership in the image of the linear combination map. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=195#L194)

### L199 toPoly

Map each entry of the integer Gram matrix into $R$. Multiply the coordinate vector on the left by the resulting matrix, then recover the polynomial by nablaCombination. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L199)

### L203 weylEval

Take the product of minors for standard tableau $i$ and evaluate it at the array $y$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L203)

### L207 linSubst

Send variable $b$ to $\sum_t z_{tb}X_t$ and extend by the polynomial algebra universal property. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L207)

### L209 fockPairing_linSubst

Write $S_z$ for the linear substitution. Induction on the polynomial using the product rule and the linear substitution on variables gives $\partial_i S_z(g)=\sum_b z_{ib}S_z(\partial_b g)$, where $i$ indexes the output variable and $b$ the input. Induct on the first argument of the pairing. Constants follow from preservation of constant terms and sums from linearity. For $fX_i$, fockPairing_mul_X moves $X_i$ to a derivative on $S_z(g)$. The chain rule just proved and the induction hypothesis give $\sum_b z_{ib}\langle S_{z^{\mathsf T}}(f),\partial_b g\rangle$. Use fockPairing_mul_X to move the derivatives back. This gives $S_{z^{\mathsf T}}(f)\sum_b z_{ib}X_b=S_{z^{\mathsf T}}(fX_i)$ in the first argument. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=212#L209)

### L218 weylGramOver

Map each entry of the integer matrix weylGram to $R$ by the integer structure map. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L218)

### L220 Monomials

For finite variables $\sigma$ and natural number $a$, take finitely supported nonnegative exponent families whose sum is $a$. This is `Monomials σ a`, encoding monomials of total degree $a$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L220)

### L222 linSubst_eq_bind₁

Unfold the matrix's toMvPolynomial. Transpose means coefficient $t$ of substitution $b$ is $A_{tb}$. Since this agrees with linSubst on the generators, the algebra maps agree. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=223#L222)

### L227 linSubst_one

By linSubst_eq_bind₁ the identity matrix substitutes each variable by itself, so it fixes $f$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L227)

### L229 linSubst_mul

Use linSubst_eq_bind₁ and bind₁_bind₁. For $X_b$ the coefficient of $X_t$ under the composite is $\sum_i A_{ti}B_{ib}$, which equals $(AB)_{tb}$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=230#L229)

### L232 map_linSubst

Apply the coefficient map to the substitution. By map_bind₁ it passes through the substitution while keeping variables fixed and applying $\psi$ to coefficients of the linear forms. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=233#L232)

### L237 Monomials.degree_eq

The subtype Monomials consists of finitely supported exponent vectors of total degree $a$, expressed by requiring the exponents to sum to $a$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L237)

### L239 Monomials.isHomogeneous_linSubst

The original monomial is homogeneous of degree $a$. By linSubst_eq_bind₁ every variable is replaced by a homogeneous linear form, so IsHomogeneous.aeval preserves the degree. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=241#L239)

### L243 sum_monomials_eq_of_isHomogeneous

Compare coefficients at each exponent. At total degree $a$ the unique indexed summand gives the coefficient of $f$. At every other degree the sum contributes zero and homogeneity makes the coefficient of $f$ zero. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=245#L243)

### L249 symPowMatrix

For column $\alpha$ take the coefficients of linSubst applied to $X^\alpha$ in the degree-$a$ monomial basis. The identity matrix acts as identity by linSubst_one. For a product, apply linSubst_mul and expand the intermediate polynomial by sum_monomials_eq_of_isHomogeneous. Linearity makes the resulting coefficients those of the matrix product, giving a monoid homomorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=252#L249)

### L256 exponentOf

At $(b,s)$ take $\beta_s(b)$. The finite index set makes the function finitely supported. If two resulting functions agree, fix $s$ and compare each $b$ to recover $\beta_s$. This proves injectivity. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=257#L256)

### L261 polyOfCoeffs

For each $\beta$ read its coordinate in $F$, multiply by its monomial from exponentOf, and sum these linear maps. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L261)

### L263 symPowMatrix_map

Apply map_linSubst on each entry, with monomial coefficient $1$ preserved. Extracting a coefficient commutes with the coefficient map, giving entrywise base change for the matrix. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=264#L263)

### L271 exists_le_cost_of_vanishing

Write $c(\alpha)=\sum_u\alpha_u/\kappa_u$. Take $g_u$ from the hypothesis and set $h_u=X_u^{\kappa_u}-g_u$. Let $\mathfrak m_t$ be the ideal of the point $z_t$, so $h_u\in\mathfrak m_t$. Take the exponent set $\Gamma$ for $|\gamma|<d$, and let $J(f)$ collect for each $t$ the coefficients of $f(X+z_t)$ on $\Gamma$. Translation carries $\mathfrak m_t^d$ to the $d$-th power of the origin ideal. Members therefore have all the specified coefficients zero. Maximal ideals of distinct points are comaximal, as are their $d$-th powers. Given any prescribed coefficients, form the polynomial of degree below $d$ at each point, translate back, and combine by the Chinese remainder theorem. Thus $J$ is surjective.

Let $b_{\alpha,\gamma}=X^\alpha\prod_u h_u^{\gamma_u}$. If $\alpha_u\ge\kappa_u$ for some coordinate, write $\alpha=\beta+\kappa_u e_u$. Then
$$
b_{\alpha,\gamma}=b_{\beta,\gamma+e_u}+g_u b_{\beta,\gamma}.
$$
The first term has $c(\beta)+|\gamma+e_u|$ equal to the old $c(\alpha)+|\gamma|$. In each monomial from the second term the sum strictly decreases, because every exponent of $g_u$ has cost below $1$. In both kinds of terms the cost of the first exponent strictly decreases. The costs are nonnegative rationals of bounded denominator, so induction on that cost terminates. At the end all $\alpha_u<\kappa_u$. If $|\gamma|\ge d$, the term lies in every $\mathfrak m_t^d$ and $J$ kills it. Thus the target of $J$ is spanned by images of $b_{\alpha,\gamma}$ with $\alpha_u<\kappa_u,\ |\gamma|<d$. The number $(\prod_u\kappa_u)|\Gamma|$ is at most the target dimension $|S||\Gamma|$, so the spanning family is independent.

Suppose all exponents of $f$ have cost below $d$. Reduce its monomials starting at $\gamma=0$. Because $c(\alpha)+|\gamma|<d$ persists, the terminal terms satisfy $|\gamma|<d$. Thus $f$ itself is in the span of the displayed family. The hypothesis gives $J(f)=0$ and independence of the images implies $f=0$, a contradiction. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=313#L271)
