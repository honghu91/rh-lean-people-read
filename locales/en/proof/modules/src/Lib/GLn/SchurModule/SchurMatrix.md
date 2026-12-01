# The standard Schur basis, rectangular substitutions, and the Weyl character formula

At each place $\tau$, the multiplicity $\kappa_\tau(h)$ specifies the number of tableau columns of height $h$. Each tableau gives a product of minors. Products from standard tableaux give a basis for all the places together. Row substitution by $Z$ can be expanded in this basis, and the coefficients define the Schur matrix. For a rectangular substitution the full determinant at the source rank also enters the expansion.

The chosen basis at a single place comes from induction on the leading exponent. The same tableaux work over every coefficient ring. [Construction of the universal minor basis by adding rows](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean#l20-polyrepexists_minorproduct_basis)

## The standard basis and expansions with a determinant factor

### L25 prod_tableauPoly_mem_nabla

Combine the tableaux at all places into a single family of columns colored by place. The product of the tableau polynomials is the minor product of this family. At a given color and height index $p$, the column weight counts the columns of that color whose height exceeds $p$, which is the diagram weight. Semi-invariance of minor products puts this product in the semi-invariant module of the diagram weight. [Semi-invariance of minor products](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l81-polyrepminorproduct_mem_nabla) · [Lean source · Identifying the tableau product with the minor product of diagram weight](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=27#L24)

### L29 isStdTableauSet_epsilon

Apply the universal minor-product basis theorem to the columns at one place and take the finite family of tableaux it supplies. Over the integers two indices giving the same tableau would give the same basis element, contradicting linear independence. Thus the tableaux themselves can serve as indices. The theorem gives linear independence and spanning over every commutative ring, and gives the alternant identity for the sum of the tableau weight monomials at one place. This supplies a finite set satisfying the standard tableau conditions, so a choice of such a set has the required properties. [Lean source · Obtaining the chosen standard tableaux from the universal basis](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=36#L29) · [Universal minor-product basis theorem](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean#l20-polyrepexists_minorproduct_basis)

### L42 linearIndependent_nablaBasis

Induct on the number of places. With no places the basis consists of $1$. Otherwise choose a place $\tau$ and regard the variables at the other places as belonging to the coefficient ring. Group a linear relation by the standard tableau at $\tau$. The single-place tableau polynomials are linearly independent over every commutative coefficient ring, so the polynomial coefficient from the other places in each group is zero. By induction the original coefficients in each group are zero. This proves independence of the products over all places. [Lean source · Splitting off the variables at one place in the induction](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=48#L38)

### L50 isRegular_detPow

Substitute $X\mapsto P-X$, where $P$ is the permutation array of the fixed numbering. This substitution is an involution and hence injective. Embed the resulting polynomial ring in the formal power series ring. The full determinant at each place now has unit constant coefficient, so the product of their powers is a unit in the series ring. Multiplication by that product is injective. Pulling back through the injective map proves the regularity of the original product of determinant powers. [Lean source · Translating to the permutation array and using the unit constant coefficient](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=53#L50)

### L56 PolyRep.rowSubst_minor

Take a minor of height equal to the source rank, with row indices given by $I$. After substitution, its matrix is the square block on the $I$ rows of $Z$ times the full square block of the source variables. Its determinant is the determinant of the first block times the full source minor. [Lean source · Factoring a full-height minor as a product of two determinants](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=58#L55)

### L60 rowSubst_detPow

Apply L56 to the full variable determinant at each place. Substitution by $g_\tau$ inserts the factor $\det(g_\tau)$. Raising to $e_\tau$ at each place and multiplying gives the overall factor $\prod_\tau\det(g_\tau)^{e_\tau}$. [Lean source · Full-height substitution on each determinant power](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=61#L60)

### L66 nabla_le_span_nablaBasis_mul_detPow

At each place add $e_\tau$ columns of height equal to the source rank. They increase the weight by $e_\tau$ at each source column index of that place. The universal minor-product basis theorem for the augmented columns puts every semi-invariant of the augmented weight in the span of those minor products.

Split each augmented product into its original columns and its added columns. By L56 with the identity substitution, an added full-height minor is a scalar multiple of the full source determinant. Expand the product for the original columns at each place in the standard basis of L29. Multiplying back the full determinant powers gives the span of the products $b_j\prod_\tau\det(y_\tau)^{e_\tau}$. [Lean source · Adding full-height columns and factoring their minors](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=76#L63)

### L78 PolyRep.nablaCombination_injective

The finite basis family is linearly independent by L42. If two coefficient families give the same linear combination, subtracting the relations makes every coefficient difference zero. Thus the linear-combination map is injective. [Lean source · Injectivity of the coordinate map from linear independence](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=79#L78)

### L84 span_nablaBasis

By L25 the basis elements belong to the semi-invariant module of diagram weight. Conversely, take all extra exponents $e_\tau=0$ in L66 to put every semi-invariant in the span of those elements. [Lean source · Combining semi-invariance and spanning in the absence of extra columns](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=86#L81)

### L88 sum_coords_nablaBasis

If $f$ is in the semi-invariant module, L84 places it in the image of the basis coordinate map. Take the chosen preimage of $f$ under that map and form its linear combination in the basis to recover $f$. [Lean source · Recovering the polynomial from its chosen preimage](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=89#L88)

### L93 PolyRep.linearIndependent_nablaBasis_mul_detPow

Multiplication by the fixed product of determinant powers is linear and injective by L50. The image of the linearly independent family from L42 is thus linearly independent. [Lean source · Preserving independence under multiplication by a regular polynomial](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=94#L91)

### L98 PolyRep.coord_mem_of_coeff_mem

Suppose $f=\sum_j x_j b_jD$, with common determinant-power factor $D$, and that every polynomial coefficient of $f$ lies in the additive subgroup $A$ of $R$. Use $R/A$ as an additive group, and embed it as the second summand of the square-zero extension $\mathbb Z\oplus(R/A)$ with multiplication $(u,a)(v,b)=(uv,ub+va)$.

Every $b_jD$ has coefficients from a universal integer polynomial. Thus using $(0,[x_j])$ as combination coefficients gives result coefficients $(0,[f_\alpha])=0$. L93 still applies over this commutative ring. Hence all the coefficients $(0,[x_j])$ are zero, giving $x_j\in A$ for each index. [Lean source · Testing whether the coordinates vanish in the additive quotient via a square-zero extension](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=104#L96)

### L107 FitsRanks.refl

With equal source and target ranks the rank inequality holds and the open interval between the ranks is empty. The column-height condition holds automatically. [Lean source · The open interval between equal ranks is empty](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source#L107)

### L110 schurDetExp_self

The additional determinant exponent counts columns of source-rank height only when the source rank is strictly smaller than the target rank. For equal ranks the definition therefore gives zero at every place. [Lean source · The zero exponent in equal rank](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source#L110)

### L112 PolyRep.schur_eq_of_expansion

Suppose row by row that $M$ gives the expansion of each substituted basis element in the products $b_jD$. By L93 the coefficients in each row are unique. The Schur matrix chooses those expansion coefficients by definition, so it equals $M$. [Lean source · Uniqueness of each coefficient row with the determinant factor](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=115#L112)

## Diagonal matrices and the character

### L117 schur_diagonal_eq_prod

Diagonal substitution multiplies each occurrence of a row in a tableau by that row's diagonal entry. Each tableau polynomial is therefore multiplied by the product of all these entries with multiplicity. By L112 the Schur matrix is diagonal, with those products as its diagonal entries. [Lean source · Collecting the diagonal factors from the tableau positions](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=119#L117)

### L124 weyl_character

At place $\tau$, let the rank be $n_\tau$. Write the diagonal entries in the chosen order as $x_i$ and put $\lambda_\tau(p)=\sum_{p<h<n_\tau}\kappa_\tau(h)$. By L117 the trace of the Schur matrix is the sum of tableau weight monomials. The places are independent, so this sum factors as a product of the separate monomial sums.

The alternant identity from L29 multiplies the monomial sum of each place by the Vandermonde determinant to give

$$
\det\bigl(x_i^{\lambda_\tau(n_\tau-1-j)+j}\bigr)_{0\le i,j<n_\tau}.
$$

Multiply over the places to obtain the Weyl character formula. The identity retains the Vandermonde factor, so it can also be evaluated on repeated diagonal entries. [Lean source · Factoring the diagonal trace into tableau sums and applying the alternant identity](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=128#L121)

### L130 schur_one

When the matrices at all places are identities, row substitution fixes every basis element. The extra exponent is zero in equal rank, so the expansion in the original basis is the identity matrix. [Lean source · Uniqueness for the identity substitution](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=131#L130)

### L135 schur_diagonal

Group the diagonal factors of L117 by row. The number of occurrences of a given row is its tableau weight, which therefore becomes the exponent of that row's diagonal entry. [Lean source · Grouping the diagonal factors by their rows](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=136#L133)

## Composition and change of coefficients for rectangular substitutions

### L140 PolyRep.diagramWeight_eq_of_fitsRanks

Suppose there is no contributing column height strictly between the source rank $n_\tau$ and target rank $m_\tau$. At $p<n_\tau$, changing from the source diagram weight to the target weight can only add columns of height $n_\tau$. If $n_\tau<m_\tau$, they add $d_\tau=\kappa_\tau(n_\tau)$ on each source index. If the ranks are equal, $d_\tau=0$. At $p\ge n_\tau$ the target weight is zero. Hence the target weight is the source weight plus the full-height weight $d_\tau$ at each place. [Lean source · Splitting the column-height sums at the source rank](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=143#L140)

### L148 sum_schur_smul_nablaBasis

Substitute $Zy$ for the row variables of the target basis element $b'_i$. Row substitution preserves semi-invariance. By L140 its weight in the source variables is the source diagram weight plus the full-height weight $d_\tau$. L66 gives an expansion in the products $b_j(y)\prod_\tau\det(y_\tau)^{d_\tau}$, and L93 gives uniqueness of the coefficients. These coefficients form row $i$ of the Schur matrix. [Lean source · Expanding the substituted basis element with the full-height factor](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=151#L145)

### L155 schur_map

Map the coefficients in L148 along the ring homomorphism. The basis minors, determinant powers, and row substitutions are defined by integer-coefficient operations. The mapped expansion is therefore the corresponding expansion for the image of $Z$ in the target ring. By the uniqueness in L112, the image of $S_\kappa(Z)$ is $S_\kappa$ evaluated on the image of $Z$. [Lean source · Mapping coefficients and using uniqueness of the expansion](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=156#L153)

### L158 map_schur

Take the $(i,j)$ entry of both sides of L155. The matrix coefficient map is entrywise, giving the change-of-coefficients identity for that entry. [Lean source · Extracting the matching entry of the matrix identity](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=159#L158)

### L163 schur_mul_left

First perform the equal-rank substitution $g$ on the larger-rank basis, with coefficient matrix $S_\kappa(g)$ and no extra determinant factor. Then substitute $Z$ in each basis element. This supplies the coefficients $S_\kappa(Z)$ and the common source determinant factor. Combining coefficients gives $S_\kappa(g)S_\kappa(Z)$ for the composite substitution $gZ$. Uniqueness of expansion gives the left multiplication formula. [Lean source · Combining the equal-rank and rectangular basis expansions](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=164#L161)

### L168 schur_mul_right

In the rectangular expansion of $b'_i(Zy)$, substitute $gy$ for $y$. Equal-rank substitution in the source basis contributes $S_\kappa(g)$. By L60 the common determinant power gains a factor $\prod_\tau\det(g_\tau)^{d_\tau}$. Hence

$$
S_\kappa(Zg)
=\left(\prod_\tau\det(g_\tau)^{d_\tau}\right)S_\kappa(Z)S_\kappa(g).
$$

[Lean source · Applying source substitution to the basis polynomials and common determinant factor](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=170#L166)

### L174 schur_apply_eq_prod

The row substitution at each place uses only variables at that place. Expand in the standard basis at each place and multiply the expansions. Distributivity combines the local indices into families of tableaux for all the places. The coefficient for a pair of families is the product of the corresponding local coefficients. By uniqueness this is the entry of the Schur matrix for all places. [Lean source · Multiplying the single-place expansions in the independent variables](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=177#L172)

### L179 schur_smul

Scaling $Z_\tau$ by $t_\tau$ is left multiplication by the scalar matrix $t_\tau I$ at the target place. L163 and L117 give the resulting factor. Each target tableau at place $\tau$ has $\sum_{h<m_\tau}h\kappa_\tau(h)$ positions, so the scalar matrix acts by the same scalar on each basis element. Multiplying over the places gives the scaling factor for the whole Schur matrix. [Lean source · Left multiplication by scalar matrices and counting the positions](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=180#L179)
