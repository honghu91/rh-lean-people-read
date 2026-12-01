# The Gram matrix of the Weyl kernel and the Fischer pairing

Write $F_\kappa$ for the highest-weight product of principal minors and $b_i$ for the standard minor basis of the same weight. The kernel $K(X,Y)=F_\kappa(Y^{\mathsf T}X)$ is semi-invariant of that weight in both groups of variables. Its expansion in both bases defines the integer matrix $G_\kappa$. The matrix $G_\kappa$ intertwines row substitutions, and its product with the matrix of Fischer pairings is the hook number times the identity. [Adjoint row substitutions for the Fischer pairing](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l56-fockpairing_rowsubst)

## Evaluation vectors and semi-invariance in both variables

### L23 PolyRep.squarePart

At place $\tau$, use the row numbering $e_\tau$ to take the first $n_\tau$ columns of the array $Y$, reindexing the columns by the row index type. The resulting square matrix has entry $Y_{\tau,a,e_\tau(b)}$ at $(a,b)$. [Lean source · Extracting a square block using the row numbering](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=23#L21)

### L25 PolyRep.schur_squarePart_mulVec

Let $P$ be the permutation array for the numbering $e$, and let $M$ be the square block from L23. The product $MP$ agrees with $Y$ on the first $n_\tau$ columns. The tableau basis only uses these columns, so the two arrays have the same evaluation vector. The Schur determinant exponent is zero in equal rank, giving $S_\kappa(M)\operatorname{ev}_P=\operatorname{ev}_Y$. [Lean source · Schur evaluation on the square block and permutation array](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=27#L25)

### L32 PolyRep.ext_weylEval

Let $R$ be a domain and the target a free module. Suppose the linear maps $L,L'$ agree on the evaluation vectors for which $D(Y)\ne0$, where $D$ is the prescribed product of determinant powers and every coordinate of $Y$ is taken from the same infinite set. Then $D(Y)(L-L')\operatorname{ev}_Y$ vanishes on all arrays from that set.

Take any target coordinate using a free-module coordinate functional $\ell$. The resulting function is the polynomial

$$
\sum_i \ell\bigl((L-L')e_i\bigr)\,b_i(Y)D(Y).
$$

This polynomial vanishes on the coordinate product of the infinite set. It involves only finitely many variables. Applying the bound on the number of roots of a nonzero univariate polynomial over a domain one variable at a time shows that the polynomial is zero. The basis family multiplied by the common factor $D$ is linearly independent, so all $\ell((L-L')e_i)$ vanish. The coordinate functionals separate vectors, giving $L=L'$. [Linear independence with a common determinant factor](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l93-polyreplinearindependent_nablabasis_mul_detpow) · [Lean source · Polynomial evaluation and linear independence with the determinant factor](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=38#L29)

### L40 PolyRep.map_weylKernel

The Weyl kernel is the integer-coefficient highest-weight polynomial composed with linear substitution specified by $Y$. Changing coefficients commutes with both steps, so mapping the kernel gives the one constructed from the image of $Y$. [Lean source · Combining change of coefficients in the polynomial and in the substitution](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=41#L40)

### L43 PolyRep.rowSubst_highestPoly

In each principal minor of height $h$ of $F_\kappa$, perform row substitution by $Y^{\mathsf T}$. The new matrix has entry $\sum_aY_{\tau,a,s}X_{\tau,a,t}$ at $(s,t)$ with $s,t<h$. Take its determinant, raise it to the column multiplicity, and multiply over heights and places to obtain the full substitution. [Lean source · Expanding the colored row substitution inside each principal minor](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=45#L43)

### L49 PolyRep.weylKernel_symm

The size-$h$ square matrix in L43 is $Y_h^{\mathsf T}X_h$. Interchanging $X_h,Y_h$ transposes it, preserving its determinant. Comparing the factors at every height and place gives $K(X,Y)=K(Y,X)$ and the corresponding identity for exchanging the two groups of formal variables. [Lean source · Exchanging the variable groups using determinant invariance under transpose](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=50#L47)

### L52 PolyRep.weylKernel_borelMul

For fixed second variable, $K(X,Y)$ is semi-invariant in $X$ of the same weight as the highest-weight polynomial, since it comes from colored row substitution. By L49 the same transformation law holds in the second variable. Thus an upper triangular column change in $Y$ multiplies the kernel by the diagonal character attached to the diagram weight. [Lean source · Symmetry transfers semi-invariance to the second variable](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=55#L52)

### L59 PolyRep.eval_toPoly

The polynomial attached to $\xi$ is defined as $\sum_i(G_\kappa\xi)_i b_i$. Evaluating termwise at $Y$ and using $b_i(Y)=(\operatorname{ev}_Y)_i$ gives $\operatorname{ev}_Y^{\mathsf T}G_\kappa\xi$. [Lean source · Writing evaluation of the linear combination in matrix form](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=60#L57)

### L62 PolyRep.nablaCombination_weylGramOver_mulVec

Multiplying the coordinate vector by $G_\kappa$ and then taking the linear combination in the standard basis is the definition of the vector-to-polynomial map. [Lean source · Unfolding the vector-to-polynomial map](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=63#L62)

### L67 PolyRep.blockScalar

At each place take the block diagonal sum of $g_\tau$ and the one-dimensional scalar block $s_\tau$. Reindex it along the bijection to the enlarged row index type. [Lean source · One-dimensional block and reindexing](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=67#L65)

### L69 PolyRep.diagramWeight_eq_succ_add

The diagram weight at index $i$ sums over heights $i<h<N_\tau$. At index $i+1$ the only possible lost height is $h=i+1$, so the difference is the number of columns at that height. If $i+1\ge N_\tau$, the contribution is zero. [Lean source · Comparing the sums at neighboring indices](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=71#L69)

### L73 PolyRep.rowSubst_weylKernel_permArray

Let $P$ be the permutation array for the row numbering $e$, and suppose $g^{\mathsf T}$ is upper triangular when ordered by $e$. The substitution of $gX$ for $X$ gives

$$
K(gX,P)=F_\kappa(P^{\mathsf T}gX)=K(X,g^{\mathsf T}P).
$$

Write $g^{\mathsf T}P=P B$, where $B=P^{\mathsf T}g^{\mathsf T}P$ is upper triangular in standard column order on the square block. By L52 the right multiplication by $B$ contributes its diagonal character in the second variable. Returning to the original row enumeration gives the factor $\prod_{\tau,a}g_{\tau,aa}^{\lambda_\tau(e_\tau(a))}$. [Lean source · Replacing the action in the first variable by upper triangular multiplication in the second](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=80#L73)

### L85 PolyRep.rankAt_eq_succ

The bijection of row indices $n_\tau\sqcup\{\ast\}\simeq n'_\tau$ gives the extended finite set cardinality as the original cardinality plus $1$. [Lean source · Cardinalities of the two sides of the bijection](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=85#L84)

### L91 toPoly_weylEval

First use integer coefficients and two groups of formal variables to define $K(X,Y)$. Its semi-invariance in $X$ gives a standard basis expansion $\sum_i c_i(Y)b_i(X)$ in $X$. By L52, $K$ is also semi-invariant in $Y$, so each monomial coefficient with respect to $X$ belongs to the semi-invariant module in $Y$. The lemma on additive coefficient conditions under a change to the standard basis puts every $c_i(Y)$ in the same module. Expanding again in the standard basis in $Y$ gives

$$
K(X,Y)=\sum_{i,j} G_{\kappa,ij}\,b_i(X)b_j(Y).
$$

These integer coefficients form $G_\kappa$ by definition. Map the integers to any commutative ring and evaluate the second group of variables at $y$. The new coefficients are $(G_\kappa\operatorname{ev}_y)_i$. This is the polynomial attached to the evaluation vector. [Lean source · Two standard basis expansions followed by evaluation in one variable](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=96#L89) · [Additive coefficient conditions under a change to the minor basis](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem)

### L101 PolyRep.weylGram_eq_submatrix

A bijective reindexing of the places renames both groups of variables and the tableaux. Each factor of the kernel and its weight is carried to the factor of the reindexed place. By L91 both matrices give the same kernel on the corresponding evaluation vectors. L32 separates the linear maps, so the integer Gram matrix undergoes the same reindexing on its rows and columns. [Lean source · Comparing the renamed kernels on evaluation vectors](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=105#L98)

### L107 map_toPoly

The vector-to-polynomial map only uses the integer Gram coefficients and the universal standard basis. The coefficient homomorphism commutes with multiplication by these integers, finite sums, and construction of the basis. Hence it can be applied directly to the input vector. [Lean source · Mapping the integers and basis polynomials in the linear combination](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source#L107)

## Row substitution and the inverse Fischer matrix

### L111 PolyRep.vecMul_schur_eq_iff

Apply the rectangular row substitution $Z$ to $\sum_i c_i b'_i$. The standard expansion of each $b'_i$ has the same determinant factor $D$, and the coefficient row after combining terms is $cS_\kappa(Z)$. Thus the result equals $(\sum_j x_jb_j)D$ exactly when $cS_\kappa(Z)=x$, because the basis multiplied by $D$ remains linearly independent. [Lean source · Comparing coefficient rows in the common-factor basis](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=113#L111)

### L120 toPoly_schur

Work over a domain of characteristic zero and assume the source and target ranks are compatible. By L32 it is enough to compare the two linear maps on evaluation vectors with $D(Y)\ne0$. For $\xi=\operatorname{ev}_Y$ the rectangular Schur formula gives $D(Y)S_\kappa(Z)\xi=\operatorname{ev}_{ZY}$. By L91, multiplying the polynomial on the left by $D(Y)$ thus gives the target-rank Weyl kernel $K(X,ZY)$.

The kernel is the product of principal minors of $Y^{\mathsf T}Z^{\mathsf T}X$ at the places. The heights below source rank give the source kernel $K(Z^{\mathsf T}X,Y)$. By the rank compatibility condition there are no contributing heights strictly between the source and target ranks. An extra factor can occur only at the source rank itself. At that height the determinant is of a product of square blocks and separates into $D(Y)$ and $D(Z^{\mathsf T}X)$. Hence

$$
K(X,ZY)=D(Y)\,K(Z^{\mathsf T}X,Y)D(Z^{\mathsf T}X).
$$

Cancel the nonzero $D(Y)$ in the domain and apply L32 to extend the equality to arbitrary $\xi$. The polynomial for $S_\kappa(Z)\xi$ is obtained by multiplying the source polynomial for $\xi$ by $D$ and then performing row substitution by $Z^{\mathsf T}$. [Lean source · Splitting the kernel by heights and extending from evaluation vectors](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=129#L117) · [Rectangular Schur action on evaluation vectors](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l47-schur_mulvec_weyleval)

### L135 fockPairing_toPoly_nablaBasis

Let $P$ be the permutation array for the fixed numbering and put $K_P=K(\cdot,P)$. Consider the Fischer pairing of $K_P$ with any standard basis element $b_i$. Scaling one row by $2$ multiplies $K_P$ by the power of $2$ prescribed by the row's diagram weight via L73. It multiplies $b_i$ by the power of $2$ prescribed by the number of times the row occurs in the tableau. Diagonal row substitution is self-adjoint, so the difference of the two powers annihilates the pairing. In a characteristic-zero domain, distinct exponents make this difference nonzero, forcing the pairing to vanish.

The equality condition for the tableau weight bound therefore applies. It gives $\langle K_P,b_i\rangle=\langle K_P,K_P\rangle\,b_i(P)$. A row permutation preserves the Fischer pairing, so $\langle K_P,K_P\rangle$ equals the Fischer square $H$ of the highest-weight polynomial, namely the hook number. [Lean source · Identifying possible nonzero pairings by diagonal row scaling](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=142#L133) · [Tableau weight equality and its linear-functional formula](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l65-map_nablabasis_eq_mul_weyleval)

For a general evaluation array $Y$, take the square block $M$ from L23 so that $MP$ agrees with $Y$ on the columns used. Thus $K(\cdot,Y)$ is $K_P$ with row substitution by $M^{\mathsf T}$. Move the substitution to the second side of the Fischer pairing, applying $M$ to $b_k$. Expansion and the result at the permutation array give $H$ times the value at $P$ of the substituted $b_k$, which is $H b_k(Y)$. By L91 and L32, the identity for evaluation vectors extends to

$$
\langle\operatorname{toPoly}(\xi),b_k\rangle=H\,\xi_k.
$$

[Lean source · Reducing evaluation to a permutation array and extending by separation](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=147#L143)

[Lean source](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=147#L135)

### L149 fockPairing_toPoly_toPoly

Expand the polynomial for the second vector as $\operatorname{toPoly}(\eta)=\sum_j(G_\kappa\eta)_j b_j$. Pair each term with the polynomial for the first vector by L135 and sum to get $H\,\xi^{\mathsf T}G_\kappa\eta$. [Lean source · Applying the coordinate pairing to the second basis expansion](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=151#L149)

### L154 weylGram_isSymm

For standard coordinate vectors $e_i,e_j$, L149 gives the pairing $H G_{\kappa,ij}$. Interchanging the vectors and using Fischer symmetry gives $H G_{\kappa,ij}=H G_{\kappa,ji}$. The hook number $H$ is a nonzero integer, so cancellation gives symmetry of $G_\kappa$. [Nonvanishing of the hook number](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l109-hooknumber_ne_zero) · [Lean source · Swapping the coordinate vectors in the Fischer pairing](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=156#L153)

### L162 weylGram_mul_fockPairing

Put $F_{ij}=\langle b_i,b_j\rangle$. Expand $\operatorname{toPoly}(e_i)$ in the standard basis and pair with $b_j$ to obtain $(G_\kappa^{\mathsf T}F)_{ij}$. By L135 this equals $H\delta_{ij}$. Symmetry of $G_\kappa$ gives $G_\kappa F=HI$. [Lean source · Writing the coordinate pairings as a matrix product over the integers](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=164#L158)

### L169 weylGram_mul_schur

In equal rank the determinant exponent of L120 is zero. The polynomial for $S_\kappa(g)\xi$ is therefore $\operatorname{toPoly}(\xi)$ with row substitution by $g^{\mathsf T}$. The left-hand polynomial has basis coordinates $G_\kappa S_\kappa(g)\xi$. By L111 the right-hand coordinates are $S_\kappa(g^{\mathsf T})^{\mathsf T}G_\kappa\xi$. Coordinate uniqueness for arbitrary $\xi$ proves equality of the two matrices. [Lean source · Comparing both coefficient vectors after equal-rank substitution](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=171#L166)

### L173 toPoly_injective

If two vectors give the same polynomial, take the Fischer pairing with each $b_k$. By L135, the two coordinate vectors agree after multiplication by $H$. The hook number $H$ is nonzero in a characteristic-zero domain, so the coordinates themselves agree. [Lean source · Recovering each coordinate from a Fischer pairing](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=174#L173)

### L177 weylGram_posDef

The integer matrix $G_\kappa$ is symmetric, so its complex version is Hermitian. If $\xi\ne0$, L173 gives a nonzero associated polynomial $p$. Conjugation of coefficients commutes with the vector-to-polynomial map, and L149 gives

$$
\langle\bar p,p\rangle_{\mathrm{Fischer}}
=H\,\xi^*G_\kappa\xi.
$$

The left side is strictly positive by Fischer positivity. Since $H>0$, we get $\xi^*G_\kappa\xi>0$, proving that the Gram matrix is positive definite. [Lean source · Fischer positivity of the polynomial attached to the nonzero vector](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=179#L176)

### L184 range_toPoly

Over the complex numbers, the positive definite matrix $G_\kappa$ is invertible. Multiplying by $G_\kappa$ before taking standard basis combinations therefore gives the same image as taking the combinations directly. The standard basis spans the semi-invariant module of the specified weight, giving the stated image. [Lean source · Reducing the image to the span of the standard basis by invertibility](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=185#L181)
