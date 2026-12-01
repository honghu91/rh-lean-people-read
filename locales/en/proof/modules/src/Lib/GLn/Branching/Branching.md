# Weyl-module duality and multiplicity-one branching

Write $S_\kappa$ for the Schur matrix, $G_\kappa$ for the Gram matrix, and $e_\kappa(y)$ for the evaluation vector of the standard minor basis at the array $y$. For an integral vector, the coordinates of $\mathrm{toPoly}_\kappa(v)$ in the standard basis are $G_\kappa v$. Starting from cyclicity of the evaluation vector, construct integral duality and branching matrices. [The Gram matrix](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l91-topoly_weyleval) · [Integral denominator bound for the branching polynomial](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l168-polyrepexists_smul_weylkernel_mul_eq_topoly)

### L30 PolyRep.ext_schur_weylEval

Let $K$ be a field of characteristic zero and $P_e$ the permutation array for an enumeration of the rows. If the first $n_\tau$ columns form an invertible square matrix in each block of $y$, then $e_\kappa(y)=S_\kappa(g)e_\kappa(P_e)$, where the family $g$ takes the first $n_\tau$ columns of the corresponding block of $y$ in the order specified by $e$. By hypothesis the two linear maps agree on these evaluation vectors. Evaluation extensionality permits restricting to the arrays on which the determinants are nonzero, so the maps agree. [Extensionality on evaluation vectors](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l32-polyrepext_weyleval) · [Lean source · Proof](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=34#L27)

### L40 scalar_of_commute_schur

Suppose $T$ commutes with $S_\kappa(g)$ for all tuples of unitary matrices. Let $v=e_\kappa(P_e)$ for a fixed enumeration $e$. Each coordinate of $(TS_\kappa(g)-S_\kappa(g)T)v$ is a complex polynomial in the matrix entries. Zariski density of the unitary tuples makes it vanish for all matrix tuples. [Zariski density of unitary matrices](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l41-polyrepzariski_dense_unitary) · [Lean source · Extending the commutation identity](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=45#L36)

Multiplying one row by $2$ acts on $v$ with eigenvalue $2^{\lambda_\tau(e_\tau(a))}$, by the row degree of the kernel at the permutation array and injectivity of $\mathrm{toPoly}$. Commutation gives the same diagonal weight for $Tv$, so its nonzero coordinates can occur only for tableaux with these row degrees. Apply the standard basis evaluation lemma to $b\mapsto\langle\mathrm{toPoly}_\kappa(Tv),b\rangle_{\mathrm F}$ and use the coordinate formula for the Fischer pairing. This makes $Tv$ a scalar multiple of $v$. It follows that $T$ acts by that scalar on the whole invertible-matrix orbit $S_\kappa(g)v$. By L30, $T$ is scalar. [Evaluation on the standard basis](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l65-map_nablabasis_eq_mul_weyleval) · [Lean source · Scalarity](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=53#L46)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=53#L40)

### L70 PolyRep.exists_int_duality_matrix

Let $e'$ be the reverse of $e$, and suppose the shapes for each block of rank $m$ satisfy $\kappa'(h)=\kappa(m-h)$ for $1\le h<m$. For a height-$h$ minor of $\kappa'$, let $I$ be its row list. Define $\rho$ by taking the first $h$ rows of $e$ followed by the remaining rows in reverse order. Choose a permutation $\pi$ taking the first $h$ entries of $\rho$ to $I$ in order. For invertible $g$, let $U=(g^{\mathsf T})_{\rho,\pi\rho}$. The upper-left block of $U^{-1}$ is the matrix for the desired minor of $g^{-\mathsf T}P_e$. The transpose of the lower-right block of $U$ is the corresponding complementary matrix for $gP_{e'}$.

If $A,B$ are the two upper blocks of $U^{-1}$, left multiplying $U$ by $\begin{pmatrix}A&B\\0&I\end{pmatrix}$ gives upper blocks $I,0$. Taking determinants gives $\det(A)\det(U)=\det(U_{\mathrm{tail,tail}})$. Since $\det(U)=\operatorname{sgn}(\pi)\det(g)$, the original minor times $\det(g)$ is the signed complementary minor. This calculation works in any commutative ring where $\det(g)$ is a unit. [Lean source · Complementary minor identity](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=91#L73)

Replacing each column minor of a target basis element by its signed complement gives an integral semi-invariant polynomial of shape $\kappa$. Expand it in the integral standard basis and use its coordinates as one row. The resulting integer matrix $J$ acts on $S_\kappa(g)e_\kappa(P_{e'})$. The product of complementary-minor identities contributes a determinant power in each block whose exponent is the total number of columns of $\kappa'$ in that block. The result equals that factor times $S_{\kappa'}(g^{-\mathsf T})e_{\kappa'}(P_e)$. [Lean source · Expansion in the integral basis](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=95#L80)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=95#L70)

### L102 exists_dual_isometry

Apply L70 in both directions. Let $J$ map from $\kappa'$ to $\kappa$, and let $J'$ be the reverse map. Reflection preserves the number of columns in each block. Write the common determinant factor as $\delta(g)=\prod_\tau\det(g_\tau)^{\sum_{0<h<n_\tau}\kappa_\tau(h)}$. Composing on the cyclic orbits of L30 gives $\delta(g)\delta(g^{-\mathsf T})=1$, hence $JJ'=I$ and $J'J=I$. Applying L70 to a product of group elements and comparing on the same orbit gives $S_\kappa(g^{-\mathsf T})J=\delta(g)^{-1}JS_{\kappa'}(g)$. At $g=I$ we get $J e_{\kappa'}(P_e)=e_\kappa(P_{e'})$. [Lean source · Inverse matrices and equivariance](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=112#L97)

Over the complex numbers, the unitary Schur action preserves the Gram inner product and $\delta(g)$ has modulus $1$. Thus the form with matrix $J^{\mathsf T}G_\kappa J$ is invariant under the unitary action for $\kappa'$. Hence $G_{\kappa'}^{-1}J^{\mathsf T}G_\kappa J$ commutes with that action and is scalar by L40. Both permutation-array evaluation vectors have squared norm $1$. Test at $e_{\kappa'}(P_e)$ to see that the scalar is $1$. Both matrices in the resulting complex equality are integral, so $J^{\mathsf T}G_\kappa J=G_{\kappa'}$ over the integers. [Lean source · Isometry](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=120#L113)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=120#L102)

### L139 SpansBranchingMaps

For integral shapes $\kappa,\kappa_0$ and determinant twists $e,e_0$, require that every complex matrix $T$ satisfying $T\rho_{\kappa,e}(\operatorname{diag}(g,1))=\rho_{\kappa_0,e_0}(g)T$ for each tuple of unitary matrices $g$ be a scalar multiple of the specified matrix $A$. [Lean source · Definition](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=141#L134)

### L148 PolyRep.exists_cyclic_lower_triangular

Use the enumeration $E$ that puts the new row last and set $v_0=e_\kappa(P_E)$. In each block let $u$ be the identity with every other entry of the last row set to $1$. For any matrix $M$ define an upper triangular matrix $Q(M)$ taking its strict upper entries from $M$ and its $c$th diagonal entry to be $M_{*,c}-\sum_{d<c}M_{dc}$, with $*$ denoting the new row. The last row of $uQ(M)$ then equals the last row of $M$. Its other rows are those of $Q(M)$. Therefore $u+M-uQ(M)=\operatorname{diag}(g,1)u$, where $g$ is the lower triangular block on the old rows. [Lean source · Matrix factorization](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=162#L148)

Set $v=S_\kappa(u)v_0$. If a row vector $r$ annihilates each $S_\kappa(\operatorname{diag}(g,1))v$, then the polynomial $P(Y)=rS_\kappa(Y)v_0$ vanishes on all $Y$ of the form

$$
Y=(u+M-uQ(M))(I+Q(M))=u+M+(M-uQ(M))Q(M).
$$

Indeed, $I+Q(M)$ is upper triangular, so the row-weight formula for the permutation kernel makes its Schur action on $v_0$ scalar. The derivative of $M\mapsto Y$ at zero is the identity. The surjective-derivative vanishing lemma implies $P$ is zero everywhere. Thus $r$ annihilates the entire invertible-matrix orbit of $v_0$, and L30 gives $r=0$. [Vanishing from a surjective derivative](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l30-eq_zero_of_submersion) · [Lean source · Cyclicity](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=165#L154)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=165#L148)

### L172 PolyRep.exists_int_branching_of_weylKernel

Let $m_\tau$ be the number of original rows. Let $F$ be the branching polynomial on the extended rows, the product of the $\gamma$ kernel with the new row first and the $\kappa'$ kernel with the new row last. Put $d_\tau=\kappa'_\tau(m_\tau)$, $\ell_\tau=\sum_{0<h\le m_\tau}\gamma_\tau(h)$, and write $L(u)=D\,\mathrm{toPoly}_{\kappa_0}(u)$ with $D(X)=\prod_\tau\det(X_\tau)^{d_\tau}$. For an array $x$ on the old rows, let $X$ be its square blocks in the fixed row order and set $K(x,y)=F(\operatorname{diag}(X^{\mathsf T},1)y)$. It is semi-invariant in $y$ of shape $\gamma+\kappa'$. Under the action on the original rows,

$$
L\!\left(\left(\prod_\tau\det(g_\tau)^{d_\tau}\right)S_{\kappa_0}(g)u\right)(x)
=L(u)(g^{\mathsf T}x).
$$

[Lean source · The kernel and the action](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=187#L168)

**Arrays with new row of the form $(a_\tau,0,\ldots,0)$.** Expand each height-$h$ minor of $\gamma$ along its first row. Pull out $a_\tau$, leaving the first $h-1$ old rows and columns $1,\ldots,h-1$ of the minor. After transposing, these are the minors for shape $\gamma(\cdot+1)$ in the cyclically shifted enumeration. The $\kappa'$ minors use the original enumeration, with the ones of height $m_\tau$ contributing the full square determinant. Let $Y$ be the square block of $y$ on the old rows. Substitute the assumed product identity for the two kernels. This expresses $cK(x,y)$ as the evaluation at $x$ of the image under $L$ of

$$
\left(\prod_\tau a_\tau^{\ell_\tau}\det(Y_\tau)^{d_\tau}\right)S_{\kappa_0}(Y)\eta.
$$

The calculation also holds in the integer polynomial ring on the entries of $y$, because the square-matrix action and minor formulas commute with the coefficient homomorphism. [Lean source · Expanding along the new row](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=200#L188)

**Integral coordinates from symbolic matrices.** For a general symbolic array $y$, multiply each block on the right by the upper triangular matrix with diagonal entries $a_\tau=y_{\tau,*,0}$, first-row entries $-y_{\tau,*,j}$ in columns $j>0$, and remaining off-diagonal entries zero. The new row then vanishes in every column after the first. Semi-invariance multiplies $K$ by a product of powers of the $a_\tau$, a monomial with coefficient $1$. The preceding case puts the transformed $cK$ in the image of $L$. Taking coefficients in $y$ commutes with the integral map $L$, and monomial multiplication just translates the exponent. Thus every monomial coefficient in $y$ of the original $cK(x,y)$ belongs to the integral image of $L$. The standard-basis coordinate lemma preserves additive coefficient conditions, so the same holds for every coefficient in the standard basis in $y$. Choose integral preimages as columns of $B$. This gives $L(Be_{\gamma+\kappa'}(y))(x)=cK(x,y)$. [The standard-basis coordinate lemma](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem) · [Lean source · Extracting an integral matrix](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=213#L201)

**Equivariance.** Replace $y$ by $\operatorname{diag}(g,s)y$. Using $X^{\mathsf T}g=(g^{\mathsf T}X)^{\mathsf T}$ and the degree of the new row expresses $K$ as $\left(\prod_\tau s_\tau^{\ell_\tau}\right)K(g^{\mathsf T}x,y)$. Over a field of characteristic zero, $L$ is injective by injectivity of $\mathrm{toPoly}$ and regularity of $D$. Extensionality on evaluation vectors therefore gives

$$
 B S_{\gamma+\kappa'}(\operatorname{diag}(g,s))
 =\left(\prod_\tau s_\tau^{\ell_\tau}\det(g_\tau)^{d_\tau}\right)S_{\kappa_0}(g)B.
$$

Use the fixed permutation array on the original rows for $x$. Then $X=I$ and $D(X)=1$. Evaluation gives the standard-basis coordinate row of $cF$ as $(G_{\kappa_0}e_{\kappa_0}(x))^{\mathsf T}B$. [Lean source · Equivariance and coordinates](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=222#L214)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=222#L172)

### L230 exists_branching_matrix

Let the larger-rank shape be $\kappa=\gamma+\kappa'$. In every block the smaller-rank shape satisfies $\kappa_0(h)=\kappa'(h)+\gamma(h+1)$ for $0<h<m_\tau$, and suppose $\kappa'_\tau(h)=0$ for $h<q$. On the original rows let $f$ advance the fixed enumeration cyclically one place. The fixed enumeration then satisfies $p_\tau(a)\le f_\tau(a)+1$. The denominator lemma gives an integer $c>0$ and a vector $\eta$ satisfying L172, with $c\le (L^L)^3$ when the number of boxes in the high columns is at most $L$. L172 gives an integral matrix $B$. For larger-rank determinant twist $e_\tau$, the block determinant $\det(g_\tau)s_\tau$ contributes to the smaller-rank twist $e_{0,\tau}=e_\tau+\kappa'_\tau(m_\tau)$ and the new-row degree $e_\tau+\ell_\tau$. [Denominator lemma](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l168-polyrepexists_smul_weylkernel_mul_eq_topoly) · [Lean source · Construction of the branching matrix](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=244#L224)

**Operator norm.** Put $T=B_{\mathbb C}$ and write its Gram adjoint as $C=G_\kappa^{-1}T^{\mathsf T}G_{\kappa_0}$. For unitary $g$, each Schur action preserves its Gram form and the determinant factor in L172 at $s=1$ has modulus $1$. Taking adjoints therefore shows $TC$ commutes with $S_{\kappa_0}(g)$. By L40, $TC=\lambda I$. Evaluate on the smaller-rank permutation vector $v_0$ to get $\lambda=\|Cv_0\|_\kappa^2$, since $\|v_0\|_{\kappa_0}^2=1$. Cauchy–Schwarz yields

$$
\|T\xi\|_{\kappa_0}^4
\le\|CT\xi\|_\kappa^2\|\xi\|_\kappa^2
=\lambda\|T\xi\|_{\kappa_0}^2\|\xi\|_\kappa^2.
$$

When $\|T\xi\|_{\kappa_0}^2>0$ cancel this factor. The zero case satisfies the bound immediately. The coordinate identity of L172 gives $\mathrm{toPoly}_\kappa(Cv_0)=cF$. The two factors of $F$ are kernels at permutation arrays, corresponding to evaluation vectors of Gram norm $1$. The product inequality for squared Gram norms gives $\lambda\le c^2\le ((L^L)^3)^2$. [Product bound for the Gram norm](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l127-weylnormsq_le_mul_of_topoly_eq) · [Lean source · Norm estimate](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=261#L245)

**Multiplicity one.** Let $x^{\mathsf T}=v_0^{\mathsf T}G_{\kappa_0}$ and use the lower-triangular cyclic vector $v$ from L148. Suppose $U$ satisfies the equivariance relation of L172 for $s=1$. If $x^{\mathsf T}Uv=0$, use the triangular row-weight formula for the fixed permutation kernel. For lower triangular $g$, the row $x^{\mathsf T}S_{\kappa_0}(g)$ is a scalar multiple of $x^{\mathsf T}$. Intertwining moves $S_\kappa(\operatorname{diag}(g,1))$ to the other side of $U$, so $x^{\mathsf T}U$ annihilates the lower-triangular orbit of $v$. By L148, $x^{\mathsf T}U=0$. Apply equivariance for invertible $g$ and divide by the nonzero determinant factor to get $x^{\mathsf T}S_{\kappa_0}(g)U=0$. The Gram transpose law identifies these rows with the Gram duals of $S_{\kappa_0}(g^{\mathsf T})v_0$. By L30 and nondegeneracy of the Gram form, $U=0$. [Lean source · One matrix coefficient determines the intertwiner](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=270#L262)

The constructed $B$ is nonzero. Its coordinate identity gives $cF$, whose factors are nonzero because each takes value $1$ on its own permutation array. Their product is nonzero in the polynomial domain. The preceding criterion gives $x^{\mathsf T}Bv\ne0$. For a matrix satisfying the premise of $\mathrm{SpansBranchingMaps}$, cancel the common determinant twists and use Zariski density of the unitary matrices to extend the identity to all $g$. Subtract the multiple of $B$ that makes $x^{\mathsf T}Uv=0$. The criterion makes the difference zero. [Lean source · Multiplicity one](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=276#L271)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=276#L230)
