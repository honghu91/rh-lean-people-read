# Twisted trace identities, Fourier decay, and matrix smoothness

### L16 trace_restrict_ne_zero

By genEigenspace_restrict, each vector in $p$ is killed by a power of $b|_p-cI$. Since $p$ is finite-dimensional, isNilpotent_iff_of_finite gives a single nilpotence exponent, so the trace is zero. Hence $\operatorname{tr}(b|_p)=c\dim_{\mathbb C}p$, which is nonzero by $c\ne0$ and $p\ne0$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=19#L16)

### L24 exists_eigenvector_of_trace_identity

Let $U=\bigcap_a E_{\theta_a}(A(k(a)))$, where $E$ denotes the generalized eigenspace taken on $p$. Restriction commutes with formation of these eigenspaces by intersecting with $p$, so $U$ is isomorphic to the hypothesized intersection in the original space. Thus the trace of $A(b)$ on $U$ is nonzero. Every operator commuting with all members of $A$ preserves $U$.

Let $S$ be the linear subspace of operator pairs $(x,y)$ that commute with their respective families and satisfy the following identity for each $t\in Q$ whose second component commutes with all members of $A'$
\[
 \operatorname{tr}(yt_2s)=c\operatorname{tr}(xt_1).
\]
The identity pair belongs to $S$. Consider two families of left multiplications on $S$, given by $(A(k(a)),A'(j(a)))$ and $(0,A'(a)-A'(b'))$, with the second family restricted to pairs satisfying $sA'(a)=A'(b')s$. The first family preserves $S$ because the left factor can be absorbed into $t$, and $Q$ is stable under it. For the second family the right-hand trace difference vanishes by cyclicity, commutation with the intervening operators, and the twisting identity. All these left multiplications commute. The functional $(x,y)\mapsto\operatorname{tr}((xA(b))|_U)$ is nonzero at the identity pair, so its kernel is a proper subspace of $S$.

Use the simultaneous generalized eigenspace decomposition for commuting operators to choose joint generalized eigenvalues $\lambda$ whose common generalized eigenspace has an element $(x,y)$ outside that kernel. If a first-family eigenvalue satisfies $\lambda_a\ne\theta_a$, then $xA(b)U$ lies in the generalized eigenspaces of $A(k(a))$ for both $\lambda_a$ and $\theta_a$. Their intersection is zero, contradicting the nonzero restricted trace. For a second-family operator the first component is zero, while the generalized eigenvalue equation for $\lambda$ in that component has a nonzero solution. Its eigenvalue is therefore zero. The generalized eigenvalue equations in the first component also put the entire image of $x$ in $U$, so $\operatorname{tr}(xA(b))$ equals its restricted trace on $U$. Substituting $t=(A(b),A'(i))$ in the trace identity and using $c\ne0$ gives $yA'(i)\ne0$. [Simultaneous generalized eigenspaces for commuting operators](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l97-exists_eigenvector_of_commute)

Its image is invariant under every $A'(a)$. Apply exists_eigenvector_of_commute there to choose a nonzero common eigenvector $v=yA'(i)v_0=A'(i)yv_0$ with eigenvalues $\Theta_a$. Since $v$ is in the image of $y$, the first family of generalized eigenvalue equations in the second component forces $\Theta_{j(a)}=\theta_a$. A second-family operator acts on $v$ with eigenvalue $\Theta_a-\Theta_{b'}$, and its generalized eigenvalue equation forces this difference to vanish. Both conclusions use the trivial intersection of distinct generalized eigenspaces. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=62#L24)

### L68 IsSampleTotal

Require finitely supported weights $w$ with $a=\sum_xw_xF(x)$. For each $y$ such that every $x$ admitting a move into $y$ in $M(x,y)$ satisfies $F(x)\ne0$, require $\sum_x w_x\,\#M(x,y)=c$. The cardinality here is the natural-number cardinality of the set, with value zero for infinite sets. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=69#L68)

### L74 IsSampleTotal.mul_eq_of_double_count

Write $w_x,u_y$ for the two finitely supported families of sample weights. For $F'(y)\ne0$, take $z$ and the bijections supplied by the hypothesis. If $M(x,z)$ is nonempty, a bijection gives a move from $y$ to $m(x)$ and $x\in S$. Thus $F(x)=F'(y)\ne0$. Apply the total condition of the first weights and replace the cardinality of $M(x,z)$ by $\#\{g\in N(y,m(x)):x\in S\}$. Hence $bc$ is a double sum over $x,y$ of $w_xu_yF'(y)$ times this cardinality. The terms with $F'(y)=0$ may be included since they vanish.

When $x\notin S$, the cardinality in the sum is zero and $F(x)=0$. If $x\in S$ and $N(y,m(x))$ is nonempty, the hypothesis gives $F'(y)=F(x)$, allowing replacement by $F(x)$ in the sum. For each $x$ with $F(x)\ne0$, every move into $m(x)$ therefore comes from an index with that same nonzero value. Use the total condition for the second weights to replace the weighted cardinality sum over $y$ by $d$. Interchanging the finite sums now gives $da$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=84#L74)

### L89 mem_rename_range_mul

By rename_eq_aeval and aeval_range, the ranges of the two renaming maps are the subalgebras generated by variables in the images of $p$ and $q$, respectively. The identity Algebra.adjoin_union_coe_submodule identifies the product of the underlying submodules with the subalgebra generated by their union. The covering hypothesis makes this the whole polynomial algebra. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=92#L89)

### L99 exists_pow_mul_norm_fourier_le

Assume $a\ne0$, the parameter $(s,a)$ lies in the unit ball, and the exponential factor has modulus at most $D$ on $K$. Induct on the desired decay order $M$, allowing the parameter space to vary. For $M=0$, compactness of $\overline B_T(0,1)\times K$ bounds the norm of $c$ by some $B$. The Fourier kernel has modulus one and the integrand vanishes off $K$, so the norm of the integral is at most $B\,\operatorname{vol}(K)D$.

In the induction step set $v=\|b\|^{-1}b$, which gives zero when $b=0$. Replace the amplitude by
\[
 c'((s,v,a),x)=a\bigl(ic(s,x)+\partial_v c(s,x)\bigr)+c(s,x)\partial_v q(s,x).
\]
This amplitude is smooth in the enlarged parameter space. Every point outside $K$ has a neighborhood on which $c$ vanishes, so $c'$ also vanishes outside $K$. Since $\|v\|\le1$, the tuple $(s,v,a)$ remains in the unit ball for the product maximum norm. Write $F=c(s,\cdot)e^{q(s,\cdot)/a}$. Smoothness and compact support make it a Schwartz function. The product and chain rules give $c'e^{q/a}=a(iF+\partial_v F)$. By fourier_lineDerivOp_eq its Fourier transform at $b$ is
\[
 a\bigl(i+2\pi i\langle b,v\rangle_{\mathbb R}\bigr)\widehat F(b).
\]
Since $\langle b,v\rangle_{\mathbb R}=\|b\|$, the second factor has norm at least $1+\|b\|$. Thus the bound of order $M+1$ follows from the bound of order $M$ for $c'$, which is given by the induction hypothesis. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=124#L99)

### L131 exists_contDiff_eventuallyEq

Analyticity gives a neighborhood of $x$ on which $f$ is smooth. By SmoothBumpFunction.nhds_basis_tsupport choose a smooth cutoff $b$ equal to one near $x$ and with topological support in that neighborhood. Set $g=bf$. On the support this is locally a product of smooth maps, and off the support it is locally zero. Hence it is globally smooth and agrees with $f$ near $x$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=135#L131)

### L137 contDiff_star

Complex conjugation is represented by the continuous real linear map starL'. A continuous linear map is smooth of every order. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source#L137)

### L139 contDiff_matrix_mul

The $(i,j)$ entry of the matrix product is the finite sum $\sum_k p_{ik}q_{kj}$. Coordinate projections are continuous linear and complex multiplication is smooth, so each entry is a sum of smooth functions. Coordinatewise smoothness gives smoothness of the matrix-valued map. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=140#L139)

### L142 contDiff_conjTranspose

The $(i,j)$ entry of the conjugate transpose is the complex conjugate of the $(j,i)$ entry. It is smooth as a composition of the coordinate projection with contDiff_star. Apply the coordinate criterion contDiff_pi'. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=143#L142)

### L145 contDiff_matrix_exp

For the operator norm on matrices, the normed-algebra exponential is analytic at every point by exp_analytic and hence smooth of all orders. The entrywise norm and operator norm give continuously linearly equivalent finite-dimensional spaces by the underlying identity. Transfer smoothness through this equivalence using comp_contDiff_iff. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=147#L145)
