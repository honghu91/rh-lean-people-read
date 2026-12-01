# Hall multiplication and the Mackey formula for block averages

Over a finite field, the ring consists of complex-valued functions on matrix similarity classes in all dimensions. Its product sums over stable subspaces of one endomorphism, using the restriction and quotient endomorphisms. A block average fixes the two diagonal types and averages over all linear maps between the blocks. The Mackey formula gives compatibility between these operations.

## Similarity classes and stable subspaces

### L21 SimClass

For all $n$, take linear endomorphisms of $k^n$. Identify two when a linear isomorphism conjugates one to the other. Take the resulting quotient type. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=21#L19)

### L25 Hall

Take the function space from similarity classes to the complex numbers. Addition and complex scalar multiplication are pointwise, and the topology is the topology of pointwise convergence. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=26#L23)

### L33 simClassOf

For $g$ on a finite-dimensional $k$-space $V$, choose a basis and express $g$ as an operator on standard coordinates. Take its similarity class. Changing bases conjugates the matrix by the transition map, so the class depends only on $g$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=33#L31)

### L35 simClassOf_out

Taking the class of its chosen representative amounts to changing the basis of that representative. Conjugation relates the two matrices, giving back the original class. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L35)

### L38 StableSubspace

A stable subspace is a linear subspace $W\subseteq V$ satisfying $g(W)\subseteq W$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=38#L37)

### L41 StableSubspace.endOnSub

Stability makes the values of $g$ on $W$ belong to $W$. Restricting to $W$ gives the endomorphism $g|_W$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=41#L40)

### L44 StableSubspace.endOnQuot

On $V/W$ send $[v]$ to $[gv]$. The difference of two representatives lies in $W$, and the difference of their images lies in $W$ by stability. This gives a well-defined quotient map. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=44#L43)

### L47 SimClass.dim

Take the dimension of the space of a representative. Linear isomorphisms preserve dimension, so the answer is independent of the representative. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=47#L46)

### L51 SimClass.charpoly

Take the characteristic polynomial of a representative. Conjugating a matrix preserves its characteristic polynomial, so the map descends to similarity classes. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=52#L49)

### L54 Hall multiplication

Define $(F*H)(g)=\sum_W F(g|_W)H(g_{V/W})$, summing over $g$-stable subspaces. Lean uses a finite-support sum. Over a finite field the relevant spaces are finite. Changing bases gives a bijection of stable subspaces and preserves the similarities of their restrictions and quotients. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=55#L54)

### L59 Hall.constOne

The function $\mathbf1$ is $1$ at every similarity class in every dimension. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=59#L57)

### L63 Hall.rankPart

The rank-$n$ component keeps the values on classes of dimension exactly $n$ and is zero in all other dimensions. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=63#L61)

### L65 Hall unit

Take the rank-zero component of $\mathbf1$. Its value is $1$ at the zero-dimensional class and zero in positive dimensions. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L65)

### L69 Hall.evalGL

Regard the invertible matrix $g$ as a linear endomorphism and evaluate the Hall function on its similarity class. This is a class function on the general linear group. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=69#L67)

### L76 simClassOf_eq_iff

Conjugacy of endomorphisms in standard coordinates is an equivalence relation. Equality in the quotient is equivalent to linear conjugacy. For arbitrary finite-dimensional spaces, compose the conjugating map with the chosen basis isomorphisms to obtain a linear isomorphism $e$ of the original spaces with $eg=g'e$. Conversely, expressing such an $e$ in the chosen bases gives the quotient relation. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=82#L76)

### L84 simClassOf_eq_of_equiv

Use the given linear isomorphism and intertwining identity in the sufficient direction of L76. The operators have equal similarity classes. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=85#L84)

### L87 exists_equiv_simClassOf_out

By L35 the chosen representative has the class of the original operator. Applying L76 to this equality gives a linear intertwining isomorphism from the representative space to the original space. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=88#L87)

### L90 dim_simClassOf

The linear isomorphism of L87 preserves dimension, so the dimension of the similarity class is the dimension of the original space. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=91#L90)

### L93 charpoly_simClassOf

By L33 the representative matrix comes from conjugation by the basis isomorphism. Its characteristic polynomial equals that of the original operator. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L93)

### L95 Hall.ext

Every class is represented by an endomorphism in standard coordinates. Thus equality on all such operators implies pointwise equality on classes by L35 and hence equality of the functions. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=96#L95)

### L98 Hall.mul_apply_eq_zero_of_dim_lt

Suppose $F$ vanishes in dimensions below $m$ and $H$ in dimensions below $n$. If $\dim V<m+n$, any stable subspace $W$ satisfies $\dim W+\dim(V/W)=\dim V$. Hence the restriction has dimension below $m$ or the quotient below $n$. In every product summand one factor is zero, so the whole value is zero. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=100#L98)

### L102 Hall.add_apply

By pointwise addition of functions, $(F+H)(c)=F(c)+H(c)$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L102)

### L104 Hall.zero_apply

The zero Hall function has complex value zero at each class. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L104)

### L106 Hall.neg_apply

Negation takes the complex negative at each class. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L106)

### L108 Hall.smul_apply

Complex scalar multiplication acts pointwise, so $(aF)(c)=aF(c)$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L108)

### L110 Hall.one_apply

The unit of L65 is the rank-zero component. Expanding the definition gives value $1$ when $c$ has dimension zero and $0$ otherwise. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L110)

### L114 blockTriangularEnd

Given $a:V\to V$, $b:W\to W$, and $x:W\to V$, define $T_x(w,v)=(bw,xw+av)$ on $W\oplus V$. The second block $V$ is stable, its restriction is $a$, and the quotient operator is $b$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=114#L112)

### L116 fintypeStableSubspace

A finite-dimensional space over a finite field has finitely many vectors. Its subsets are finite in number, and so are its subspaces and its stable subspaces. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=117#L116)

### L119 fintypeLinearHom

Both finite-dimensional spaces over a finite field are finite sets. There are finitely many functions between them, and the linear maps form a subset. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L119)

### L121 simClassOf_endOnQuot

Suppose the surjection $p$ intertwines $g,g'$ and $\ker p=W$. The quotient isomorphism $V/W\to V'$ sends $[v]\mapsto p(v)$. It sends $g_{V/W}[v]$ to $p(gv)=g'p(v)$. Thus the quotient operator is similar to $g'$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=123#L121)

### L125 simClassOf_endOnSub

Suppose the injection $p$ intertwines $g,g'$ and has image the stable subspace $U$. Corestricting $p$ to $U$ gives an isomorphism. The intertwining relation makes it conjugate $g$ to $g'|_U$, so their classes agree. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=127#L125)

### L131 StableSubspace.comap

Take a $g'$-stable subspace $U$. If $p(v)\in U$, then $p(gv)=g'p(v)\in U$, so $p^{-1}(U)$ is $g$-stable. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=131#L129)

### L135 simClassOf_endOnSub_comap

Suppose $p$ is injective and $U\subseteq\operatorname{im}p$. The restriction of $p$ gives an isomorphism from $p^{-1}(U)$ to $U$. Restriction preserves the intertwining relation, so the two restricted operators are similar. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=137#L135)

### L141 StableSubspace.sum_comap

Image and inverse image under $p$ give a bijection between subspaces containing $\ker p$ and subspaces contained in $\operatorname{im}p$. Intertwining makes both operations preserve stability. Reindex the finite sums along this bijection. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=143#L141)

### L152 simClassOf_endOnQuot_comap

Suppose $p$ is surjective. Composing $p$ with the quotient by $U$ gives a surjection $V\to V'/U$ with kernel $p^{-1}(U)$. It still intertwines the operators, so the quotient operators are similar by L121. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=153#L151)

## Ring structure and block averages

### L158 Hall.mul_simClassOf

The product is first defined using chosen representatives of the similarity classes. The conjugating isomorphism of L87 identifies the stable subspaces of the representative and of the original $g$, and preserves the restriction and quotient classes. Reindex along this bijection to write the sum using $g$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=160#L155)

### L163 simClassOf_eq_dualMap

Let $X$ act by $g$, making $V$ a finitely generated torsion $k[X]$-module. The structure theorem over the principal ideal domain decomposes it into cyclic modules $k[X]/(P)$. On one of degree $d$, let $\ell$ extract the coefficient of $X^{d-1}$ in the remainder of degree less than $d$. Set $B(u,v)=\ell(uv)$. If $u\ne0$ has remainder of degree $j$, take $v=X^{d-1-j}$. The product has degree within the remainder range and nonzero leading coefficient, so $B$ is nondegenerate. Multiplication by $X$ is self-adjoint for this pairing by commutativity. The direct sum of these pairings gives an isomorphism $V\to V^*$ intertwining $g$ with its dual, proving similarity. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=173#L162)

### L175 The commutative Hall ring

The product distributes over pointwise addition. For the left unit of L65, only $W=0$ contributes, and for the right unit only $W=V$ contributes. Both $(F*H)*J$ and $F*(H*J)$ sum over the same stable flags $U\subseteq W\subseteq V$, evaluating the three factors on $U,W/U,V/W$. The correspondence of stable subspaces in the quotient from L141 gives equality of the sums.

For commutativity pass from a stable $W$ to its annihilator $W^\perp$ in $V^*$. The restriction to $W^\perp$ is dual to the quotient operator, and the quotient operator there is dual to the original restriction. By L163 both dual operators are similar to their originals. Thus the factors exchange roles and the sum is unchanged. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=187#L175)

### L189 Hall.one_sub_constOne_pow_eq_zero

Put $A=1-\mathbf1$, which vanishes in rank zero. By L98, if $A^m$ vanishes in ranks below $m$, then $A^m A$ vanishes in ranks below $m+1$. There are no negative ranks, giving the induction base at exponent zero. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=190#L189)

### L192 Complex algebra structure of the Hall ring

Compatibility of pointwise scalar multiplication with the Hall product follows termwise from complex multiplication. Sending $a\in\mathbb C$ to $a$ times the Hall unit makes the commutative ring a complex algebra. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L192)

### L196 Hall.isUnit_constOne

Put $A=1-\mathbf1$. By L189, $A^m$ vanishes at a class of dimension $n$ for all $m>n$. Thus the geometric series $B=\sum_{m\ge0}A^m$ is finite at each class. When evaluating $(1-A)B$ at the chosen class, both the restriction and quotient have dimensions at most $n$, so use a common truncation $\sum_{m=0}^n A^m$. Multiplication telescopes to $1-A^{n+1}$, whose current coordinate is that of $1$. Thus $\mathbf1 B=1$, proving invertibility of the constant function. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=199#L194)

### L205 Hall.blockAverage

For representatives of the two similarity classes $a,b$, range over the linear maps $x$ from the space of $b$ to the space of $a$. The uniform mean of $F(T_x)$ is the block-average function with those fixed diagonal blocks. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=206#L203)

### L210 Hall.moebius

Take the inverse $\mu$ of $\mathbf1$ for the Hall product. Expanding the inverse identity at each class gives the summation recurrence for the Möbius function of the lattice of stable subspaces. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=210#L208)

### L214 Hall.mulMu

Define $(F\mu)(c)=F(c)\mu(c)$ by multiplying $F$ pointwise with this Möbius function. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=214#L212)

### L218 Hall.IsCuspidal

Require the block average of $F$ to vanish whenever both diagonal blocks have positive dimension. This defines a cuspidal function. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=218#L216)

### L222 Hall.rankInner

For fixed rank $n$, take the uniform mean of $\overline{F(g)}H(g)$ over $\mathrm{GL}_n(k)$, evaluating both functions on similarity classes. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=223#L220)

### L227 Hall.skew

Fix $F,H$, rank $n$, and a block $a$. Take the rank-$n$ inner product of $F$ with the function of the other block $b$ given by the block average of $H$. The result is a function of $a$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=227#L225)

### L233 Hall.brauerLift

Apply $\eta$ to each root in $K$ of the characteristic polynomial, summing with multiplicities. This gives the Brauer class function. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=233#L231)

### L237 Hall.greenCuspidal

Multiply the root sum $B_\eta$ pointwise by the Möbius function, then apply the Hall product with $\mathbf1$ to obtain $C_\eta=(B_\eta\mu)*\mathbf1$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=237#L235)

### L242 IsCentralProj.isChar

Let $e\in\mathbb C[G]$ be a central self-adjoint idempotent. Left multiplication by $e$ is a projection $P$ on the left regular representation. Centrality makes its image invariant under left translations, with character $\mathrm{tr}(P\rho(g))$ at $g$. Expand $P=\sum_h e_h \rho(h)$. The regular trace of the product vanishes unless $hg=1$, when it is $|G|$. Thus the image character is $|G|e_{g^{-1}}$. Its dual representation has character $g\mapsto |G|e_g$. The Lean proof obtains the same conclusion by identifying irreducible multiplicities with traces of the corresponding projections. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=246#L239)

### L253 Hall.blockAverage_simClassOf

Choose intertwining isomorphisms from the representatives of $a,b$ to the original spaces. Composing a map between the blocks with these isomorphisms gives a bijection of off-diagonal blocks. The resulting block operators are conjugated by the diagonal change of basis, preserving each value of $F$. Reindex by this bijection to take the mean in the original spaces. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=256#L253)

### L260 Hall.blockAverage_mul

Use $T_x$ from L114. The left side averages over $x$ and sums over $T_x$-stable subspaces $U\subseteq W\oplus V$. Let $A=U\cap V$ and $B=\operatorname{pr}_W U$. Then $A,B$ are stable under $a,b$, respectively. Once $A,B$ are fixed, the subspace is determined by a linear map $B\to V/A$. Lift and extend its negative to $s:W\to V$ so that

$$
U=\{(w,v)\mid w\in B,\ v+s(w)\in A\}.
$$

All maps $s$ giving the same subspace differ by a map in $S_{A,B}=\{y:W\to V\mid y(B)\subseteq A\}$. Choose one representative $s$ for each coset. The shear $(w,v)\mapsto(w,v+s(w))$ sends $U$ to $B\oplus A$ and conjugates $T_x$ to $T_y$ with off-diagonal block $y=x+sb-as$. Stability is equivalent to $y\in S_{A,B}$. Thus $(x,U)$ corresponds bijectively to $(A,B,y,[s])$, since these data recover $U$ and $x=y+as-sb$. [Lean source · Parametrization](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=267#L258) · [Lean source · The inverse bijection](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=292#L281)

Restriction to $U$ and passage to its quotient give diagonal blocks $(a|_A,b|_B)$ and $(a_{V/A},b_{W/B})$, with off-diagonal blocks $y|_B:B\to A$ and $\bar y:W/B\to V/A$. The linear map from $y\in S_{A,B}$ to the pair of off-diagonal blocks is surjective. Extend the first block to $W\to A$. Lift the second block to $V$ and compose with $W\to W/B$. Adding the two maps yields a preimage. Thus uniform $y$ gives a uniformly distributed pair, and the mean factors as the product of the two block averages. Since $|S_{A,B}|\cdot|\operatorname{Hom}(W,V)/S_{A,B}|=|\operatorname{Hom}(W,V)|$, the normalization of the original average cancels that count. Summing over $A,B$ gives the Hall product separately in the variables $a$ and $b$. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=280#L268)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=292#L260)

### L294 Hall.blockAverage_of_dim_eq_zero

If either space has dimension zero, the only map connecting the blocks is zero. Removing the zero summand by the natural direct-sum isomorphism identifies the operator with the other block, so the mean is the value of $F$ there. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=298#L294)

### L301 Hall.charpoly_endOnSub_mul_endOnQuot

Extend a basis of $U$ to a basis of $V$ by representatives of a quotient basis. Since $U$ is stable, the matrix is block triangular with the restriction and quotient matrices as diagonal blocks. The same decomposition of $XI-g$ makes its determinant the product of the diagonal-block determinants. Thus the two characteristic polynomials multiply to the original one. [Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=305#L300)
