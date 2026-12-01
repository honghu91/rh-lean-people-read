# Injectivity and Gram determinant factorization for a chain of lifts

View the theta lifts and descents as linear arrows in a triangle. The weighted square identities, adjoint identities, and injectivity at the first arrows express the inner product of a whole chain in terms of the first arrow of each row. This gives the determinant factorization. [Construction of the arrows](/proof/notes?file=src%2FNew%2FExchange%2FTriangleArrows.lean#l113-dataexists_istriangle)

### L20 IsTriangle

Write $F_{i,n}$ for the spaces at the nodes, $a_{i,n}:F_{i,n}\to F_{i,n+1}$ for the lifts, $d_{i,n}:F_{i,n+1}\to F_{i+1,n}$ for the descents, and $j_i:V\to F_{i,0}$ for the isometric embeddings of the common space. The weights are natural numbers, viewed as real scalars. We suppress the twist parameter, with the identities understood at every parameter value. The triangle satisfies the following laws.

- The scalar family identically equal to one has cost zero. Product costs are bounded by the sum of the costs, and the bound may be increased.
- For $i+n+1<m$, there exists $\beta$ such that $w_n a_{i+1,n}d_{i,n}=\overline\beta^{-1}w_{n+2} d_{i,n+1}a_{i,n+1}$. Under the additional condition $G$, the cost of $\beta$ is at most one and there exists $\lambda$ of cost zero. For any $z$ there is an adjoint vector $x$ such that $\langle a_{i,n+1}y,z\rangle=\langle y,x\rangle$ holds for every input vector and $\langle d_{i,n}x,u\rangle=\lambda\langle d_{i,n+1}z,a_{i+1,n}u\rangle$ holds for every test vector.
- At the first arrows of each row before the last, $\langle z,a_{i,0}j_i y\rangle=\langle d_{i,0}z,j_{i+1}y\rangle$. The composite $d_{i,0}a_{i,0}j_i y$ can be written as $j_{i+1}v$ with $v=0\Rightarrow y=0$.

[Lean source · All the triangle assumptions](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=27#L18)

### L31 weightedChain

Let $C_{i,0}$ be the identity and define $C_{i,n+1}=w_n a_{i,n}C_{i,n}$ recursively. Thus $C_{i,n}$ is the composite of the first $n$ weighted lifts in row $i$, with weights allowed to depend on the twist parameter. [Lean source · Definition of the weighted chain](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=31#L29)

### L36 IsTriangle.weightedChain_descent

Suppose every $w_n$ is nonzero. For $i+n<m$ construct $\beta_n,\kappa_n$ by induction so that the following holds. Inverses use the convention that the inverse of zero is zero.

$$
C_{i+1,n}d_{i,0}a_{i,0}y
=\frac{w_{n+1}}{w_1w_0\overline{\beta_n}}\,
d_{i,n}C_{i,n+1}y .
$$

Under condition $G$, we also require a cost of at most $n$ for $\kappa_n\beta_n$ and the following adjoint identity for the factor κₙ

$$
\langle z,a_{i,n}C_{i,n}j_i y\rangle
=\kappa_n\langle d_{i,n}z,C_{i+1,n}j_{i+1}y\rangle .
$$

For $n=0$ take $\beta_0=\kappa_0=1$. The first identity follows from the definition of the weighted chain, and the second from the adjoint law for the first arrows. For the induction step, compose both sides of the first identity with $w_n a_{i+1,n}$ on the left. Use the current square to replace $a_{i+1,n}d_{i,n}$ by a scalar times $d_{i,n+1}a_{i,n+1}$. This introduces $w_{n+2}$. The factor $w_{n+1}$ goes into $C_{i,n+2}$ and the square factor is multiplied into $\beta_n$.

For the second identity, move $a_{i,n+1}$ to an adjoint vector in the test argument, then apply the previous adjoint identity to $a_{i,n}C_{i,n}$. The adjoint law for the square replaces the pairing against the descent $d_{i,n}$ of that vector by the one with $d_{i,n+1}z$. The factor $w_n$ goes into $C_{i+1,n+1}$, and the new adjoint factor is multiplied into $\kappa_n$. The new factors for $\beta$ and $\kappa$ cost at most one and zero respectively. The product now has cost at most $n+1$. [Lean source · Simultaneous induction on the two identities](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=43#L36)

### L47 IsTriangle.eq_zero_of_weightedChain

Induct on the length of the chain. At length zero, $C_{i,0}j_i=j_i$ is an isometric embedding. Suppose $C_{i,n+1}j_i y=0$. The first identity of L36 gives $C_{i+1,n}d_{i,0}a_{i,0}j_i y=0$. The first-arrow law writes the intermediate vector as $j_{i+1}v$. Since $i+1+n\le m$, the induction hypothesis gives $v=0$, and the first-arrow law gives $y=0$. This proves injectivity on the common base space for every chain in the stated range. [Lean source · Shorten the chain by moving to the next row](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=50#L45)

### L54 IsTriangle.inner_weightedChain_eq

Assume $G$. Let the domain be a complex module and let $s:U\to V$ be a map. Suppose the Gram pairing of the first arrow in each row before the last is given by an endomorphism $S_i:U\to U$ as follows.

$$
w_0\langle a_{i,0}j_i x,a_{i,0}j_i s(y)\rangle
=\langle x,s(S_i y)\rangle
\quad(x\in V,\ y\in U).
$$

For $i+n=m$, we construct an endomorphism $T_i$ and a scalar family $\eta$ of cost at most $n^2$ with the following properties at every twist.

$$
\langle C_{i,n}j_i x,C_{i,n}j_i s(y)\rangle
=\eta\,\frac{w_0w_1^n}{w_n}\langle x,s(T_i y)\rangle,\qquad
\det T_i=\prod_{i\le k<m}\det S_k.
$$

For length zero set $T_i=1$ and take the scalar family identically one. The determinant is the empty product, and the pairing identity follows since $j_i$ is isometric. For length $n+1$ put $A=C_{i,n+1}$ and $B=C_{i+1,n}$. The first-arrow law gives $v_x$ with $j_{i+1}v_x=d_{i,0}a_{i,0}j_i x$. The second identity of L36 turns the left-hand side into

$$
w_n\kappa_n\langle d_{i,n}A j_i x,Bj_{i+1}s(y)\rangle .
$$

The first identity of L36 gives $Bj_{i+1}v_x=w_{n+1}d_{i,n}A j_i x/(w_1w_0\overline{\beta_n})$. When $\beta_n\ne0$, substitute in the pairing and conjugate the scalar from its first argument to get

$$
w_n\kappa_n\beta_n\,\frac{w_1w_0}{w_{n+1}}
\langle Bj_{i+1}v_x,Bj_{i+1}s(y)\rangle .
$$

When $\beta_n=0$, the first identity gives $Bj_{i+1}v_x=0$. By L47 we have $v_x=0$, and the first-arrow law gives $x=0$. The pairing equality therefore also holds in this case. [Lean source · Adjoint square identity and the zero-factor case](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=66#L59)

Apply the induction hypothesis to $B$. The adjoint identity at the first arrow and the definition of $S_i$ give $w_0\langle v_x,s(u)\rangle=\langle x,s(S_i u)\rangle$. Combining the weights gives $w_0w_1^{n+1}/w_{n+1}$, and we take $T_i=S_iT_{i+1}$. Multiplicativity of the determinant gives the required product. The new scalar family is the product of the old one with $\kappa_n\beta_n$ and has cost at most $n^2+n\le(n+1)^2$. [Lean source · Combine the Gram identities, costs, and determinants](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=66#L54)
