# Pseudocharacters, limits of traces, and sums over fibres

### L24 twistByChar

Define the twist by $g\mapsto\mu(g)R(g)$. Scalar matrices from units commute with all matrices, and multiplicativity of $\mu,R$ gives multiplicativity of the twist. The identity still maps to the identity matrix. [Lean source · Multiplicativity of a character twist](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=25#L24)

### L27 IsTraceNondeg.twist

The scalar $\mu(g)$ is nonzero, so the two images before and after twisting span the same subspace. If $\operatorname{tr}(x\mu(g)R(g))=0$ for every $g$, cancel $\mu(g)$ to get $\operatorname{tr}(xR(g))=0$. The original nondegenerate trace pairing gives $x=0$. [Lean source · Twists preserve the nondegenerate trace pairing](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=28#L27)

### L33 IsTraceNondeg.exists_cancel_chars

Let $k$ be algebraically closed of characteristic zero. Let the two trace-nondegenerate representations $r_i$ have dimension $\#n+\#t$ and satisfy $\operatorname{tr}r_i(g)=T(g)+\sum_j\psi_{ij}(g)$. Assume the two families of scalar characters are disjoint. Combine all $r_i$ and $\psi_{ij}$ as a group image $\rho$ in $\prod_{i=0,1}(M_m(k)\times k^t)$. If $x$ in its span satisfies $x\rho(g)x=0$ for every $g$, semiprimeness from trace nondegeneracy makes the matrix components zero. At the identity the scalar components square to zero, so $x=0$. The Wedderburn decomposition gives $\rho=F\circ s$ with $s(G)$ spanning a finite product of matrix algebras. Define $\tau_i$ by taking the matrix trace in group $i$ of $F$ and subtracting the sum of the scalar components in that group. Both $\tau_i$ give $T$ on the corresponding group elements of $s(G)$, so they coincide by linearity. Cyclicity of trace and commutativity of the scalars give $\tau_0(xy)=\tau_0(yx)$. [Wedderburn decomposition of a semiprime span](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l105-exists_wedderburn)

Take a diagonal matrix unit $e=E_{00}$ in any block. If $\tau_0(e)$ is not the image of a natural number, some scalar component $j_i$ of each group $i$ is nonzero on $e$. Otherwise $\tau_i(e)$ would be the trace of an idempotent, hence its rank. A nonzero scalar idempotent is $1$. By $e\,s(g)\,e=(s(g)_{00})e$, evaluating in the two chosen scalar components makes both characters equal to $g\mapsto s(g)_{00}$, contradicting the disjointness assumption. Thus on every such $e$ the value $\tau_0(e)$ comes from a natural number. Also $\tau_0(1)=\#m-\#t=\#n$. Construct the trace-nondegenerate representation of that dimension from the cyclic linear form. Its trace at $g$ is $\tau_0(s(g))=T(g)$. [Constructing a representation from a cyclic trace form](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l55-exists_rep_of_trace) · [Lean source · Cancellation of the disjoint character families](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=49#L33)

### L57 det_aeval_neg_eq_prod_roots

Over an algebraically closed field, polynomials are products of constants and linear factors. For fixed $A$, the desired identity is preserved by polynomial multiplication, since evaluation, determinants, and the product over roots are multiplicative. A constant polynomial gives $c^{\#n}$ on both sides, because the characteristic polynomial has $\#n$ roots with multiplicity. For $q=X-r$, the left side is $\det((-r)I-A)=\chi_A(-r)$ and the right side is $\prod_\lambda(-r-\lambda)$. These agree by the monic factorization of the characteristic polynomial. Factorization of the polynomial therefore proves the general case. [Lean source · Factoring the polynomial into constants and linear terms](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=60#L57)

### L62 trace_pow_eq_sum_roots

Apply the determinant identity to $q(X)=u-(-X)^m$. For each $u\in k$ this gives $\chi_{A^m}(u)=\prod_\lambda(u-\lambda^m)$. Equality of polynomial evaluations over the infinite field gives the factorization of the characteristic polynomial. Thus the new root multiset is given by the powers $\lambda^m$, and its sum is the trace of the matrix power. [Lean source · Characteristic roots of a matrix power](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=65#L62)

### L70 charpoly_eq_mul_of_trace_pow_add

Assume the field is algebraically closed of characteristic zero and $\operatorname{tr}(A^m)=\operatorname{tr}(B^m)+\sum_e\alpha_e^m$ for all $m\ge0$. Let $U$ be the characteristic root multiset of $A$, and let $V$ combine the characteristic roots of $B$ with the $\alpha_e$, keeping multiplicities. The matrix-power trace formula gives equal power sums for the two multisets. Write each as the finitely supported multiplicities of $x\in k$, giving a finite linear relation among distinct functions $m\mapsto x^m$. These are distinct homomorphisms from the additive monoid $\mathbf N$ to the multiplicative monoid of the field, and are linearly independent. In characteristic zero, the natural-number multiplicities embed injectively, so $U=V$. Factoring the monic characteristic polynomials by their roots gives $\chi_A=\chi_B\prod_e(X-\alpha_e)$. [The trace of a matrix power is the power sum of its roots](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l62-trace_pow_eq_sum_roots) · [Lean source · Equality of root multisets from traces of powers](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=76#L70)

### L86 uniformClosure

In the function space with the topology of uniform convergence, take the topological closure of the $K$-linear span of $S$. Regard the resulting submodule as a submodule of the underlying functions. [Lean source · Uniform closure of a linear span](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source#L86)

### L90 mem_uniformClosure

A neighborhood basis for uniform convergence consists of sets of functions satisfying $\|f(x)-g(x)\|\le\varepsilon$ for all $x$, with $\varepsilon>0$. Belonging to the closure means that every such neighborhood meets the span. [Lean source · Neighborhood characterization of the uniform closure](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=92#L90)

### L96 IsApproximatingMonoid

The submonoid $N$ must be closed. For each $\eta>0$, take the finite linear combination $\sum_i c_{\eta,i}x_{\eta,i}$. As $\eta\to0^+$, these combinations must converge uniformly on the submonoid to the first coordinate $t$. [Lean source · Closed submonoid and uniform approximation](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=98#L96)

### L103 isApproximatingMonoid_of_mem_closure

Choose $z$ with $f(z)\ne0$. The uniform-closure criterion gives, for each $\eta>0$, a finite sum $\sum_i a_{\eta,i}y_{\eta,i}$ with $y_{\eta,i}\in S$ and uniform error at most $\eta$ from $f/f(z)$. Let $N$ be the closure of all tuples of common eigenvalues realized by linear operators preserving uniform norm bounds. These tuples form a submonoid: the identity operator gives the identity tuple and composition gives coordinatewise multiplication. The eigenvalue relation also survives composition when some $y_{\eta,i}=0$.

Apply an operator $T$ realizing such a tuple and evaluate at $z$. The uniform bound for $T$ gives error at most $\eta$ between the first eigenvalue and $\sum_i a_{\eta,i}y_{\eta,i}(z)\lambda_{\eta,i}$. For fixed $\eta$, this closed inequality uses only finitely many coordinates and therefore holds on the closure. Take $c_{\eta,i}=a_{\eta,i}y_{\eta,i}(z)$ to get uniform convergence and the required tuple membership. [Lean source · Extending the eigenvalue approximation to the closure](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=113#L103)

### L118 IsApproximatingMonoid.tendstoUniformly_eval

Induct on monomials and addition. For a monomial $a\prod_j X_j^{m_j}$, multiply the elements $f_j^{m_j}$ in $N$ at each parameter. The product remains in $N$, and each coordinate equals the monomial value before including $a$. Apply uniform convergence on $N$ and the uniform continuity of multiplication by $a$. Addition follows by linearity of the finite sum and closure of uniform convergence under addition. [Lean source · Uniform convergence after polynomial evaluation](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=122#L118)

### L126 newtonPoly

Define the polynomials recursively in $j$. Put $N_{0,m}=1$ and $N_{j+1,m}=X_m N_{j,1}-jN_{j,m+1}$ for every $m$. [Lean source · Recurrence defining the Newton polynomials](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=127#L126)

### L129 eval_newtonPoly

Let $p_m$ be the power sums. Induct on $j$ in the recurrence and expand to see that replacing all power sums $p_m$ by $p_m+a^m$ adds $ja\,N_{j,m}(p)+a^mN_{j,1}(p)$ to the value of $N_{j+1,m}$. The same recurrence gives zero constant term for positive-order $N_{j,m}$. Now induct on the multiset. At the empty multiset both sides are zero in positive order and $1$ in order zero. When adjoining $a$, the increment in the formula at $m=1$ is $(j+1)aN_{j,1}(p)$. By induction it is $(j+1)!a e_j$, matching the increment $a e_j$ of $e_{j+1}$ when adjoining $a$, after multiplication by the factorial. [Lean source · Induction on the multiset in Newton's identity](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=135#L129)

### L140 exists_rep_of_pseudo

Let $k$ be algebraically closed of characteristic zero and $d=\#n$. Assume $T$ satisfies every polynomial identity holding for traces of representations of dimension $d$. Extend $T$ linearly to $t:k[G]\to k$. For group-algebra variables, substitute $\sum_g a_g X_g$ for a variable naming $\sum_g a_g g$. The hypothesis then gives the corresponding group-algebra trace identities for $t$. In particular, evaluation on $xy-yx$ gives $t(xy)=t(yx)$. Hence $I=\{x:\forall y,\ t(xy)=0\}$ is a two-sided ideal. Setting $y=1$ shows that $t$ vanishes on $I$, so it descends to a trace form $\tau$ on $Q=k[G]/I$.

To prove $Q$ is finite-dimensional, suppose there are $d^2+1$ linearly independent classes modulo $I$ with representatives $x_i$. Then the linear forms $y\mapsto t(x_i y)$ are independent by the definition of the trace radical. For any equally many $y_j$, the determinant $\det(\operatorname{tr}(\rho(x_i y_j)))$ vanishes for every $\rho:k[G]\to M_d(k)$, because the matrix space has dimension $d^2$. Applying this polynomial trace identity gives $\det(t(x_i y_j))=0$ for all $(y_j)$. The minors criterion now says the linear forms are dependent, a contradiction.

Suppose $x\in Q$ satisfies $x^{m+1}=\lambda^m x$ for every $m\ge0$. Choose a group-algebra representative. On traces of the powers of any matrix of size $d$, the value of $N_{d+1,1}$ is zero, because it is $(d+1)!$ times the elementary symmetric function of order $d+1$. Applying this trace identity gives $N_{d+1,1}((\tau(x^i))_i)=0$. The power relation and the recurrence give the value $\lambda^m\prod_{i=0}^j(\tau(x)-i\lambda)$ for $N_{j+1,m+1}$ on these traces. At $m=0$, a vanishing product in a field gives $\tau(x)=i\lambda$ for some $0\le i\le d$.

Let $\pi:G\to Q$ be the canonical map. If $x\pi(g)x=0$ for all $g$, then each $x\pi(g)$ squares to zero. The preceding conclusion with $\lambda=0$ gives $\tau(x\pi(g))=0$. The group elements span and the trace radical has been quotiented out, so $x=0$. Write $\pi=F\circ s$ by the Wedderburn decomposition. Then $\tau\circ F$ is a cyclic form on a finite product of matrix algebras. Each diagonal matrix unit maps to an idempotent, so $\lambda=1$ shows its trace comes from a natural number. The identity $X_1-d=0$ gives trace $d$ on the unit. Construct the trace-nondegenerate representation of dimension $d$ from this cyclic form. Its trace at $g$ equals $\tau(\pi(g))=T(g)$. [Constructing a representation from a cyclic trace form](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l55-exists_rep_of_trace) · [Lean source · Semisimple decomposition and representation of the pseudocharacter](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=170#L140)

### L175 exists_trace_limit

Fix $g$. For each $\eta>0$, the finite weighted sums along $F(g)$ converge because their individual coordinates converge. The uniform estimate on $N$ approximates the first coordinate by these sums with error tending uniformly to zero. Thus on the product of $F(g)$ with itself, the difference of first coordinates tends to $0$. The filter is proper, so the first coordinate defines a Cauchy filter. It is eventually in the complete set $L$, giving a limit $T(g)\in L$. Together with the trace limits in the other coordinates and closedness of $N$, this gives $p_g=(T(g),(\operatorname{tr}r_i(g))_i)$ in $N$.

On all $p_g$, uniform approximation makes $T$ the uniform limit of finite weighted sums of continuous functions, hence continuous. If a polynomial $D$ in trace variables vanishes on every trace of the given dimension, evaluating $D$ at each existing representation coordinate gives zero. Uniform convergence after polynomial evaluation sends those zero weighted sums to $D(T)$, so $D(T)=0$. The pseudocharacter construction yields a trace-nondegenerate representation $R$ with trace $T$. The continuity lemma for traces gives continuity of $R$, and $p_g\in N$ supplies the required membership condition. [Constructing a representation from a pseudocharacter](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l140-exists_rep_of_pseudo) · [A continuous trace gives a continuous representation](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l159-istracenondegcontinuous_of_trace) · [Lean source · The trace limit and its representation](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=187#L175)

### L189 det_one_sub_smul_eq_prod_roots

In the determinant identity take $q(X)=1+cX$. Its matrix value at $-N$ is $1-cN$, and its scalar value at $-\lambda$ is $1-c\lambda$. [Lean source · Substitution into the root product for the determinant](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=191#L189)

### L193 finsum_image_eq_zero_of_fibers

Group the sum over the finite set $S$ by the fibres of $\psi$. For $c\in\psi(S)$ the restricted fibre is finite and nonempty. By hypothesis each contribution $G(t)/D$ equals $F(c)/\#\psi^{-1}(c)$ with the fibre restricted to $S$, so the fibre total is $F(c)$. The sum over the image is therefore $(\sum_{t\in S}G(t))/D=0$. With Lean's convention that division by zero gives zero, this calculation also covers $D=0$. [Lean source · Summing by the nonempty fibres](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=198#L193)
