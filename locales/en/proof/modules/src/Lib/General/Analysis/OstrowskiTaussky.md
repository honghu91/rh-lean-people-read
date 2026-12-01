# Elementary estimates, strong integrals, and the Ostrowski–Taussky inequality

The last inequality transfers a positive semidefinite lower bound for the Hermitian part to a lower bound for the absolute determinant of a complex matrix. [Application of the determinant inequality to a real-place volume lower bound](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean)

### L12 le_totient_mul_log

Let $n\ge1$ and list its distinct prime divisors as $p_1<\cdots<p_k$. Since $p_i\ge i+1$, we have

$$
\frac{\varphi(n)}{n}=\prod_{i=1}^k(1-p_i^{-1})
\ge\prod_{i=1}^k\frac{i}{i+1}=\frac1{k+1}.
$$

Also $n\ge\prod_i p_i\ge2^k$, so $k\log2\le\log n$. Using $\log2\ge1/2$ gives $k\le2\log n$, hence $n\le\varphi(n)(2\log n+1)$. When $n=1$ the prime product is empty and the same bound holds. [Lean source · Comparing the product of prime divisors, Euler's totient, and the logarithm](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=19#L12)

### L26 genericSchur

Take a generic monic polynomial of degree $a$ with independent variables in an integer polynomial ring as its lower coefficients. Divide each $T^{l_j}$ by it and place the coefficients of the remainder of degree less than $a$ in column $j$. The determinant of this coefficient matrix is the generic Schur polynomial used here. [Lean source · Determinant of the monic remainder coefficient matrix](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=26#L24)

### L30 rootCoeffEval

For a multiset $s$ of roots, form $P_s(T)=\prod_{r\in s}(T-r)$. Sending the $i$th generic coefficient variable to the coefficient of $T^i$ in $P_s$ defines a specialization homomorphism from the integer polynomial ring to the coefficient ring. [Lean source · Specializing each variable to a coefficient of the product of root factors](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=31#L28)

### L33 rootCoeffEval_map

For a ring homomorphism $f:R\to S$, the monic polynomial obtained from the images of the roots in $S$ is obtained by applying $f$ to every coefficient of $P_s$ and viewing them in $S$. Since specialization is compatible with the ring operations, specialization at the image roots equals specialization at the original roots followed by $f$. [Lean source · Ring homomorphisms preserve polynomial products and map coefficients](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=34#L33)

### L36 rootCoeffEval_genericSchur_mul_det

Over an integral domain, specialize the generic monic polynomial to the product of root factors for a multiset of roots $r_i$. Remainders under monic division are compatible with coefficient specialization. Let $C$ be the specialized remainder coefficient matrix and $V_{ik}=r_i^k$ the Vandermonde matrix. The monic divisor vanishes at each $r_i$, so $T^{l_j}$ and the remainder agree at $r_i$, giving $(VC)_{ij}=r_i^{l_j}$. Taking determinants yields

$$
\det V\cdot \operatorname{rootCoeffEval}(s)(\operatorname{genericSchur}(l))
=\det(r_i^{l_j})_{i,j}.
$$

The multiplicative identity also holds for repeated roots. [Lean source · Identifying the matrix product by evaluating the remainders at the roots](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=42#L36)

### L45 Subgroup.IsOpen

A subgroup $U$ is open if its underlying set is open in the topology of the ambient group. [Lean source · Topological definition of an open subgroup](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=46#L44)

### L50 IsCompact.eventually_forall_mem

Let $K$ be compact and $f$ jointly continuous. Suppose $W$ is a neighborhood of $f(x_0,y)$ for each $y\in K$. For each $y$, continuity gives a neighborhood $U_y$ of $x_0$ and an open neighborhood $V_y$ of $y$ with $f(U_y\times V_y)\subseteq W$. Choose finitely many $V_y$ covering $K$ and intersect the corresponding $U_y$. The intersection is a single neighborhood of $x_0$ that works for all of $K$. [Lean source · Making the neighborhood condition uniform by compactness](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=53#L48)

### L55 Ideal.mk_span_eq_iff_dvd_sub

In the quotient by the principal ideal $(a)$, the images of $x$ and $y$ coincide exactly when $x-y\in(a)$. Membership in this ideal means that some $r$ satisfies $x-y=ar$, which is $a\mid(x-y)$. [Lean source · Expanding equality of quotient classes and principal ideal membership](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=56#L55)

### L63 strongIntegral

For a family of operators $F(y)$, first form the function $x\mapsto\int F(y)x\,d\mu(y)$ by integrating its value on each vector. If this is the underlying function of a bounded linear operator, take that operator. Lean uses a chosen inverse for the coercion to underlying functions, yielding a default choice in the absence of such an operator. [Lean source · Taking the operator preimage of the vectorwise integral](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=63#L61)

### L66 rep_apply_apply

The monoid homomorphism $\rho$ carries a product to composition of operators, so $\rho(gh)v=\rho(g)(\rho(h)v)$. [Lean source · Applying the multiplicativity of the operator homomorphism to a vector](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=67#L65)

### L69 HasDerivAt.map_clm

A continuous complex-linear map $L$ also acts as a continuous real-linear map. Composing with a differentiable curve in a real parameter, the chain rule takes the derivative $f'(t)$ to $L(f'(t))$. [Lean source · Restricting scalars to the reals and applying the chain rule](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=70#L69)

### L74 strongIntegral_apply

Let $X,Z$ be Banach spaces and assume $F(\cdot)x$ is integrable for every $x$. Define the linear map

$$
A:X\to L^1(\mu;Z),\qquad A x=[F(\cdot)x].
$$

Suppose $x_j\to x$ and $Ax_j\to h$ in $L^1$. The latter sequence has a subsequence converging almost everywhere to $h$. By continuity of $F(y)$, for almost every $y$ the same subsequence of $F(y)x_j$ tends to $F(y)x$. Uniqueness of the limit gives $h=Ax$. The graph of $A$ is closed, so the closed graph theorem makes $A$ continuous. Composing with the bounded integration map on $L^1$ produces the bounded linear operator $x\mapsto\int F(y)x\,d\mu(y)$. This is the strong integral, which therefore takes the displayed integral as its value on each $x$. [Definition of the strong integral](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l63-strongintegral) · [Lean source · The closed graph in $L^1$ makes the vectorwise integral a bounded operator](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=79#L72)

### L84 l2_opNorm_single

A matrix with sole entry $c$ at $(i,j)$ sends $v$ to $cv_j e_i$. Its operator norm is at most $|c|$, and the unit vector $e_j$ attains this bound. Thus its norm is exactly $|c|$. [Lean source · Computing the operator norm using the Gram matrix of a single-entry matrix](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=86#L84)

### L88 l2_opNorm_le_of_apply

Write the matrix as the sum of its single-entry matrices. If the absolute value of each entry is at most $M$, the preceding formula and the triangle inequality give $\|A\|\le\sum_{i,j}|A_{ij}|\le mnM$. [Lean source · Summing the norms of the single-entry matrices](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=90#L88)

### L92 norm_apply_le_l2_opNorm

Entry $(i,j)$ is coordinate $i$ of the vector $Ae_j$. A coordinate's absolute value is at most the Euclidean norm, and $\|Ae_j\|\le\|A\|\|e_j\|=\|A\|$. [Lean source · Applying the operator norm bound to a standard basis vector](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=93#L92)

### L97 ostrowski_taussky

Let $H,\Theta$ be complex matrices of order $N$, with $H\succeq0$ and $\Theta+\Theta^*-H\succeq0$. If $\det H=0$, the claimed inequality follows immediately. If $\det H\ne0$, then $H$ is positive definite. Put $T=2H^{-1}\Theta$. For any eigenvalue $\lambda$ and nonzero eigenvector $v$ one has $2\Theta v=\lambda Hv$. Multiplying on the left by $v^*$ and taking real parts gives

$$
2\Re(v^*\Theta v)=(\Re\lambda)v^*Hv.
$$

Since $\Theta+\Theta^*-H\succeq0$, the left side is at least $v^*Hv$. Positive definiteness gives $v^*Hv>0$, so dividing by this factor gives $\Re\lambda\ge1$, hence $|\lambda|\ge1$. The determinant is the product of the eigenvalues with their algebraic multiplicities, so

$$
1\le|\det T|=\frac{2^N|\det\Theta|}{|\det H|}.
$$

Rearranging gives $|\det H|\le2^N|\det\Theta|$. [Lean source · Bounding the real parts of all eigenvalues of $2H^{-1}\Theta$ and taking the determinant](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=106#L95)
