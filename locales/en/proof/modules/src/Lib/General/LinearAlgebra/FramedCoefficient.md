# Matrix logarithms, Lagrange weights, and coefficients in a new frame

The first part uses the Frobenius norm to prove a determinant formula involving the matrix logarithm near the identity. The interpolation weights then turn powers of integer nodes into columns with a prescribed Gram matrix. Finally we transport matrix coefficients and their convolution identities from a diagonal Hermitian form to a general frame. [Using interpolation weights to construct a frame at a Bessel peak](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l108-issteepexists_istwofactor_besselpairhom)

### L15 intDiagonal

Embed the entries of the integer vector $w$ in $\mathbb C$ and place them on the diagonal, with zero off the diagonal. This gives $\operatorname{diag}(w)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=15#L14)

### L17 frobenius_norm_sq_eq_sum

The Frobenius norm is the Euclidean norm of the vector of all matrix entries, so $\|X\|_{\rm F}^2=\sum_{i,j}|X_{ij}|^2$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=18#L17)

### L20 norm_trace_mul_le

Expand $\operatorname{tr}(XY)=\sum_{i,j}X_{ij}Y_{ji}$ as the Frobenius inner product $\langle X^*,Y\rangle$. Taking its modulus and applying Cauchy–Schwarz yields $|\operatorname{tr}(XY)|\le\|X\|_{\rm F}\|Y\|_{\rm F}\le\rho\sigma$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=22#L20)

### L24 trace_star_mul_self_eq_norm_sq

Expand $(X^*X)_{jj}=\sum_i|X_{ij}|^2$ and sum over $j$. This gives $\operatorname{tr}(X^*X)=\|X\|_{\rm F}^2$, with the real right side included into the complex numbers. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=25#L24)

### L27 frobenius_norm_mul_of_unitary

If $X^*X=I$, then $(XY)^*(XY)=Y^*Y$ by substituting $X^*X=I$. Taking traces gives equality of squared Frobenius norms, so the nonnegative square roots satisfy $\|XY\|_{\rm F}=\|Y\|_{\rm F}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=28#L27)

### L30 norm_smul_le_of_le_one

If $0\le\rho\le1$ and $\|X\|_{\rm F}\le\sigma$, then $\|\rho X\|_{\rm F}=\rho\|X\|_{\rm F}\le\sigma$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=31#L30)

### L33 inv_one_add_bounds

For $\|X\|_{\rm F}\le\sigma\le1/2$, the Neumann series makes $I+X$ invertible and gives

$$
(I+X)^{-1}-I=\sum_{j\ge1}(-X)^j.
$$

Submultiplicativity of the Frobenius norm bounds the right side by $\sigma/(1-\sigma)\le2\sigma$. Invertibility gives a nonzero determinant and both inverse identities. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=39#L33)

### L42 logOneAdd

Define $\mathcal L(X)=\int_0^1 (I+sX)^{-1}X\,ds$. If $\|X\|_{\rm F}<1$, the Neumann series converges uniformly on the segment and can be integrated term by term, giving $\mathcal L(X)=\sum_{j\ge1}(-1)^{j-1}X^j/j$. This is the logarithm of $I+X$ near the identity. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=42#L41)

### L44 trace_mul_logOneAdd

If $\|X\|_{\rm F}\le1/2$, each $I+sX$ with $0\le s\le1$ is invertible. Inversion is continuous along the segment, and continuity on the compact interval gives integrability. Moving the continuous linear map $Y\mapsto\operatorname{tr}(DY)$ outside the integral gives

$$
\int_0^1\operatorname{tr}\bigl(D(I+sX)^{-1}X\bigr)\,ds
=\operatorname{tr}\bigl(D\mathcal L(X)\bigr).
$$

[Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=48#L44)

### L52 det_one_add_eq_exp_trace_logOneAdd

Put $A(t)=I+tX$ and $L(t)=\int_0^t\operatorname{tr}(A(s)^{-1}X)\,ds$. The matrix $A(t)$ is invertible for $0\le t\le1$. Jacobi's formula and the fundamental theorem of calculus give

$$
\frac{d}{dt}\det A(t)=\det A(t)\operatorname{tr}(A(t)^{-1}X),
\qquad
L'(t)=\operatorname{tr}(A(t)^{-1}X).
$$

The derivative of $\det A(t)\exp(-L(t))$ is therefore zero. Its value at $t=0$ is one, hence it is one at $t=1$. Taking $D=I$ in L44 gives $L(1)=\operatorname{tr}(\mathcal L(X))$, so $\det(I+X)=\exp(\operatorname{tr}\mathcal L(X))$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=63#L50)

### L65 norm_logOneAdd_le

If $\|X\|_{\rm F}\le1/2$, apply L33 to $sX$ to get $\|(I+sX)^{-1}-I\|_{\rm F}\le2s\|X\|_{\rm F}$. Consequently

$$
\|(I+sX)^{-1}X\|_{\rm F}
\le \bigl(1+2s\|X\|_{\rm F}\bigr)\|X\|_{\rm F}
\le 2\|X\|_{\rm F}.
$$

Integrating over an interval of length one gives $\|\mathcal L(X)\|_{\rm F}\le2\|X\|_{\rm F}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=67#L65)

### L69 norm_proj_mul_le

Suppose $P=P^*=P^2$. Then $U=2P-I$ is unitary and $PX=(X+UX)/2$. Unitary multiplication preserves the Frobenius norm, so the triangle inequality gives $\|PX\|_{\rm F}\le\|X\|_{\rm F}\le\rho$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=71#L69)

### L77 coordProj

Given a coordinate predicate $p$, put one at the diagonal entries with $p(i)$ and zero elsewhere. This gives the coordinate projection. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=77#L75)

### L79 isStarProjection_coordProj

The coordinate projection is real diagonal with entries in $\{0,1\}$. It equals its conjugate transpose and its square. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=80#L79)

### L82 norm_entryMask_le

Keep the matrix entries satisfying the predicate and replace the rest by zero. The squared Frobenius norm keeps only a subset of the original nonnegative terms, so the norm cannot increase. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=83#L82)

### L85 isAccretive_of_norm_sub_one_lt

If $\|X-I\|_{\rm F}<1$, then for every nonzero $v$ we have

$$
\Re(v^*Xv)\ge
\|v\|^2-\|X-I\|_{\rm F}\|v\|^2>0.
$$

The operator norm is at most the Frobenius norm, giving this estimate. Hence the Hermitian part of $X$ is positive definite. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=89#L85)

### L91 flenstedJensen_shift_eq_conj

Write $\Xi(A,Z)$ for the Flensted–Jensen integral and set $B=I-u$. A nonzero $u_{ij}$ can only occur in a same-sign block with $\ell_i<\ell_j$. Thus $B$ is block diagonal by sign, upper triangular within each block in the order of $\ell$, and has all diagonal entries equal to one. Suppose the Hermitian parts of $X,BX$ are positive definite. Invariance under the choice of factorization gives $\Xi(I,BX)=\Xi(B,X)$. Left multiplication by $B$ multiplies the lowest $K$-type weight minor by the diagonal character, which is one because the diagonal of $B$ is all ones. Thus $\Xi(B,X)=\Xi(I,X)$. [Independence of factorization for accretive matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l67-flenstedjensen_eq_of_accretive) · [Transformation of weight minors under triangular matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l34-iskdominantweightminors_oppborel_mul)

In the integral for $\Xi(I,Z)$, the numerator is the squared modulus of the compact weight minor. Replacing $Z$ by $Z^*$ conjugates the denominator since the principal minors commute with conjugate transpose in this sense. The normalizing constant is real, so $\Xi(I,Z^*)=\overline{\Xi(I,Z)}$. Combining the identities gives $\Xi(I,(BX)^*)=\overline{\Xi(I,X)}$. [The normalized integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=98#L91)

### L106 exists_lagrange_weights

Let $x_0,\ldots,x_{M-1}$ be strictly decreasing integer nodes. For index $k$, in the product $d_k=\prod_{j\ne k}(x_k-x_j)$, exactly $k$ factors are negative. Its modulus is a positive integer, so $c_k=\sqrt{|d_k|}$ satisfies $c_k\ge1$ and $d_k=(-1)^k c_k^2$. For a polynomial $P$ of degree less than $M$, Lagrange interpolation gives

$$
P(T)=\sum_{k=0}^{M-1}P(x_k)
\frac{\prod_{j\ne k}(T-x_j)}{d_k}.
$$

The coefficient of $T^{M-1}$ in each numerator is one, so $[T^{M-1}]P=\sum_k(-1)^k P(x_k)/c_k^2$. With an empty node set the degree condition allows only the zero polynomial, so the identity holds there as well. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=112#L102)

### L117 SignFrame

A signed frame is an invertible matrix $p$ with $p^*Jp=\operatorname{diag}(\varepsilon)$. Thus the columns of $p$ have the prescribed Gram signs for the form $J$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=117#L116)

### L123 frameEquiv

If $g^*Jg=J$, rewrite it in the basis $p$ to show that $p^{-1}gp$ preserves $\operatorname{diag}(\varepsilon)$. The reverse map is conjugation by $p$. The maps are continuous inverse group homomorphisms, giving a topological group isomorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=123#L121)

### L126 HCParam.psiInFrame

Evaluate the coefficient of the diagonal form at $p^{-1}gp$ to obtain the coefficient in the frame, $\psi_{\rm fr}(g)=\psi_\ell(p^{-1}gp)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=126#L125)

### L129 continuous_psiInFrame

The coefficient for the diagonal form and the frame isomorphism are continuous, so their composite $\psi_{\rm fr}$ is continuous. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=130#L128)

### L132 measurePreserving_frameEquiv

The frame $p$ carries $J$ to $\operatorname{diag}(\varepsilon)$. The change of frame formula for compact-dual Haar measures applies to this isometry of forms and preserves the chosen normalization under conjugation. Thus $g\mapsto p^{-1}gp$ is measure preserving. [Change of frame for compact-dual Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l173-measurepreserving_haaru) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=133#L132)

### L135 integral_comp_frameEquiv

Make the measure-preserving change of variables. The integral on $U(J)$ of a function pulled back along the frame isomorphism equals the integral of the original function on the group of the diagonal form. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=137#L135)

### L142 isIdempotentKernel_psiInFrame

Under the large-gap hypothesis, the discrete series kernel for parameter $-\ell$ is a minimal idempotent kernel. The conjugate-parameter identity writes it as $\deg_\ell\psi_\ell$. Pull it back along the frame isomorphism. The isomorphism preserves continuity, conjugation under inversion, and the value at the identity. The measure-preserving substitution preserves integrability and the convolution identity. Thus $\deg_\ell\psi_{\rm fr}$ satisfies all idempotent kernel conditions. [Kernel formula for the conjugate parameter](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l21-conj_dskernel_neg) · [Idempotence on the diagonal form](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l64-hcparamhaslargegapisidempotentkernel_dskernel) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=147#L139)
