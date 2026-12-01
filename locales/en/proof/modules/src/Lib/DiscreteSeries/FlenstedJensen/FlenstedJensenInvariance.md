# Analyticity and splitting independence of the Flensted–Jensen integral

Write $m_w$ for the product of weighted principal minors, put $\mu=\lambda+\rho$ and $\Lambda=\mu-2\rho_c$, and let $K$ be the compact subgroup of the signed unitary group. A matrix is strictly accretive if its Hermitian real part is positive definite. [Weighted principal minors and the coefficient integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen)

### L15 twoRho_lt_twoRho

For each $j$, the term $\mathbf 1_{l_j<t}-\mathbf 1_{t<l_j}$ is nondecreasing in $t$. If $l_a<l_b$, increasing $t$ from $l_a$ to $l_b$ strictly increases at least the term with $j=a$. Summing over $j$ gives $2\rho_a<2\rho_b$. [Lean source · Comparing the counting contributions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=16#L15)

### L18 analyticAt_matrix_inv

If $\det s\ne0$, the matrix $s$ lies in the open set of invertible matrices. The inverse is the adjugate divided by the determinant, hence analytic near the point. The formal proof uses analyticity of inversion on units and identifies it with the nonsingular matrix inverse. [Lean source · Applying analyticity of inversion at an invertible matrix](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=19#L18)

### L21 fderiv_eq_of_borel_equivariant

Let $D$ be the complex derivative of $f$ at $s$. Suppose the right triangular parameters satisfy $f(c(b))=\operatorname{diagChar}_w(b)f(s)$. The specified curve is $s+tv=c(I+t E_{ij})$, with $i,j$ of the same sign and $E_{ij}$ in an allowed triangular direction. The triangular multiplier remains invertible for small $t$. When $i\ne j$, all diagonal entries are $1$, so the derivative along the curve is zero. When $i=j$, the only varying factor is $(1+t)^{w_i}$ with derivative $w_i$. Comparing with $D(v)$ gives $\mathbf 1_{i=j}w_i f(s)$. [Lean source · Differentiating the diagonal character along a matrix unit](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=29#L21)

### L33 isAnalyticFamily_flenstedJensen

Assume $a(x)$ is analytic near the unitary element $g$ and $a(g)$ is the signed block-diagonal part of $g$. At $g$, the matrix $a(g)$ is invertible, and $a(g)^{-1}g$ is strictly accretive. Unitary conjugation by $k\in K$ preserves this property, and its principal submatrices are strictly accretive. Thus the denominator minors are nonzero. Temporarily take $k$ and $k^*$ as independent matrix variables. The weighted minors, inversion, and division then give an analytic expression near each point. Restrict the two compact parameters back to $k,k^*$ to obtain a family analytic in $x$ with continuous compact-group parameter. [Lean source · Checking the analytic family with independent matrix parameters](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=38#L33)

### L42 HCParam.analyticAt_dsCoeff

Take $a(x)$ to be the signed block-diagonal projection. It is continuous complex linear, hence analytic, and satisfies the preceding value condition at $g$. Integration over the compact parameter preserves analyticity. Dividing by the fixed squared $K$-type norm proves that $\psi_\lambda$ is analytic at every unitary matrix. [Holomorphic integration over a compact parameter](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l22-isanalyticfamilyanalyticat_integral) · [Lean source · Using the standard splitting and integrating the analytic family](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=43#L40)

### L49 HCParam.HasGap.paramAddRho_lt_iff

If $l_i<l_j$, then $2\rho_i<2\rho_j$, so $l_i+2\rho_i<l_j+2\rho_j$. The gap condition makes these numerators even. Division by two gives $\mu_i<\mu_j$. For the converse, distinctness and the order preservation just proved exclude the opposite order and equality. [Lean source · Comparing the parameters before and after adding the root contribution](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=50#L49)

### L52 HCParam.HasGap.isKDominant_neg_paramAddRho

If $l_i<l_j$, the preceding result gives $\mu_i<\mu_j$ and hence $-\mu_i>-\mu_j$. This is dominance of $-\mu$ for the order $l$ on the full compact group. [Lean source · Negating the order comparison](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=53#L52)

### L57 HCParam.HasGap.isKDominant_lowestKType

Suppose $i,j$ have the same sign and $l_j<l_i$. Let $r_a$ count all parameters below $l_a$, and let $r_a^c$ count those of the same sign below it. Distinctness gives a full root-sum difference of $2(r_i-r_j)$ and a compact root-sum difference of $2(r_i^c-r_j^c)$. Thus

$$
(2\Lambda_j-l_j)-(2\Lambda_i-l_i)
=-2(r_i-r_j)+4(r_i^c-r_j^c)
\le 2(r_i-r_j).
$$

The $l_a$ all have the same parity. At most $(l_i-l_j)/2$ of them lie in $[l_j,l_i)$, so $2(r_i-r_j)\le l_i-l_j$. Substitution gives $\Lambda_j\le\Lambda_i$, precisely $K$-dominance for the order $-l$. [Lean source · Embedding two copies of the count into the integer interval](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=62#L55)

### L67 flenstedJensen_eq_of_accretive

Fix $g$ and suppose $a,b$ are signed block-diagonal matrices with $a^{-1}g,b^{-1}g$ strictly accretive. Strict accretivity makes these products invertible, hence $a,b,g$ are invertible. The inverses of the products are strictly accretive as well, so $a,b$ belong to the block-diagonal part of $\mathcal C=\{A:\operatorname{Re}(g^{-1}A)\succ0\}$. The inverse-matrix identity for negated weights and $k^*=k^{-1}$ rewrite the integral as [Strict accretivity and inversion](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l221-matrixisaccretivedet_ne_zero_and_inv_mul)

$$
\frac1{c_\Lambda}\int_K\Phi(A,k)\,dk,\qquad
\Phi(A,k)=\frac{m_\Lambda(Ak)m_\Lambda(k^{-1})}
{m_\mu(k^{-1}g^{-1}Ak)}.
$$

The domain $\mathcal C$ is convex since positive definite Hermitian real parts remain so under convex combinations. It suffices to show that the integral has derivative zero in every block-diagonal direction. The analytic family with compact parameter can first be differentiated as a continuous-function-valued map and then integrated by the continuous linear integral functional. Thus differentiation under the integral is valid. [Lean source · Rewriting the integral, obtaining the convex domain, and differentiating inside it](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=87#L64)

Fix a direction $X$ and set $Y=(Ak)^{-1}Xk$. It is still signed block diagonal, and $X=\sum_{ij}Y_{ij}AkE_{ij}k^{-1}$. For a same-sign matrix unit with $l_j\le l_i$, use the curve $A+tAkE_{ij}k^{-1}$. The corresponding matrices in the numerator and denominator are both multiplied on the right by $I+tE_{ij}$. Since $\Lambda,\mu$ are dominant for $-l$, the triangular transformation law gives relative weight $\Lambda-\mu=-2\rho_c$. Only the diagonal directions contribute, with sum $-\Phi(A,k)\sum_i2\rho_{c,i}Y_{ii}$. [Triangular transformation of weighted principal minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l26-iskdominantweightminors_mul_borel) · [Lean source · Expanding the direction and applying the triangular transformation law](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=116#L107)

For the other half of same-sign matrix units, with $l_i<l_j$, set $P_{ij}(k)=\Phi(A,k)Y_{ij}(k)$. Right Haar invariance makes $\int_K P_{ij}(kb)\,dk$ constant for $b\in K$. The integral is analytic near the identity. Its complex derivative vanishes along the compact Lie algebra and therefore on its complex span, including $E_{ij}$. With $b=I+tE_{ij}$, the opposite triangular transformation law gives $\Phi(A,kb)=\Phi(Ak b k^{-1},k)$. Also [Opposite triangular transformation of weighted principal minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l34-iskdominantweightminors_oppborel_mul)

$$
Y_{ij}(kb)=(b^{-1}Yb)_{ij}
=Y_{ij}+t(Y_{ii}-Y_{jj})-t^2Y_{ji}.
$$

Hence the integral of $Y_{ij}D_A\Phi[AkE_{ij}k^{-1}]$ equals the integral of $-\Phi(A,k)(Y_{ii}-Y_{jj})$. Summing over this half gives $\sum_{l_i<l_j,\ \varepsilon_i=\varepsilon_j}(Y_{ii}-Y_{jj})=-\sum_i2\rho_{c,i}Y_{ii}$, which cancels the diagonal contribution. The integral has derivative zero, so it is constant along each segment in the convex domain. Substituting $a,b$ gives equality for the two splittings. [Lean source · Vanishing derivative by right Haar invariance](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=106#L88) · [Lean source · Combining the two triangular contributions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=116#L107)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=116#L67)

### L121 dsCoeff_eq_flenstedJensen

For a unitary matrix $g$, the standard splitting uses its signed block-diagonal part $a_0$, with $a_0^{-1}g$ strictly accretive. The proposed $a$ satisfies the splitting independence hypotheses, so $\mathcal J_\lambda(a_0,a_0^{-1}g)=\mathcal J_\lambda(a,a^{-1}g)$. The left side defines $\psi_\lambda(g)$. [Lean source · Comparing the standard block splitting with the given one](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=123#L118)
