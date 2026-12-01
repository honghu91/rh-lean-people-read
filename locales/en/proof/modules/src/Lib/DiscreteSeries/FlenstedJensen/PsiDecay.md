# Coefficient decay from inequalities for principal minors

### L12 weightMinors_pos

Every principal submatrix of a positive-definite matrix is positive definite, so its determinant is strictly positive. The empty principal minor is $1$. Each factor of the weighted minor is one of these positive numbers or its quotient by the positive full determinant. Only finitely many factors contribute, so the product is strictly positive. [Lean source · positivity of each factor of the finite product](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=14#L12)

### L20 norm_dsCoeff_sq_mul_det_pow_le_one

Let $c\le h$ be a natural number, where $h$ is the parameter gap. First let $z$ be a positive-definite element of the signed unitary group and let $a$ be its block diagonal part. By $z^{-1}=JzJ$, we have $a=(z+z^{-1})/2$ positive definite. Positivity and unitary preservation of the signed form give $\det z=1$. Write $\mu=\lambda+\rho$ and use $m_{\mu+c}(a)=(\det a)^c m_\mu(a)$. For an integer threshold $t$ put $P=\{i:\mu_i\ge t\}$, $Q=\{i:\mu_i+c\ge t\}$, and $D=Q\setminus P$. The parameters at indices in $D$ lie in the half-open interval $[t-c,t)$. The $\mu$ values for opposite signs differ by at least $h$ because $2\rho$ is ordered with $l$. Therefore $D$ has just one sign when nonempty. The principal block of $a$ on $D$ equals that of $z$. [Lean source · writing the determinant power as a weight shift](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=34#L18)

Write $\Delta_S$ for the principal minor on $S$. Jacobi's complementary minor formula gives $\Delta_Q(z^{-1})=\Delta_{Q^c}(z)$. Apply Fischer's inequality to the disjoint blocks $P,Q^c$ of $z$, then use the same complementary minor formula and the signed conjugacy of the matrix and its inverse to obtain

$$
\Delta_P(z)\Delta_Q(z^{-1})
\ \ge\ \Delta_{P\cup Q^c}(z)=\Delta_D(z)=\Delta_D(a).
$$

A second Fischer inequality for the disjoint blocks $P,D$ of $a$ gives $\Delta_Q(a)\le\Delta_P(a)\Delta_D(a)$. Hence each threshold satisfies $\Delta_Q(a)/\Delta_P(a)\le\Delta_P(z)\Delta_Q(z^{-1})$. Multiply over a finite interval containing all contributing thresholds. Since $\det z=\det z^{-1}=1$ and $z^{-1}$ has the same weighted minors as $z$, the result is $(\det a)^c\le |m_{-\mu}(z)|^2$. [Fischer's inequality](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l116-fischer_inequality) · [Jacobi's complementary minor formula](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l140-jacobi_complementary_minor) · [Lean source · comparing the principal minors at every threshold](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=38#L30)

For arbitrary $g$ use the polar decomposition $g=kz$ with $k\in K$. The block diagonal determinant has the same modulus as that of $a$. The polar integral has denominator $m_{-\mu}(u^*zu)$. Conjugating by $u\in K$ preserves positive definiteness and the modulus of the block determinant. The previous comparison thus gives the uniform lower bound $|\det a|^{c/2}$ for the denominator's modulus. The numerator factors are $m_\Lambda(ku)$ and $\overline{m_\Lambda(u)}$. Cauchy–Schwarz and the translation invariance of compact Haar measure bound the integral of their product in absolute value by $c_\Lambda$. Canceling the normalization constant gives $|\psi_\lambda(g)|^2|\det a_g|^c\le1$. [Polar decomposition integral for the coefficient](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l28-dscoeff_polar) · [Lean source · bounding the denominator and integrating](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=48#L39)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=48#L20)

### L52 norm_dsCoeff_le_pow

For a nonempty coordinate set, the block diagonal determinant obeys $|\det a_g|\ge(\|g\|/2)^2$ with the operator norm. Its right-hand side is positive since the matrix is invertible. Substituting into the previous bound gives $|\psi_\lambda(g)|^2\le (2/\|g\|)^{2c}$. Taking the nonnegative square root gives $|\psi_\lambda(g)|\le(2/\|g\|)^c$. [Operator-norm estimate for the block determinant](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean#l19-sq_le_norm_det_blockdiagpart) · [Lean source · substituting the determinant bound and taking square roots](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=54#L50)
