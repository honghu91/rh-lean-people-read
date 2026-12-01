# Gaussian shape of discrete series coefficients near the identity

### L16 gapWeightedNormSq

For an integral weight vector $w$ and a matrix $X$, define $\mathcal D_w(X)=\sum_{i,j}|w_i-w_j||X_{ij}|^2$. An entry receives greater weight in the square sum when its row and column weights are farther apart. [Lean source · Define the weighted matrix square sum](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=16#L15)

### L18 sum_norm_lie_coordProj_sq

Let $a=\sum_i|w_i|$ and let $P_t$ project onto the coordinates with $w_i\ge t$. The $(i,j)$ entry of $[P_t,X]$ is $(\mathbf1_{w_i\ge t}-\mathbf1_{w_j\ge t})X_{ij}$. Among the integers $-a<t\le a$, precisely $|w_i-w_j|$ separate the two coordinates. Summing the squares over entries and thresholds gives $\sum_t\|[P_t,X]\|^2=\mathcal D_w(X)$ for the Frobenius norm. Likewise $X_{ii}$ appears in $\operatorname{tr}(P_tX)$ at exactly $w_i+a$ thresholds, so $\sum_t\operatorname{tr}(P_tX)=\sum_i(w_i+a)X_{ii}$. [Lean source · Exchange sums and count the thresholds](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=25#L18)

### L27 norm_weightMinors_sq_le_exp

For a compact group element $k$, the weight-minor product $m_w(k)$ is the product of the threshold minors $\Delta_{P_t}(k)$ times a power of the determinant. The determinant has modulus $1$. Fix a projection $P=P_t$ and set $B=(I-P)kP$. Unitarity $k^*k=I$ gives

$$
|\Delta_P(k)|^2=\det(I-B^*B)\le \exp(-\operatorname{tr}(B^*B)).
$$

Each eigenvalue of $B^*B$ lies in $[0,1]$, so $1-\lambda\le e^{-\lambda}$ gives the bound for each determinant factor. Unitarity makes the two off-diagonal blocks relative to $P$ have equal Frobenius norms. Hence $\operatorname{tr}(B^*B)=\|[P,k]\|^2/2$. Multiply over the thresholds and use the preceding identity to get $|m_w(k)|^2\le\exp(-\mathcal D_w(k)/2)$. [Lean source · Use the eigenvalues of the compressed matrix and the commutator norm](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=41#L27)

### L48 dsCoeff_gaussian_shape

Assume the rank $n\ge1$. The parameter $l$ satisfies the large-gap condition, including injectivity, parity, and a gap of at least $500n^3+A$ between half-parameter entries of opposite sign in the signature. Suppose $|l_i|\le L$, the Frobenius norm of $X=g-I$ satisfies $\|X\|\le\delta$, and $T\ge\max\{1,n^2,n^2\log(n+L+1)\}$ with $\delta T\le10^{-12}$. Define $\log g$ by the matrix power series. Put $\mu=l/2+\rho$ and $\Lambda=\mu-2\rho_c$, and set

$$
E=\operatorname{tr}(\operatorname{diag}(\Lambda)\log g),\quad
q=\mathcal D_{-\mu}(X)/4,\quad \kappa=e^{-q}.
$$

Since $q\ge0$, we have $\kappa\in[0,1]$. The quantity to estimate is $\psi_l(g)e^{-E}-\kappa$. [Lean source · Choose the nonnegative Gaussian factor](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=63#L43)

**Combine the principal-minor expansions.** The expansion lemma writes the coefficient as $\mathrm{FJ}_l(I,y)$, whose denominator is the weight-minor product of weight $-\mu$. Use the expansion at each threshold and combine the trace terms and squared commutator norms by counting thresholds. The determinant power cancels the common offset in the trace sum. The denominator becomes $\exp(q-E-r(k))$. Replacing the trace weight $\mu$ by $\Lambda$ contributes to the error, since $|2\rho_c(i)|\le n$ and $\|\log g\|\le2\delta$. Comparing the weight differences gives $\mathcal D_{-\mu}(k)\le\mathcal D_\Lambda(k)+2n^2$. Adding these and the individual minor errors gives

$$
|r(k)|\le10^6\delta\bigl(q+D(k)+n^2\bigr),
\qquad D(k)=\mathcal D_\Lambda(k)/2.
$$

[Lean source · Combine the thresholds and compare the weights](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=84#L64) · [Full principal-minor expansion](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean#l49-exists_principalminor_eq_exp)

**Compare the normalized integrals.** Put $c_\Lambda=\int_K|m_\Lambda(k)|^2\,dk$, using Haar measure of mass $1$. The Flensted–Jensen formula gives

$$
\psi_l(g)e^{-E}-\kappa
=c_\Lambda^{-1}\!\int_K |m_\Lambda(k)|^2 e^{-q}(e^{r(k)}-1)\,dk .
$$

On the part with $|r(k)|<1/20$, the exponential estimate gives $|e^{r(k)}-1|<1/10$. Since the integral of the normalized weight on all of the compact group is one, this part contributes at most $\kappa/10$. [Lean source · Normalize the integral and bound the small-error part](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=95#L85) · [Definition of the Flensted–Jensen integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen)

On the rest of the group the error bound and $10^6\delta T\le10^{-6}$ give $q+D(k)\ge49999T$ and then $q+D(k)-|r(k)|\ge49998T$. The weight-minor bound gives $|m_\Lambda(k)|^2\le e^{-D(k)}$. The ball-measure estimate for the compact group of mass $1$ gives $1\le4(2000(n+L+1)^6)^{2n^2}c_\Lambda$. Taking logarithms and using the assumed bounds on the scale gives $c_\Lambda^{-1}\le e^{30T}$. The normalized integrand on the remaining part has modulus at most $2e^{-(49998-30)T}\le e^{-100T}$. Integration and addition of the two contributions yield $|\psi_l(g)e^{-E}-\kappa|\le\kappa/10+e^{-100T}$. [Lean source · Use weight-minor decay where the error is large](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=99#L94) · [Bound the normalization constant using the measure of a ball](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l49-measure_ball_le_integral_dscoeff)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=99#L48)
