# Uniqueness and holomorphy of the archimedean theta section

Write $\widetilde f(x)=\theta(\varrho(x)f)$. The embedding $\operatorname{realVec}y$ places Fock coordinates at infinity and zero in the finite part. The holomorphy assertion assumes all signs are positive and $f$ is fixed by the archimedean vacuum projection. [Theta evaluation and rational quasi-periodicity](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add)

### L14 Space.continuous_realVec

Each infinite coordinate is a continuous coordinate projection multiplied by a fixed scale, and each finite coordinate is zero. Continuity in the product topology gives continuity of $\operatorname{realVec}$. [Lean source · continuity of the coordinate embedding](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=14#L13)

### L18 Space.entireTheta

Define $\Theta_f(y)=\widetilde f(\operatorname{realVec}y)/e_\infty(y)$. Dividing by the nonzero vacuum function is multiplication by $\exp(|y|^2/2)$. [Lean source · removing the Gaussian factor from the theta section](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=18#L16)

### L22 Space.eq_zero_of_realVec

Suppose $\widetilde f$ vanishes at all vectors with zero finite part. Let $X$ be the frame of $V$. Consider $x=X^{-1}(u,q_f)$ with arbitrary archimedean vector $u$, $q\in E^n$, and the finite diagonal image $q_f$. The rational shift in frame coordinates is $\gamma'=X^{-1}(-q)_{\mathbb A}$. Then $x+\gamma'$ has zero finite part, so it can be written as $\operatorname{realVec}y$. Rational quasi-periodicity gives $\widetilde f(x)=\beta(\gamma',x)\widetilde f(x+\gamma')=0$.

The number field is dense in the finite adeles, so the vectors $x$ are dense in the full adelic space, using that $X^{-1}$ is a homeomorphism. Continuity makes $\widetilde f$ vanish everywhere. Injectivity of theta evaluation gives $f=0$. [Density of the number field in the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean source · canceling the finite coordinates by a rational shift and using density](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=26#L20)

### L28 Space.entireTheta_eq_integral

Assume all signs are positive and $P^\infty f=f$. Write $f=I(e_\infty,f)$. Equivariance of the integrated action gives $\varrho(\operatorname{realVec}y)f=I(U(y)e_\infty,f)$. Apply $\theta$ and divide by $e_\infty(y)$. The integral formula for theta and the Gaussian translation identity give

$$
\Theta_f(y)
=\int \exp\!\left(\sum_p y_p\bar w_p\right)e_\infty(w)\widetilde f(\operatorname{realVec}w)\,d\mu_\infty(w).
$$

Here $\zeta(x)=\bar x$, so the exponent $\zeta(y)^*\zeta(w)$ of the kernel is $\sum_p y_p\bar w_p$. [Commuting the theta functional with the archimedean integral](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FRealData.lean#l20-spacetheta_integrated) · [Translation formula for the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l44-beta_mul_realvac) · [Lean source · identifying the kernel for positive signs](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=32#L28)

### L36 Space.differentiable_entireTheta

The integrand in L28 is holomorphic in $y$. Fix $y_0$ and take a neighborhood satisfying $\|y\|_\infty\le R$. With $m$ infinite coordinates, the real part of the exponent is at most $mR\|w\|_\infty$. Also $|\widetilde f(\operatorname{realVec}w)|\le\|\theta\|\|f\|_1$, so the integrand is bounded by a constant times $\exp(mR\|w\|_\infty)e_\infty(w)$. This function is integrable. Differentiation under the integral gives complex differentiability of $\Theta_f$ at $y_0$. Since $y_0$ was arbitrary, $\Theta_f$ is entire. [Integrability of an exponential times a Gaussian](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l49-integrable_exp_mul_realvac) · [Complex differentiation under local integrable domination](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l95-eventually_differentiableat_integral) · [Lean source · local integral domination at every center](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=41#L34)
