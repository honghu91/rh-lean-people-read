# Logarithmic differentiation and real determinants on unitary groups

Let $G=U(J)$ with Hermitian involution $J$. The form $Jg^{-1}dg$ transports tangent vectors to skew-Hermitian matrices, where real coordinates give a determinant. This determinant enters the Cayley density and its integration over the coordinates of one column. [Proof of the Cayley density via logarithmic differentiation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l128-abs_det_logderivu_cayleychart)

### L19 DifferentiableAtU

At a point $p$ of a real normed space, require $\Phi$ to be real differentiable at $p$ when its value $\Phi(p)\in U(J)$ is viewed as a complex matrix. [Lean source · Differentiability as a matrix-valued map](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=19#L17)

### L23 logDerivU

Write $g=\Phi(p)$ and let $d\Phi_p(v)$ be its matrix differential. Define

$$
\omega_\Phi(p)(v)=g^*J\,d\Phi_p(v)=Jg^{-1}d\Phi_p(v).
$$

The second equality uses $g^*Jg=J$. This is the pullback of $Jg^{-1}dg$ in direction $v$ of the parameter space. [Lean source · Define by left multiplication by $g^*J$](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=23#L21)

### L27 conjTranspose_logDerivU

Differentiate $\Phi^*J\Phi=J$ at $p$ to obtain

$$
d\Phi_p(v)^*Jg+g^*Jd\Phi_p(v)=0.
$$

The two terms are adjoints of each other, so $\omega_\Phi(p)(v)^*=-\omega_\Phi(p)(v)$. [Lean source · Differentiate the Hermitian form identity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=30#L27)

### L32 logDerivU_mul

Write $g=\Phi(p)$ and $h=\Psi(p)$. The product rule gives $d(gh)=dg\,h+g\,dh$. Hence

$$
J(gh)^{-1}d(gh)
=h^*(Jg^{-1}dg)h+Jh^{-1}dh,
$$

Here $Jh^{-1}=h^*J$. This is the product rule for the logarithmic differential. [Lean source · Expand the matrix derivative and use the group law](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=34#L32)

### L39 abs_det_skew_congruence

Let $C$ be an $N\times N$ complex matrix. The congruence $L_C(X)=C^*XC$ preserves the skew-Hermitian subspace $\mathcal K$. Every complex matrix has a unique expression $S+iT$ with $S,T\in\mathcal K$, obtained from its skew-Hermitian and Hermitian parts. Since $L_C$ is complex linear, it has two identical blocks in the real decomposition $\mathcal K\oplus i\mathcal K$. The real determinant formula for left and right multiplication gives determinant $|\det C|^{4N}$ on the whole space. Thus one block has absolute determinant $|\det C|^{2N}$.

Composing with a linear map on the parameter space multiplies this by the absolute determinant of that map in the same real coordinates. When $C$ is singular, both sides are zero. [Real determinant of two-sided multiplication on complex matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean#l14-det_mulleft_mulright_real) · [Lean source · Decompose the real matrix space into identical blocks](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=46#L36)

### L50 Haar.det_eq_mul_of_block_triangular

If the first component of a linear endomorphism of $V\times W$ depends only on $v$ and equals $Av$, its matrix in the product basis has the form

$$
\begin{pmatrix}A&0\\ C&B\end{pmatrix}.
$$

The determinant of this block triangular matrix is $\det A\det B$, with $B$ the block from $W$ to $W$. [Lean source · Use the product basis and the block determinant formula](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=54#L48)

### L61 Additive Haar measure on a product

Take the product of the additive Haar measures on the two spaces. Coordinatewise translation preserves both measures, so their product is additive Haar measure. [Lean source · Product instance for additive Haar measures](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source#L61)

### L63 Gaussian normalization on matrix coordinates

Let the Gaussian on one $V$ coordinate be given by $q$. The corresponding function on matrices sums the $q(x_{ab})$, so the Gaussian exponential factors entrywise. Integrate iteratively with respect to the finite product measures over the rows and columns. Applying the one-coordinate normalization to each factor gives the one-coordinate exponent times the number of entries. [Gaussian integral normalization](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l68-hasgaussianintegral) · [Lean source · Apply the Gaussian product rule to rows and columns](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=64#L63)

### L67 circleScalar

For $t\in\mathbb R$, take $g=e^{it}I$. Since $|e^{it}|=1$, we have $g^*Jg=J$, giving a scalar rotation in the unitary group. [Lean source · Construct the rotation from a unit-modulus exponential](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=68#L66)

### L74 lintegral_gaussian_eq_one

Gaussian normalization at $\pi$ gives $\int e^{-\pi q(x)}dx=1$. The integrand is nonnegative, so the extended nonnegative integral also equals one. [Lean source · Evaluate the Gaussian integral at $\pi$](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=75#L72)

### L80 HasGaussianIntegral.measurePreserving

Let $e:V\to W$ be a real linear isomorphism with $q'(ex)=q(x)$. The pushforward of volume and the original volume on $W$ are additive Haar measures and differ by a positive scalar. The map $e$ transports the Gaussian, so $e^{-\pi q'}$ integrates to one for both measures. The scalar is one, proving that $e$ preserves measure. [Lean source · Identify the Haar measures by a common Gaussian integral](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=83#L77)

### L88 HasGaussianIntegral.exists_measurePreserving_equiv

Let $f$ be a linear map from the real matrix space to an equal-dimensional $V$ with $q(fy)=\sum_{a,b}y_{ab}^2$. If $fy=0$, the identity $q(0)=q(f0)=0$ makes the sum of squares zero, whence $y=0$. Thus $f$ is injective and equal dimensions make it an isomorphism. The matrix sum of squares and $q$ agree under $f$, so L80 makes the isomorphism measure preserving. Its inverse provides the desired $e$, whose inverse is the original $f$. [Lean source · Use the sum of squares, equal dimensions, and Gaussian normalization](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=93#L85)
