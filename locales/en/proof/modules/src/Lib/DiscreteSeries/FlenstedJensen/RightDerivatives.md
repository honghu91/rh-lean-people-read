# Right-multiplication directional derivatives on the unitary group

Put $J=\operatorname{diag}(\varepsilon)$. Write $\mathfrak u(J)$ for the real Lie algebra of matrices with $X^*J+JX=0$. Use the group curve $g\exp(tY)$, with velocity $gY$ at the starting point. [Definitions of the Lie algebra and its exponential](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l22-unitarylie)

### L21 SmoothMat

Take the real-smooth functions on the space of complex matrices. The sum, zero function, and complex scalar multiples are smooth, so they form a complex subspace. [Lean source · Closure of the smooth functions under linear operations](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=22#L20)

### L24 SmoothMat.differentiable

Smoothness in all orders implies first-order Fréchet differentiability. Thus each such function is differentiable over the reals. [Lean source · Taking first-order differentiability](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=25#L24)

### L29 expU_zero

The exponential series of the zero matrix has only the constant term $I$. The underlying matrix determines the unitary element, so $\exp_U(0)=1$. [Lean source · Computing the zero exponential in matrices](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source#L29)

### L31 U.continuous_mat

Taking the underlying matrix of a unitary element is a continuous subspace projection. [Lean source · Continuity of the matrix projection](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source#L31)

### L33 continuous_expU

The matrix exponential and the inclusion of the Lie algebra into matrices are continuous. The composite is the underlying matrix of the unitary exponential, so continuity in matrix coordinates gives continuity into the unitary group. [Lean source · Reducing to continuity of the matrix exponential](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=34#L33)

### L36 hasDerivAt_expU

For real $t$ and fixed $Y$, termwise differentiation gives $\frac{d}{dt}\exp(tY)=\exp(tY)Y$. Left multiplication by fixed $g$ is linear. Thus $\gamma(t)=g\exp(tY)$ satisfies $\gamma'(t)=\gamma(t)Y$. [Lean source · Differentiating the exponential and multiplying on the left](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=37#L36)

### L43 SmoothU

Restrict smooth functions on the ambient matrix space to the signed unitary group. The image of this linear restriction is the space of smooth functions on the group used here. [Lean source · Defining smooth group functions as restrictions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=43#L42)

### L50 GlModule.onRange

If the kernel of the linear map $\iota$ is invariant under every $\rho(X)$, the action descends to $M/\ker\iota$. Transport it through the isomorphism $[v]\mapsto\iota(v)$ onto $\operatorname{im}\iota$. The transported action preserves linearity and the commutator identities, and satisfies $\rho_{\rm im}(X)\iota(v)=\iota(\rho(X)v)$. [Lean source · Passing through the quotient and its isomorphism with the image](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=54#L48)

### L58 unitaryLiePart

Write $X^\sharp=J^{-1}X^*J$. Since $J$ is Hermitian, $\sharp$ is a conjugate-linear involution. Put $P(X)=(X-X^\sharp)/2$. We have $P(X)^\sharp=-P(X)$, precisely the defining condition of $\mathfrak u(J)$. [Lean source · Projecting to the negative part of the conjugate-linear involution](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=59#L56)

### L61 eq_unitaryLiePart_add_I_smul

Conjugate linearity of $\sharp$ gives

$$
\mathrm iP(-\mathrm iX)=\tfrac12(X+X^\sharp).
$$

Adding $P(X)$ gives $X$. Every complex matrix is thus a complex linear combination of two real unitary Lie algebra elements. [Lean source · Expanding and adding the two projections](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=62#L61)

### L66 rightDerivMat

For $Y\in\mathfrak u(J)$, define $R_Y f(x)=Df(x)[xY]$. Both $Df$ and the vector field $x\mapsto xY$ are smooth, so the output is smooth. For any complex matrix use $R_X=R_{P(X)}+\mathrm i R_{P(-\mathrm iX)}$ for the complex linear extension. The projection decomposition verifies complex linearity in $X$, and complex linearity in $f$ follows from differentiation. [Lean source · Extending directional derivatives from two real directions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=70#L64)

For real Lie algebra directions $X,Y$ the commutator of the differential operators is the vector field bracket applied to $f$. The second derivative terms cancel by symmetry, leaving $Df(x)[(xX)Y-(xY)X]=R_{[X,Y]}f(x)$. Both sides are complex bilinear in the directions, so this identity extends to all complex matrices and verifies the $\mathfrak{gl}_N(\mathbb C)$ module bracket condition. [Lean source · Verifying the commutator through the vector field bracket](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=73#L70)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=73#L66)

### L77 rightDeriv

Suppose a smooth matrix function vanishes on the unitary group. Its restriction to every curve $g\exp(tY)$ is identically zero, with derivative zero at $t=0$. By the chain rule this derivative is $R_Yf(g)$. Complex linear extension shows that for all $X$, $R_Xf$ also vanishes on the group. The restriction kernel is therefore invariant. Apply the action on the image of a linear map to obtain the directional derivative action on smooth functions on the group. [Lean source · Invariance of the restriction kernel under the derivatives](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=79#L75)

### L83 SmoothU.continuous

A smooth function on the group is the restriction of a smooth matrix function. The latter is differentiable and hence continuous. Compose it with the continuous matrix inclusion of the group. [Lean source · Restricting the continuous ambient extension](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=84#L83)

### L88 hasDerivAt_curve

If a group curve satisfies $\gamma'(t)=\gamma(t)X$, differentiating $\gamma(t)^*J\gamma(t)=J$ gives $X^*J+JX=0$, so $X$ is a real unitary Lie direction. Choose a smooth ambient extension $F$ of $f$. The chain rule gives derivative $DF(\gamma(t))[\gamma(t)X]$, which on the group equals $R_Xf(\gamma(t))$. The descended action makes this independent of the extension. [Lean source · Checking tangency and applying the chain rule](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=93#L86)

### L95 hasDerivAt_rightDeriv_expU

Take $\gamma(t)=g\exp(tY)$. The exponential derivative gives $\gamma'(t)=\gamma(t)Y$. Apply the preceding chain rule to get the derivative of $t\mapsto f(\gamma(t))$ as $R_Yf(\gamma(t))$. [Lean source · Specializing the group chain rule to the exponential curve](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=97#L95)

### L99 rightDeriv_eq_fderiv

Suppose $F$ has complex Fréchet derivative $D$ at $g$ and agrees with $f$ on the group. For any real unitary Lie direction $Y$, differentiate along $g\exp(tY)$ at zero. The chain rule gives $D(gY)$, while the group identity gives $R_Yf(g)$. Uniqueness equates them. Decompose $X=P(X)+\mathrm iP(-\mathrm iX)$ and use complex linearity of $D$ to get $R_Xf(g)=D(gX)$. [Lean source · Comparing curve derivatives and extending complex linearly](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=102#L99)

### L104 rightDeriv_comp_clm

Suppose $f'=L\circ f$ near $g$ with $L$ continuous complex linear. At each $y$ in an open neighborhood of agreement the exponential curve remains in that neighborhood for times near $t=0$. Its derivative is the original curve derivative followed by $L$. First use uniqueness of the derivative for real unitary Lie directions, then extend complex linearly to get $R_Xf'=L\circ R_Xf$ near the point. [Lean source · Comparing derivatives using local agreement along curves](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=108#L104)

### L110 one_le_cast_card

A nonempty finite type has at least one element and hence cardinality at least one. Casting to the reals preserves the inequality. [Lean source · Casting the positive cardinality bound](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=111#L110)
