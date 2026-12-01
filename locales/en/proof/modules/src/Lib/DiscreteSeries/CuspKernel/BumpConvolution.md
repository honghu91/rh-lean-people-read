# Differentiating convolution with compactly supported smooth functions

Let $G=U(\operatorname{diag}\varepsilon)$ and let $F$ be a continuous function into a complex normed vector space. A Haar change of variables moves the curve parameter to the smooth factor in the convolution. This makes it possible to differentiate with only continuity assumed for $F$. [Proof · Application to Bessel vectors of each order](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l27-isbesselfunctionhasschurbound_of_convolve_eq)

For a complete target, use the Bochner integral. For an incomplete target, Mathlib defines the integral to be zero, so the convolution derivative formula still holds. [Mathlib source · Definition of the Bochner integral](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L138-L141)

### L19 Bumps

Consider the smooth complex-valued functions of compact support. The zero function has empty support, the support of a sum is contained in the union of the two supports, and scalar multiplication preserves compact support. These functions therefore form a complex linear subspace. [Lean source · The subspace of compactly supported smooth functions](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=20#L18)

### L26 bumpDeriv

Apply a right derivative to a compactly supported smooth function. Outside the closed support the function is locally zero, so the right derivative vanishes there. The closed support of the derivative is therefore contained in that of the original function. The action by right derivatives thus restricts to this subspace. [Right derivatives depend only on the local function](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l104-rightderiv_comp_clm) · [Lean source · Restrict the right derivative action using local vanishing](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=27#L24)

### L31 integrable_bump_inv_smul

If $\alpha$ is smooth with compact support, so is $y\mapsto\alpha(y^{-1})$, since inversion is a smooth homeomorphism. Its pointwise scalar action on the continuous function $F(y)$ produces a continuous compactly supported function, which is Haar integrable. [Lean source · Inversion preserves compact support, and continuous compactly supported functions are integrable](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=32#L31)

### L36 smear

For each $g$, apply the preceding integrability result to the continuous left translate $y\mapsto F(gy)$ and define

$$
\operatorname{smear}(F,\alpha)(g)=\int_G \alpha(y^{-1})F(gy)\,dy .
$$

The integrand is linear in $\alpha$, and each term is integrable. Pointwise integration therefore gives a complex linear map from compactly supported smooth functions to vector-valued functions. [Integrability with the inverted weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l31-integrable_bump_inv_smul) · [Lean source · Define the integral and check linearity pointwise](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=38#L34)

### L43 hasDerivAt_smear

Suppose the curve $\gamma$ has derivative $\gamma(t_0)X$ at $t_0$. Substitute $y=\gamma(t)u$ in the convolution. Left invariance of Haar measure gives

$$
\operatorname{smear}(F,\alpha)(\gamma(t))
=\int_G \alpha(y^{-1}\gamma(t))F(y)\,dy .
$$

Take a compact neighborhood $Q$ of $\gamma(t_0)$ and write $\operatorname{supp}\alpha$ for the closed support. For $t$ near $t_0$, if either $\alpha(y^{-1}\gamma(t))$ or $\alpha(y^{-1}\gamma(t_0))$ is nonzero, then $y$ lies in the compact set $K=Q(\operatorname{supp}\alpha)^{-1}$. For $y$ in $K$, both $y^{-1}\gamma(t)$ and $y^{-1}\gamma(t_0)$ lie in a fixed compact set. Use a common Lipschitz bound for the smooth function on this set and the bound on the difference quotient $\|\gamma(t)-\gamma(t_0)\|/|t-t_0|$ from differentiability of $\gamma$ at $t_0$. The norm of the integrand's difference quotient is then bounded by a constant multiple of

$$
\mathbf 1_K(y)\|y^{-1}\|\|F(y)\|
$$

This majorant is integrable by continuity on the compact set. Dominated convergence therefore permits differentiation under the integral. For fixed $y$, the curve $y^{-1}\gamma(t)$ has the same right-derivative factor $X$, giving

$$
\frac{d}{dt}\Big|_{t=t_0}\operatorname{smear}(F,\alpha)(\gamma(t))
=\int_G (D_X\alpha)(y^{-1}\gamma(t_0))F(y)\,dy
=\operatorname{smear}(F,D_X\alpha)(\gamma(t_0)).
$$

The last equality reverses the same Haar change of variables. [Compute the right derivative along a curve](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l88-hasderivat_curve) · [Lean source · Bound the difference quotient on a compact set](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=56#L45) · [Lean source · Differentiate under the integral and return to convolution](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=61#L57)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=61#L43)

### L63 rightDeriv_smear

Suppose the underlying function of the smooth function $f$ equals $\operatorname{smear}(F,\alpha)$. For $Y$ in the real unitary Lie algebra, apply the convolution derivative formula along $t\mapsto g\exp(tY)$ at $t=0$. Uniqueness of the derivative gives $D_Yf(g)=\operatorname{smear}(F,D_Y\alpha)(g)$. Any complex matrix $X$ can be written as $Y+iZ$, where $Y,Z$ lie in that real Lie algebra. Both sides are complex linear in $X$, so the equality holds for all $X$. [Derivative formula for the convolution](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [Right derivative along the exponential curve](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l95-hasderivat_rightderiv_expu) · [Complexification of the unitary Lie algebra](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l61-eq_unitaryliepart_add_i_smul) · [Lean source · Identify the derivatives along exponentials and extend complex linearly](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=66#L63)
