# Reaching the initial rows from the definite end

First prove surjectivity of the descent in the first column. Then show that forms on the smaller space are detected by restrictions from the space of rank one larger. Thus algebraic forms at the definite end span the initial grid rows after descent and restriction. [The restriction as a linear map](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l47-dataexists_restrict_bordered)

### L21 Data.iotaPlus_adjoint_weightedChain

Fix the grid and twist. Let $a_i,d_i$ be the lift and descent at step $i$ of the first column, and $w_i$ the order of the general linear group over the triangle residue ring at that step. Write $U_0=y$, $U_{i+1}=w_i a_i U_i$, and $I_i\phi=\mathrm{iotaPlus}(\vartheta,z,i)\phi$. For $i<m$ the descent recursion gives $I_i\phi=w_i d_i I_{i+1}\phi$. For the complementary type kernels, adjointness in the bilinear pairing and movement of the scalar give [Bilinear adjointness for the lift integral](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l80-isarrowintegral_mul_formlift_swap)

$$
\int I_{i+1}\phi\,U_{i+1}
=\int w_i d_i I_{i+1}\phi\,U_i
=\int I_i\phi\,U_i.
$$

Use the corresponding quotient measure at each node. Iteration gives $\int I_i\phi\,U_i=\int I_0\phi\,y$. For each $i<m$ the principal congruence kernel of the triangle modulus fixes the datum of that edge. The finite Weil action leaves a determinant character. This character is trivial for the untwisted grid, and for the twisted grid it is trivial on the congruence kernel and at places outside the support. Apply this at the source and target to see that $I_i\phi$ and $U_{i+1}$ are fixed by the respective congruence kernels. [Lean source · Bilinear adjointness and level invariance at both ends](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=34#L18)

### L39 Data.gridLevelForms_eq_map_iotaPlus

Take $z=\mathrm{true}$ and the trivial twist. By L21 the image of descent $I_0$ lies in the required level. The level at the definite end is open and the type kernel is cuspidal, so that level space is finite-dimensional. The descent image therefore has an orthogonal projection. Let $z_0$ in the initial level space be orthogonal to this image. Take the conjugate-type form $y=\overline{z_0}$ and lift it to $U_m$. The invariance in L21 puts it at the final principal level, so $\phi=\overline{U_m}$ is an admissible test. Since $I_m$ is the identity,

$$
\|U_m\|_{\mathrm{Pet}}^2
=\int I_m\overline{U_m}\,U_m
=\int I_0\overline{U_m}\,\overline{z_0}
=0 .
$$

The weighted lifting chain is injective on the initial level, so $z_0=0$. The image has orthogonal projection and zero orthogonal complement inside the initial level. It therefore equals that whole space. [Injectivity of the weighted lift](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l47-istriangleeq_zero_of_weightedchain) · [Lean source · Testing with the conjugate form at the final node](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=56#L36)

### L67 eq_zero_of_petersson_restrict_eq_zero

Let the smaller space have rank $n$, and add a positive line to get the larger space. Require the large-gap conditions at $4A,2A$ for the respective types and absolute value at most $L$ for the smaller parameters. Assume

$$
8(n+1)^2<A,\quad N<A,\quad 2f(n+1)+2\le A,\quad
g_{\rm prod}\kappa^2\le\beta,\quad
2000(n+L+1)^6\le\beta,\quad f\le\beta,\quad
m\ge\beta^{20A(f+1)} .
$$

Here $\kappa$ is the cusp constant and $f$ is the number of infinite places. At each infinite place the absolute value of the larger principal level generator is at least $m^{3n+2}$. At every infinite place choose a real point $\omega_w$ from hypothesis $H$ with $\|\omega_w\|^2\le\beta$. The overlap integral of the smaller coefficient and the conjugate larger coefficient along the embedding has modulus at least $v/\beta^N$, where $v$ is the Haar volume of the smaller ball $\|u-1\|\le1$. Set $\omega=(\omega_w)_w$ as a common testing point. Let $y$ be a form of the chosen smaller level orthogonal to every larger restriction $x\mapsto\phi((x\oplus1)\omega)$. Given $\|y\|_\infty\le S$, we show $\|y\|_\infty\le S/2$. [Lean source · Parameters, the overlap hypothesis, and the reduction to halving](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=98#L64)

Let $K$ be the smaller type kernel, the product at each place of the formal degree and the conjugate matrix coefficient. Matrix coefficient decay bounds $|K(u)|\prod_w\|u_w\|^{2A}$ and the translation difference used below by integrable tails. Put $B(u)=\prod_w d_w(2/\|u_w\|)^{2A}$ with $d_w$ the formal degrees. The product Haar integral and tail estimate give

$$
J:=\int B\ \le\ \frac{m}{16\beta\,(\beta^N(2\beta)^{3A})^f}.
$$

**Larger first minimum.** Let $\lambda(x)$ be the first minimum of the lattice moved to $x$, and take $\delta=m^{-2}$. If $\lambda(x)\ge(\delta/(g_{\rm prod}\kappa^2))^n$, then $g_{\rm prod}\kappa^2\le\beta\le m$ gives $\lambda(x)m^{3n+2}\ge m^2$. The deep-level Poincaré period estimate therefore applies with error parameter $m$. For any larger real point $\alpha$, test with the Poincaré form for the larger type kernel. Orthogonality makes its restriction period zero. Dividing the error bound by the positive level volume yields

$$
\bigl|R(C_{\alpha,\omega})y(x)\bigr|
\le \frac{10S}{m}\prod_w
\bigl(32\|\alpha_w\|^2\|\omega_w\|^2\bigr)^A v,
\qquad
C_{\alpha,\omega}(r)=
\prod_w\overline{\psi'_w(\alpha_w^{-1}(r_w\oplus1)\omega_w)} .
$$

Here $R(C)y(x)=\int C(r)y(x(r,1))\,dr$ and $\psi'_w$ is the larger matrix coefficient. Take $\alpha=(u\oplus1)\omega$ and change variables by $r\mapsto ur$. The left side becomes $|R(C_{\omega,\omega})y(x(u,1))|$. Since $\|\alpha_w\|^2\le\beta\|u_w\|^2$, the right side is at most $\frac{10S}{m}((32\beta^2)^A v)^f\prod_w\|u_w\|^{2A}$. Integrate this estimate with weight $|K(u)|$, using decay of order $4A$ at each place. The remaining factor is $(2/\|u_w\|)^{2A}$ at each place, with an extra constant $2^{2A}$. Since $\beta\ge16$, we have $4\cdot32\beta^2\le(2\beta)^3$. The integral of the bound is therefore at most $\frac{10S}{m}((2\beta)^{3A}v)^f J$. Fubini and the rank-one convolution identity for the type kernel identify the original averaged convolution with

$$
y(x)\int C_{\omega,\omega}(r)\frac{\overline{K(r)}}{K(1)}\,dr .
$$

The coefficient factors over the places and has modulus at least $(v/\beta^N)^f$. Divide by this bound and substitute the estimate for $J$ to get a value at most $10S/(16\beta)\le S/2$. [Poincaré main term and error estimate](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l25-norm_poincare_period_sub_le) · [Rank-one convolution for the type kernel](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l168-spaceisformrealconv_translate) · [Lean source · Using the zero test period and dividing by the overlap](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=118#L99)

**Smaller first minimum.** The short-vector cusp lemma bounds $\|y(x)\|$ by a translation difference with $u$ satisfying $\operatorname{dist}(u,1)\le\delta$. Since $R(K)y=y$, a change of variables writes the difference as

$$
y(x(u,1))-y(x)=\int \bigl(K(u^{-1}r)-K(r)\bigr)y(x(r,1))\,dr .
$$

Apply the Lipschitz bound at each place and use $|\psi_w|\le1$. The difference of the products of normalized coefficients is at most $\beta^2m^{-2}$. Combine this with the triangle inequality and decay of order $4A$ for the two terms. Taking square roots gives $|K(u^{-1}r)-K(r)|\le(\beta/m)(B(u^{-1}r)+B(r))$. Haar translation invariance bounds the difference by $2\beta JS/m\le S/2$. Both cases give the halving. Starting from a finite bound and iterating yields $y=0$. [Short-vector cusp lemma](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean#l78-spaceisformnorm_le_of_firstminimum_lt) · [Lipschitz bound for the matrix coefficients](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l18-norm_dscoeff_sub_le) · [Lean source · Comparing convolutions in the small-minimum case](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=135#L119)

[Lean source](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=135#L67)

### L142 Data.eq_zero_of_orthogonal_gridLevelForms

In L67 take $V=Y_0$ and use $\mathrm{gridSigns\_zero}$ to identify $Z_{0,0}=Y_0\oplus\langle1\rangle$. Set $n=r$, $A=r^4$, $N=20(2r+1)^2$, $\beta=(\sqrt{g_{\rm prod}})^{\lceil x\rceil}$, and $m=\beta^{20A(f+1)}$. The grid parameter bounds give the weight bound and gaps for the two type kernels. The principal level generator is $\bar\pi_G^{b_1}$. The equality $\pi_G\bar\pi_G=g_{\rm prod}$ and the scale comparison give absolute value at least $m^{3r+2}$ for this generator at each infinite place. Steepness of both parameters gives the two-factor restriction construction and points $\omega_w$. The Laplace estimate with gap parameter $r^7$ bounds the overlap modulus below by $v/\beta^N$, and the norm estimate of the construction gives $\|\omega_w\|^2\le\beta$. L67 supplies a real point detecting all $Y_0$ forms in the chosen level. [Construction of the two-factor restriction](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l200-issteepexists_istwofactor_restriction) · [Laplace lower bound for the overlap integral](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l134-istwofactorlaplace_method) · [Steepness of the grid parameters](/proof/notes?file=src%2FNew%2FExchange%2FSteepParameters.lean#l13-dataexists_issteep) · [Lean source · Checking the halving hypotheses and applying the Laplace bound](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=162#L137)
