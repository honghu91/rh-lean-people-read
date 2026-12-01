# Cayley coordinates and Haar density on a unitary group

Let $J$ be a Hermitian involution of order $N$, and let $S(y)$ be the skew-Hermitian matrix represented by the real matrix $y$. The Cayley map takes these $N^2$ real coordinates into the unitary group. The absolute determinant of the pullback of $Jg^{-1}dg$ gives the coordinate density. Scalar rotation then gives a change-of-variables inequality that will establish invariance under group translations. [Real coordinates for skew-Hermitian matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean)

The absolute determinant of congruence on the skew-Hermitian space is the square root of that on the full matrix space viewed over the reals. [Real-coordinate determinant of congruence](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence)

### L21 cayleyDenom

Put $T=\tfrac12J^{-1}S(y)$. The Cayley denominator is $D_J(y)=I-T$. Since $S(y)^*=-S(y)$ we have $T^*J+JT=0$. [Lean source · Defining the Cayley denominator from real coordinates](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=21#L19)

### L28 cayleyChart

If $D=I-T$ is invertible, put $g=(I+T)D^{-1}=2D^{-1}-I$. The relation $T^*J+JT=0$ gives

$$
(I+T)^*J(I+T)=(I-T)^*J(I-T).
$$

Apply congruence by $D^{-1}$ on both sides to get $g^*Jg=J$. When the denominator is singular Lean's total matrix inverse is zero, giving the value $-I$, which also lies in the group. [Lean source · The Gram identity on the regular domain and the singular-denominator value](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=31#L26)

### L35 cayleyDensity

The coordinate density is

$$
w_J(y)=\bigl(|\det J|\,|\det D_J(y)|^2\bigr)^{-N}.
$$

On the coordinate domain $\det D_J(y)\ne0$, this density equals the absolute Jacobian of the pulled-back differential form on the group. [Absolute determinant of the Cayley logarithmic differential](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l128-abs_det_logderivu_cayleychart) · [Lean source · The Cayley density formula](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=35#L33)

### L39 sphereDensity

Define $\sigma_k(u)=2\pi^k u^{k-1}/(k-1)!$. For $k\ge1$, the sphere of radius $\rho$ in $\mathbb C^k$ has real dimension $2k-1$ and surface area $\rho\,\sigma_k(\rho^2)$. [Lean source · Sphere density and radius parameter](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=39#L37)

### L42 volU

Define $V_N=\prod_{k=1}^{N}\sigma_k(1)$, with each factor the area of a unit sphere in a complex vector space. This constant normalizes the Cayley measure of the compact unitary group. [Lean source · Product of the sphere areas up to dimension $N$](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=42#L41) · [Normalization by successive row integration](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean#l18-isprobabilitymeasure_haaru)

### L47 haarU

On the open set $\mathcal D_J=\{y:\det D_J(y)\ne0\}$, multiply Lebesgue measure by the density $w_J(y)/V_N$ and push it forward to $U(J)$ by the Cayley map. Denote this measure by $\mu_J$. [Lean source · Pushing forward weighted Lebesgue measure by the chart](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=48#L44)

### L50 measureSpaceU

Use $\mu_J$ as the volume measure on $U(J)$. Subsequent group volumes use this normalization. [Lean source · Assigning the Cayley measure to the unitary group](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source#L50)

### L52 volU_pos

Each $\sigma_k(1)=2\pi^k/(k-1)!$ is positive, so the finite product $V_N$ is positive. In dimension zero the empty product is one. [Lean source · Positivity of the volume constant](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source#L52)

### L54 det_cayleyDenom_one_ne_zero

When $J=I$, the Hermitian part of the denominator $I-S(y)/2$ is $I$. A nonzero kernel vector $v$ would give $0=\|v\|^2$ by taking the real part of its pairing with its image. This contradiction shows that the determinant is nonzero. [Lean source · The positive definite Hermitian part forces invertibility](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=55#L54)

### L64 measurable_cayleyChart

On $\mathcal D_J$ the adjugate divided by the determinant gives the inverse matrix, so the Cayley map is continuous. On the measurable complement its value is the constant $-I$. With the measurable structure on the unitary group induced by the ambient matrices, the resulting total Cayley map is measurable. [Lean source · Measurability from the formula for the matrix inverse](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=65#L64)

### L68 continuous_cayleyDenom

The denominator is affine in $y$ because $S$ is real-linear. A finite-dimensional affine map is continuous. [Lean source · Expanding the linear part of the Cayley denominator](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=68#L67)

### L73 logDerivU_cayleyChart

At a point where the denominator is invertible, set $X=D_J(y)^{-1}$, so $g=2X-I$. In direction $v$, the derivative of the matrix inverse gives

$$
dg(v)=XJ^{-1}S(v)X.
$$

Also $Jg^{-1}=g^*J$. Using $g=(I+T)X$ and $(I+T)^*J=J(I-T)$ gives $g^*JX=X^*J$, so

$$
Jg^{-1}dg(v)=X^*S(v)X.
$$

This establishes differentiability of the Cayley map and the formula for the pulled-back differential form. [Lean source · Differentiating the matrix inverse and using unitarity to obtain a congruence](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=81#L70)

### L84 cayleyChartInv

Solve $g=2D^{-1}-I$ to get $D=2(g+I)^{-1}$ and hence $T=I-2(g+I)^{-1}$. The real coordinates of the skew-Hermitian matrix $2JT$ give the inverse chart formula. [Lean source · Solving for the real coordinates of $2J(I-2(g+I)^{-1})$](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=84#L83)

### L86 cayleyChart_injOn

On $\mathcal D_J$, the matrix $g+I=2D^{-1}$ is invertible. Substituting it in the inverse formula recovers $y$, the original coordinates of $S(y)$. Thus the chart has a left inverse on its domain and is injective there. [Lean source · Composing the explicit inverse chart with the Cayley map](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=87#L86)

### L89 cayleyChart_cayleyChartInv

Suppose $g+I$ is invertible and put $T=(g-I)(g+I)^{-1}$. Multiplying $T^*J+JT$ on the left by $(g+I)^*$ and on the right by $g+I$ gives $2(g^*Jg-J)=0$. Hence $2JT$ is skew-Hermitian and is recovered by taking its real coordinates and converting back. The denominator $I-T=2(g+I)^{-1}$ is invertible and the Cayley formula gives $g$. [Lean source · The inverse chart recovers the group element when $g+I$ is invertible](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=93#L89)

### L95 measurableEmbedding_cayleyChart

The chart is continuous on $\mathcal D_J$, its image consists of the elements for which $g+I$ is invertible, and the inverse chart is continuous on that image. This is a homeomorphism of open subspaces and hence a measurable embedding for their Borel structures. [Lean source · Measurable embedding on the open chart domain](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=97#L95)

### L105 lintegral_eq_cayleyChart

Insert the definition of $\mu_J$ into the nonnegative integral. Pull back the integrand through the measurable embedding by the pushforward formula, then expand the weighted measure to get

$$
\int_{U(J)}^- f(g)\,d\mu_J(g)
=\int_{\mathcal D_J}^-\frac{w_J(y)}{V_N}\,f(\mathcal C_J(y))\,dy.
$$

Here $\mathcal C_J$ denotes the Cayley map. [Lean source · Expanding the pushforward, density, and coordinate domain](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=109#L99)

### L112 cayleyChart_jacobian

Let $J'$ also be a Hermitian involution. Near $p$, suppose the map into $U(J')$ is $\Phi(q)=a\mathcal C_J(y(q))b$, where $a,b$ are invertible, $b^*(\epsilon J)b=J'$, and $\epsilon$ is a nonzero real number. Assume $L=dy_p$ exists and $D_J(y(p))$ is invertible. Let $e$ give linear coordinates from the parameter space to real matrices, and write $g=\mathcal C_J(y(p))$ and $X=D_J(y(p))^{-1}$. The left factor cancels in the logarithmic differential, so

$$
J'\Phi^{-1}d\Phi(v)
=\epsilon b^*Jg^{-1}dg(v)b
=\epsilon (Xb)^*S(Lv)(Xb).
$$

The skew-Hermitian space has real dimension $N^2$. The congruence on it has absolute real determinant $|\det(Xb)|^{2N}$. Scaling by $\epsilon$ contributes $|\epsilon|^{N^2}$, while $L$ in the parameter coordinates contributes $|\det(e^{-1}L)|$. Take the determinant of $b^*(\epsilon J)b=J'$ and use $|\det J'|=1$ to obtain

$$
|\epsilon|^{N^2}|\det b|^{2N}=|\det J|^{-N}.
$$

Now $\det X=(\det D_J(y(p)))^{-1}$ gives absolute Jacobian $|\det(e^{-1}L)|w_J(y(p))$. [Real determinant of a congruence on skew-Hermitian matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence) · [Lean source · Composing derivatives and cancelling the form scale and the right matrix determinant](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=123#L112)

### L128 abs_det_logDerivU_cayleyChart

In the preceding formula take $a=b=I$, $\epsilon=1$, $y(p)=p$ and identity coordinates. The ordinary coordinate Jacobian is one, so the absolute determinant of $Jg^{-1}dg$ in real coordinates is $w_J(y)$. [Lean source · Applying the Jacobian formula to the untranslated Cayley chart](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=130#L125)

### L135 Haar.lintegral_chart_rotate_le

Let $\Phi$ map a finite-dimensional real normed space into $U(J)$ and be injective and differentiable on a measurable set $A$. Suppose the pullback of $Jg^{-1}dg$ has absolute Jacobian $w(p)$ in the given measure-preserving linear coordinates. For fixed $g\in U(J)$, if $e^{it}g+I$ is singular, then $e^{it}$ belongs to the finite spectrum of $-g^{-1}$. The corresponding $t$ form an at most countable set and hence a null set. Exchange the order of $t,p$ by Fubini. For almost every $t$, there is a measurable full-measure subset $A_t$ of $A$ on which we can define

$$
u(p)=\mathcal C_J^{-1}(e^{it}\Phi(p)).
$$

The map $u$ is injective on $A_t$ because $\Phi$, the rotation, and the inverse chart are all injective on their respective domains. The inverse chart consists of smooth matrix operations and hence $u$ is differentiable at these points. [Lean source · Using the finite spectrum to choose rotations and inverse coordinates almost everywhere](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=151#L132)

Fix such a $t$. Left multiplication by the constant matrix $e^{it}I$ preserves $Jg^{-1}dg$, and the rotated $\Phi$ equals $\mathcal C_J\circ u$. The Jacobian formula for Cayley composition gives $w(p)$ as $w_J(u(p))$ times the absolute coordinate Jacobian. Apply the area formula to the injective map $u$ to turn the left integral into the Cayley density integral over $u(A_t)\subseteq\mathcal D_J$. Enlarge the domain to all of $\mathcal D_J$ to obtain the inequality for every $f\ge0$. [Cayley Jacobian under coordinate composition](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l112-cayleychart_jacobian)

$$
\int_A^-\frac{w(p)}{V_N}f(e^{it}\Phi(p))\,dp
\le\int_{U(J)}^-f(g)\,d\mu_J(g).
$$

[Lean source · Applying the area formula in inverse Cayley coordinates and enlarging the domain](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=159#L152)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=159#L135)

### L163 lintegral_comp_le_haarU

Suppose a bijection $\phi:U(J)\to U(J')$ is given by $\phi(g)=agb$, with $a,b$ invertible, $\epsilon$ a nonzero real number, and $b^*(\epsilon J)b=J'$. The composition $\phi\circ\mathcal C_J$ has Jacobian $w_J$. The rotated integral bound holds for almost every $t$. Also require that $-t$ satisfy the bound for the Cayley chart of $J'$ itself. Because $t\mapsto-t$ preserves Lebesgue measure, both requirements can hold simultaneously. In the first bound take the test function $g'\mapsto f(e^{-it}g')$, which cancels the rotation on the left. Then use the second bound to obtain [Jacobian of the Cayley composition](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l112-cayleychart_jacobian) · [Change-of-variables bound after rotation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l135-haarlintegral_chart_rotate_le)

$$
\int_{U(J)}^- f(\phi(g))\,d\mu_J(g)
\le \int_{U(J')}^- f(e^{-it}g')\,d\mu_{J'}(g')
\le\int_{U(J')}^- f(g')\,d\mu_{J'}(g').
$$

[Lean source · Cancelling the rotation by using two opposite angles](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=169#L163)

### L173 measurePreserving_haarU

The inverse is $\phi^{-1}(g')=a^{-1}g'b^{-1}$ and satisfies $(b^{-1})^*(\epsilon^{-1}J')b^{-1}=J$. Apply the integral bound to the inverse and the test function $f\circ\phi$ to obtain the reverse inequality. Thus $\phi$ preserves the integral of every nonnegative measurable test function, which is $\phi_*\mu_J=\mu_{J'}$. [Integral upper bound for the bijection](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l163-lintegral_comp_le_haaru) · [Lean source · Applying the integral bound to both the bijection and its inverse](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=177#L171)

### L181 Cayley measure is Haar measure

Cover the coordinate domain by countably many sets on which both the coordinate norm and the density are bounded. Each has finite weighted Lebesgue measure. The measurable embedding takes these sets to measurable sets, and the complement of the image has measure zero, so $\mu_J$ is $\sigma$-finite. Near $y=0$, the denominator is invertible and the density is positive, giving nonzero measure. For any left translation use right matrix $I$ in the measure-preservation formula to see that $\mu_J$ is left invariant. Haar uniqueness for left-invariant measures then identifies $\mu_J$ as a positive multiple of Haar measure. [Measure preservation for the Cayley measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l173-measurepreserving_haaru) · [Lean source · Sigma-finiteness, positivity, left invariance, and Haar uniqueness](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=189#L181)
