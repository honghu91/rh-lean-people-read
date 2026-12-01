# From Schur bounds for derivatives to a mean-square bound at a fixed section point

Let $k=\dim X_0$, $n=\varrho+1$, and $r=k+2\varrho+1$. Write $G_1$ for the real-place group, $\mathcal U^0$ for the frame-fixing unipotent subgroup, and $\mathcal H$ for the positive definite unitary subgroup. Write $\Omega$ for the open cell, $Z\mapsto\gamma_Z$ for its section, and $\mathfrak g(Z)$ for the discriminant. [Construction of the open-cell section](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean)

The density in the chart can be read block by block from the differential of the section. We use the one-dimensional Sobolev trace inequality successively to estimate the value at a corner of a cube. [Jacobian in the open-cell coordinates](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l67-opencellchart_jacobian) · [Sobolev trace on an interval](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l53-sobolev_trace) · [Iteration of the Sobolev trace to a cube corner](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l66-sobolev_chain)

The Schur bounds at each derivative order follow from the reproducing identity for the discrete series kernel. [Bounds for weighted integrals of derivatives from the reproducing identity](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l27-isbesselfunctionhasschurbound_of_convolve_eq)

### L19 le_lintegral_of_gramSection

Let $f\ge0$ be measurable and suppose that for every $k_0\in\mathcal H$ the quantity $L$ is bounded above by

$$
\int_\Omega c_G\mathfrak g(Z)^{k-1}
\int_{\mathcal H}\int_{\mathcal U^0}\int_{\mathcal U^0}
 f\bigl(u k_0\gamma_Z(vh)^{-1}\bigr)\,du\,dv\,dh\,dZ .
$$

We prove $L\le\int_{G_1}f$. The open-cell chart has coordinates $Z$, two sets of unipotent coordinates, a full Cayley coordinate for $\mathcal H$, and a Cayley column for $k_0$. The chart is injective on the open cell. Its Haar density is $\mathfrak g(Z)^{k-1}$ times the two Cayley densities, divided by $\operatorname{vol}U(r)$. The change-of-variables lemma supplies a central phase that works for every integrand. Absorb left translation by its inverse into $f$. Haar invariance cancels the rotation, and the unrotated chart integral is bounded above by the group integral. [Jacobian of the open-cell chart](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l67-opencellchart_jacobian) · [Injectivity of the open-cell chart](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l117-opencellchart_injon) · [Change of variables after a central rotation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l135-haarlintegral_chart_rotate_le) · [Lean source · Cancelling the central rotation in the Haar integral](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=28#L19)

The full Cayley coordinate on the right gives the normalized Haar measure $dh$ and the factor $\operatorname{vol}U(k)$. Integration of the Cayley column density on the left gives $\operatorname{sphereDensity}(k,1)$, since the complementary block is zero and has Cayley density one. Combining these factors with $1/\operatorname{vol}U(r)$ gives $c_G$. Thus the chart integral is the average of the displayed integral against the probability measure obtained by normalizing the left Cayley column density. The integrand of this average is at least $L$ for each $k_0$, so the group integral is at least $L$. [Integral of the Cayley density for one column](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean#l13-lintegral_cayleydensity_skewcolumnequiv) · [Haar measure in full Cayley coordinates](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l105-lintegral_eq_cayleychart) · [Lean source · Separating the coordinate measures to obtain $c_G$](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=33#L29)

[Lean source](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=33#L19)

### L38 lintegral_mul_le_of_frameMatrix_le

Let $w,\phi\ge0$ be measurable, assume $w$ is left $\mathcal S$-invariant and $\int_{\mathcal U^0}\phi(uy)\,du\le K$ for each $y$, and let $R\ge1$. Suppose that if $s\in\mathcal U$ and both $y,sy$ give nonzero values of $\phi$, every entry of the frame matrix of $s$ has absolute value at most $R$. Unfold $\int\phi w$ along the $\mathcal U$-orbits. Since $w$ is constant on each orbit, it suffices to prove $\int_{\mathcal U}\phi(uy)\,du\le K(2R)^{2n^2}$ on each orbit. If the integrand vanishes on the orbit the bound is immediate. Otherwise use right translation in the unimodular group to choose a point where $\phi$ is nonzero. Split Haar measure into the Haar measure on $\mathcal U^0$ and Lebesgue measure in the upper-triangular frame coordinates. Each frame coordinate contributing to the integral lies in the complex disk of radius $R$, of area $\pi R^2\le(2R)^2$. There are at most $n^2$ such coordinates. For each fixed set of coordinates the integral on the $\mathcal U^0$ fiber is bounded by $K$. Since $R\ge1$ this gives the claimed orbit bound. Multiply by $w$ and integrate over the quotient.

$$
\int_{G_1}\phi w\le K(2R)^{2n^2}\int_{\mathcal U\backslash G_1} w .
$$

[The Haar measure of $\mathcal U$ in fiber and frame coordinates](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l239-shapebesselhaar) · [Lean source · Restricting the fiber integral to bounded frame coordinates](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=54#L35)

### L62 lintegral_gramSection_integral_le

Let $P\ge8r$. Suppose the $P^{-6}$ neighborhood of $Z$ is contained in the open cell, the frame discriminant there is at least $c>0$, and the norms of the matrix and its inverse and the inverse square root of the last-coordinate defect are all at most $P$. Suppose the Bessel vector $F_0$ belongs to a family of continuous Bessel derivative vectors $F_w$, where the terms in a derivative along a curve are obtained by prepending a matrix index. Assume that for every derivative word $w$ of length at most $2n^2$, the vector $F_w$ has Schur constant at most $P^{2|w|}D$. Take measurable, integrable $\phi$ with $\|y\|\le P^{20}$ whenever $\phi(y)\ne0$. We prove at the fixed point $Z$ that

$$
c_Gc^{k-1}\int_{\|u\|\le P^{20}}\int_{\mathcal H}
\left\|\int_{G_1}\phi(y)F_0(\gamma_Z(uh)^{-1}y)\,dy\right\|^2 dh\,du
\ \le\ P^{2000n^2} D\int_{G_1}|\phi|^2 .
$$

[The derivative word rule and the Schur bound on the quotient](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l54-schurle "Starts at the first subsection for these definitions or lemmas") · [Lean source · Hypotheses and conclusion of the section mean-square bound](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=68#L58)

**Put the section point in a real coordinate cube.** Identify frame matrices with $d=2n^2$ real coordinates by their real and imaginary parts. Let $e$ be the measure-preserving coordinate map and put $X=Z+e(x)$. On the cube $0\le x_a\le P^{-8}$ we have $\|X-Z\|\le2n^2 P^{-8}<P^{-6}/2$. Let $Q$ be the open ball centered at $Z$ of radius $P^{-6}/2$. For every $X\in Q$, the ball of radius $P^{-6}/2$ centered at $X$ lies in the original neighborhood. The section matrix bound gives $\|\gamma_X\|\le P^{12}$ and $\|d\gamma_X\|\le4P^{18}$. Fix $(h,u)$, where the embedding of $h$ is unitary and $\|u\|\le P^{20}$, and set $g_x=\gamma_X(uh)^{-1}$. The map $e$ sends a unit real coordinate direction to a matrix unit or its imaginary multiple, of operator norm one. Differentiate along this coordinate and write $g_x'=g_x A_x$. Since a group element and its inverse have equal operator norms, $\|g_x^{-1}\|\le P^{32}$, and $\|g_x'\|\le4P^{38}$. Consequently $P^{40}\|A_x\|\le P^{112}$. [Local norm and derivative bounds for the section matrix](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l96-norm_sectionmatrix_le) · [Lean source · Choosing measure-preserving coordinates and the small cube](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=80#L69) · [Lean source · Bounding the logarithmic derivative coefficient of the moving section](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=104#L92)

**Construct integrals that can be differentiated successively.** At $g_x y$ the logarithmic derivative coefficient is $y^{-1}A_x y$. Expand each entry as $\sum_{a,b}(y^{-1})_{ia}(A_x)_{ab}y_{bj}$, and take the four matrix indices together as one letter $\ell$. For a word $w$, let $\operatorname{pr}(w)$ be the word retaining the Bessel derivative indices $(i,j)$. Define $\psi_w$ by starting with $\phi$ and multiplying by $(y^{-1})_{ia}y_{bj}/P^{40}$ for each letter. Where $\phi$ is nonzero these factors have absolute value at most one, so $|\psi_w|\le|\phi|$. Define

$$
f_w(x,h,u)=\int \psi_w(y)\,F_{\operatorname{pr}(w)}(g_x y)\,dy .
$$

The Bessel vectors and their derivative vectors are bounded and $\phi$ is integrable. In $Q$, each coordinate derivative is dominated by a finite constant times $|\phi(y)|$, so the dominated differentiation theorem permits differentiation under the integral. Pull the coefficients $P^{40}(A_x)_{ab}$ outside the integrals and use the triangle inequality to obtain

$$
\|\partial_{x_a}f_w(x,h,u)\|\le P^{112}\sum_\ell\|f_{\ell w}(x,h,u)\|.
$$

[Lean source · Test functions absorbing the factors in $y^{-1}A_xy$](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=90#L81) · [Lean source · Using an integrable majorant to differentiate under the integral](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=115#L105)

**Use the Schur bound on the quotient to control the cube integral.** Fix a word $w$ and choose a nonnegative measurable function $\chi$ whose integral along each $\mathcal U^0$-orbit is one. Write $Z(g)$ for the frame Gram matrix of a group element and define

$$
m(g)=\chi(g)\,\mathbf 1_{\{Z(g)\in Q\}},\qquad
V_w(g)=\left\|\int\psi_w(y)F_{\operatorname{pr}(w)}(gy)\,dy\right\|^2.
$$

The function $V_w$ is left $\mathcal S$-invariant. In particular it is unchanged by the left $\mathcal U^0$ and $\mathcal H$ factors in the chart. These factors also preserve the Gram matrix. Integration of $mV_w$ over the left $\mathcal U^0$ thus leaves $V_w$ times the indicator of $Q$. The coordinates preserve measure, and $\mathfrak g(X)\ge c$ on $Q$. For each left compact factor, the open-cell chart integral therefore dominates the integral of $|f_w|^2$ on the cube with measure $c_G c^{k-1}dh\,du$ in $(h,u)$, where we may restrict further to $\|u\|\le P^{20}$. The open-cell integral lower bound puts this cube integral below $\int_{G_1}mV_w$. If $m(g)$ and $m(sg)$ are both nonzero and $s\in\mathcal U$, then $Z(g)$ and $Z(sg)$ belong to $Q$. From $Z(g)=\mathrm{frameMatrix}(s)^* Z(sg)$, multiplication by the inverse of $Z(sg)$ bounds each frame matrix entry by $P^2$. The integral of $m$ on each $\mathcal U^0$-orbit is at most one. Apply the unipotent orbit bound with $K=1,R=P^2$, then apply the Schur bound to $\psi_w$ and use $|\psi_w|\le|\phi|$. The resulting upper bound for this word's cube integral is

$$
(2P^2)^{2n^2}P^{2|w|}D\int|\phi|^2.
$$

For $|w|\le d$ this is at most $P^{10n^2}D\int|\phi|^2$. [Relation between the unipotent frame matrix and the Gram matrix](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l88-realframegram_eq_framematrix_mul) · [Lean source · Passing through the group integral to apply Schur's bound on the quotient](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=131#L116)

**Apply the Sobolev trace in each coordinate.** The cube has side length $P^{-8}$ and the derivative coefficient is $P^{112}$. There are $r^4\le P^4$ possible letters. The Sobolev factor per coordinate is at most

$$
2P^8\bigl(1+(r^4P^{112})^2\bigr)\le P^{242}.
$$

Iterating over $d=2n^2$ coordinates and multiplying by the cube integral bound gives a mean square at the corner $x=0$ of at most $P^{494n^2}D\int|\phi|^2\le P^{2000n^2}D\int|\phi|^2$. For the empty word $F_{\operatorname{pr}(\varnothing)}=F_0$ and $\psi_{\varnothing}=\phi$, so this is the claimed estimate at the fixed section point. [Iterating the one-dimensional Sobolev trace over the coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l66-sobolev_chain) · [Lean source · Substituting the alphabet size, scale, and Schur constant](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=134#L132)

[Lean source](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=134#L62)
