# Norm bounds for rational translates, cusp averages, and the Petersson pairing

Let $U(J)$ be the signature unitary group, where $J$ is a Hermitian involution. We construct isotropic dilations near the identity and use them for lattice-height bounds and cusp averages. We then compute the effect of archimedean convolution on the Petersson pairing. [Mathematical proof · The dilation group and its conditions](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l58-dilationgroup)

### L29 exists_conj_mem_dilationGroup

Suppose the column space of $A$ is totally isotropic, $x\in U(J)$, and $c>0$. Then $L=x^{-1}\operatorname{im}A$ is also totally isotropic. Let $P$ be the orthogonal projection onto $L$ for the usual Euclidean inner product. Then $Q=JPJ$ projects onto $JL$. Because $L$ is totally isotropic, $L$ and $JL$ are Euclidean-orthogonal, so $PQ=QP=0$. Define

$$
y=I+cP-\frac{c}{1+c}Q.
$$

On $L$, $JL$, and their joint Euclidean orthogonal complement, the map multiplies by $1+c$, $(1+c)^{-1}$, and $1$, respectively. Since $J$ exchanges the first two spaces and preserves the last, $y^*Jy=J$. Also $\|y-I\|_{\rm op}\le c$. The conjugate $xyx^{-1}$ multiplies $\operatorname{im}A$ by $1+c$. If $v$ is orthogonal to $A$ for the form given by $J$, then $Qx^{-1}v=0$, so $xyx^{-1}v-v$ belongs to $\operatorname{im}A$. Pairing under $J$ with another such orthogonal vector $w$ is unchanged, giving the second condition of the dilation group. [Lean source · Constructing the dilation from the projections onto the isotropic subspace and its $J$-image](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=46#L26)

### L55 ThetaKernel.exists_norm_le_of_isCompact

On the compact set $K$, for each fixed datum $\phi$, the map $k\mapsto\omega(k)\phi$ is continuous. Its norm is bounded, so the operator family is pointwise bounded. The data space is Banach, and the Banach–Steinhaus theorem now gives a common bound on operator norms for all $k\in K$. [Lean source · Applying uniform boundedness to strong continuity on a compact set](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=57#L53)

### L61 ThetaKernel.exists_rat_norm_le_height

Fix the source element $g_0$. By Mahler's compactness criterion, the target elements of height at most $2$ have rational left translates in a single compact set. The purely archimedean target elements with operator norm at most $2$ at each place also form a compact set. Apply L55 to the product of the source points $g_0,1$ with the union of these two compact sets to obtain a common bound $C$. Take any sufficiently large exponent $A$ so that $C\le2^A$. [Mathematical proof · Compact rational representatives from a lower bound on the first minimum](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l147-spacemahler_criterion) · [Lean source · A common operator bound on the two compact sets](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=70#L59)

For integers $k\ge0$, show that any point of height $\le2^{k+1}$ has a rational translate of operator norm $\le 2^{(k+1)A}$. The case $k=0$ uses the compact set from Mahler's criterion. For $k\ge1$, take the vectors in the original lattice with archimedean length below $1$. The rational Hermitian pairing of any two vanishes by finite integrality and the product of their archimedean norms being below $1$. Hence they span a totally isotropic space at each infinite place. Apply L29 with $c=1$ to choose a purely archimedean unitary element $y$ that doubles those coordinates and satisfies $\|y_w\|_{\rm op},\|y_w^{-1}\|_{\rm op}\le2$.

Replace the target point $g$ by $g'=g(y^{-1},1)$. Finite integrality is unchanged and the new archimedean coordinates are the images of the old ones under $y$. Every nonzero vector of old length below $1$ doubles in length, so from the original height bound $2^{k+1}$ its new length is at least $2^{-k}$. Every vector of old length at least $1$ has new length at least $1/2\ge2^{-k}$ by $\|y^{-1}\|\le2$. Hence the height of $g'$ is at most $2^k$ and induction applies. To recover $g$, multiply on the right by $(y,1)$. Its operator norm contributes a factor at most $2^A$, proving the bound in the current dyadic range. [Mathematical proof · Vanishing of the Hermitian pairing on short integral lattice vectors](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one) · [Lean source · Doubling the short vectors to lower the height by one dyadic step](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=87#L72)

For $H=\operatorname{ht}(g)$, use the general lower bound of one on the height to put it in a range $2^k\le H\le2^{k+1}$. The bound is $2^{(k+1)A}\le2^A H^A$. Thus there is a rational $\gamma$ with $\|\omega(g_0,\gamma g)\|\le2^A\operatorname{ht}(g)^A$. [Lean source · Choosing the dyadic range and converting to a power of the height](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=71#L66)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=87#L61)

### L99 Space.IsForm.norm_le_of_dist_le

Let $F$ be a bounded automorphic form fixed by the cusp kernel $e$, and let $a$ be a totally isotropic adelic matrix that is nonzero at each infinite place. Let $N$ be the subgroup of dilations with multiplier one, fixing $a$ and acting trivially on $a^\perp/a$, and let $\Gamma_N$ be the intersection of $N$ with the conjugated rational group. Assume every $u\in N$ has a left translate by $\Gamma_N$ in a fixed compact set $K$, on which $|F(gu)-F(g)|\le D$. Rational invariance of $F$ extends the bound to all of $N$. The quotient $\Gamma_N\backslash N$ has finite, right-translation-invariant quotient measure, which can be normalized to a probability measure. [Lean source · Using compact representatives and rational invariance to obtain a finite covolume and extend the difference bound](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=115#L93)

For the archimedean variable $x$, put $f(x)=\int_{\Gamma_N\backslash N}F(gu(x,1))\,du$. Boundedness and continuity of $F$ and finiteness of the quotient measure give boundedness and continuity of $f$ by dominated convergence. If an archimedean element $r$ fixes $a$ and acts trivially on the corresponding orthogonal quotient at infinity, then $(r,1)$ belongs to $N$. Right translation $u\mapsto u(r,1)$ gives $f(rx)=f(x)$.

At an infinite place $w_0$ put $\mathcal H(x)=\log\|x_{w_0}^{-1}a_{w_0}\|_{\rm op}$. The matrix is nonzero, so the logarithm is defined. Left multiplication by an element dilating $a$ by a common scalar $\tau$ at all infinite places lowers the height by $\log|\tau|$. Right multiplication by $q$ changes $\mathcal H$ by at most $\log\|q_{w_0}\|_{\rm op}$ in absolute value, using equality of the norms of a signature unitary element and its inverse. The norm product $\prod_w\|q_w\|_{\rm op}$ bounds this logarithmic difference, so multiplication by $|e|$ gives an integrable bound. By L29, for every identity neighborhood and every conjugated position the same multiplier $1+c\ne1$ can be chosen, giving the dilation hypothesis of the vanishing lemma for an idempotent kernel. That lemma yields $R(e)f=0$. [Mathematical proof · Vanishing for an idempotent kernel with a logarithmic height](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l104-integral_idem_mul_eq_zero) · [Lean source · Constructing the logarithmic height and checking the hypotheses for cusp-kernel vanishing](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=132#L116)

Also $R(e)F=F$, so Fubini gives $R(e)f(1)=f(1)$. Thus the quotient average of $F(gu)$ is zero. All these values lie in the closed disk of radius $D$ centered at $F(g)$. The disk is closed and convex and contains their average, proving $|F(g)|\le D$. [Mathematical proof · Interchanging the integrals for a bounded function and an archimedean convolution kernel](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l119-integral_mul_realconv) · [Lean source · Combining the zero quotient average with convexity](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=125#L113)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=132#L99)

### L141 Space.integral_comp_mul_right

A continuous rationally left-invariant function $F$ can be integrated on the rational quotient. Right translation preserves the quotient measure, so $F(\cdot x)$ and $F$ have the same distribution there. Their integrals agree, and integrability of either one is equivalent to integrability of the other. [Lean source · Applying right invariance of the quotient measure to a left-invariant function](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=144#L141)

### L146 inner_eq_petersson

The inner product on the form space is defined as the Petersson pairing $\int_{[S]}\bar y\,y'$. The two notations therefore have the same value. [Lean source · Expanding the definition of the inner product](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=146#L146)

### L148 Space.IsAutomorphic.petersson_comp_mul_right

In $\int\overline{F(gx)}F'(g)\,dg$, change variables by $g\mapsto gx$ using L141. The second factor becomes $F'(gx^{-1})$. Thus translating the first argument on the right by $x$ has the same effect as translating the second on the right by $x^{-1}$. [Lean source · Changing variables in the product of the two factors](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=151#L148)

### L153 Space.inner_formRep

The finite adelic group acts by the same right translation on the two forms. By L148, transferring the first translation to the second argument replaces it by the inverse translation, which cancels the existing translation there. Hence the inner product is preserved. [Lean source · Canceling the translations after moving the first to the second argument](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=154#L153)

### L156 Space.conj_petersson

Move complex conjugation inside the Petersson integral to get $\overline{\bar F F'}=F\overline{F'}$. Commutativity of scalar multiplication gives $\overline{\langle F,F'\rangle}=\langle F',F\rangle$. [Lean source · Conjugating the integral and interchanging the two factors](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=157#L156)

### L161 Space.IsForm.conj

Automorphy and boundedness are preserved by pointwise conjugation. If $R(e)F=F$, conjugating the right convolution integral gives $R(\bar e)\bar F=\bar F$. Thus $\bar F$ is a form of the conjugate kernel type. [Lean source · Transferring the automorphy and convolution conditions under conjugation](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=162#L161)

### L168 Space.IsForm.realConv_translate

Suppose $R(e)F=F$. In the convolution of $F(\cdot x)$ by $e$, substitute $R(e)F$ for $F$ and combine the two integrals over the archimedean group. The resulting kernel at $y$ is $\int e(z)e((zx)^{-1}y)\,dz$. The rank-one identity for the idempotent cusp kernel gives $\overline{e(x)}e(y)/e(1)$. Using $R(e)F=F$ again gives $R(e)(F(\cdot x))=\overline{e(x)}F/e(1)$. [Mathematical proof · Composition of convolutions with an intervening right translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l124-realconv_realconv) · [Lean source · Using the translated idempotent identity to obtain a matrix coefficient](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=170#L166)

### L176 Space.IsForm.petersson_real_translate

Apply L148 to the archimedean convolution $R(e)$ and interchange integrals. The adjoint of right translation by $x$ is right translation by $x^{-1}$. Together with $e(x^{-1})=\overline{e(x)}$ and the change of variables by inversion on the archimedean group, this gives self-adjointness of $R(e)$ for the Petersson pairing. Since $F=R(e)F$, we have $\langle F,F'(\cdot x)\rangle=\langle F,R(e)(F'(\cdot x))\rangle$. By L168 the second argument is $\overline{e(x)}F'/e(1)$, so

$$
\langle F,F'(\cdot x)\rangle
=\frac{\overline{e(x)}}{e(1)}\langle F,F'\rangle .
$$

[Mathematical proof · Moving the archimedean convolution into the right-hand argument of the Petersson pairing](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l128-spacepetersson_realconv_right) · [Lean source · Computing the pairing by self-adjointness and the rank-one translation formula](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=182#L174)

### L186 Space.IsForm.petersson_realConv_realConv

Let $\alpha,\beta$ be integrable. Both forms are bounded and the quotient measure is finite, allowing Fubini for the convolutions. The first argument of the pairing contributes $\overline{\alpha(x)}$ and the second contributes $\beta(y)$. By L148, $\langle F(\cdot x),F'(\cdot y)\rangle$ becomes $\langle F,F'(\cdot x^{-1}y)\rangle$. L176 gives the coefficient, so

$$
\langle R(\alpha)F,R(\beta)F'\rangle
=\left(\int\!\!\int\overline{\alpha(x)}\beta(y)
\frac{\overline{e(x^{-1}y)}}{e(1)}\,dy\,dx\right)
\langle F,F'\rangle .
$$

[Lean source · Interchanging the integrals and applying the Petersson formula for a right translate](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=191#L184)
