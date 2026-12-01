# Convolution, circle averages, and vanishing for idempotent kernels

The group integrals use Haar measure. After establishing product integration, convolution, and the Cauchy–Schwarz bound, we prove that an idempotent kernel annihilates certain subgroup-invariant functions under the stated height and translation hypotheses. The vanishing lemma is used for the constant term of cusp forms. [Application of the vanishing lemma to cusp forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l99-spaceisformnorm_le_of_dist_le)

### L22 IsBoundedMeasurable

Require $F:Z\to X$ to be strongly measurable and require one constant $C$ with $\|F(z)\|\le C$ for every $z$. Strong measurability is used for Bochner integration. The pointwise norm bound applies after each translation. [Lean source · Strong measurability and a global norm bound](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=24#L20)

### L28 The extended nonnegative real number one is finite

The extended nonnegative real $1$ comes from a finite real number, so $1\ne\infty$. This supplies the exponent condition for the $L^1$ estimate. [Lean source · The exponent one is finite](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source#L28)

### L30 IsBoundedMeasurable.of

A continuous map from a second-countable space equipped with its Borel measurable structure is strongly measurable. A uniform norm bound then gives the bounded strong measurability condition. [Lean source · Continuity and boundedness give the condition](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=32#L30)

### L34 IsBoundedMeasurable.comp

Compose $F$ with the measurable map $j$. Simple functions approximating the strongly measurable function still give simple approximants after composition with $j$, so $F\circ j$ is strongly measurable. The global bound for $F$ bounds the composite. [Lean source · Composition preserves strong measurability and the bound](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=35#L34)

### L37 IsBoundedMeasurable.memLp_top

The pointwise norm bound gives the same bound almost everywhere. Together with strong measurability it puts $F$ in $L^\infty(\mu)$. [Lean source · Essential boundedness from the pointwise bound](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=38#L37)

### L40 IsBoundedMeasurable.integrable_mul_comp

If $c$ is integrable, $F$ bounded strongly measurable, and $j$ measurable, then $c(a)F(j(a))$ has a strongly measurable representative. Its norm is bounded by $C|c(a)|$, with $C$ a bound for $F$. Thus the product is integrable. [Lean source · Integrability of the product of an $L^1$ function and an $L^\infty$ function](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=42#L40)

### L46 sq_lintegral_le

Suppose $f,g\ge0$ are almost everywhere measurable and $h^2\le fg$ pointwise in the extended nonnegative reals. Then $h\le\sqrt f\sqrt g$, so monotonicity and Cauchy–Schwarz for lower integrals give

$$
\left(\int^-h\,d\mu\right)^2
\le\left(\int^-\sqrt f\sqrt g\,d\mu\right)^2
\le\left(\int^-f\,d\mu\right)\left(\int^-g\,d\mu\right).
$$

The square roots and inequalities are in the extended nonnegative reals. If one factor has integral zero, it vanishes almost everywhere, and so do the product and $h$. Their integrals are zero. [Lean source · Hölder’s inequality with exponent two for the square-root factors](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=49#L44)

### L55 MeasureTheory.MeasurePreserving.fubini

Let the two product measures be s-finite. Suppose the measurable map $T$ satisfies $T_*(\nu\times\mu)=\rho$ and $F$ is integrable for $\rho$. The pushforward integration formula makes $F\circ T$ integrable for the product measure with the same integral. Apply Fubini in the two coordinates to obtain

$$
\int\!\int F(T(k,g))\,d\mu(g)\,d\nu(k)=\int F\,d\rho .
$$

[Lean source · Change of variables by pushforward, followed by Fubini](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=58#L53)

### L63 integral_skew_product

Assume the two measures are s-finite, $(k,g)\mapsto T_k(g)$ is jointly measurable, and each $T_k$ preserves $\mu$. For a measurable set $B$, write $B_k$ for its section at $k$. Since $\mu(T_k^{-1}(B_k))=\mu(B_k)$, integrating the sections shows that $(k,g)\mapsto(k,T_k(g))$ preserves $\nu\times\mu$. If $f$ is integrable for the product measure, measure preservation and Fubini make the function $g\mapsto\int f(k,T_k(g))\,d\nu(k)$ integrable and give

$$
\int\!\left(\int f(k,T_k(g))\,d\nu(k)\right)d\mu(g)
=\int\!\left(\int f(k,g)\,d\mu(g)\right)d\nu(k).
$$

[Lean source · Measure preservation of the skew product and interchange of integrals](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=68#L60)

### L73 integral_conv

Use s-finite measures and assume $\mu$ is left invariant on the group, whose multiplication and inversion are measurable. Let $k$ be integrable for $\nu$, let $\alpha$ be integrable for $\mu$, let $F$ be bounded strongly measurable with values in a complex Banach space, and let $j$ be measurable. The norm of the joint integrand $k(x)\alpha(g)F(j(x)g)$ is bounded by $|k(x)||\alpha(g)|\|F\|_\infty$, with the pointwise supremum norm. Hence either order of integration is valid. For fixed $x$ change variables to $g'=j(x)g$ and use Fubini. This gives

$$
\int \beta(g')F(g')\,d\mu(g'),\qquad
\beta(g')=\int k(x)\alpha(j(x)^{-1}g')\,d\nu(x).
$$

This combines the two weights into one convolution weight. [Lean source · Product integrability, left translation, and Fubini](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=80#L70)

### L84 IsIdempotentKernel

The complex-valued function $e$ is continuous and integrable, satisfies $e(g^{-1})=\overline{e(g)}$ and $e(1)\ne0$, and obeys the identity below for all $x,y$.

$$
\int e(z)e((zx)^{-1}y)\,dz=\frac{e(x^{-1})e(y)}{e(1)}.
$$

This identity controls the translated integral of the kernel product. Setting $x=1$ gives convolution idempotence. [Lean source · Continuity, integrability, Hermitian symmetry, and the translated integral identity](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=89#L82)

### L91 IsIdempotentKernel.convolution_self

Take $x=1$ in the reproducing identity. Since $e(1)\ne0$, the factor on the right is one and $\int e(z)e(z^{-1}y)\,dz=e(y)$. [Lean source · The reproducing identity at the identity element](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=92#L91)

### L104 integral_idem_mul_eq_zero

Let $G$ be locally compact and second countable and let $e$ be an idempotent kernel as above. Take a continuous height $H:G\to\mathbb R$ and an integrable moment $|e(g)|\ell(g)\in L^1$ with $|H(xg)-H(x)|\le\ell(g)$. Let $D\le G\times\mathbb C^\times$ satisfy $H(zg)=H(g)-\log|c|$ for $(z,c)\in D$. Assume each neighborhood $W$ of the identity admits a nonzero complex scalar with $|\tau|\ne1$ such that for every $x$ there is $b_x\in W$ with $(xb_xx^{-1},\tau)\in D$. For a bounded continuous function $f$ invariant on the left under $N=\{r:(r,1)\in D\}$, we must prove $\int e(g)f(xg)\,dg=0$ for all $x$. [Lean source · The height, moment, and conjugate translation hypotheses](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=109#L98)

**Restrict to the range of the convolution projection.** On bounded continuous functions define $Tf(x)=\int e(g)f(xg)\,dg$. The integrable function $|e|\|f\|_\infty$ supplies domination for continuity and gives $\|Tf\|_\infty\le\|e\|_1\|f\|_\infty$. By Fubini, left translation, and $e*e=e$, we have $T^2=T$. The operator $T$ commutes with left translations. Let $\mathcal P$ consist of functions fixed by $T$ and invariant on the left under $N$. Then $Tf\in\mathcal P$, so it suffices to show $\mathcal P=\{0\}$. [Lean source · The convolution operator and its invariant fixed subspace](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=126#L110)

**Find a translation close to the identity.** Continuity of left translation in the Haar $L^1$ norm gives a neighborhood $W$ such that $\|e-e(b^{-1}\cdot)\|_1<1/2$ for $b\in W$. Choose the corresponding $\tau$ and elements $b_x$, with $b_1$ the choice at $x=1$. Membership $(b_1,\tau)\in D$ makes $b_1$ normalize $N$, so $Uf(x)=f(b_1x)$ preserves $\mathcal P$. The following product lies over the identity in the second factor.

$$
(b_1,\tau)(xb_xx^{-1},\tau)^{-1}
=(b_1xb_x^{-1}x^{-1},1)\in D,
$$

Thus for $f\in\mathcal P$ we have $f(b_1x)=f(xb_x)$. Use $Tf=f$ and replace $g$ by $b_x^{-1}g$ in the integral for the latter value. This gives

$$
|f(x)-Uf(x)|\le\|e-e(b_x^{-1}\cdot)\|_1\|f\|_\infty.
$$

Taking the supremum gives $\|1-U\|\le1/2$. [Lean source · Using two elements of $D$ to compare the translations](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=135#L118)

**Use the height phase to force a vanishing operator power.** Choose an integer $m>0$ satisfying the following inequality.

$$
\frac{\pi}{m|\log|\tau||}\int |e(g)|\ell(g)\,dg<1.
$$

Set $M(x)=\exp(i\pi H(x)/(m\log|\tau|))$ and $Sf=T(Mf)$. The height $H$ is left $N$-invariant, so this operator preserves $\mathcal P$. From $H(b_1x)=H(x)-\log|\tau|$ we get $M(b_1x)=e^{-i\pi/m}M(x)$ and hence $US=e^{-i\pi/m}SU$. Commuting the translation past the other operator $m$ times yields $US^m=-S^mU$. Consequently

$$
2S^m=(1-U)S^m+S^m(1-U),\qquad
2\|S^m\|\le2\|1-U\|\,\|S^m\|\le\|S^m\|.
$$

It follows that $S^m=0$. [Lean source · The phase and anticommutation force the operator power to vanish](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=139#L130)

**Prove injectivity.** For $f\in\mathcal P$, the identity $Tf=f$ gives

$$
Sf(x)-M(x)f(x)
=\int e(g)\bigl(M(xg)-M(x)\bigr)f(xg)\,dg .
$$

The Lipschitz bound for the unit-circle exponential and the height difference give $\|Sf-Mf\|_\infty\le c_0\|f\|_\infty$, where $c_0$ is the coefficient required to be less than one when choosing $m$. If $Sf=0$, the identity $|M|=1$ gives $\|f\|_\infty\le c_0\|f\|_\infty$, so $f=0$. Thus $S$ is injective. With $S^m=0$ this gives $\mathcal P=\{0\}$. Hence the original $Tf$ is zero. [Lean source · The Lipschitz bound gives injectivity, and the power vanishes](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=148#L140)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=148#L104)

### L153 integral_eq_of_circle_mean

Let the measure on the underlying space be s-finite. Suppose each $T_\theta$ preserves $\mu$, the map $(\theta,x)\mapsto T_\theta x$ is jointly measurable, $f$ is integrable, and $g(x)=\int f(T_\theta x)\,d\theta$, with Haar probability measure on the circle. Apply the measure-preserving integral formula L63 to obtain

$$
\int g(x)\,d\mu(x)
=\int\!\left(\int f(T_\theta x)\,d\mu(x)\right)d\theta
=\int f(x)\,d\mu(x).
$$

[Lean source · Applying skew-product Fubini to the measure-preserving circle family](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=156#L150)

### L161 integral_toCircle

Suppose $f$ is complex differentiable on the closed unit disk. It is holomorphic in the interior and continuous on the closed disk. By Cauchy's formula, for each $0<r<1$ the value $f(0)$ is the average of $f(re^{2\pi it})$ over $0\le t\le1$. Let $r$ increase to one. Continuity gives uniform convergence to the boundary values, so the average remains $f(0)$. The normalized interval parameter gives Haar probability measure on $\mathbb R/\mathbb Z$. [Lean source · The holomorphic mean-value formula in circle coordinates](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=165#L158)

### L169 le_of_halving

Suppose $f$ is bounded above and $c\ge0$. If some value exceeds $c$, then $M=\sup f>c$, so $M$ is a positive upper bound. By hypothesis each value is at most $M/2$ or at most $c$. Thus $\max(M/2,c)$ is also an upper bound, strictly smaller than $M$. This contradicts the definition of the supremum. [Lean source · Excluding a value above the bound by halving the supremum](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=171#L167)
