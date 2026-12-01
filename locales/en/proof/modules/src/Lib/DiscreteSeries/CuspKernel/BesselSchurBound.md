# Convolution of Bessel vectors and Schur orthogonality

Let $G$ be a locally compact Polish group with two-sided Haar measure. The subgroup $S\le G$ carries an inversion-invariant s-finite measure admitting a cutoff function. Let $\nu$ be the s-finite orbit measure constructed from that cutoff. For a left $S$-invariant integrand, its $\nu$-integral can be computed on the quotient $S\backslash G$. We first establish the convolution identities and then use the reproducing kernel to compute the squared norm of the convolution. [Proof of the right-translation formula for orbit measure](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l168-identdistrib_orbitmeasure_mul_right)

The translated integral identity for a reproducing kernel also gives idempotence under convolution. [Conditions on an idempotent kernel](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l84-isidempotentkernel)

### L15 convolve

For a vector-valued function $F$ and a scalar function $x$, use the following convolution convention.

$$
(F*x)(y)=\int_G x(a^{-1})F(ya)\,da .
$$

If $F$ is scalar-valued as well, the change of variable $b=ya$ gives the equivalent expression $\int_G F(b)x(b^{-1}y)\,db$. [Lean source · Definition of vector-valued convolution](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=16#L13)

### L22 IsBesselFunction

Require $F:G_1\to\mathbb C^I$ to be bounded and strongly measurable. For $u\in\mathcal U$, require $F(uy)=\exp(\sigma(u)-\overline{\sigma(u)})F(y)$, where $\sigma$ is the sum of the simple-root coordinates. For the embedded $h\in U(\kappa)$, require $F(\iota(h)y)=\operatorname{rep}(h)F(y)$. The first action is by a unit-modulus scalar, and the second is by a unitary matrix. [Lean source · Bounded measurability and the two left transformation laws](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=24#L18)

### L28 besselValueRep

A unitary matrix acts on the Euclidean space $\mathbb C^I$ as a continuous linear isometry with inverse the conjugate transpose. Reading each matrix of the representation as this operator gives a representation in the unitary operator group. [Lean source · The unitary matrix representation as a representation by continuous operators](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=29#L26)

### L46 lintegral_enorm_sq

If $F\in L^1(\nu)\cap L^\infty(\nu)$, then $\|F\|^2\le\|F\|_\infty\|F\|$ almost everywhere, so $\|F\|^2$ is integrable. Its real integral is nonnegative. As an extended nonnegative real it equals $\int^-\|F\|^2\,d\nu$. [Lean source · Essential boundedness gives integrability of the squared norm](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=47#L43)

### L49 IsIdempotentKernel.integral_inv_mul_translate

Let $\psi$ be a continuous integrable Hermitian reproducing kernel with $d=\psi(1)\ne0$. Its reproducing condition is the following identity.

$$
\int_G \psi(b)\psi((b x)^{-1}y)\,db=\frac{\psi(x^{-1})\psi(y)}{\psi(1)}
$$

Set $x=g^{-1}$ and use the measure-preserving inversion $a=b^{-1}$ for two-sided Haar measure. This gives $\int_G\psi(a^{-1})\psi(gay)\,da=\psi(g)\psi(y)/d$. Evaluating self-convolution at the identity and using $\psi(b^{-1})=\overline{\psi(b)}$ also gives $d=\int_G|\psi(b)|^2db>0$. [The reproducing kernel and self-convolution](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l84-isidempotentkernel "Starts at the first subsection for these definitions or lemmas") · [Lean source · Inversion and choice of translation parameter](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=51#L49)

### L53 convolve_star

Write $x^\star(y)=\overline{x(y^{-1})}$. Evaluate $\psi*x=x$ at $y^{-1}$ and conjugate. Using $\overline{\psi(y^{-1}a)}=\psi(a^{-1}y)$ gives

$$
x^\star(y)=\int_G x^\star(a)\psi(a^{-1}y)\,da=(x^\star*\psi)(y).
$$

The final equality uses the equivalent scalar convolution formula. [Lean source · Inversion and conjugation turn left reproduction into right reproduction](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=56#L53)

### L60 integrable_convolve

Assume $x,z\in L^1(G)$. Take the absolute value of the convolution integrand and then integrate in $y$. Right translation $y\mapsto ya$ preserves Haar measure, as does inversion. Tonelli gives

$$
\int_G\int_G |z(a^{-1})x(ya)|\,da\,dy=\|z\|_1\|x\|_1<\infty .
$$

The triangle inequality for integrals now gives $x*z\in L^1(G)$. [Lean source · Integrability from the measure-preserving skew product](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=61#L60)

### L70 IsBoundedMeasurable.continuous_convolve

Suppose $F$ is bounded and strongly measurable and $x\in L^1(G)$. Substitute $b=ya$ to express $(F*x)(y)$ as $\int_G x(b^{-1}y)F(b)\,db$. The weight $b\mapsto x(b^{-1}y)$ is a left translate of $x(\cdot^{-1})$ and is continuous in $y$ in the $L^1$ norm. Pairing with bounded $F$ is an operator with norm at most $\|F\|_\infty$. Thus convolution is continuous. [Lean source · Pairing the translated $L^1$ weight with an $L^\infty$ vector](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=73#L67)

### L75 IsBoundedMeasurable.convolve_right

The convolution is continuous. The bound $\|(F*x)(y)\|\le \|F\|_\infty\int_G |x(a^{-1})|\,da=\|F\|_\infty\|x\|_1$ also makes it bounded. [Lean source · The uniform integral bound and continuity](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=77#L75)

### L81 IsBoundedMeasurable.integrable_smul

Fix $y$. The map $a\mapsto F(ya)$ is strongly measurable and bounded. Multiplication by the integrable scalar $x(a)$ gives a product with norm bounded by $\|F\|_\infty |x(a)|$, so the product is integrable. [Lean source · An integrable weight times a bounded strongly measurable factor](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=82#L79)

### L84 IsBoundedMeasurable.convolve_assoc

Expand $((F*x)*z)(y)$. The integrand has norm bounded by $\|F\|_\infty|z(b^{-1})||x(a^{-1})|$, so Fubini applies. For fixed $b$, substitute $c=ba$ to write the vector factor as $F(yc)$ and use $a^{-1}=c^{-1}b$ in the scalar term. Integrating first in $b$ gives $\int_G x(c^{-1}b)z(b^{-1})\,db=(x*z)(c^{-1})$. Thus $((F*x)*z)(y)=(F*(x*z))(y)$. [Lean source · The skew-product substitution and Fubini give associativity](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=85#L84)

### L92 IsBoundedMeasurable.lintegral_sq_convolve

Use functions with values in a complex Hilbert space. Assume $F$ is bounded, strongly measurable, and integrable for $\nu$, with left $S$ action $F(sy)=c(s)F(y)$ and $|c(s)|=1$. Assume $\psi$ is a bounded reproducing kernel as above, $F*\psi=F$, $x\in L^1(G)$, and $\psi*x=x$. Set $A=F*x$. Convolution preserves the same left transformation law and makes $A$ bounded. The identity $x=\psi*x$ gives boundedness of $x$, which thus belongs to $L^2(G)$. [Lean source · Hypotheses for Schur orthogonality](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=41#L34) · [Lean source · Boundedness of the convolutions](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=95#L89)

**Express the squared norm as an inner product.** Use the convention that the inner product is linear in the second variable. Set $b(a,y)=\langle A(ya),x(a)F(y)\rangle$. Left translation multiplies both vectors by the same unit-modulus factor, so $b(a,\cdot)$ is left $S$-invariant. For fixed $y$, inversion of $a$ gives $\int_G b(a,ya^{-1})\,da=\langle A(y),A(y)\rangle$. Also $|b(a,y)|\le\|A\|_\infty |x(a)|\|F(y)\|$, so $b$ is integrable for the product measure. The right-translation formula for orbit measure applies to $b$ and its absolute value. Thus replacing $y$ by $ya^{-1}$ also preserves the absolute integral of each slice. This gives the integrability needed for the two uses of Fubini.

$$
\begin{aligned}
\int_G \|A(y)\|^2\,d\nu(y)
 &=\int_G\int_G b(a,y)\,da\,d\nu(y)\\
 &=\int_G\langle (A*x^\star)(y),F(y)\rangle\,d\nu(y).
\end{aligned}
$$

The last line uses conjugate linearity in the first variable, which moves $x(a)$ to that variable as $\overline{x(a)}=x^\star(a^{-1})$. [Lean source · Right translation of the quotient variable and both product-integrability checks](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=103#L96) · [Lean source · Two applications of Fubini and moving the inner product through the integral](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=115#L107)

**Use the reproducing kernel to evaluate the convolution.** For integrable $w$, expand $(\psi*w)*\psi$. Integrate the two $\psi$ factors first and use the translated identity from L49 to obtain

$$
((\psi*w)*\psi)(g)=\frac{(\psi*w)(1)}{d}\,\psi(g).
$$

Take $w=x*x^\star$. Associativity, $\psi*x=x$, and $x^\star*\psi=x^\star$ give $(\psi*w)*\psi=w$ and $\psi*w=w$. Also $w(1)=\int_G |x(a)|^2\,da$, so $x*x^\star=(\|x\|_2^2/d)\psi$. By associativity and $F*\psi=F$ we get $A*x^\star=(\|x\|_2^2/d)F$. Substitution into the preceding computation gives

$$
\|F*x\|_{L^2(\nu)}^2=\frac{\|x\|_{L^2(G)}^2}{d}\,\|F\|_{L^2(\nu)}^2 .
$$

The factor is a nonnegative real, so conjugation in the inner product leaves it unchanged. Apply L46 to pass from the real integral of the integrable squared norm to the extended nonnegative integral, obtaining the stated equality. [Lean source · Reproduction from both sides gives a constant multiple of the kernel](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=111#L104) · [Lean source · Combining the inner product with the nonnegative squared norm](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=115#L112)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=115#L92)

### L119 IsBoundedMeasurable.lintegral_sq_convolve_convolve_le

Retain the hypotheses of L92. For $z\in L^1(G)$ set $z^\vee(a)=z(a^{-1})$ and $q=x*z^\vee$. Associativity gives $(F*x)*z^\vee=F*q$ and $\psi*q=q$. The function $q$ is integrable, and the left reproducing identity with a bounded kernel gives boundedness. Hence it belongs to $L^2(G)$. The first application of Schur orthogonality gives $\|F*q\|_{L^2(\nu)}^2=(\|q\|_2^2/d)\|F\|_{L^2(\nu)}^2$. [Lean source · The combined scalar weight has left reproduction](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=125#L117)

**Estimate the combined weight.** Conjugate inversion gives $q^\star*\psi=q^\star$. Apply Schur orthogonality to the scalar function $q^\star$ on $G$, using the trivial orbit subgroup, to get $\|q^\star*x\|_2^2=\|q\|_2^2\|x\|_2^2/d$. Evaluating the associative convolution at the identity gives

$$
\|q\|_2^2=(q^\star*q)(1)
=((q^\star*x)*z^\vee)(1)
=\int_G (q^\star*x)(a)z(a)\,da .
$$

Cauchy–Schwarz bounds the square of this value by $\|q^\star*x\|_2^2\int^-_G|z|^2$. If $\|q\|_2^2>0$, cancel this finite positive factor in the extended nonnegative reals to obtain $\|q\|_2^2\le(\|x\|_2^2/d)\int^-_G|z|^2$. If $\|q\|_2^2=0$, the inequality holds immediately. Substituting into the first Schur equality gives

$$
\int_G^-\|(F*x)*z^\vee\|^2\,d\nu
\le \frac{\|x\|_2^2}{d}\,\frac{\|F\|_{L^2(\nu)}^2}{d}\,\int_G^-|z|^2 .
$$

The last integral may be infinite, and the products are taken in the extended nonnegative reals. [Lean source · Schur orthogonality on the trivial quotient and the Cauchy–Schwarz bound](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=132#L126) · [Lean source · Substitution into Schur orthogonality for the outer convolution](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=137#L133)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=137#L119)
