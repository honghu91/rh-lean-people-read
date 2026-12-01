# Kronecker's first limit formula and the logarithm of CM theta

### L25 kronecker_limit

Let $A$ be the lattice area and $\Delta$ its discriminant, and fix a normalization parameter $k>0$. The upper half-plane parametrization writes the lattice as $\Lambda=a(\mathbf Z z+\mathbf Z)$ with $y=\Im(z)>0$ and $A=|a|^2y$. For $m>0,\ n\in\mathbf Z$, set $w=|mz+n|$ and define the error between a row term and its integral [Upper half-plane parametrization of the lattice](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l136-exists_lattice_eq_mul_tau)
$$
D_{m,n}(s)=\int_0^1\bigl(w^{-2s}-|mz+n+u|^{-2s}\bigr)\,du
$$
For $1\le s\le2$, all but finitely many $(m,n)$ have $w>2$, and the moduli in the integral are at least $w/2$. On this range the derivative of the power function and the mean value theorem give $|D_{m,n}(s)|\le4(w/2)^{-3}$. The sum of inverse cubes over the nonzero lattice points converges. The error series therefore converges uniformly on $[1,2]$ and is continuous up to $s=1$.

Join the unit intervals of one row to form the real line. The real-line power integral gives $G(s)m^{1-2s}$ with $G(s)=\sqrt\pi\,\Gamma(s-\tfrac12)y^{1-2s}/\Gamma(s)$. The sum of the positive rows is the error sum plus $G(s)\zeta(2s-1)$. By symmetry the negative rows give the same sum. The zero row contributes $2\zeta(2s)$, with the origin term set to zero. Decompose $\zeta$ into its pole term and regular part $\zeta_0$ to get [Power integral on the real line](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l181-lintegral_norm_add_rpow)
$$
(s-1)\sum_{m,n}|mz+n|^{-2s}=(s-1)T(s)+G(s),
$$
Here $T(s)=2\bigl(\sum_{m>0,n}D_{m,n}(s)+(2s-1)^{-1}+\Re\zeta_0(2s)+G(s)\Re\zeta_0(2s-1)\bigr)$ is right-continuous at $1$. Set $F(s)=(ky)^s((s-1)T(s)+G(s))$. The lattice parametrization and the area formula cancel the factor $|a|^2$ in the normalized lattice terms, so this is the normalized series sum on $1<s<2$. Since $G(1)=\pi/y$, it has $F(1)=\pi k$.

To compute $T(1)$, expand the cotangent in partial fractions for each positive row. Taking imaginary parts converts the paired reciprocal terms to inverse squared moduli. For $q=e^{2\pi iz}$ the constant term of the cotangent expansion cancels the integral of the row. The remaining geometric series gives
$$
\sum_{m>0,n}D_{m,n}(1)=-\frac{2\pi}{y}\log|P|,\qquad P=\prod_{m>0}(1-q^m).
$$
The series $\sum_{m,j\ge1}|q|^{mj}/m$ is summable, so interchange the sums and use $\log(1-w)=-\sum_{j\ge1}w^j/j$ to express the result by the product. This yields $T(1)=2(-2\pi\log|P|/y+\pi^2/6+\pi\gamma/y)$. The Gamma values and derivatives at $1/2$ and $1$ give $G'(1)=-2\pi(\log2+\log y)/y$. By right continuity the right derivative of $(s-1)T(s)$ is $T(1)$. Apply the product rule and the discriminant identity
$$
\log|\Delta|=12\log(2\pi/|a|)-2\pi y+24\log|P|
$$
to simplify the result to $F'_+(1)=\pi k(2\gamma-\log(A/(k\pi^2))-\log|\Delta|/6)$. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=88#L25)

### L93 Typeclass instance L93

The norm of $p$ in $C_p$ is less than $1$, so its image in the residue field of the valuation ring is zero. Since $p$ is prime, CharP.of_eq_zero identifies the characteristic as $p$. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=94#L93)

### L97 map_sqrt_neg_sq

The quadratic field element $i\sqrt d$ has square $-d$. Apply the $p$-adic embedding and use preservation of products and integers. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source#L97)

### L100 normPairClosure

Take the closure of the pairs $(\iota_p(a),\iota_p(a\bar a))$ for quadratic integers $a$ in $C_p\times C_p$. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source#L100)

### L102 sqrt_neg_mem_quadInt

Use the quadratic algebraic integer sqrtNegDInt as the representative. Its complex image is $i\sqrt d$. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source#L102)

### L105 QuadField.exists_map_eq_and_map_star_eq_pow

Set $q=\mathrm{primeNorm}(d,p)$ and assume $z^q=z$. Write $F(z)=z^p$ and let $e=\phi(c_0(d))$ be the image of the integral basis generator. By the quadratic splitting criterion, in the inert case Frobenius sends $e$ to its conjugate image $1-e$. In the other cases $q=p$, so $z$ is in the prime field and has an ordinary integer representative. Conjugation fixes that representative, whose image is $z^p=z$. [Frobenius criterion on the integral basis generator](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l54-quadfieldeq_map_c%E2%82%80_pow_iff)

In the inert case $q=p^2$, so $F^2z=z$. The Legendre-symbol identity gives $2e-1$ nonzero, since $p=2$ is never inert under the hypotheses on the field. Under $F$, both this denominator and $z-Fz$ change sign. Thus $n=(z-Fz)/(2e-1)$ is fixed by $F$, and $m=z-ne$ is also fixed by $F$. By mem_bot_iff_intCast choose integer representatives for these two prime-field values. Set $a=m+n c_0(d)$. Then $\phi(a)=z$, and the conjugate maps to $m+n(1-e)=Fz$. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=113#L105)

### L115 mem_normPairClosure_of_pow_eq

Put $q=\mathrm{primeNorm}(d,p)$. Apply exists_map_eq_and_map_star_eq_pow to the residue class of $\zeta$ to choose a quadratic integer $a$ with $\iota_p(a)$ and $\iota_p(\bar a)$ congruent to $\zeta$ and $\zeta^p$, respectively. Both target values have norm $1$ and are fixed by the $q$th power. If $x$ and such a target $y$ are congruent, then $|x/y-1|<1$. By continuousAddCharEquiv_of_norm_mul, $j\mapsto(x/y)^j$ extends to a continuous character on $\mathbf Z_p$. Since $p\mid q$, we have $q^n\to0$. Thus $(x/y)^{q^n}\to1$ and $x^{q^n}\to y$. For the quadratic integers $a^{q^n}$ the first coordinate converges to $\zeta$, and the second coordinate, the product with the image of the conjugate, converges to $\zeta\zeta^p$. This puts the requested pair in the closure. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=130#L115)

### L134 mv_constantCoeff_eq

The constant coefficient of the one-variable power series is its coefficient at the zero exponent vector when written as a multivariate series. The two definitions agree. [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=135#L134)

### L144 CMLattice.exists_log_theta

Write $\Theta=\operatorname{taylorVia}(\iota_p,C.\theta)$. Since $\Theta(0)=1$, the series is invertible. Define $L$ by integrating $-\Theta'/\Theta$ term by term with constant term zero, so $L'=-\Theta'/\Theta$. The quotient of $\exp(-L)$ by $\Theta$ has derivative zero and constant term $1$. In characteristic zero the derivative detects every nonconstant coefficient, so $\Theta=\exp(-L)$. Since $\theta$ is even, $\theta'(0)=0$ and $[X]L=0$.

Differentiate the addition formula for $\theta(z+w)\theta(z-w)$ twice in $w$ and set $w=0$. Use $\theta(0)=1$, $\theta'(0)=0$, and the value and first derivative of sigma at zero to get $\theta'(z)^2=\theta(z)\theta''(z)+(-\theta''(0)+\mathrm{translatedWp}(z))\theta(z)^2$. Pass from this identity near zero to the Taylor series via $\iota_p$. Substitute $\Theta'=-\Theta L'$ and cancel the invertible factor $\Theta^2$. Thus $L''=\operatorname{C}(L_2)+\operatorname{taylorVia}(\iota_p,\mathrm{translatedWp})$ with $L_2=-\iota_p(\theta''(0))$. [Addition formula for the CM theta function](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l323-cmlatticetheta_add_mul_theta_sub)

For a nonzero quadratic integer $a$, multiplication by $a$ preserves the CM lattice and defines a self-isogeny of degree $N$. The area relation gives $N=a\bar a$. The rescaling integrality theorem puts the parameter rescaled by $\iota_p(a)$ in $\mathfrak o[[\phi]]$ and gives $\Theta(\iota_p(a)X)=\Theta(X)^N v$ with $v\in\mathfrak o[[\phi]]$. Thus $v=\exp(\iota_p(N)L-L(\iota_p(a)X))$. At $a=0$ the rescaled parameter is zero and the exponential is one. Rescaling, scalar multiplication, and formal exponentiation on zero-constant series are coefficientwise continuous. Substitution of the parameter identifies $\mathfrak o[[\phi]]$ with a closed subring, so the parameter and exponential integrality extend to every $(b,M)$ in normPairClosure. [Integrality of the rescaled parameter and theta quotient](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l149-cmlatticerescale_translatedwpderiv_mem) · [Power-series generation by the parameter](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l290-cmlatticeisseriesgenerator_translatedwpderiv)

Set $v=\exp(ML-L(bX))$. Its constant term is $1$, so $v$ is invertible in $\mathfrak o[[\phi]]$. This ring is closed under formal differentiation, so $(ML-L(bX))'=v^{-1}v'$ also belongs to it. For a pair coming from a quadratic integer $a$, differentiate this derivative once more and take the constant term. The translated Weierstrass function has constant term zero, so the resulting coefficient is $\iota_p(a(\bar a-a))L_2$ and belongs to the local integer ring. Take the integral generator $\beta$ and its conjugate. Subtract the first coefficient from the conjugate-element coefficient, whose multipliers differ by $\beta^2-\bar\beta^2=i\sqrt d$. Closure under subtraction gives $\|\iota_p(i\sqrt d)L_2\|\le1$. [Closure of the parameter subring under formal differentiation](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l302-cmlatticederiv_mem_phiseriesring) · [Lean source](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=178#L144)
