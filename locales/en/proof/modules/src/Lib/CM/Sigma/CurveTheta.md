# The Weierstrass curve, uniformization, and theta functions of a CM lattice

### L34 PeriodPair.exists_weierstrassP_eq_of_cubic

By thetaSpace_two_eq_span, the section $Q-x\sigma^2$ belongs to the theta space of $(2H,\chi^2)$, where $Q=\wp\sigma^2$ off the lattice and has value $\sigma'^2$ at lattice points. Since $\sigma'$ is nonzero on the lattice, a zero of the section must be off the lattice. If the section were everywhere nonzero, eq_exp_of_ne_zero would make the Riemann form of $2H$ zero, contradicting nondegeneracy from positivity. At a zero $z$, we have $\sigma(z)\ne0$ and hence $\wp(z)=x$. The Weierstrass equation gives $\wp'(z)^2=y^2$. If the sign is opposite to the required value, replace the point by $-z$, since $\wp$ is even and $\wp'$ is odd. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=39#L34)

### L43 analyticAt_

The point $z$ belongs to the complement of the lattice. Apply analyticOnNhd_weierstrassP on a neighborhood in that complement. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L43)

### L45 analyticAt_

The same argument with analyticOnNhd_derivWeierstrassP shows that $\wp'$ is analytic at $z$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L45)

### L49 sigma_two_mul

Fix $z$ and differentiate the sigma addition formula with respect to $w$ off the lattice. Then set $w=z$. The identities $\sigma(0)=0$ and $\sigma'(0)=1$ make the derivative of the left side $-\sigma(2z)$. On the right only $\wp'(z)\sigma(z)^4$ remains. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=51#L49)

### L53 derivWeierstrassP_eq_zero_iff

Off the lattice $\sigma(z)\ne0$, so L49 gives $\wp'(z)=0$ exactly when $\sigma(2z)=0$. Apply sigma_eq_zero_iff. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=54#L53)

### L56 deriv_derivWeierstrassP

Differentiate the Weierstrass equation off the lattice to obtain $2\wp'(\wp''-6\wp^2+g_2/2)=0$. If $\wp'(z)\ne0$, cancel it. If $\wp'(z)=0$, L53 gives $2z\in\Lambda$. Differentiate L49 and evaluate at this point to get $2\sigma'(2z)=-\wp''(z)\sigma(z)^4$. Since the lattice points are simple zeros of $\sigma$, this gives $\wp''(z)\ne0$. Differentiate the earlier product identity off the lattice again. At $z$ the only remaining term is $2\wp''(z)(\wp''(z)-6\wp(z)^2+g_2/2)=0$. Cancel $\wp''(z)$ to conclude. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=62#L56)

### L65 taylorAtZero

Set coefficient $n$ of the formal series equal to $f^{(n)}(0)/n!$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L65)

### L69 taylorVia

Apply the ring homomorphism $\iota$ to the coefficients of taylorAtZero to obtain the formal series over the target semiring. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L69)

### L72 linearSeries

In the multivariable formal series ring, form $c_i X_i$ for each index and sum over the finite index set. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=73#L72)

### L76 quadGen

In $\mathbb C$, put $\omega=(1+i\sqrt d)/2$, taking the square root via the reals. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L76)

### L79 quadInt

Embed the ring of integers of the quadratic field $K$ into $K$, then take its image subring under the given complex embedding. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L79)

### L83 CMLattice

In addition to a period basis, specify $t\notin\Lambda$ with $2t\in\Lambda$ and require $g_2=12\wp(t)^2-4$ and $a_1^2=12\wp(t)$. When $d\ne0$, the image of the ring of integers must preserve the lattice, and $\omega t$ and $\bar\omega t$ must both be outside the lattice. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=91#L83)

### L96 CMLattice.Λ

Take the integral span of the period basis inherited by CMLattice. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L96)

### L100 CMLattice.twistedTranslate

Apply thetaShift for the Hermitian form $mH$. It translates $f$ by $y$ and multiplies by the corresponding nonzero exponential factor. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L100)

### L104 CMLattice.multiplier

Multiply the sigma sign multiplier by the Riemann phase of $H$ determined by $t$. This is the new multiplier. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L104)

### L108 CMLattice.sections

Take the theta space for $(mH,\chi^m)$, consisting of entire functions with that transformation law. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L108)

### L112 CMLattice.θ

Take the twisted translate of sigma at $t$ for $H$ and divide it by its value at zero. The denominator is nonzero since the exponential factor never vanishes and $t$ is outside the lattice. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L112)

### L115 CMLattice.translatedWp

Translate the argument of $\wp$ by $t$, then subtract its value at $t$. Denote the result by $\xi$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L115)

### L118 CMLattice.translatedWpDeriv

Define the coordinate $\phi=(\wp'(z+t)-a_1\xi)/2$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L118)

### L121 CMLattice.phiThetaCube

Define the entire function $G=\sigma(\sigma'\theta-\sigma\theta'-(a_1/2)\sigma\theta)$ using $\sigma,\theta$ and their derivatives. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L121)

### L126 CMLattice.translatedWpDeriv_zero

We have $\xi(0)=0$. Since $t$ is a nonzero class of order two, L53 gives $\wp'(t)=0$. Substituting into the definition gives $\phi(0)=0$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=127#L126)

### L129 conj_quadGen

Complex conjugation fixes the real numbers $1,\sqrt d$ and sends $i$ to $-i$. Thus $\bar\omega=(1-i\sqrt d)/2=1-\omega$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L129)

### L131 CMLattice.quadGen_mem_quadInt

The integer generator $c_0(d)$ maps to $\omega$ under the specified complex embedding by definition. Hence $\omega$ belongs to quadInt. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L131)

### L133 conj_mem_quadInt

If $x$ is the complex image of an algebraic integer $y$, then $\bar x$ is the image of the integer $\bar y$. This uses stability of the ring of integers under quadratic conjugation and compatibility of the complex embedding with conjugation. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=134#L133)

### L136 exists_lattice_eq_mul_tau

Take $a=\omega_2\ne0$ and choose the sign of $\omega_1$ so that $\tau=\pm\omega_1/\omega_2$ has positive imaginary part. Adjusting the signs of the integer coordinates gives a unique representation as $a(m\tau+n)$. The parallelogram area formula gives $A=|a|^2\operatorname{Im}\tau$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=142#L136)

### L144 g₂_g₃_eq_eisenstein

Use $e$ to index the Eisenstein sums by pairs $(m,n)$ and factor out $a^{-k}$ from each term of degree $-k$. The Eisenstein $q$-expansions and the values of $\zeta(4),\zeta(6)$ give $g_2=(2\pi/a)^4E_4/12$ and $g_3=(2\pi/a)^6E_6/216$. Substitute and apply discriminant_eq_E₄_cube_sub_E₆_sq to get the discriminant formula. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=151#L144)

### L153 weierstrass_disc_ne_zero

Use L136 to choose $a\ne0$ and $\tau\in\mathfrak H$. By L144 the discriminant is a nonzero scale factor times $\Delta(\tau)$, which is nonzero by discriminant_ne_zero. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=155#L153)

### L159 exists_lattice_of_g₂_g₃

Let $D=a^3-27b^2\ne0$ and take the weight-$12$ modular form $g=E_4^3-(12a)^3\Delta/D$. If $g(\tau)=0$, compute the invariants by L144 with period basis $\tau w,w$. For $a\ne0$, the vanishing of $g$ and the nonvanishing of $\Delta(\tau)$ imply that the Eisenstein value in the denominator is nonzero. Choose $c=2\pi/w$ with $c^4=12a/E_4(\tau)$. This nonzero root gives $g_2=a$. The equality $g(\tau)=0$ and the discriminant formula give $g_3^2=b^2$. If needed replace $c$ by $ic$, preserving the fourth power and reversing the sixth power. If $a=0$, then $E_4(\tau)=0$. Nonvanishing of the discriminant gives $E_6(\tau)\ne0$ and also $b\ne0$, so take $c^6=216b/E_6(\tau)$. In both cases $c$ is nonzero and determines a nonzero $w$. The two periods are linearly independent over the reals because $\tau$ lies in the upper half-plane. Thus failure to find a period basis would make $g$ nowhere zero in the upper half-plane. The reciprocal $1/g$ would then be holomorphic of weight $-12$. At the cusp $E_4$ tends to $1$ and $\Delta$ to zero, so $1/g$ is bounded there. Level one has one cusp up to equivalence. By levelOne_neg_weight_eq_zero, $1/g$ would vanish identically, contradicting its nonzero value at every point. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=175#L159)

### L178 CMLattice.latticeModule

Take the additive subgroup $\Lambda$. Its action by the ring of integers passes through the complex embedding and preserves the subgroup by CMLattice.mul_mem_of_quadInt, making it a submodule. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=179#L178)

### L183 QuadField.scaledIdeal

For the first factor take the submodule generated over the ring of integers by the unit $u$. For the second factor take the submodule given by the complex image of the fractional ideal. Both constructions respect multiplication, and their product in the commutative submodule monoid gives $(u,\mathfrak a)\mapsto u\mathfrak a$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=185#L183)

### L191 QuadField.mem_scaledIdeal

Expand scaledIdeal. Multiplication by the cyclic submodule generated by $u$ gives exactly the elements $uy$ with $y\in\mathfrak a$, by mem_span_singleton_mul. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=192#L191)

### L198 QuadField.exists_latticeModule_eq_scaledIdeal

Choose an integral basis $b_0,b_1$ of the nonzero fractional ideal $\mathfrak c$. Their complex images are linearly independent over the reals. If they were dependent, $b_0/b_1$ would be real, and expanding $\omega b_1$ in the integral basis would make $\omega$ real, contradicting $d>0$. Thus each complex unit $c$ gives a period basis $L_c=(cb_0,cb_1)$ whose lattice is $c\mathfrak c$ and is stable under the ring of integers. For either $a=\omega$ or $\bar\omega$, the lattice elements whose image under multiplication by $a/2$ remains in the lattice of $L_1$ form a proper subgroup. Otherwise $a/2$ and $1+a/2$ both preserve the lattice. By exists_isIsogeny_of_mul_mem_lattice their squared absolute values would be integers, whereas their difference is $1+\operatorname{Re}(a)=3/2$. Two proper subgroups cannot cover a group, so choose $l$ outside their union. Then $t_0=l/2$ and its multiples by $\omega,\bar\omega$ lie outside the lattice, since membership of the half period itself would imply membership of its two multiples. Its double $2t_0$ is in the lattice.

Choose $c^4=3\wp_{L_1}(t_0)^2-g_2(L_1)/4$. The right side is nonzero. Indeed $\wp'(t_0)=0$, and vanishing of the right side would make $\wp(t_0)$ a repeated root of the Weierstrass cubic, contrary to L153. Scale the periods and the point $t_0$ by $c$. Lattice membership and nonmembership are preserved, while $\wp$ and $g_2$ scale by $c^{-2},c^{-4}$ respectively. Thus $g_2(L_c)=12\wp_{L_c}(ct_0)^2-4$. Then take $a_1$ to be a square root of $12\wp_{L_c}(ct_0)$ to obtain the CM data. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=222#L198)

### L225 QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one

If the class of $\mathfrak c$ is $1$, it is a principal fractional ideal generated by $\gamma$. Take $u$ to be the inverse of the complex image of $\gamma$. Then $u\mathfrak c$ is the identity submodule, so its product with $N$ is $N$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=228#L225)

### L230 CMLattice.exists_latticeModule_eq_scaledIdeal

Use $\omega\omega_2\in\Lambda$ to write $(\omega-n)\omega_2=m\omega_1$ with $m,n\in\mathbb Z$. Since $\omega$ is nonreal, $\omega-n\ne0$. Let $\mathfrak a$ be the nonzero fractional ideal of $K$ generated by $1,m/(\omega-n)$. Multiplying by the nonzero $\omega_1$ gives generators $\omega_1,\omega_2$. The ring-of-integers span equals the integral lattice because it is stable under the ring of integers. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=234#L230)

### L236 CMLattice.exists_latticeModule_eq_scaledIdeal_mul

First write $\Lambda_C=v\mathfrak a$. Apply L198 to $\mathfrak c\mathfrak a$ to obtain $\Lambda_D=w\mathfrak c\mathfrak a$. Take $u=w/v$ and use multiplicativity of scaledIdeal to get the claimed equality. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=239#L236)

### L243 QuadField.latticeEquiv

The map $y\mapsto uy$ is additive from $\mathfrak a$ to $\Lambda$. It is injective since $u$ is nonzero and surjective by $\Lambda=u\mathfrak a$ and L191. Thus it is an additive isomorphism. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=245#L243)

### L249 QuadField.area_eq_of_eq_scaledIdeal

Take the power basis $(1,c_0)$ of the ring of integers and use L243 to pull the integral lattice basis back to the fractional ideal. The absolute determinant of its rational coordinate matrix in the power basis is $\operatorname{absNorm}(\mathfrak a)$. The complex image of $c_0$ has imaginary part $\sqrt d/2$, which is the area of the power basis. Multiplication by $u$ has real determinant $|u|^2$. The product of these three factors gives the area formula. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=258#L249)

### L262 CMLattice.isAppellHumbert_multiplier

Apply the shift rule to the Appell–Humbert data for sigma, taking the twisted translate by $t$. Its multiplier is sigmaSign times the Riemann phase for $t$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L262)

### L266 CMLattice.θ_mem

Twisted translation preserves entireness and changes the multiplier to C.multiplier by thetaShift_mem. Normalizing by the nonzero value at zero does not affect the transformation law. Thus the normalized function is a section of degree one. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=267#L266)

### L269 CMLattice.differentiable_θ

The definition of a degree-one section includes entireness. This condition follows from θ_mem. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L269)

### L274 CMLattice.θ_zero

At $z=0$ the numerator is the denominator. Since $t\notin\Lambda$, the denominator is nonzero and the value is $1$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L274)

### L278 CMLattice.θ_eq_zero_iff

Both the exponential factor and the normalizing denominator are nonzero, so vanishing is equivalent to $\sigma(z+t)=0$, that is, $z+t\in\Lambda$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L278)

### L284 CMLattice.multiplier_eq_neg_sigmaSign

Apply the Appell–Humbert multiplication rule for sigmaSign to the lattice elements $2t,z$. Since $t$ is outside the lattice, $\operatorname{sigmaSign}(2t)=-1$. The cross phase is the phase of $z$ against $t$. Solving for the product of this phase with the sign at the lattice variable gives $\chi(z)=-\operatorname{sigmaSign}(2t+z)$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=285#L284)

### L288 CMLattice.θ_neg

Oddness of sigma writes $\sigma(t-z)$ as $-\sigma(z-t)$. The transformation law for the lattice vector $2t$ relates $\sigma(z-t)$ to $\sigma(z+t)$. Its sign is $-1$ and its exponential cancels the ratio of the two twisted-translation factors at $z,-z$. The two values of theta therefore agree. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=289#L288)

### L293 CMLattice.θ_sq

By evenness, write $\theta(z)^2$ as $\theta(z)\theta(-z)$. Expanding cancels the linear translation exponents. Apply sigma_add_mul_sigma_sub with $u=t,v=z$ and divide by $\sigma(t)^2$, which is nonzero. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=294#L293)

### L296 CMLattice.g₃_eq

Since $2t\in\Lambda$ and $t\notin\Lambda$, we have $\wp'(t)=0$. Evaluate the Weierstrass equation at $t$ and rearrange. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=297#L296)

### L304 CMLattice.σ_two_mul_sq

Square L49 off the lattice and use the Weierstrass equation and the formula for $g_3$ in L296. Expanding at $e=\wp(t)$ gives $(\wp-e)(4(\wp-e)^2+a_1^2(\wp-e)+4)$. Use L293 to eliminate $\wp-e$ and collect the powers of sigma. Both sides are entire, so eq_of_eq_off_lattice extends the identity to the whole plane. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=305#L304)

### L308 CMLattice.disc_eq

Substitute $g_2=12e^2-4$ and $g_3=4e^3-g_2e$ and expand to obtain $g_2^3-27g_3^2=144e^2-64$. Replace using $a_1^2=12e$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L308)

### L310 CMLattice.deriv_translatedWp

Differentiating the translated $\wp$ gives $\wp'(z+t)$, because $\wp(t)$ is constant. Expanding the definition of $\phi$ turns the right-hand side into that same value. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=311#L310)

### L313 CMLattice.deriv_translatedWpDeriv_eq

For $z+t$ off the lattice, L56 gives $\wp''(z+t)=6\wp(z+t)^2-g_2/2$. Differentiate $\phi$ and use L310 for $\xi'$. Then use $\wp(z+t)=\xi+e$, $g_2=12e^2-4$, and $a_1^2=12e$. The linear terms in the translated coordinate cancel, giving $1+3\xi^2-a_1\phi$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=315#L313)

### L319 CMLattice.weierstrass_equation

Substitute $\wp(z+t)=\xi+e$ and $\wp'(z+t)=2\phi+a_1\xi$ into the Weierstrass equation. L296 cancels the constant term and the given formulas for $g_2$ and $a_1^2$ cancel the quadratic terms. Dividing by $4$ leaves $\phi^2+a_1\xi\phi=\xi^3+\xi$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=321#L319)

### L323 CMLattice.theta_add_mul_theta_sub

First let $w$ be outside the lattice. Expand the shifted theta factors. Their exponential product is the exponential factor in $\theta(z)^2$. Use the sigma addition formula at $z+t,w$, then use L293 to write $\wp(w)$ as $\theta(w)^2/\sigma(w)^2+\wp(t)$. Simplifying gives the claimed right-hand side. Both sides are entire in $w$, so eq_of_eq_off_lattice gives the identity for all $w$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=325#L323)

### L327 CMLattice.analyticAt_translatedWp_zero

The translation takes zero to $t\notin\Lambda$. The function $\wp$ is analytic at $t$, so translating and subtracting the constant leaves a function analytic at zero. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=328#L327)

### L330 CMLattice.analyticAt_translatedWpDeriv_zero

The function $\wp'$ is analytic at $t$ and $\xi$ is analytic at zero. Translation, linear combination, and division by the constant preserve analyticity. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=331#L330)

### L337 CMLattice.deriv_translatedWpDeriv_zero

Evaluate L313 at $z=0$, which is allowed because $t\notin\Lambda$. Since $\xi(0)=\phi(0)=0$, we get $\phi'(0)=1$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=338#L337)

### L342 CMLattice.phiThetaCube_spec

Set $w=-t$ in the theta addition identity. The equality $\theta(-t)=0$ reduces its right side to a constant multiple of the translated coordinate times the square of theta. On the left, the shifted sigma factors are related by the transformation law along $2t$, whose exponential cancels the dependence on the argument in the translation factors. This yields $\sigma^2=c\xi\theta^2$ for a nonzero constant $c$ independent of $z$. Differentiate twice on the open set around zero where the shifted point is outside the lattice. We have $\sigma(0)=0,\sigma'(0)=1,\theta(0)=1,\xi(0)=\xi'(0)=0$ and $\xi''(0)=2$ by L310 and L337, so $2=2c$. Differentiate $\sigma^2=\xi\theta^2$ once, multiply by $\theta/2$, and subtract $\sigma^2\theta'+(a_1/2)\sigma^2\theta$. The result is $G=(\xi'-a_1\xi)\theta^3/2=\phi\theta^3$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=350#L342)

### L354 CMLattice.phiThetaCube_sq_add

For $z+t$ off the lattice, multiply L319 by $\theta^6$. Use L342 to replace $\xi\theta^2$ by $\sigma^2$ and $\phi\theta^3$ by $G$. Both sides of the resulting equation are entire, so eq_of_eq_off_lattice extends it to the plane. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=356#L354)

### L360 CMLattice.θ_two_mul

When $z+t$ is off the lattice, set $w=z$ in L323. The left side is $\theta(2z)\theta(0)$. On the right use L342 to replace $\xi\theta^2$ by $\sigma^2$. Since $\theta(0)=1$, this gives the doubling formula. Both sides are entire and the identity extends everywhere. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=361#L360)

### L363 CMLattice.multiplier_quadGen_mul

Let $a=\omega$ or $\bar\omega$. It and its conjugate preserve the lattice, and $a\bar a=2(\lfloor d/8\rfloor+1)$ is an even integer. If $t+az/2\in\Lambda$, multiply by $\bar a$ and subtract $(a\bar a/2)z$ to get $\bar a t\in\Lambda$, contrary to the CM conditions. Therefore $(2t+az)/2$ is outside the lattice, and L284 makes the multiplier $1$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=367#L363)

### L369 CMLattice.mul_mem_or_mul_sub_t_mem

Suppose $2x\in\Lambda$. Since multiplication by $a$ preserves the lattice, take the class $[ax]$ in $\frac12\Lambda/\Lambda$. Apply L363 and L284 at $2x,2t,2(x-t)$ to see that $ax+t,at+t,a(x-t)+t$ lie outside the lattice. The CM datum puts both $t$ and $at$ outside the lattice, and nonmembership of $at+t$ makes their classes distinct. Thus $[t]$ and $[at]$ are distinct nonzero classes. The quotient has four elements $0,[t],[at],[t]+[at]$. The first and third nonmembership conditions exclude $[ax]=[t]$ and $[ax]=[t]+[at]$. The remaining two classes give $ax\in\Lambda$ or $a(x-t)\in\Lambda$. [The order-two point in the CM datum](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l83-cmlattice) · [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=373#L369)

### L377 CMLattice.multiplier_eq_canonicalMultiplier

Decompose $z$ as $\omega z+\bar\omega z$. Both terms lie in the lattice and have multiplier $1$ by L363. The Appell–Humbert multiplication law leaves the cross exponent $\exp(\pi i E(\bar\omega z,z))$, using $\omega=1-\bar\omega$ and alternation of $E$. This is the specified canonicalMultiplier. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=381#L377)

### L386 CMLattice.comp_mul_mem_sections

The area relation $a\bar a\,\operatorname{area}(\Lambda)=N\operatorname{area}(\Lambda')$ gives $H'(au,av)=NH(u,v)$. Multiplication by $a$ maps the lattice into the target lattice and commutes with multiplication by $\bar\omega$. By L377 the pullback of the target canonical multiplier is the original multiplier raised to the $N$th power. Apply the transformation law of the degree-$k$ target section. The resulting law uses $kNH$ and $\chi^{kN}$, and the composite is entire. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=390#L386)
