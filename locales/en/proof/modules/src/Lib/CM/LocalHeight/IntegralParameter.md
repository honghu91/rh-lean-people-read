# Local heights and integral formal parameters of a CM curve

### L32 expSubst

Substitute the multivariable series $a$ into the usual formal exponential over $\mathbb C_p$. Vanishing of its constant coefficient makes the substitution well defined degree by degree. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L32)

### L34 constantCoeff_subst_mv

The constant coefficient of a substituted series is the sum of the constant coefficients of $a^j$ weighted by the original coefficient of degree $j$. Since $a(0)=0$, only $j=0$ contributes, giving the original constant coefficient. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=35#L34)

### L37 expSubst_add

Put $E=\exp(-a-b)$. Compute the constant terms and partial derivatives of $E\exp(a+b)$ and $E\exp(a)\exp(b)$. Since the substituted series have zero constant terms, both products have constant coefficient $1$. By the derivative of the exponential and the substitution chain rule, the terms $-\partial a-\partial b$ cancel $\partial a+\partial b$ in every partial derivative. Those derivatives vanish, so MvPowerSeries.pderiv.ext in characteristic zero makes both products equal to $1$. Uniqueness of the inverse gives $\exp(a+b)=\exp(a)\exp(b)$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=40#L37)

### L42 expSubst_sum

Induct on the finite set. The empty sum is zero and its exponential is $1$, the empty product. On adjoining one term, both the previous sum and the new term have zero constant coefficient. Apply expSubst_add and the induction hypothesis. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=44#L42)

### L46 norm_natCast_eq_inv_pow_padicValNat

By PadicComplex.norm_extends', the norm of a natural number in $\mathbb C_p$ is its norm in $\mathbb Q_p$. For $n\ne0$, apply Padic.norm_eq_zpow_neg_valuation and rewrite the negative power as a natural-number power of $p^{-1}$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=47#L46)

### L51 padicValNat_factorial_mem_Icc

Legendre's formula gives $(p-1)v_p(n!)=n-s_p(n)$, where $s_p(n)$ is the sum of the base-$p$ digits. By $n<p^K$, there are at most $K$ digits. Each lies between $0$ and $p-1$, giving $0\le s_p(n)\le K(p-1)$. Since $p>1$, dividing by $p-1$ gives the two bounds of the interval. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=55#L51)

### L57 rpow_le_norm_factorial

Apply the upper bound from the preceding result using $n<p^n$, which follows from Nat.lt_pow_self. This gives $v_p(n!)\le n/(p-1)$. Since $p>1$, raising $p$ to the negative exponents reverses the inequality. Use the norm formula for the nonzero factorial. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=59#L57)

### L61 subst_rescale_eq_subst_smul

Interpret rescale as substitution of $cX$. By subst_comp_subst_apply, composing with substitution of $a$ is one substitution. The identities subst_smul and subst_X give $(cX)(a)=ca$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=62#L61)

### L69 CMLattice.constantCoeff_taylorVia

The constant coefficient of taylorAtZero is $f(0)$. Applying $\iota$ coefficientwise gives $\iota(f(0))$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=70#L69)

### L72 CMLattice.derivative_taylorVia

In degree $j$, the left coefficient is $(j+1)\iota(f^{(j+1)}(0))/(j+1)!$ and the right coefficient is $\iota(f^{(j+1)}(0))/j!$. They agree by cancellation of factorials in characteristic zero. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=73#L72)

### L77 CMLattice.taylorAtZero_congr

The set $\{z:z+C.t\notin C.\Lambda\}$ is open and contains $0$, since the lattice is closed and $C.t$ is outside it. The two functions agree on this open set. The equality-of-derivatives lemma Set.EqOn.iteratedDeriv_of_isOpen gives equality of every derivative at zero, so all Taylor coefficients agree. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=79#L77)

### L81 CMLattice.taylorVia_curve_eq

The Weierstrass equation holds whenever $z+C.t\notin C.\Lambda$. Use taylorAtZero_congr to expand at zero and apply the ring map $\iota$ coefficientwise. Addition and multiplication are preserved, giving the power-series equation. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=84#L81)

### L86 CMLattice.derivative_taylorVia_translatedWp

Use derivative_taylorVia to commute differentiation and expansion, then substitute the pointwise identity C.deriv_translatedWp. Taylor expansion preserves addition and multiplication by constants, so the result is $2\phi+\iota(a_1)\xi$, where $\xi,\phi$ are the expansions of the two translated functions. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=89#L86)

### L91 CMLattice.derivative_taylorVia_translatedWpDeriv

Use deriv_translatedWpDeriv_eq on the open set where $z+C.t$ lies outside the lattice, then use taylorAtZero_congr for the expansions at zero. By derivative_taylorVia and compatibility with sums and products, the result is $1+3\xi^2-\iota(a_1)\phi$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=94#L91)

### L106 CMLattice.norm_disc_eq_one

Let $\gamma=(1+i\sqrt d)/2$ generate the quadratic ring of integers. Put $v(C)=240G_4(C)/\operatorname{sumInvPow}_4(C.t-\gamma C.t)-16$ and $a(C)=|\iota(v(C))|$. Let $I=(1,-\gamma/2)$ be the fractional ideal used to enlarge the lattice. First compare adjacent data $C,D$ with the lattice of the latter obtained by multiplication by this ideal and scaling. Write $T=\gamma C.t$. By the two-torsion condition and the ring-of-integers action, after undoing the scale the lattice of $D$ is the disjoint union of $C.\Lambda$ and $T+C.\Lambda$. Split the inverse-fourth-power sum over these two cosets and factor out the inverse fourth power of the scale. Apply this identity at $C.t-T$ and at zero. Substitute phiThetaCube_spec, a₁_sq, g₂_eq, and the Weierstrass derivative identities, and simplify to obtain [Coordinate identities for $\operatorname{phiThetaCube}$ and their proof](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l342-cmlatticephithetacube_spec)
$$
v(D)=-(a_1(C)^4-64)v(C),\qquad
(48+v(C)+a_1(C)^4-64)(-v(D))=4096.
$$

The second identity makes $v(D)$ nonzero, and the first then makes $v(C)$ nonzero. In particular, if $a(C)=a(D)$, the first identity gives norm $1$ for the discriminant. Write $A=a(C),D_0=a(D),q=|\iota(4096)|$. The identities also give $(q\le D_0\ \land\ A\notin(1,D_0))\iff D_0\le A\le1$. Indeed, $D_0\le A\le1$ gives discriminant norm $D_0/A\le1$. The ultrametric inequality and the second identity then give $q\le D_0$. Conversely, the inequality with $q$ gives $|\iota(48+v(C)+a_1^4-64)|\le1$. If the norms $A,D_0/A$ are unequal and either exceeds $1$, the uniquely largest term would make the sum have norm greater than $1$. If those norms are equal and exceed $1$, then $1<A<D_0=A^2$, contrary to the interval condition. Hence $D_0\le A\le1$.

Induct on products of the ideal class of $I$. The product is realized by passing through an intermediate CM lattice and composing the nonzero scales. To compose the norm relation, use $q\le1$. The displayed equivalence gives three possibilities for consecutive norms $A,B$. If $A<q$, then $A<B<q$. If $q\le A\le1$, then $q\le B\le A$. If $A>1$, then either $B<q$ or $B>A$. These rules compose and imply the same equivalence between the starting and ending norms. Equality of starting and ending norms is possible only in the middle range, where all intervening norms must also be equal. The first step then shows that the original discriminant is a unit. Apply the result to the power of $I$ given by the order of the ideal class group. This power is principal, so the starting and ending data can both be taken to be $C$. The equal-norm conclusion applies. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=137#L106)

### L139 norm_lt_one_of_eq_mul_add_mul

Since $\|x\|,\|y\|$ are at most $1$, each of $\|xu\|$ and $\|yv\|$ is less than $1$. The ultrametric inequality bounds the norm of the sum by the maximum of those two norms, still less than $1$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=141#L139)

### L153 CMLattice.norm_a₁_le_one

The image of $a_1^4-64$ has norm $1$ and the norm of $64$ is at most $1$. The valuation ring is closed under addition, so the image of $a_1^4$ belongs to it. Take fourth roots of the nonnegative norms to get the bound. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=154#L153)

### L158 CMLattice.naiveHeight

Under the fixed $p$-adic embedding, take the maximum of the norms of $\sigma(w)$ and $\theta(w)$ as the local height. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L158)

### L160 CMLattice.naiveHeight_spec

The functions $\sigma$ and $\theta$ have no common zeros, so one can choose a nonzero value $c$ of one of them under the $p$-adic embedding whose norm is the height. Put $a=\iota_p(\sigma(w))/c$, $b=\iota_p(\theta(w))/c$, $x=\iota_p(\sigma(2w))/c^4$, and $g=\iota_p(\operatorname{phiThetaCube}(w))/c^3$. Thus $|a|,|b|\le1$ and one of their values is $1$. The doubling identities give $b^4-a^4$ for normalized $\theta(2w)$ and $x^2=(ab)^2(4(a^4+b^4)+a_1^2(ab)^2)$, with $a_1$ interpreted in $\mathbb C_p$. Integrality of $a_1$ and the ultrametric inequality bound both doubled coordinate norms by $1$. Suppose both are smaller than $1$. Since $a=1$ or $b=1$, with $u=(ab)^2$ we have $|1-u^2|<1$. Put $B=a_1^2-8u$ and expand to get
$$
a_1^4-64=Bx^2+(B(B+12u)-64)(1-u^2).
$$
Both coefficients on the right are integral, so L139 bounds the right-hand side by a norm strictly less than $1$. This contradicts the unit discriminant. Thus the doubled height is the fourth power of the original height. Finally, phiThetaCube_sq_add after normalization gives $g^2+a_1a^2bg=a^6+a^2b^4$. If $|g|>1$, the term $g^2$ strictly dominates all the other terms, which is impossible. Therefore $|g|\le1$. Restoring the scale gives the third estimate. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=176#L160)

### L181 CMLattice.norm_monomialSection_le

Expand the monomial $\theta^a\sigma^{2b}G^c$. The first two factors are bounded using the definition of height. The norm of $G$ is at most the cube of the height by naiveHeight_spec. Multiplicativity of the norm adds the exponents to $a+2b+3c$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=182#L181)

### L190 CMLattice.norm_translate_le_naiveHeight_pow

Let $H,H'$ be the heights of the two data, and $U_y$ the degree-one twisted translation on the target. Define
$$
r(z)=\frac{|\iota_p(U_y1(az))|H'(az+y)}{H(z)^N}.
$$
The denominator is positive by naiveHeight_spec. First show that $r$ is bounded. Sections of degree $m$ are spanned by the corresponding monomials, and norm_monomialSection_le bounds each monomial relative to $H^m$. The triangle inequality then gives a uniform bound for any fixed section relative to that power of the height. Since $ny\in\Lambda'$, the shift by $y$ belongs to the dual lattice in degree $2n$, so the twisted translates of $\sigma^{2n}$ and $\theta^{2n}$ are sections of degree $2n$. Pullback by the isogeny gives degree $2nN$. Use thetaShift_pow and take the root of order $2n>0$ to bound the two degree-one twisted translates relative to $H^N$. Their maximum gives a uniform bound on $r$.

Let $r_0$ be the ratio for the identity isogeny on the target and $M=\sup r$. Assume $r_0\le\max(1,r)$ pointwise. If $M>1$, both $r$ and $r_0$ are at most $M$. The fourth power of the degree-one translation factor at a point is the product of the same factor at twice that point and at twice the point plus the shift. This follows by expanding the affine-linear exponent. Substitution and the doubling identities $H(2z)=H(z)^4$ and its target counterpart give $r(z)^4=r(2z)r_0(2az+y)\le M^2$. Taking the supremum gives $M^4\le M^2$, a contradiction. First use this argument for the identity isogeny, for which the comparison assumption is automatic, to get $r_0\le1$. It then applies to the original isogeny and gives $r\le1$. The degree-$m$ translation factor is the $m$th power of the degree-one factor. Combining it with the given bound on $g$ at $az+y$ gives the bound $H(z)^{mN}$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=214#L190)

### L222 IsSeriesGenerator

The series $T$ has zero constant coefficient and linear coefficient $1$. For every $f$, membership in $A$ means there is a formal series $g$ over the valuation ring with $f=g(T)$, after including the coefficients of $g$ into $\mathbb C_p$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=223#L222)

### L228 constantCoeff_rescale

Rescaling multiplies the degree-$j$ coefficient by $a^j$. The constant coefficient has $j=0$, so the factor is $1$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=229#L228)

### L231 rescale_smul

In each degree both coefficients are obtained by multiplying the original coefficient by $a^j$ and $c$. These commute in the coefficient ring, so the coefficients agree. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L231)

### L233 constantCoeff_subst_eq

Apply L34 in one variable. Since $T$ has zero constant coefficient, the constant coefficient after substitution is the original one. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=234#L233)

### L241 coeff_one_subst

Expand the linear coefficient using coeff_subst'. The zeroth power is constant, with zero linear coefficient. For $j\ge2$, the vanishing constant term of $T$ makes $T^j$ start in degree at least two. Only $j=1$ contributes, giving $[X]f$ times $[X]T$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=242#L241)

### L244 rescale_subst

Express rescale as substitution of $aX$. Associativity of substitution first substitutes $aX$ into $T$, giving $f(T(aX))$. The inner series $T(aX)$ is rescale $a$ applied to $T$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=245#L244)

### L247 continuous_subst

Apply coeff_subst_finite to write each output coefficient on a fixed finite index set. It is a finite linear combination of the input coefficients with multipliers depending only on $T$, hence continuous in the coefficientwise topology. Coordinatewise continuity gives continuity of the substitution map. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=249#L247)

### L253 IsSeriesGenerator.exists_subst_inverse

Since $T$ has zero constant coefficient and linear coefficient $1$, substInvOfIsUnit gives its compositional inverse $Z$, with zero constant term and both compositions equal to $X$. If $f=g(T)$, substituting $Z$ gives $f(Z)=g$ in the image of the coefficient inclusion. Conversely, if $f(Z)=g$, substituting $T$ gives $f=g(T)$ and hence membership in $B$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=256#L253)

### L258 IsSeriesGenerator.generator_mem

In the generator definition choose the integral series $g=X$, which becomes $T$ on substitution of $T$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L258)

### L260 IsSeriesGenerator.smul_mem

Use exists_subst_inverse to test membership in the coordinate $Z$. Substitution is linear in the coefficients. If $f(Z)$ has integral coefficients and $|c|\le1$, then $c f(Z)$ still has integral coefficients. Substituting back gives the claim. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=261#L260)

### L263 IsSeriesGenerator.norm_coeff_le_one

Write $f=g(T)$ with integral coefficients for $g$. By constantCoeff_subst_eq the constant coefficient of $f$ equals that of $g$. By coeff_one_subst and $[X]T=1$ their linear coefficients also agree. Both coefficients belong to the valuation ring. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=264#L263)

### L266 IsSeriesGenerator.of_mem

Write $f=g(T)$ for an integral series $g$. The constant and linear coefficient formulas give $g(0)=0$ and $[X]g=1$, so $g$ has a compositional inverse over the valuation ring. Every integral series $h$ can be written as $u(g)$ by taking $u=h\circ g^{-1}$. Thus $h(T)=u(f)$. Conversely $u(f)=(u\circ g)(T)$ with integral coefficients and defined substitution because $g(0)=0$. Together with the given first two coefficients of $f$, this gives IsSeriesGenerator. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=270#L266)

### L272 IsSeriesGenerator.exists_mul_eq_one

Write $f=g(T)$. Substitution preserves the constant coefficient, so the constant coefficient of $g$ has norm $1$ and is a unit of the valuation ring. The formal-series unit criterion gives an integral inverse $u=g^{-1}$. Substitution preserves multiplication, so $u(T)\in B$ and $f u(T)=1$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=274#L272)

### L276 IsSeriesGenerator.rescale_mem

Write $f=g(T)$ and $T(aX)=u(T)$ with both $g,u$ integral. Comparing constant coefficients gives $u(0)=0$. By rescale_subst and associativity of substitution, $f(aX)=g(u(T))=(g\circ u)(T)$. The composite is still an integral series, proving membership in $B$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=278#L276)

### L284 CMLattice.phiSeriesRing

First include series over the valuation ring coefficientwise into $\mathbb C_p[[X]]$, then substitute the Taylor series of $\phi$. The latter has zero constant coefficient, so substitution is a ring homomorphism. The image of the composite is the required subring. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=285#L284)

### L290 CMLattice.isSeriesGenerator_translatedWpDeriv

The Taylor series of $\phi$ has zero constant coefficient and linear coefficient $1$, by evaluating the translated derivative function and its derivative at zero. The definition of phiSeriesRing as an image gives exactly the membership criterion for substitution of integral series into $\phi$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=291#L290)

### L293 CMLattice.taylorVia_translatedWp_mem_phiSeriesRing

In the integral power series ring consider the monic polynomial $U^3+(1-a_1X)U-X^2$, interpreting $a_1$ in the valuation ring. Modulo $(X)$, zero is a root with derivative $1$ in $U$. By HenselianRing.is_henselian, lift it to an integral root $g(X)$ with zero constant coefficient. Substitute the expansion of $\phi$ for $X$, so $g(\phi)$ satisfies the substituted cubic. By taylorVia_curve_eq, the series of $\xi$ satisfies the same cubic, and both solutions have zero constant coefficient. In the local ring $\mathbb C_p[[X]]$, the factor left after dividing the difference of cubic values by the difference of the roots has constant coefficient $1$ and is a unit. Thus IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub gives equality of the roots. Hence $\xi=g(\phi)$ lies in the required subring. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=298#L293)

### L302 CMLattice.deriv_mem_phiSeriesRing

Write $f=g(\phi)$ with integral coefficients for $g$. Its derivative $g'$ still has integral coefficients, so $g'(\phi)$ belongs to the subring. By derivative_taylorVia_translatedWpDeriv, $\phi'=1+3\xi^2-a_1\phi$. The preceding result places $\xi$ in the subring. The generator $\phi$ is also there, and multiplication by the integral scalar $a_1$ preserves membership. Hence $\phi'$ belongs to the subring. The formal chain rule $f'=g'(\phi)\phi'$ and closure under products prove the claim. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=306#L302)
