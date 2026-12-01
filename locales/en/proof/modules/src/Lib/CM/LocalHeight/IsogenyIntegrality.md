# Conjugate sections, local heights, and integrality of isogenies

### L23 thetaQuotient

Define thetaQuotient as the Taylor series at zero of the theta function of $C'$ multiplied by the inverse of the coefficientwise $\sigma$-image of the theta series of $C$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=24#L23)

### L26 taylorAtZero_monomialSection

Let $X,Y$ be the Taylor series of translatedWp and translatedWpDeriv. Both have zero constant term and satisfy $X'=2Y+a_1X$ and $Y'=1+3X^2-a_1Y$. The coefficient map $\sigma$ takes these equations to those for $C'$. Induct on the degree using $[T^{n+1}]S=[T^n]S'/(n+1)$ and the product rule. This identifies the coefficients of $X,Y$ for $C'$ with the images under $\sigma$ of the corresponding series for $C$. One can carry an arbitrary prefactor through the induction. In the $X^2$ term, replace the two $X$ factors in turn.

Near zero, the identity monomialSection_eq expresses a monomial section as the theta power of degree $m$ times the corresponding monomial in $X,Y$. Both theta series have constant term $1$, so the series of $\theta'$ is thetaQuotient times the conjugate theta series. Substitute this identity and the comparison of $X,Y$ into the monomial formula and factor out the $m$th power of thetaQuotient. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=34#L26)

### L39 exists_conjugate_section

First choose $y,\mu$ by comparing the generators $\theta,\sigma_L^2,G$ of degrees $1,2,3$, where $\sigma_L$ is the lattice sigma function and $G$ is phiThetaCube. If $z+C'.t$ lies in the target lattice, take $y=C.t$. Both theta values vanish. The sigma values are nonzero because $t$ is a nonzero point of order two. By phiThetaCube_sq_add both sides satisfy $G^2=\sigma_L^6$. Let $r$ be the ratio of the target $G$ value to the conjugate source $G$ value and $q$ the analogous sigma ratio. Thus $r^2=q^6$. Put $\mu=r/q^2$ to get $\mu\ne0$, $\mu^2=q^2$, and $\mu^3=r$.

If $z+C'.t$ lies outside the lattice, pull the values of $(X',Y')$ back by $\sigma^{-1}$. Since $a_1'=\sigma(a_1)$, they satisfy the curve equation of $C$. Use exists_weierstrassP_eq_of_cubic to find the preimage $w$ in Weierstrass coordinates, and put $y=w-C.t$. The two theta values are nonzero, so set $\mu=\theta'(z)/\sigma(\theta(y))$. The identities $\sigma_L^2=X\theta^2$ and $G=Y\theta^3$ scale the three generators by $\mu,\mu^2,\mu^3$ respectively.

The same pair $y,\mu$ works for every degree. Induct on the span of monomial sections of the given degree, keeping differentiability. For a monomial take the section of $C'$ with the same exponents. The Taylor identity comes from taylorAtZero_monomialSection and the value identity comes from scaling the three generators. The zero section lifts to zero. Add lifts to handle addition, and apply $\sigma$ to the scalar to handle scalar multiplication. Taylor series and evaluation respect these operations, yielding the required section. [Span by monomial sections of a fixed degree](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean#l65-cmlatticesections_le_span_monomialsection) · [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=55#L39)

### L67 exists_val_coeff_le_val_eval

Let $V$ be the valuation ring. For each nonzero $f_i$ choose a nonzero coefficient $c_i$ of maximal valuation. Every coefficient is then $c_i$ times an element of $V$. Write $f_i=c_i g_i$ with the corresponding coefficient of $g_i$ equal to $1$. If $f_i=0$, take $c_i=0$ and $g_i=1$. All $g_i$ now have nonzero reductions in the residue field. As $K$ is algebraically closed, its valuation ring is absolutely integrally closed, and its residue field is algebraically closed and in particular infinite. The finite product of the reduced polynomials is nonzero, so choose a residue point where it is nonzero. Lift its coordinates to $V$. Each value of $g_i$ is then a unit. Every original coefficient has valuation at most $v(c_i)$, and $v(f_i(y))=v(c_i)$, so the same $y$ satisfies all the desired inequalities. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=80#L67)

### L85 CMLattice.exists_eq_theta_pow_mul_of_norm_le

Write $\xi=\mathrm{translatedWp}$ and $\varphi=\mathrm{translatedWpDeriv}$. The monomial span in the given degree yields, wherever $\theta\ne0$,
\[
 f=\theta^m\bigl(P_0(\xi)+\varphi P_1(\xi)\bigr).
\]
Apply monomialSection_eq to each monomial section to obtain the two polynomials, then sum the expressions with the coefficients of the linear combination. When $m$ is even, evaluate the same monomials at $C.t$. Only the pure $\sigma_L^{m}$ term can contribute, since $\theta(C.t)=0$ and a standard monomial containing one $G$ in even degree still has a positive theta power. Thus $f(C.t)=[X^{m/2}]P_0\cdot\sigma_L(C.t)^m$.

Put $F(X)=4X^3+a_1^2X^2+4X$. Choose a $p$-adic integral $x$ by the simultaneous coefficient bound, so that evaluation at $x$ of each of $P_0,P_1,F$ has valuation at least that of any of its coefficients. We have $\|\iota_p(F(x))\|\ge1$. Otherwise the bounds for the quadratic and linear coefficients of $F$ make $\|\iota_p(a_1^2)\|$ and $\|\iota_p(4)\|$ both less than $1$. The nonarchimedean triangle inequality then gives $\|\iota_p(a_1^4-64)\|<1$, contrary to the discriminant norm formula. Choose $v$ with $v^2=F(x)$, so $\|\iota_p(v)\|\ge1$. [A single evaluation controlling all coefficients](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l67-exists_val_coeff_le_val_eval) · [Norm of the discriminant](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l106-cmlatticenorm_disc_eq_one)

Insert $x+\wp(t),v$ in the Weierstrass cubic. By exists_weierstrassP_eq_of_cubic, take a parameter $z$ with $\xi(z)=\xi(-z)=x$ and $\varphi(-z)=\varphi(z)-v$. The latter uses evenness of $\wp$, oddness of $\wp'$, and the period $2t$. Both points avoid the theta zeros. Since $\sigma_L^2=\xi\theta^2$ and $x$ is integral, the naive height at either point equals the norm of its theta value. The hypothesis at the two points gives $\|\iota_p(P_0(x)+\varphi(\pm z)P_1(x))\|\le1$. Subtraction makes $vP_1(x)$ integral. Since $\|\iota_p(v)\|\ge1$, the value $P_1(x)$ is integral. The bound for $G$ in naiveHeight_spec and $G=\varphi\theta^3$ also give integrality of $\varphi(z)$, hence of $P_0(x)$. By the choice of evaluation point, every coefficient of $P_0,P_1$ is integral.

Take $u$ to be the $p$-adic Taylor series of $P_0(\xi)+\varphi P_1(\xi)$. The series of $\xi$ belongs to phiSeriesRing, $\varphi$ is its generating parameter, and the polynomial coefficients are integral. Thus $u$ belongs to that ring. Taking series near $0$ gives the factorization of $f$. If $f$ is even, then $\theta$ is also even and the normalized values of $f$ at the two points agree. Hence $vP_1(x)=0$. Since $v\ne0$ and the evaluation point controls all coefficients of $P_1$, we obtain $P_1=0$. Take $P=P_0$ and use the evaluation formula at $t$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=117#L85)

### L122 congruencePart

At degree $n$ keep the original coefficient when $n\equiv r\pmod m$. Otherwise set it to zero. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=123#L122)

### L125 congruencePart_eq_sum

Compare the coefficient in each degree $n$. Rescaling the input by $\zeta^i$ multiplies the coefficient by $(\zeta^i)^n$, and the outer weight multiplies by $(\zeta^i)^{-r}$. The resulting geometric sum has ratio $\zeta^n/\zeta^r$. Since $\zeta$ is a primitive $m$th root, the ratio is $1$ exactly when $n\equiv r\pmod m$. The sum of $m$ terms multiplied by $1/m$ then equals $1$. Otherwise the ratio has $m$th power $1$ and is different from $1$, so the geometric sum vanishes. This gives the prescribed coefficient. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=129#L125)

### L131 eq_sum_pow_of_sub_pow_eq

Raise both sides of $x=s-s^{(d')^e}$ to the power $(d')^{el}$. By the Frobenius power identity in characteristic $d'$, $x^{(d')^{el}}=s^{(d')^{el}}-s^{(d')^{e(l+1)}}$. Summing over $l<B$ telescopes to $s-s^{(d')^{eB}}$. Rearranging gives the identity, with an empty sum for $B=0$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=133#L131)

### L140 CMLattice.rescale_translate_eq_theta_pow_mul

The formula for the degree of a translated section makes $z\mapsto(U_y\theta)(\bar\delta z)$ a section of degree $N$. Since $\delta y$ is in the lattice and $\delta\bar\delta=N$, the lattice inclusion of the isogeny implies that $Ny$ is in the lattice. The area formula and $\delta\ne0$ give $N>0$. The theta function is bounded by the naive height, and the local height estimate bounds the pullback section by the $N$th power of the naive height. Apply the integral factorization. The linear change of variable rescales the series, giving $\theta^N u$. [Degree of a translated section](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean#l79-cmlatticetwistedtranslate_comp_mem) · [Local height bound for isogeny pullback](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l190-cmlatticenorm_translate_le_naiveheight_pow) · [Integral factorization of a section](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l85-cmlatticeexists_eq_theta_pow_mul_of_norm_le) · [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=145#L140)

### L149 CMLattice.rescale_translatedWpDeriv_mem

Pullback along the isogeny sends $\theta'$ of degree one and $G'=\varphi'(\theta')^3$ of degree three to sections of degrees $N$ and $3N$. These monomial sections satisfy the height bounds by norm_monomialSection_le and norm_translate_le_naiveHeight_pow. Apply exists_eq_theta_pow_mul_of_norm_le to both. The pullback series are $\theta^N U$ and $\theta^{3N}V$, respectively, with $U,V$ in phiSeriesRing. Comparing constant terms in the first factorization, the normalized theta series have constant coefficient $1$, so $U(0)=1$. The generating-series lemma exists_mul_eq_one makes $U$ invertible in the integral series ring. In the series identity for $G'=\varphi'(\theta')^3$, cancel $\theta^{3N}$, whose constant term is one. Thus the pullback series of $\varphi'$ is $VU^{-3}$ and is integral. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=159#L149)

### L163 CMLattice.norm_le_one_of_isogeny

Use exists_isIsogeny_of_mul_mem_lattice to complete the lattice inclusion to an isogeny condition for some $N$. The pullback parameter lies in phiSeriesRing by rescale_translatedWpDeriv_mem, so norm_coeff_le_one bounds its degree-one coefficient by $1$. The target parameter originally has linear coefficient $1$, and rescaling by $a$ turns it into $\iota_p(a)$. This gives the claimed bound. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=165#L163)
