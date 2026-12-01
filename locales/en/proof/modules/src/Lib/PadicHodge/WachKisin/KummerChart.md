# Fixed ratios, the different exponent, and Galois divisibility in a Kummer chart

### L26 Lift.Chart.IsChartOf.dvd_extendToBPlus

Let $T$ be the chart bicommutant. The extensions to $B^+$ of $S$-linear maps preserving the image of $A_{\max}$ are automatically $\mathbb Q_p$-linear, by applying linearMap_compatibleSMul to the localization of $\mathbb Z_p$. Hence $T$ is a $\mathbb Q_p$-subalgebra. If $g$ fixes every element of $\theta\varphi^{-n}(S)$ that belongs to $\theta(T)$, then $n=0$ shows $g$ fixes $\theta(S)$, since the image of $S$ is in the bicommutant. Hence $g$ fixes the Witt constants and $\theta(z)$. By the chart compatibility hypothesis $g\in j(\Gamma)$, so it fixes each $a_l$. The fixed-element lemma gives $a_l\in\theta(T)$. [Fixed elements in the image of the bicommutant](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l47-liftchartmem_of_fixed_thetaphiinvs)

Take $t\in T$ with $\xi\mid t-a_l$. Let $P$ be the minimal polynomial of $a_l$. By separability take a Bézout coefficient $g$ with $gP'\equiv1\bmod P$. Then $F=X-gP$ satisfies $F(a_l)=a_l$ and $F'(a_l)=0$. The binomial expansion makes $F(t)-a_l$ a multiple of $(t-a_l)^2$. Repeated evaluation in $T$ gives approximations modulo $\xi^{2^r}$. Thus for every natural number $m$ choose $t_{m,l}\in T$ with $\xi^m\mid t_{m,l}-a_l$.

In $B_{\mathrm{dR}}^+$ the sums $\sum_l a_ly_l$ and $\sum_l t_{m,l}y_l$ agree modulo $\xi^m$. Since $E$ and $\xi$ are associated and xi_pow_dvd_iff detects divisibility in $B^+$, the first sum is divisible by $\xi^m$ exactly when the second is divisible by $E^m$ in that ring. Apply $\widehat f$ to the latter divisibility. By linearity over $T$ and membership $E,t_{m,l}\in T$, we get $E^m\mid\sum_l t_{m,l}\widehat f(y_l)$. Return to divisibility by $\xi^m$ and replace the approximants by $a_l$. The implication for every $m$ compares discrete valuations, allowing infinite valuation for zero, and gives the claimed divisibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=49#L26)

### L54 exists_witt_coeff_of_isChartOf

Since $b'\ne0$, the cross-multiplication identity makes the quotient $b/b'$ fixed in $B_{\mathrm{dR}}$. Apply BdR.exists_sub_mem_of_smul_sub_mem with the zero submodule to get $b=ab'$ for $a$ in the fixed field of $j(\Gamma)$ in $\overline{\mathbb Q}_p$. By surj₂ for the localization, write both elements with the same power of $\mu$ as denominator. Their numerators $B,C\in B^+$ satisfy $B=aC$ in the de Rham ring. The denominator is a unit in the localization, so $C\ne0$. If all extended coordinates of $C$ were zero, the coordinate approximations and eq_zero_of_p_pow_amaxImage would force $C=0$. Choose an index $i$ with $C_i\ne0$. Apply dvd_extendToBPlus to coefficients $(1,-a)$ and the $i$th coordinate map. Since $B-aC=0$, the resulting sum is also zero, giving $B_i=aC_i$.

By eq_zero_of_z_pow_dvd, not every power of $z$ divides $C_i$. Remove the common power of $z$ from the coordinate pair and write $(B_i,C_i)=z^n(\gamma_0,\gamma_1)$ so the two entries are not both divisible by $z$. Since $C_i\ne0$, the factor $z^n$ is nonzero and cancellation gives $\gamma_0=a\gamma_1$. The coordinates are in the bicommutant, and mem_bicommutant_of_mul puts both entries in it after removing $z^n$. For a common sufficiently large $m$, write $p^m\gamma_l=w_l+zu_l$ by eventually_exists_pow_mul_eq_add_z_mul, with $w_l\in W(\mathbb F_{p^f})$ and $u_l$ in the bicommutant.

Subtract to get $aw_1-w_0=z(u_0-au_1)$. The left side is algebraic over $\mathbb Q_p$. If nonzero, its inverse is algebraic over $\mathbb Q_p$ and hence integral over $B^+$. Since $u_0-au_1$ is integral over $B^+$, the equation would place the inverse of $z$ in the integral closure of $B^+$. Units descend along integral extensions, so $z$ would be a unit in $B^+$, contradicting the maximality of the extracted power of $z$. Thus $aw_1=w_0$. If $w_1=0$, then $w_0=0$, and canceling the unit $p^m$ of $B^+$ makes both entries divisible by $z$. Hence $w_1\ne0$ and we can write it as $p^r t$ with $t$ a Witt unit. The identities $p^ra=t^{-1}w_0$ and $b=ab'$, together with injectivity of the embedding into $B_{\mathrm{dR}}$, give the result. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=83#L54)

### L87 Bcris.exists_witt_ratio

The cross-multiplication equality holds in a neighborhood of the identity. In the nonarchimedean group choose an open subgroup $U$ inside that neighborhood, with structure map $U\hookrightarrow G_p$. Take an adapted Kummer chart and apply exists_witt_coeff_of_isChartOf. The desired $f$ is the degree of the chart's Witt constant field. [Existence of a Kummer chart adapted to an open image](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean#l173-liftexists_kummer_chart) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=91#L87)

### L102 Lift.KummerChart.galMonoid

Take the image of the composite monoid homomorphism $\Gamma'\hookrightarrow\Gamma\to\mathbb Z\times\Gamma$. The second arrow sends $g$ to $(0,g)$, so the image consists exactly of these pairs, with the inherited multiplication and identity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L102)

### L105 Lift.KummerChart.zTau

Multiply $\tau$ by the chart coordinate $z$ in $A_{\inf}$ and call the product $\delta$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L105)

### L107 Lift.KummerChart.frobE_eq

Take the image of the chart element $E$ after acting by $\varphi^a$. The identity coe_φ_pow gives compatibility of the inclusion with powers of Frobenius on $A_{\inf}$, so this is $\varphi^a(E)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L107)

### L109 Lift.KummerChart.p_not_dvd_frobE

If $p\mid\varphi^a(E)$, apply the inverse Frobenius power to the factorization. It fixes $p$, so $p\mid E$. Since $E$ is associated to $\xi$, this implies $p\mid\xi$, contrary to not_p_dvd_xi. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=110#L109)

### L114 Lift.KummerChart.frobEUnit

By p_not_dvd_frobE, $p$ does not divide $\varphi^a(E)$. The lemma isUnit_WittCFlat_of_not_p_dvd therefore supplies its image as a unit of $W(C^\flat)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L114)

### L118 Lift.KummerChart.zTauUnit

By not_p_dvd_tau and the chart condition not_p_dvd_z, $p$ divides neither of $\tau,z$. Since $p$ is prime in $A_{\inf}$ it also does not divide $\tau z$. Apply isUnit_WittCFlat_of_not_p_dvd to form the corresponding Witt unit. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=119#L118)

### L125 Lift.KummerChart.frobE_ne_zero

If $\varphi^a(E)=0$, it is divisible by $p$ because $0=p\cdot0$. This contradicts p_not_dvd_frobE. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L125)

### L129 Lift.KummerChart.exists_derivative_dvd_p_pow

Use Weierstrass division at $E=\varphi^0(E)$ and take the unique remainder $R$ of $z^e$ of degree less than $e$. Let $P=X^e-R$, so $E\mid P(z)$. If $e=1$, the polynomial $R$ is constant and $P'=1$, allowing exponent $0$.

If $e\ne1$, put $m=v_p(e)+1$. Divisibility is total in $\mathcal O_C$, so it suffices to rule out $p^m\mid\theta(P'(z))$. If this held, the lifting of divisibility and the coordinate retraction that is the identity on $S$ would give $x\in S$ with $P'(z)\equiv p^m x\bmod E$. Both $P'$ and the product of $p^m$ with the Weierstrass remainder of $x$ have degree less than $e$ and represent $p^mx$ modulo the divisor, so uniqueness makes them equal. The coefficient of $X^{e-1}$ gives $p^m\mid e$ in the Witt constant ring, and then in $\mathcal O_C$ by $\theta$. Divisibility in $\mathcal O_C$ is detected by the norm, which restricts to the usual norm on $\mathbb Q_p$. This would give $v_p(e)\ge m$, contrary to the choice of $m$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=143#L129)

### L146 Lift.KummerChart typeclass instance at L146

Restrict the map from $\Gamma$ to $G_p$ to $\Gamma'$. By nhds_one_le_map_nearOne, the image of $\Gamma'$ contains an identity neighborhood. Such a subgroup is open because translating the neighborhood gives one at every element. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=147#L146)

### L151 Lift.KummerChart.not_frobE_dvd_p

By frobE_dvd_iff, $\varphi^a(E)\mid p$ is equivalent to $\theta\varphi^{-a}(p)=0$. This value is $p$ in the characteristic-zero domain $\mathcal O_C$ and is nonzero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L151)

### L153 Lift.KummerChart.frobE_dvd_phi_pow_tau

Since $a<b$, write $b=a+c+1$. Applying $\theta\varphi^{-a}$ to $\varphi^b(\tau)$ gives $\theta(\varphi^c(\mu))$, since $\varphi(\tau)=\mu$. This vanishes because $\mu=[\epsilon]-1$ and the untilt of $\epsilon$ is $1$, so each forward Frobenius iterate also has untilt one. Apply frobE_dvd_iff. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=155#L153)

### L159 Lift.KummerChart.not_frobE_dvd_frobE_of_ne

Each $\varphi^n(E)$ is prime. By frobE_dvd_iff, $\varphi^n(E)$ does not divide $\varphi^n(\tau)$, since $\theta(\tau)\ne0$. Suppose $\varphi^a(E)\mid\varphi^b(E)$. If $a<b$, the primes are associated, so frobE_dvd_phi_pow_tau gives $\varphi^b(E)\mid\varphi^b(\tau)$. If $b<a$, the same lemma gives $\varphi^b(E)\mid\varphi^a(\tau)$, so the assumed divisibility gives $\varphi^a(E)\mid\varphi^a(\tau)$. Both cases contradict the preceding observation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=161#L159)

### L163 Lift.KummerChart.smul_phi_pow_comm

In $\mathbb Z\times\Gamma$ the second component of $\varphi$ is $1$ and the first lies in the abelian group $\mathbb Z$. Thus $g$ commutes with $\varphi$ and all its powers. The action law turns this into the claimed identity on every $x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=164#L163)

### L166 Lift.KummerChart.phi_pow_smul_z

The coordinate $z$ is a Teichmüller lift, on which Frobenius takes the $p$th power. Iterating $a$ times takes the $p^a$th power. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L166)

### L168 Lift.KummerChart.zTau_dvd_phi_pow_smul

Since $\varphi^a(z)=z^{p^a}$, it is divisible by $z$. Also $\tau=[\epsilon^{1/p}]-1$, whose Frobenius image has the form $t^{p^a}-1$ with $t=[\epsilon^{1/p}]$. The factorization $t-1\mid t^{p^a}-1$ shows that $\tau$ divides its Frobenius image. Multiply the two divisibilities. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=169#L168)

### L173 Lift.KummerChart.not_frobE_dvd_zTau

If $\varphi^a(E)\mid\delta$, then by zTau_dvd_phi_pow_smul it also divides $\varphi^a(\delta)$. By frobE_dvd_iff this would imply $\theta(\delta)=\theta(z)\theta(\tau)=0$, although both factors are nonzero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=174#L173)

### L177 Lift.KummerChart.zTau_mul_E_dvd_smul_sub

Represent $g$ by $\gamma\in\Gamma'$. It fixes the Witt constants and $\theta(z)$. Since $E\tau$ and $\mu$ are associated, dvd_smul_sub_of_fixesLambda reduces the claim to $z\mu\mid\gamma(z)-z$. Write $z=[\varpi]$ and $\gamma(z)=[\varpi']$. Their images under $\theta$ agree, so untilt_dvd_iff gives $\varpi'=\varpi\eta$. Since the untilts are equal and $\theta(z)\ne0$, the untilt of $\eta$ is $1$. Thus $\theta$ kills every forward Frobenius iterate of $[\eta]-1$. By mu_dvd_of_theta_frobEnd, $\mu\mid[\eta]-1$. Since $\gamma(z)-z=z([\eta]-1)$, the required divisibility follows. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=183#L177)
