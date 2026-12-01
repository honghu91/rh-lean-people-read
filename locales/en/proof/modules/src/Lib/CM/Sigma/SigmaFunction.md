# The sigma function of a period lattice

### L16 eq_zero_of_entire_mul_eq_zero

Choose a point where $f(z)\ne0$. Continuity makes $f$ nonvanishing on a neighborhood, and $fg=0$ makes $g$ identically zero there. The identity theorem for holomorphic functions, AnalyticOnNhd.eq_of_eventuallyEq, extends vanishing to the whole plane. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=20#L16)

### L24 IsAppellHumbert.exists_apply_ne_zero

Write the degree as $m+1$ with $m\ge1$ and take a nonzero theta function $f$ of degree one. For an arbitrary $h$, apply the theta shift with its exponential factor to $f^m$ by $h$ and to $f$ by $-mh$. The theta-shift and product transformation laws make the additional phases inverse to one another. Thus the product has degree $m+1$ and multiplier $\chi^{m+1}$. If the space has a common zero at $z$, removing the nonzero exponential factors gives $f(z+h)^m f(z-mh)=0$ for every $h$. Since $m>0$, the first power can be omitted in this vanishing identity. Both factors are entire in $h$, and the affine changes of variable are surjective, so each factor is nonzero as a function. This contradicts eq_zero_of_entire_mul_eq_zero. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=32#L24)

### L34 PeriodPair.eq_of_eq_off_lattice

The excluded set is a translate by $-t$ of the countable lattice, whose complement in $\mathbb C$ is dense. The map $z\mapsto(f(z),g(z))$ is continuous and the diagonal is closed, so the set where the functions agree is closed. It contains the dense complement and hence the whole plane. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=36#L34)

### L40 PeriodPair.area

Define the area to be $\left|\operatorname{Im}(\overline{\omega_1}\omega_2)\right|$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L40)

### L44 PeriodPair.hermitianForm

Conjugate the first argument of complex multiplication, giving a complex-linear map in the second argument. Treat the first argument as real-linear and scale by $\pi/L.\mathrm{area}$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=45#L44)

### L49 PeriodPair.IsIsogeny

Require that $ax\in\Lambda_M$ for every $x\in\Lambda_L$, and that $a\bar a\,L.\mathrm{area}=N\,M.\mathrm{area}$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=50#L49)

### L52 area_pos

The vectors $\omega_1,\omega_2$ are a real basis of $\mathbb C$, so their coordinate matrix in the basis $(1,i)$ has nonzero determinant. This determinant is $\operatorname{Im}(\bar\omega_1\omega_2)$, and its absolute value, the area, is positive. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=53#L52)

### L57 sigmaSign

If $w/2\in L.\mathrm{lattice}$, set $\operatorname{sigmaSign}_L(w)=1$. Otherwise set it to $-1$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L57)

### L59 hermitianForm_apply

Expand hermitianForm. Conjugate the first input and multiply the second input by it, giving $H(l,z)=(\pi/L.\mathrm{area})(z\bar l)$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=60#L59)

### L64 riemannForm_hermitianForm

The Riemann form is the imaginary part of $H(u,v)$ divided by $\pi$. Substitute hermitianForm_apply and cancel $\pi$ to obtain $\operatorname{Im}(\bar u v)/L.\mathrm{area}$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=65#L64)

### L67 exists_riemannForm_periods_eq_sign

Substitute $u=\omega_1,v=\omega_2$ in the formula. The denominator is the positive absolute value of the numerator. Take $k=1$ for positive numerator and $k=-1$ for negative numerator, so $E(\omega_1,\omega_2)=k$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=68#L67)

### L70 half_mem_lattice_iff_even

In the real basis $(\omega_1,\omega_2)$, the vector divided by $2$ has coordinates $m/2,n/2$. It belongs to the period lattice exactly when these coordinates are integers, which means $2$ divides both $m,n$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=73#L70)

### L80 isAppellHumbert_hermitianForm

The real part of $H$ is symmetric, and $\operatorname{sigmaSign}$ has modulus one on the lattice. Take lattice vectors of coordinates $(a,b),(c,d)$. The integer Riemann pairing $E$, taking the second vector as first argument, is $k(cb-da)$ with $k=\pm1$. The exponential factor is then $(-1)^{k(cb-da)}$. By half_mem_lattice_iff_even the sign depends only on the coordinate parities modulo $2$. The sign of the first vector is given by exponent $a+b+ab$ modulo $2$. On adding the two vectors, the exponent differs from the sum of their exponents by $ad+bc$, which has the same parity as $k(cb-da)$. Thus the sign satisfies the semicharacter law. These are the three Appell–Humbert conditions. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=86#L80)

### L90 exists_isIsogeny_of_mul_mem_lattice

The points $a\omega_1,a\omega_2$ belong to $\Lambda_M$, so the Appell–Humbert condition on $M$ makes their Riemann pairing an integer $j$. The explicit pairing is $|a|^2\operatorname{Im}(\bar\omega_1\omega_2)/M.\mathrm{area}$. Taking absolute values and multiplying by the positive denominator gives $a\bar a\,L.\mathrm{area}=|j|\,M.\mathrm{area}$. Choose $N=j.\mathrm{natAbs}$ and use the given lattice inclusion. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=93#L90)

### L95 Typeclass instance L95

For $u\ne0$, the Riemann positivity expression $E(u,iu)$ becomes $|u|^2/L.\mathrm{area}>0$. This proves positivity. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L95)

### L97 IsAppellHumbert.finrank_thetaSpace_nsmul

By finrank_sq_eq_relIndex the dimension squared is the index of the period lattice $\Lambda$ inside the dual lattice $\Lambda'$ for $mH$. For positive degree, $\Lambda=m\Lambda'$. Indeed, for $l\in\Lambda$, Appell–Humbert integrality gives $l/m\in\Lambda'$. Conversely, if $x\in\Lambda'$, the pairings of $mx$ with $\omega_1,\omega_2$ under the Riemann form for $H$ are integers $a,b$. With $k=E(\omega_1,\omega_2)=\pm1$, alternation and the real basis give $mx=kb\omega_1-ka\omega_2$, so $mx\in\Lambda$. By index_range_nsmul, the index in the rank-two lattice $\Lambda'$ is $m^2$. The dimension is a natural number, hence equals $m$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=107#L97)

### L112 IsAppellHumbert.thetaSpace_two_eq_span

Define $Q(z)=\wp(z)f(z)^2$ off the lattice and give it the value $f'(z)^2$ on the lattice. The theta transformation law carries $f(0)=0$ to every lattice point. Near a lattice point $z_0$, separate the corresponding double-pole term of $\wp$ and write the product using the analytic difference quotient $\operatorname{dslope}(f,z_0)$ as
\[
 \operatorname{dslope}(f,z_0)^2-(z_0^{-1}f)^2+\wp_{L\setminus\{z_0\}}f^2 .
\]
The last $\wp$ term is the sum with the pole contribution at $z_0$ omitted. At $z_0$ the formula gives $f'(z_0)^2$. Away from the lattice $\wp$ is locally holomorphic, so $Q$ is entire. Off the lattice, periodicity of $\wp$ and the transformation law of $f$ give the degree-two law for $Q$. Use eq_of_eq_off_lattice to extend it to lattice points. The function $f^2$ has the same law.

If $Q=cf^2$, the pole of $\wp$ at the origin implies that $\wp$ avoids $c$ in a sufficiently small punctured neighborhood. There $f$ must vanish off the lattice, and it already vanishes at lattice points. The identity theorem gives $f=0$, a contradiction. Thus $Q,f^2$ are linearly independent and span the degree-two space by finrank_thetaSpace_nsmul. By exists_apply_ne_zero for degree two, this space has no common zero. At an off-lattice point with $f=0$, the value of $Q$ is also zero. A lattice point with $f'=0$ would likewise have $Q=0$. Both contradict the absence of common zeros, so the zeros are exactly the lattice points and are simple. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=131#L112)

### L138 exists_sigma

Take a nonzero theta function $f$ of degree one. The sign $\operatorname{sigmaSign}$ is unchanged under negation, so $f(-z)$ satisfies the same transformation law. Thus $g(z)=f(z)-f(-z)$ belongs to the same space and is odd. If $g=0$, then $f$ is even. Put $\lambda=m\omega_1+\omega_2$ and use translation by $\lambda$ at $-\lambda/2$. Its exponent is zero and its sign is $-1$, so evenness forces $f(\lambda/2)=0$. For $m=0,1$, these zeros give, after theta-shifting $f$ by $\omega_2/2$, a nonzero degree-one theta function vanishing at $0$ and $\omega_1/2$. Apply thetaSpace_two_eq_span with the shifted multiplier to get $\omega_1/2$ in the lattice, contradicting the lattice membership criterion for half periods. Thus $g\ne0$. The function is zero at $0$, so the same lemma gives $g'(0)\ne0$. Multiplying by $g'(0)^{-1}$ normalizes the derivative of the odd function. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=146#L138)

### L150 PeriodPair.σ

Choose by exists_sigma an odd theta function whose derivative at zero is $1$, and define it to be $L.\sigma$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L150)

### L154 sigma_mem_thetaSpace

The first property of the witness defining $L.\sigma$ by exists_sigma is membership in the specified theta space. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L154)

### L156 differentiable_sigma

The first condition for membership in the theta space is complex differentiability. Apply it to sigma_mem_thetaSpace. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L156)

### L159 sigma_neg

Oddness in exists_sigma gives $\sigma(-z)=-\sigma(z)$ at $z$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L159)

### L161 sigma_apply_zero

In sigma_neg take $z=0$, obtaining $\sigma(0)=-\sigma(0)$. Since $2\ne0$ over the complex numbers, $\sigma(0)=0$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L161)

### L164 deriv_sigma_zero

The normalization condition in exists_sigma for the chosen $L.\sigma$ gives $\sigma'(0)=1$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L164)

### L167 PeriodPair.σ_ne_zero

If $\sigma$ were identically zero, its derivative at $0$ would be zero, contradicting deriv_sigma_zero. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L167)

### L169 sigma_eq_zero_iff

Use sigma_mem_thetaSpace, $\sigma\ne0$, and $\sigma(0)=0$ in thetaSpace_two_eq_span. Its first assertion is the criterion for the zeros. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=170#L169)

### L177 sigma_add_mul_sigma_sub

Fix $v\notin\Lambda$. The function $F(z)=\sigma(z+v)\sigma(z-v)$ is entire and has the degree-two transformation law, since the terms involving $v$ in the two sigma exponents cancel. By thetaSpace_two_eq_span, $F=AQ+B\sigma^2$, where $Q$ is $\wp\sigma^2$ off the lattice and $\sigma'^2$ on it. At $0$, we have $Q(0)=1,\sigma(0)=0$ and $F(0)=-\sigma(v)^2$, so $A=-\sigma(v)^2$. At $v$, the equality $F(v)=0$ and nonvanishing $\sigma(v)\ne0$ give $B=\wp(v)\sigma(v)^2$. For $u\notin\Lambda$, substituting these coefficients gives $\sigma(u+v)\sigma(u-v)=\sigma(u)^2\sigma(v)^2(\wp(v)-\wp(u))$. [Proof that the two functions span the degree-two theta space](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l112-isappellhumbertthetaspace_two_eq_span) · [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=183#L177)
