# Division and generators of theta sections, and Taylor series

### L18 CMLattice.monomialDeg

The triple of exponents $(a,b,c)$ has degree $a+2b+3c$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source#L18)

### L22 CMLattice.monomialSection

Take the pointwise product of entire functions $\theta^a(\sigma^2)^bG^c$, where $\sigma$ is the lattice sigma function and $G$ is phiThetaCube. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=23#L22)

### L25 CMLattice.differentiable_monomialSection

The functions $\theta,\sigma,G$ are entire. Their nonnegative integer powers and finite products are entire, so every monomial section is complex differentiable. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=26#L25)

### L30 CMLattice.monomialSection_eq

When $z+t\notin\Lambda$, substitute $\sigma(z)^2=\theta(z)^2\,\mathrm{translatedWp}(z)$ and $G(z)=\theta(z)^3\,\mathrm{translatedWpDeriv}(z)$. Combining the powers of theta gives the degree of the monomial. [The theta cube product with the Weierstrass derivative](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l342-cmlatticephithetacube_spec) · [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=32#L30)

### L36 CMLattice.monomialSection_mem

Differentiability follows from L25. Given a period $\ell$, first apply L30 on $z+t\notin\Lambda$. Both translated Weierstrass functions are periodic, so the theta multiplier at $z+\ell$ is raised to the power $a+2b+3c$. Both sides are entire, and the identity off the shifted lattice extends to all $z$. [Extending the identity from off the lattice](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l34-periodpaireq_of_eq_off_lattice) · [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=39#L36)

### L43 CMLattice.sections_zero_le_const

A degree-zero section is entire and periodic for the lattice. The degree-zero case of the section theorem makes it equal everywhere to its value at $0$, so it lies in the submodule of constant functions. [The theorem for sections of nonpositive degree](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l81-isappellhumbertapply_smul_of_nonpos) · [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=44#L43)

### L49 CMLattice.section_division

Let the degree-$m$ section be $g(z)=(U_y\theta_D)(az)$ with $a\ne0$. Let $f$ have degree $m+k$ and vanish at every zero of $g$. Theta is a translate of sigma times a nowhere-zero exponential factor. The zeros of sigma are simple, so the product and chain rules make the derivative of $g$ nonzero at each of its zeros. [Simplicity of the zeros of sigma](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l112-isappellhumbertthetaspace_two_eq_span)

Where $g$ is nonzero set $c=f/g$. Where $g(z)=0$ set $c(z)=f'(z)/g'(z)$. Since $f(z)=g(z)=0$, the divided differences of the two functions at $z$ extend holomorphically. The denominator divided difference is nonzero at $z$, so their quotient is holomorphic nearby and gives $c$. Away from zeros of $g$ the ordinary quotient is holomorphic. For a period $\ell$, divide the two transformation laws at nonzeros. At a zero differentiate the laws, using the zero values to remove the terms containing derivatives of the multipliers. The ratio of the multipliers in both cases is the one for degree $k$, so $c$ is a section of degree $k$ and belongs to $S$. The quotient gives $cg=f$ off the zero set, and both sides vanish on the zero set. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=61#L49)

### L65 CMLattice.sections_le_span_monomialSection

Use two-step induction on the degree. In degree zero L43 gives the monomial $1$. By the dimension formula for positive degrees, the degree-one space is one-dimensional. It contains the nonzero section $\theta$, so $\theta$ spans it. [Dimension of the positive-degree theta spaces](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l97-isappellhumbertfinrank_thetaspace_nsmul)

In degree $m+2$, take the monomial $P$ with exponents $(0,\lfloor m/2\rfloor+1-(m\bmod2),m\bmod2)$. It has no theta factor, its last exponent is at most $1$, and its degree is $m+2$. At $-t$ the sigma function is nonzero, and phiThetaCube_sq_add together with $\theta(-t)=0$ gives $G(-t)\ne0$. Thus $P(-t)\ne0$. Subtract $(f(-t)/P(-t))P$ from an arbitrary section $f$. The remainder vanishes at $-t$. Its transformation law makes it vanish on $-t+\Lambda$, the zero set of theta. By section_division, dividing by $\theta$ gives a section in the degree-$m+1$ monomial span from induction. Multiplication by $\theta$ increases only the first exponent by one. Restore the subtracted monomial to obtain the required expansion. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=76#L65)

### L79 CMLattice.twistedTranslate_comp_mem

The area formula for the isogeny degree gives $\delta\bar\delta=N$. Pull back $\theta$ along $\bar\delta$ to get a section of degree $N$. Set the translation parameter to $b=y/\bar\delta$. Since $Nb=\delta y\in\Lambda$, Appell–Humbert integrality puts $b$ in the dual lattice for the degree-$N$ form. Theta translation by $b$ therefore preserves the section condition. In the translation formula, $\bar\delta b=y$ and $\delta\bar\delta=N$. This gives translation of the original function by $y$ followed by substitution of $\bar\delta z$. [Pulling back sections along an isogeny](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l386-cmlatticecomp_mul_mem_sections) · [Dual lattice for a multiple of the form](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l148-mem_duallattice_nsmul) · [Translation by the dual lattice preserves sections](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l200-isappellhumbertthetashift_mem_of_dual) · [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=83#L79)

### L87 coeff_taylorAtZero

The definition of taylorAtZero uses its coefficient sequence, so coeff_mk gives the coefficient of degree $n$ as $f^{(n)}(0)/n!$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=88#L87)

### L90 constantCoeff_taylorAtZero

The constant term has index $n=0$. The zeroth iterated derivative is $f$, and $0!=1$, so the coefficient is $f(0)$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=91#L90)

### L93 taylorAtZero_const

Compare coefficients. The degree-zero coefficient is $c$ and all positive-order iterated derivatives vanish, giving the constant series $\mathrm C(c)$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=94#L93)

### L96 taylorAtZero_comp_mul

Induct on the derivative order. At order zero the value at the origin is unchanged. By deriv_comp_mul_left one derivative introduces a factor $a$. Apply induction to the derivative of the function, giving a factor $a^n$ for order $n$ at zero. Dividing by $n!$ gives the coefficient rule for rescale. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=98#L96)

### L100 eq_of_taylorAtZero_eq

Equality of the series gives equality of all Taylor coefficients at $0$. Both functions are everywhere complex differentiable and hence entire. Uniqueness of the entire Taylor expansion by taylorSeries_eq_of_entire' gives pointwise equality. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=102#L100)

### L104 taylorAtZero_add

Analyticity at $0$ supplies smoothness of every order. Iterated derivatives distribute over addition by iteratedDeriv_fun_add. Division by the same $n!$ gives the coefficient identity for addition of series. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=106#L104)

### L108 taylorAtZero_mul

Analyticity at $0$ allows the iterated Leibniz formula. The product derivative of order $n$ is a sum over $i+j=n$. After division by $n!$, the identity $\binom{n}{i}/n!=1/(i!j!)$ makes the summands products of the corresponding Taylor coefficients. This is the convolution coefficient coeff_mul of the formal product. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=111#L108)

### L113 taylorAtZero_eval

Use Horner induction on the polynomial. For constants use taylorAtZero_const, and for addition and multiplication by $f$ use taylorAtZero_add and taylorAtZero_mul. These operations preserve analyticity at $0$. Taking Taylor series thus follows the same Horner recursion with the Taylor series of $f$ substituted for the variable. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=115#L113)

### L117 taylorAtZero_pow

Apply taylorAtZero_eval to the polynomial $X^n$. Evaluation becomes the pointwise power on the function side and the $n$th power on the formal-series side. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=118#L117)

### L121 valRingCp

Take the integer subring of the norm valuation on $\mathbb C_p$. Its elements have norm at most $1$. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source#L121)

### L125 seriesToCp

Use MvPowerSeries.map to apply the inclusion $\mathrm{valRingCp}(p)\hookrightarrow\mathbb C_p$ coefficientwise. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source#L125)

### L127 seriesToCp_smul

For each coefficient, multiplying by $k$ in the integer ring and then including the result gives the product of its image with the image of $k$ in $\mathbb C_p$. The two operations therefore agree coefficientwise. [Lean source](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=128#L127)
