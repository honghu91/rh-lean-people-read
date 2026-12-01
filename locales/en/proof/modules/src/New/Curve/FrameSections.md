# Finite theta data from a tight frame

A tight frame expresses the multivariable Hermitian form as a sum of the one-variable Hermitian forms of a curve. As a result, a product of curve sections has the standard theta transformation law and can be realized by a finite Weil vector. We also compare the Taylor coefficients of this realization and prove integrality of its finite values.

### L22 Space.taylor_line_eq_subst_jetSeries

Suppose all signs are positive and $f$ belongs to the finite Weil part. On the line $z=a u v$, write the entire theta function as an integral of the product of the real vacuum, the values of $f$ on the real slice, and the exponential kernel. Expand the exponential in $u$ to get powers of the corresponding linear form divided by factorials. The finite part has the Gaussian real component, so the real-slice values are bounded. On any fixed bounded disk for $u$, an exponential majorant times the Gaussian vacuum is integrable, so termwise integration is valid. The linear substitution formula for jets identifies these integrals with the coefficients of $T_a f$ under $z_i=v_i u$. The two one-variable Taylor series therefore agree. [Integral formula for the entire theta function](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l28-spaceentiretheta_eq_integral) · [Linear substitution in a jet series](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean#l40-jet_subst_linearseries) · [Lean source · Gaussian bounds, termwise integration, and linear substitution](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=38#L20)

### L42 Space.eq_zero_of_jetSeries_eq_zero

If $a\ne0$ and $T_a f=0$, the entire function on each line has zero Taylor series. Uniqueness for entire functions gives zero on that line at $u=a^{-1}$ as well. Thus the entire theta function vanishes on all real vectors. There it equals the real-slice value of $f$ divided by a nonzero Gaussian factor. Real-slice evaluation detects Weil vectors, so $f=0$. [Taylor formula along a line](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l22-spacetaylor_line_eq_subst_jetseries) · [Injectivity of real-slice evaluation](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l22-spaceeq_zero_of_realvec) · [Lean source · Entire-function uniqueness and evaluation on the real slice](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=46#L42)

### L51 Space.jetSeries_eq_prod

Suppose $\Theta_f(cz)=\prod_i G_i(\mu_{c,i}\cdot z)$ with each $G_i$ entire. Set $z=0$ to get $\theta(f)=\prod_iG_i(0)$. To compare the homogeneous Taylor terms at any degree, set $z=u v$ and read that coefficient in $u$. L22 gives the coefficient on the left, and multiplication and linear substitution of the one-variable Taylor series give it on the right. Equality for all $v$ implies equality of the two homogeneous polynomials in that degree. Doing this for every degree gives

$$
T_c f=\prod_i\bigl(\operatorname{Taylor}_0 G_i\bigr)(\mu_{c,i}\cdot z).
$$

[Lean source · Compare homogeneous terms by their values everywhere](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=67#L48)

### L72 Parameters.latticeModule_cmCurve

The curve and $\Omega_0$ are chosen from the same existence theorem for scaled ideal lattices. Its equality says that the curve's lattice module is $\Omega_0\mathcal O_K$. [Curve with the specified scaled ideal lattice](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l198-quadfieldexists_latticemodule_eq_scaledideal) · [Lean source · Read off the lattice module](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=73#L72)

### L76 Parameters.omega₀_mem_cmCurve_lattice

Since $1\in\mathcal O_K$, L72 gives $\Omega_0=\Omega_0\cdot1$ in the lattice. [Lean source · Read membership in the scaled ideal](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=77#L75)

### L79 Parameters.norm_map_psi₀

The values of the standard finite additive character have finite order. Any unital multiplicative map to a normed field preserves the finite-order relation, so the image has norm one. [Lean source · Norm of a finite-order element](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=81#L79)

### L89 Parameters.exists_finitePart_of_isTightFrame

Suppose $\delta\bar\delta=N\ne0$ and the $w_i$ form a degree-weighted tight frame of length $M$. Let $a$ be a curve lattice point and suppose the curve lattice has area $|a|^2M\sqrt d/(2N)$. For each frame vector and each space coordinate $k$, take the linear form

$$
A_{i,k}(z)=\frac{a}{\bar\delta\,\mathrm{areaScale}}
\sum_\tau\overline{\Phi_\tau(w_i)}z_{\tau,k}.
$$

Pull the curve monomial sections of degree $m_i$ back along $A_{i,k}$ and multiply them. By the tight-frame identity, summing the rank-one Hermitian forms with weights $m_i$ cancels the terms with $\tau\ne\tau'$ and gives the factor $M$ at equal places. With the area identity this makes the sum of the pulled-back forms equal to the standard Hermitian form. [Lean source · Use the tight-frame and area identities coordinatewise](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=108#L83)

For rational shifts from the standard lattice, the relevant frame pairings are integers in the base field. The curve shifts lie in the lattice because the normalized period condition first multiplies by $\bar\delta$, canceling the denominator of the linear form. The remaining integral action preserves the lattice, which contains $a$. The multipliers of the individual factors multiply according to the degrees. The Riemann forms add by the preceding identity, so the product has the standard theta transformation law. Realization of the entire theta function gives a finite vector $F$ and a vacuum expansion with modulus $\delta$. [Realize the entire theta function by a finite Weil vector](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean#l64-spaceexists_entiretheta_eq) · [Lean source · Check the lattice shifts and multipliers and realize the product](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=117#L109)

A rational Heisenberg shift changes each curve factor into its normalized translate $G_{i,k}$. The Taylor product lemma gives the value at zero and the Taylor series. For any finite point choose a rational point inducing the same finite shift on $F$. Its value under $F$ is therefore the product of the curve values at zero. Clearing the denominators of the rational point and using $\delta\bar\delta=N$ makes each curve shift torsion modulo the lattice. The local integrality bound for translated curve sections applies to each value at zero, so the finite values of $F$ have norm at most one at every $p$-adic embedding. [Rational approximation of finite shifts](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean#l32-exists_finiteimage_approx) · [Local height bound for a translated curve section](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l190-cmlatticenorm_translate_le_naiveheight_pow) · [Taylor product formula](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l51-spacejetseries_eq_prod) · [Lean source · Rational approximation, integrality, and Taylor comparison](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=126#L118)

[Lean source](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=126#L89)
