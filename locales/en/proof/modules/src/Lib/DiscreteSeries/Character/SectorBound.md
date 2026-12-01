# Haar change of variables on triangular open orbits and Weyl dimension

Write $G_\varepsilon=U(\operatorname{diag}\varepsilon)$ and let $B_o$ be the group of invertible matrices upper triangular for the order given by distinct integers $o$.

### L16 openOrbit

Take all matrices admitting a factorization $gb$ with $g\in G_\varepsilon$ and $b\in B_o$. This is the set admitting a signed-unitary representative modulo right multiplication by the triangular group. [Lean source · Define the open orbit by factorization](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=16#L14)

### L20 IsBorelMatrix.unitary_eq_of_mul_eq

If $gb=g'c$, then $(g')^{-1}g=cb^{-1}$ is both signed-unitary and upper triangular. Its inverse is still upper triangular, and the unitary inverse formula by conjugate transpose and diagonal sign matrices makes it lower triangular as well. Hence the element is diagonal. Its entries $c_{ii}/b_{ii}$ have unit modulus and are strictly positive by hypothesis, so they equal $1$. This gives $g=g'$. [Lean source · A triangular unitary quotient is diagonal](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=24#L20)

### L30 abs_det_lowerLiePart

Take $b\in B_o$ with diagonal entries $d_i=b_{ii}>0$. Compute the real Jacobian of conjugating by $b$ and projecting to the lower-triangular Lie coordinates. Order the real skew coordinates by $|o_i-o_j|$ and then by the indices, with two real coordinates for each unordered pair of distinct indices. Expand

$$
(bYb^{-1})_{ij}=\sum_{k,l}b_{ik}Y_{kl}(b^{-1})_{lj}.
$$

Suppose $Y$ has no entry with grade difference above $o_i-o_j$. Triangularity allows nonzero coefficients of the conjugation only at indices with equal or greater difference, so only the term with $k=i,l=j$ contributes. Its value is $(d_i/d_j)Y_{ij}$. Hence the operator in the indicated real basis is triangular. For each pair with $o_j<o_i$ the two diagonal factors have absolute value $d_i/d_j$. The diagonal real skew coordinates contribute only sign factors of absolute value one. [Lean source · Control each coordinate by triangularity](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=42#L26)

The determinant modulus is $\prod_{o_j<o_i}(d_i/d_j)^2$. The exponent of $d_i$ after combining numerator and denominator contributions is $2(\#\{j:o_j<o_i\}-\#\{j:o_i<o_j\})$, which is $2(2\rho(o))_i$. Thus the modulus is $\left|\operatorname{diagChar}_{2\rho(o)}(b)\right|^2$. [Lean source · Multiply the triangular diagonal and combine exponents](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=45#L43)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=45#L30)

### L50 isOpen_openOrbit_and_lintegral_le

For $y\in G_\varepsilon B_o$, rescale its factors by a unit-modulus diagonal matrix so the triangular factor $B(y)$ has positive diagonal. By uniqueness the signed-unitary representative $\Phi(y)$ is then unique. Fix $y_0=\Phi(y_0)B(y_0)$ and send a nearby matrix to $\Phi(y_0)^{-1}y B(y_0)^{-1}$, equal to $I$ at $y_0$. Use the local triangular chart at the identity, with $\exp$ of the lower Lie projection for the unitary representative. The diagonal of the nearby triangular factor is real because the Lie projection removes the imaginary part, and is positive near the identity. This yields a factorization throughout a neighborhood, so the orbit is open. [Local triangular coordinates at the identity](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l33-exists_borel_chart) · [Lean source · Normalize the diagonal and factor nearby matrices](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=74#L47)

Restrict to $y\in G_{\varepsilon'}\cap G_\varepsilon B_o$. Then $\Phi(y)=y B(y)^{-1}$ lies in $G_\varepsilon\cap G_{\varepsilon'} B_o$. If two points have the same $\Phi$, the two positive-diagonal triangular factors give factorizations of it with representatives in $G_{\varepsilon'}$. Uniqueness makes those points equal. For a source tangent $\dot y=yY$, differentiate the local chart at the identity after translating there. The logarithmic derivative of the representative is the lower-triangular Lie projection of $B(y)YB(y)^{-1}$. The previous determinant calculation gives the absolute real Jacobian $\left|\operatorname{diagChar}_{2\rho(o)}(B(y))\right|^2$. [Lean source · Prove injectivity and identify the differential](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=88#L75)

If $f(yb)=|\operatorname{diagChar}_{2\rho(o)}(b)|^2 f(y)$, its positive part has the same transformation law. At $y=\Phi(y)B(y)$ the factor is precisely the Jacobian just computed. The Haar change-of-variables inequality in Cayley coordinates bounds the integral of $f^+$ on the source orbit by its integral on the target orbit. [Haar change of variables in Cayley coordinates](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l135-haarlintegral_chart_rotate_le) · [Lean source · Combine the Jacobian and weight transformation](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=84#L75)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=88#L50)

### L93 integral_haar_eq_integral_openOrbit

Use the preceding inequality in both directions between the compact unitary group $G_1$ and $G_\varepsilon$. This gives equality for nonnegative integrals with the weight transformation. QR factorization puts every element of $G_\varepsilon$ in $G_1B_o$, so the orbit in $G_\varepsilon$ is the entire group. Apply equality to $|F|$. Continuity makes this integrable on the compact side, hence $F$ is integrable on $G_\varepsilon$. Apply equality to the positive and negative parts of each real-linear component of $F$ to obtain equality of the complex integrals. The open orbit integral on the compact side is the full integral minus the integral on the complement. [Lean source · Compare in both directions and use absolute values and positive and negative parts](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=107#L90)

### L115 weyl_dimension_formula

For the all-positive signature let $l=2\lambda$ be a parameter satisfying the gap condition and $N$ the number of indices. Put $\delta_i=\#\{j:l_j<l_i\}$. Then $\rho_i=\delta_i-(N-1)/2$ and the lowest weight is $\Lambda=\lambda-\rho$. Evaluate the Weyl formula along $x_i(t)=e^{2\pi\mathrm i t\delta_i}$. The numerator exponents are $\eta_i=\Lambda_i+\delta_i=\lambda_i+(N-1)/2$. Transpose the numerator determinant and order the indices by $\delta_i=0,1,\ldots,N-1$. This gives the Vandermonde determinant in $e^{2\pi\mathrm i t\eta_i}$. The denominator is the Vandermonde determinant in $e^{2\pi\mathrm i t\delta_i}$. [Weyl character formula for the compact group](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean#l43-orbitalweyl_character_ktypechar) · [Lean source · Exchange the exponent sequences along the torus path](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=123#L113)

As $t\to0$, the difference for each pair divided by $2\pi\mathrm i t$ tends to $\eta_i-\eta_j$ in the numerator and $\delta_i-\delta_j$ in the denominator. Divide both sides by the same power of $t$ and use $\chi_\Lambda(1)=c_\Lambda^{-1}$ to get

$$
c_\Lambda^{-1}
=\frac{\prod_{\lambda_j<\lambda_i}(\lambda_i-\lambda_j)}
{\prod_{\delta_j<\delta_i}(\delta_i-\delta_j)}
=\frac{\prod_{\lambda_j<\lambda_i}(\lambda_i-\lambda_j)}
{\prod_{r=0}^{N-1}r!}.
$$

The last equality multiplies the positive differences $r,r-1,\ldots,1$ for each fixed rank $r$. [Lean source · Take first-order limits and multiply the factorials](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=132#L124)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=132#L115)

### L137 twoPowDiagConj

For an integer vector $f$, take $D_f=\operatorname{diag}(2^{f_i})$ and form $u^*D_fu$. Congruence by an invertible matrix preserves positive definiteness of the diagonal matrix. [Lean source · Form the positive diagonal by integer powers and take a congruence](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=137#L136)

### L144 le_norm_weightMinors_twoPowDiagConj

Suppose $u$ is unitary, $f_a+|m|\le f_c$ whenever $l_c<l_a$, and $h\le|l_i-l_j|$. First take $l_j\le l_i$. In the other order negate $(l,f)$ together and use the identity relating negation of the weight to inversion of the matrix. Expand the weight minor as a product of threshold minors and a power of the full determinant. The full determinants of $D_f$ and $u^*D_fu$ agree, so it suffices to compare each threshold. [Finite threshold product formula](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l35-weightminors_eq_det_zpow_mul_prod) · [Lean source · Use inversion to choose the order and identify the $h$ distinguished thresholds](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=158#L141)

At a threshold $t$ put $P=\{a:l_a\ge t\}$, $Q=P^c$ and $F=\min_{a\in Q}f_a$. Every threshold used is above the minimum of $l$, so $Q$ is nonempty. Truncate the exponents to $f'_a=\min(f_a,F)$. This keeps $f_a$ on $P$ and gives the constant $F$ on $Q$. Put $Z=u^*D_{f'}u$. Then $Z\le u^*D_fu$ and $Z\le 2^F I$, with monotonicity of positive definite principal minors. If $t\in(l_i-h,l_i]$, then $i\in P,j\in Q$. In that case put $q=\{j\}$. At the other thresholds put $q=\varnothing$. Fischer and Jacobi give

$$
\Delta_P(Z)\,2^{F|Q\setminus q|}
\ \ge\ \Delta_{q^c}(Z)
=\det Z\,\Delta_q(Z^{-1}).
$$

Also $\det Z=2^{F|Q|}\Delta_P(D_f)$. Thus $\Delta_P(u^*D_fu)\ge\Delta_P(D_f)2^{F|q|}\Delta_q(Z^{-1})$. [Fischer's inequality](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l116-fischer_inequality) · [Jacobi's complementary principal minor identity](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l140-jacobi_complementary_minor) · [Lean source · Truncate the weights and compare the complementary blocks](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=166#L159)

For empty $q$ the additional factor is $1$. Otherwise $(Z^{-1})_{jj}=\sum_a 2^{-f'_a}|u_{aj}|^2\ge 2^{-f_i}|u_{ij}|^2$. Since $F-f_i\ge|m|\ge m$, the factor is at least $2^m|u_{ij}|^2$. Exactly $h$ integer thresholds yield this factor. Multiplying the individual bounds yields the required power of exponent $h$. [Lean source · Extract the term involving $|u_{ij}|^2$ in the inverse diagonal entry](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=170#L167)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=170#L144)
