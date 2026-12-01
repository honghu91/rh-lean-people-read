# The canonical semicharacter and normalized translations

### L18 canonicalMultiplier

Write $E_B$ for the Riemann form of $B$. Define $\chi_b(x)=\exp(\pi iE_B(bx,x))$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source#L18)

### L22 normalizedShift

Let $T_x$ denote the twisted translation for $B$. Define $\widetilde T_x=\chi_b(x)^{-1}T_x$. The exponential is nonzero, so its reciprocal exists. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source#L22)

### L30 thetaShift_prod

Evaluate both sides at an arbitrary $z$. The translation in the argument gives $\prod_i f_i(A_i z+A_i u)$ by linearity of the maps $A_i$. The exponent in the twisted translation is the sum of $-B_i(A_i u,A_i z)-B_i(A_i u,A_i u)/2$ over all indices. Exponentiation turns that sum into a product. Combining the corresponding factors gives the stated identity. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=31#L30)

### L38 mem_thetaSpace_iff_normalizedShift

By the definition of the theta space, $f$ must be entire and, for each $l\in L$ and every $z$, satisfy
$$
f(z+l)=\chi_b(l)\exp(B(l,z)+B(l,l)/2)f(z).
$$
Multiply by the reciprocals of the two nonzero factors to get $\widetilde T_l f(z)=f(z)$. Conversely, multiply back by the same factors. Equality at each point gives equality of the functions. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=39#L38)

### L45 isAppellHumbert_canonicalMultiplier

Symmetry of the real part is an assumption. The exponent of $\chi_b$ is purely imaginary, so its modulus is one. For the semicharacter law, expand the quotient $\chi_b(l+m)/(\chi_b(l)\chi_b(m))$. After dividing by $\pi i$, its exponent is
$$
E_B(bl,m)+E_B(bm,l)=E_B(m,l)+2E_B(bl,m),
$$
The equality uses the given adjoint relation $E_B(bu,w)+E_B(u,bw)=E_B(u,w)$ and alternation. For $l,m\in L$, the integrality hypothesis on $E_B(bL,L)$ makes the last term an even integer, which contributes a factor of $1$ in the exponential. The quotient therefore equals $\exp(\pi i E_B(m,l))$, as required by the semicharacter law in `IsAppellHumbert`. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=49#L45)

### L54 IsAppellHumbert.normalizedShift_normalizedShift

By `IsAppellHumbert.thetaShift_thetaShift`, composing the unnormalized shifts contributes a factor of $\exp(\pi iE_B(x,y))$ relative to $T_{x+y}$. Normalization contributes the further factor $\chi_b(x+y)/(\chi_b(x)\chi_b(y))$. By bilinearity the combined exponent, divided by $\pi i$, is $E_B(x,y)+E_B(bx,y)+E_B(by,x)$. The adjoint relation and alternation turn this sum into $2E_B(bx,y)$. The resulting phase is $\exp(2\pi iE_B(bx,y))$. [Composition of twisted translations](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l158-isappellhumbertthetashift_thetashift) · [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=57#L54)
