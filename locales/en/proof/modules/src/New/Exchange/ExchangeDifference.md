# The difference of theta integrals as an equivariant linear map

### L17 thetaSmall

On the smaller side, transpose the column datum $\Psi$ to obtain row data for $W,V$. Read the finite part at the conjugates of the original split places, and combine it with the infinite-place vector $v$ to form the theta datum. The two characters are $\mathrm{rankTwist}(\nu,n)$ and $\upsilon^{\operatorname{rk}V}$. The quotient integral over $U(V)$ is $\theta_{\mathrm{small}}(v,\Psi)$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=18#L14)

### L26 exists_isEquivariantLift

Suppose the source $W$ has even rank, $v,v'$ are rapid data, and $c$ is a fixed complex number. Fix the parameter $\sigma$ splitting the source indices into those of the two target spaces. Each quotient theta integral is computed by a linear map on bounded data. The first takes row data $\Phi$. A change of variables on the target gives determinant equivariance under $\Phi(g\,\cdot)$, so the linear factorization for local partners applies. There is therefore a linear map that recovers the first integral for the matching $\Phi$ using only the column datum $\Psi$. Subtract $c$ times the second linear theta integral to obtain $\mathcal D$. Let $M$ be the image of the space of locally matching pairs in its second coordinate. If a pair satisfies integral matching and $\Psi$ is locally constant, then $\Psi$ belongs to $M$, and

$$
\mathcal D\Psi=\theta_{\mathrm{large}}(v,\Phi)
-c\,\theta_{\mathrm{small}}(v',\Psi).
$$

[Linear theta integration](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean#l56-exists_linear_thetaintegral) · [Linear factorization through the matching column data](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l70-matchingpairsexists_linear_factor) · [Lean source · Construction of $M$ and $\mathcal D$](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=42#L23)

Each $\mathcal D\Psi$ is a linear combination of two automorphic functions. For a finite translation supported at the split places, translate the matching row and column data simultaneously by the local group, so the translated column data still belong to $M$. Transfer the translation to the Weil data and read the determinant characters at the original and conjugate supports. Even rank makes the decompositions of the rank-twist characters agree. Both terms have the same remaining factor, namely $\mathrm{localChar}(\upsilon^{b})^{-1}$ evaluated at the local determinant, with $b=\operatorname{rk}V'$. Thus $\mathcal D$ obeys the equivariance law. Away from the support, the integral finite translations fix both finite data, hence the difference. To verify the equivariance needed for factoring the first integral, realize the local translation by a finite adelic group element. Change variables by that element in the target quotient and use the transformation formula for the Weil datum to obtain the required determinant factor. [Stability of matching pairs under translation](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l46-matchingpairstranslate_mem) · [Lean source · Equivariance on and off the support and the change of variables](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=60#L42)

[Conditions defining an equivariant lift](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean#l150-isequivariantlift) · [Lean source](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=60#L26)
