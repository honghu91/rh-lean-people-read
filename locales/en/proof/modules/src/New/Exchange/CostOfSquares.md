# Square costs of twist normalization factors

Fix the data $D$. A family of complex numbers $c(\vartheta)$ costs at most $n$ squares if, for every fit family of twists $\vartheta_\iota$, its inverse squared ratio $|c(\vartheta_\iota)/c(1)|^{-2}$ has height at most $2nt_D x^{999}$. [Definition of square cost](#l17-datacostssquares)

## Multiplication and residue ring cardinalities

### L17 Data.CostsSquares

Fix a function $c$ on twists. For each fit family of twists $\theta$, consider the family $\|c(\theta_\iota)/c(1)\|^{-2}$ indexed by the embeddings. The function $c$ costs at most $n$ squares if each such family has height at most $2ntx^{999}$. [Lean source · Definition of square cost by a height bound](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=18#L14) · [Definition of the height bound](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l21-heightle)

### L22 Data.CostsSquares.mul

For each twist the inverse squared ratio for $cc'$ is the product of those for the two factors. Subadditivity of the height bound under multiplication gives $2(n+n')t_D x^{999}$. If $n+n'\le N$, monotonicity gives the bound $2Nt_Dx^{999}$. [Lean source · Multiplicativity and monotonicity of height bounds](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=24#L20)

### L28 Data.card_𝔪

In the modulus $\mathfrak m_{\vartheta,e}$ the chosen places have exponent $e$ and the twist places have exponent $1$. The sets of places are disjoint. The Chinese remainder theorem decomposes the residue ring, and each factor at a place $w$ with exponent $e$ has cardinality $q_w^e$. Thus the total cardinality is $(\prod_{w\text{ chosen}}q_w)^e$ times the norm of the twist level. [Lean source · Multiply the residue ring cardinalities place by place](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=29#L26)

### L33 Data.CostsSquares.of_norm_sq_eq_mul_card_zpow

Suppose $|c(\vartheta)|^2=C\,|\mathcal O_E/\mathfrak m_{\vartheta,e}|^k$, with $C,k$ fixed. If an inverse squared ratio is nonzero, its numerator and denominator before inversion are nonzero. Cancel the common constant and the common contribution of the chosen places to leave the twist level norm raised to the power $-k$. For the prime associated to $\iota$ this norm is coprime to that prime, so its local absolute value is $1$. A zero ratio also has local absolute value at most $1$. Thus the auxiliary number $1$ and zero logarithmic bounds witness height at most $0$. [Lean source · Removing an integer power of the level norm](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=36#L31) · [Lemma · The twist level norm is a local unit for a fit family](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l151-dataisfitfamilyheightle_of_eq_zpow_mul)

### L38 Data.CostsSquares.one

Apply the preceding result to the constant function $c=1$ with $C=1,k=0$ to obtain square cost zero. [Lean source · Specialize to the constant function](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source#L38)

## Ramified characters and residue factors

### L42 Data.isPrimitiveMulChar_of_isTameFor

The modulus at exponent $1$ has residue ring the product of the corresponding residue fields. For $a\ne0$ choose a nonzero component $a_w$. The tameness hypothesis gives a nontrivial multiplicative character on that factor. Choose a unit $u$ on which the character at $u$ differs from $1$. Take $c$ with coordinate $(u-1)/a_w$ at this factor and zero at the other factors. Then $1+ca$ has coordinate $u$ in the chosen factor and $1$ elsewhere. Hence $\chi(1+ca)$ is neither zero nor $1$, as required by the primitivity criterion. [Lean source · Choose a nonzero component, choose a unit, and lift](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=49#L40)

### L54 Data.exists_isTameFor_costsSquares_one

Suppose $(\nu,z)$ is ramified exactly at the chosen places, $1\le j\le m$, and the modulus has exponent $e\ge1$. Multiply the infinite weights and tame local characters of $\nu$ and $\vartheta^j$. The chosen ramification places of the former are disjoint from the twist places of the latter, so the product satisfies the tameness conditions at the given modulus. Take its inverse to obtain the character in the assertion. [Lean source · Multiply the weights and tame characters, then invert](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=59#L51)

Suppose $|c(\vartheta)|^2$ is a fixed constant times the product of the $L$-values at the point $z$. For an index where the inverse squared ratio is nonzero, apply `Pair.lValueProd_eq` to get

$$
|c(\vartheta_\iota)/c(1)|^{-2}
=\mathrm{levelNorm}(\vartheta_\iota)^{-z^2}
\prod_{u=1}^z \rho_u(\vartheta_\iota^j)^{-2}
$$

Here $\rho_u$ is the normalized ratio for the same character at the lower point $u$. At the prime associated to the embedding, the level norm factor is a unit. The fit family condition for ramified ratios bounds the height of each family $\rho_u^{-1}$ by $x^{999}$. Squaring and adding the bounds gives $2zx^{999}\le2t_Dx^{999}$. Height monotonicity covers the indices where the inverse squared ratio is zero, so the cost is at most one square. [Lemma · Factorization of the product of $L$-values](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l166-datapairlvalueprod_eq) · [Lemma · The ramified ratio condition for fit twists](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l256-dataisfitfamily) · [Lean source · Add the height bounds for the inverse ratios](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=63#L59)

[Lean source](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=63#L54)
