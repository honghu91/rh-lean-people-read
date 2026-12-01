# Laurent polynomials, Weyl alternants, and torus evaluation

For an integer exponent vector $\nu$ write the Laurent monomial as $X^\nu$. The Weyl group consists of the coordinate permutations preserving the signature $\varepsilon$.

### L21 Orbital.torusEval

For unit-circle coordinates $x=(x_a)$ define evaluation by $X^\nu\mapsto\prod_a x_a^{\nu_a}$. Every $x_a$ is nonzero, so adding exponents corresponds to multiplying their values. Linear extension gives an algebra homomorphism from Laurent polynomials to $\mathbb C$. [Lean source · Extend the multiplicative evaluation on monomials](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=22#L19)

### L25 Orbital.oppositePairs

Take the Cartesian product of the positive and negative index sets. Each unordered opposite-sign pair has a unique representative with positive index first. [Lean source · Take the product of the two signature fibers](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=25#L24)

### L29 Orbital.alternant

For each signature-preserving permutation $w$, multiply $X^{l\circ w}$ by the sign $\operatorname{sgn}(w)$. Summing these terms gives the alternant. [Lean source · Sum with permutation signs](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=29#L27)

### L33 Orbital.IsWeylAntisymm

A function $t(\gamma)$ of exponents is antisymmetric if every signature-preserving $w$ satisfies $t(\gamma\circ w)=\operatorname{sgn}(w)t(\gamma)$. [Lean source · Specify the law for all signature-preserving permutations](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=33#L31)

### L37 Orbital.leadingMonomials

Consider pairs $(a,P)$ with coefficient $1$ at $X^a$, componentwise nonnegative exponents in the support of $P$, and $\langle l,\gamma\rangle<\langle l,a\rangle$ for all other support exponents $\gamma$. Every exponent in the product support is a sum of exponents in the two supports and remains nonnegative. If either exponent is below the leading exponent in its factor, the pairing of the sum is strictly below $\langle l,a+b\rangle$. Hence $X^{a+b}$ comes only from multiplying the two leading monomials and has coefficient $1$. The identity pair satisfies the conditions, so the pairs form a submonoid. [Lean source · Identify the unique leading exponent of the product](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=41#L35)

### L47 HCParam.rootProd

For each ordered pair with $r(\varepsilon_a,\varepsilon_b)$ and $l_b<l_a$, take the factor $X_a-X_b$. Their product is oriented by the root order of $l$. [Lean source · Multiply the selected root factors](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=48#L45)

### L52 HCParam.lowerCount

Coordinate $a$ counts the indices $b$ with $r(\varepsilon_a,\varepsilon_b)$ and $l_b<l_a$. It is the $a$th coordinate of the exponent obtained by selecting the first term $X_a$ in every root factor with that first index. [Lean source · Count the contributions to the leading exponent](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=52#L50)

### L58 Orbital.rootProd_mem_leadingMonomials

Suppose $o$ respects the strict order of $l$. In each factor $X_a-X_b$ we have $\langle o,e_a\rangle=o_a>o_b=\langle o,e_b\rangle$. Thus $X_a$ is the unique leading term with coefficient $1$. Multiplication in the submonoid of leading-term pairs gives the unique leading exponent as the sum of the $e_a$ over all factors, with coordinates $\operatorname{lowerCount}$. [Lean source · Multiply the leading terms of the linear factors](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=62#L58)

### L64 Orbital.torusEval_rootProd_ne_zero

Torus evaluation takes the root product to $\prod(x_a-x_b)$. If $x$ is injective, each pair has distinct $a,b$ and hence distinct coordinate values. Every factor is nonzero, so the product is nonzero. [Lean source · Reduce nonvanishing to the individual differences](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=65#L64)

### L67 Orbital.alternant_apply

For the coefficient at exponent $\gamma$, a permutation contributes $\operatorname{sgn}(w)$ exactly if it preserves the signature and $\nu\circ w=\gamma$. Sum these contributions. [Lean source · Expand the monomial coefficient](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=68#L67)

### L72 Orbital.torusEval_alternant

Let the entry be $M_{ab}=x_a^{\nu_b}$ when $\varepsilon_a=\varepsilon_b$ and zero otherwise. Expand $\det M$ over permutations. A permutation failing to preserve the signature has a zero factor. The remaining terms are $\operatorname{sgn}(w)\prod_a x_a^{\nu_{w(a)}}$, the torus evaluation of the alternant. [Lean source · Expand the determinant over the signature-preserving permutations](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=73#L70)

### L75 Orbital.continuous_torusEval

Every integral power of a unit-circle coordinate is continuous. Finite products give continuous monomials and the finite support sum gives continuity of the Laurent polynomial on the torus. [Lean source · Use continuity of finite products and sums](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source#L75)

### L77 Orbital.eq_of_torusEval_eq

The integral exponent monomials are pairwise orthogonal Fourier characters of the compact torus, and hence linearly independent. If two Laurent polynomials have identical evaluations, apply independence to their difference to make each coefficient zero. [Lean source · Recover coefficients by Fourier orthogonality](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=78#L77)

### L82 Orbital.denseRange_torusEval

The exponential homeomorphism sends Fourier characters of the additive circle to integer powers on the unit circle. Taking the coordinate product gives the Laurent monomials. The span of the Fourier characters is uniformly dense in continuous functions, so the transferred span of Laurent evaluations is uniformly dense as well. [Lean source · Transfer Fourier density through the torus homeomorphism](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=86#L80)

### L88 Orbital.torusEval_comp_perm

For a monomial $X^\nu$, evaluation at $x\circ w$ gives $\prod_a x_{w(a)}^{\nu_a}=\prod_b x_b^{\nu_{w^{-1}(b)}}$. This is evaluation at $x$ after reindexing the exponent vector. Linearity proves the identity for all Laurent polynomials. [Lean source · Reindex the product of monomial coordinates](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=89#L88)

### L91 Orbital.torusEval_comp_eq_mul_iff

The reindexed polynomial has at exponent $\nu$ the original coefficient at $\nu\circ w$. If its evaluations equal the original ones multiplied by $c$, injectivity of evaluation gives $P_{\nu\circ w}=cP_\nu$. Conversely the coefficient identities give polynomial equality and hence equality on the torus. [Lean source · Transfer the transformation law through injective evaluation](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=93#L91)

### L95 Orbital.isWeylAntisymm_alternant

In the determinant formula, reindexing torus coordinates by a signature-preserving $w$ permutes the rows. The determinant acquires $\operatorname{sgn}(w)$. The preceding equivalence turns this into antisymmetry of the coefficients. [Lean source · Use determinant row signs to prove coefficient antisymmetry](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=96#L95)

### L103 Orbital.apply_comp_perm_of_conj_invariant

The permutation matrix preserves the signature, is unitary in the standard form and commutes with $J_\varepsilon$. It belongs to the compact subgroup and conjugates a diagonal element by permuting its diagonal entries. By hypothesis $d$ has the value $f$ on every conjugate of an element of the torus. Thus the values of $f$ at the original and permuted coordinates agree. [Lean source · Conjugate by the permutation matrix](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=106#L100)

### L110 Orbital.torusEval_rootProd_noncompact

Assume $l$ is injective. In each opposite-sign pair the root factor is oriented by the order of $l$. Index the pair as $(a,b)$ with positive index first. If $l_a>l_b$ the factor is $x_a-x_b$. If $l_a<l_b$, reversing the difference introduces $-1$. Doing this for all opposite-sign pairs gives the product of differences with positive index first times the product of reversal signs. [Lean source · Reindex opposite-sign pairs and extract their signs](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=113#L110)

### L115 Orbital.torusEval_rootProd_noncompact_comp

The overall sign in the previous formula depends on $l$ and the signature, independently of $x$. A signature-preserving $w$ permutes the positively oriented pairs bijectively by $(a,b)\mapsto(w(a),w(b))$. Hence the difference product is unchanged under $x\mapsto x\circ w$. [Lean source · Reindex the opposite-sign pairs](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=117#L115)

### L119 Orbital.alternant_coeff_of_isKDominant

Let $\delta_a$ count the indices in the same block with parameter less than $l_a$. Order each block by increasing $l$. The dominant weights $\nu$ and $\nu'$ are each nondecreasing, and $\delta$ is strictly increasing. Thus $\nu+\delta$ and $\nu'+\delta$ are both strictly increasing within each block. A signature-preserving permutation sending the first vector to the second must preserve the strict orders and is the identity. Hence the coefficient of $\operatorname{alternant}(\nu+\delta)$ at $\nu'+\delta$ is $1$ if $\nu'=\nu$ and zero otherwise. [Lean source · Only the identity permutation can contribute](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=125#L119)

### L127 Orbital.exists_sign_isKDominant

If $\gamma$ has two equal coordinates in a signature block, their transposition fixes $\gamma$ and negates the antisymmetric value. Thus each antisymmetric function vanishes at $\gamma$, and we can take $s=0$ and dominant weight $\nu=0$. Otherwise choose a signature-preserving permutation $w$ sorting $\gamma$ strictly increasingly in each block in increasing order of $l$. The coordinates are integers, so consecutive differences are at least $1$. Subtract the block ranks $\delta$ to obtain dominant weight $\nu=\gamma\circ w-\delta$. Since $t(\gamma\circ w)=\operatorname{sgn}(w)t(\gamma)$ and the sign squared is $1$, we get $t(\gamma)=\operatorname{sgn}(w)t(\nu+\delta)$. [Lean source · Treat repeated coordinates, otherwise sort and subtract the block rank](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=139#L127)
