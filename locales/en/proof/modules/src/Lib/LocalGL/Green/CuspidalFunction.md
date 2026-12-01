# Hall adjoints, the Möbius function, and Green cuspidality

Hall multiplication sums over invariant subspaces and their quotients. Block averaging fixes the two diagonal blocks and averages the upper off-diagonal block. Compatibility with Hall multiplication expresses cuspidality in terms of products and inner products of class functions.

### L19 Hall.rankInner_mul_eq_rankInner_skew

Take the rank-$d+n$ inner product of the Hall product with $F$ and group terms by dimensions of the invariant subspace and quotient. Since $f$ is supported in rank $d$, only the term of rank $d$ for that factor and rank $n$ for $H$ contributes. That term uses the rank-$d$ adjoint $\operatorname{skew}_d(f,F)$, so the inner product is $\langle H,\operatorname{skew}_d(f,F)\rangle_n$. [Decomposing the Hall inner product by block ranks](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean#l31-hallrankinner_mul_eq_sum_skew) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=22#L19)

### L25 Hall.simClassOf_eq_of_dim_zero

A zero-dimensional vector space is uniquely isomorphic to the standard zero-dimensional space, and it has a single endomorphism. The isomorphism sends any zero-dimensional representative to the standard zero map, so the similarity class is unique. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=26#L24)

### L28 Hall.mul_apply_of_dim_zero

The zero-dimensional operator has only the zero invariant subspace. Its restriction and quotient have the same zero-dimensional similarity class, so $(F*H)(o)=F(o)H(o)$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=29#L28)

### L33 Hall.rankInner_mul_of_isCuspidal

Let $c$ be cuspidal in rank $d>0$. In $\langle c,F*H\rangle_d$ group the terms by the dimensions of the two blocks. When both are positive, the block average of $c$ is zero. Only the splits $(d,0)$ and $(0,d)$ contribute. The rank-zero group average is evaluation on its unique class, giving

$$
\langle c,F*H\rangle_d
=\langle c,F\rangle_d\langle 1,H\rangle_0+
\langle 1,F\rangle_0\langle c,H\rangle_d.
$$

[Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=37#L33)

### L39 Hall.skew_of_isCuspidal

To take the adjoint with $f$ in rank $d>0$ at a class of positive remaining rank, average $c$ on two positive-dimensional blocks. Cuspidality makes this zero. In remaining rank zero the block average is the original value of $c$, so the adjoint is $\langle f,c\rangle_d$ there. The result is that scalar times the rank-zero Hall unit. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source#L39)

### L41 Hall.skew_mul

Let $c$ be cuspidal and $d>0$. Expand the block average of $F*H$. The block-average product formula gives separate sums over invariant subspaces and quotients in the two diagonal blocks. In the block paired against rank $d$, L33 retains only the contributions in which $F$ or $H$ occupies the whole rank. Summing the first gives $\operatorname{skew}_d(c,F)*H$, and summing the second gives $F*\operatorname{skew}_d(c,H)$. This is the Leibniz identity. [Block-average product formula](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l260-hallblockaverage_mul) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=43#L41)

### L53 Hall.crapo_complementation

Let $L$ be a finite modular lattice, and let the sum of $\mu$ on each lower interval with nonzero top be zero, with $\mu(\top)\ne0$. Fix $W$ and choose a maximal element $C$ whose meet with $W$ is zero. Put $D=W\vee C$. If $D\ne\top$, we will show $\mu(U)=0$ for every $U\nleq D$.

For any such $U$ we must have $U\wedge D\ne0$. Otherwise the modular law gives $(U\vee C)\wedge D=C\vee(U\wedge D)=C$. Meeting with the fixed element, which lies below the defining join, gives $(U\vee C)\wedge W=C\wedge W=0$. Maximality of $C$ forces $U\vee C=C$, contrary to $U\nleq D$.

Use well-founded induction down the lower interval for $U\nleq D$. In $\sum_{A\le U}\mu(A)=0$ the terms also satisfying $A\le D$ are exactly those below $U\wedge D$, for which the sum is zero. Of the other terms all strictly below $U$ vanish by induction, so $\mu(U)=0$. At $U=\top$ this is a contradiction. Thus $D=\top$, and together with $W\wedge C=0$ this gives a complement to $W$. [Lean source · Modular lattice argument](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=58#L53)

### L63 Hall.mu_mul_constOne

The constant function $\mathbf1$ is invertible in the Hall algebra. Define $\mu$ as its multiplicative inverse. Thus $\mu*\mathbf1$ is the Hall unit, supported in dimension zero. [Invertibility of the constant function in the Hall algebra](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l196-hallisunit_constone) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source#L63)

### L65 Hall.sum_inverse_constOne

Evaluate L63 on the similarity class of $g$ and expand the product. The constant function has value $1$ on each quotient, so the left side sums the $\mu$ values over the invariant subspaces. The right side is $1$ only in dimension zero. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=66#L65)

### L71 Hall.isSemisimple_of_mu_ne_zero

On the modular lattice of invariant subspaces of $g$, let $\mu(W)$ be the Möbius value of $g|_W$. For every nonzero invariant subspace $X$, apply L65 to $g|_X$ to obtain $\sum_{W\le X}\mu(W)=0$. If $\mu(g)\ne0$, L53 gives a complement to every invariant subspace in the same lattice. Such complements are preserved by $g$, so $g$ is semisimple. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=75#L71)

### L77 Hall.mu_apply_of_dim_zero

Evaluate L63 on the zero-dimensional class. By L28 the left side is $\mu(o)\cdot1$ and the right side is $1$. Hence $\mu(o)=1$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=78#L77)

### L80 Hall.blockAverage_mulMu

Use the Hall product in two variables, summing separately in each block. Block averaging respects this product. The block average of $\mathbf1$ is $\mathbf1\otimes\mathbf1$, whose inverse is $\mu\otimes\mu$. Apply block averaging to L63 and use uniqueness of the inverse to get $\operatorname{blockAverage}(\mu)(a,b)=\mu(a)\mu(b)$.

An upper triangular operator with diagonal blocks $a,b$ and nonzero $\mu$ value is semisimple by L71. Its invariant block has an invariant complement, so this operator is conjugate to the direct sum of the diagonal blocks. When averaging the pointwise product $B\mu$, the nonzero terms therefore have a common value $B(b\oplus a)$ for $B$. Pull it outside the average. The remaining average of $\mu$ is $\mu(a)\mu(b)$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=93#L80)

### L95 Hall.conj_mu

Hall multiplication has real counting coefficients, so pointwise conjugation preserves products. Conjugate L63. The function $\mathbf1$ and the Hall unit are real-valued, so $\bar\mu$ is also the inverse of $\mathbf1$. Uniqueness gives $\bar\mu=\mu$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=96#L95)

### L98 Hall.greenCuspidal_mul_constOne

Let $B_\eta$ be the Brauer class function given by summing over characteristic roots, and set $C_\eta=(B_\eta\mu)*\mathbf1$ with $B_\eta\mu$ pointwise multiplication. For any invariant subspace the characteristic polynomial is the product of the restriction and quotient characteristic polynomials, so $B_\eta(g)$ is the sum of their root sums. Multiply by $\mu$ on the invariant subspace and sum over the subspaces to obtain

$$
B_\eta\cdot(\mu*\mathbf1)=C_\eta+\mu*B_\eta.
$$

By L63 the left side is supported in dimension zero, where the root sum vanishes. It is therefore identically zero, so $C_\eta=-\mu*B_\eta$. Multiply by $\mathbf1$ and use L63 to get $C_\eta*\mathbf1=-B_\eta$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=102#L98)

### L104 Hall.greenCuspidal_eq_zero_of_dim_lt_one

Dimension less than $1$ is zero. The zero-dimensional characteristic polynomial has no roots, so the Brauer root sum vanishes. Hall multiplication is pointwise in dimension zero, and therefore $C_\eta$ vanishes on that class. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=105#L104)

### L107 Hall.isCuspidal_greenCuspidal

By L80 and additivity of the Brauer root sum on direct sums, the block average of $B_\eta\mu$ is

$$
(B_\eta\mu)(a)\mu(b)+\mu(a)(B_\eta\mu)(b).
$$

Apply the block-average product formula to $C_\eta=(B_\eta\mu)*\mathbf1$. The result is $C_\eta(a)(\mu*\mathbf1)(b)+(\mu*\mathbf1)(a)C_\eta(b)$. If both blocks have positive dimension, L63 makes both summands zero, proving that $C_\eta$ is cuspidal. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=109#L107)
