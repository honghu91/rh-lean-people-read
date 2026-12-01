# Polynomial model for the cyclic Frobenius twist

## Letters, matrices, and monomial weights

### L21 twoBlock

Given $r$, divide the coordinates $b\in\{0,\ldots,k-1\}$ into two blocks. Label $b<r$ by $0$ and the other coordinates by $1$. These blocks determine the parabolic flag and the corresponding parahoric subgroup. [Lean source · The two coordinate blocks](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=21#L20)

### L25 TwistingData

Let $W,R$ be a local ring and a commutative ring, respectively, and let $\mathbb Z/L$ be the set of letters. The twisting data consist of a prime $p$, a prime power $P_0=p^{o_0}\ge5$, a ring map $\iota_s:W\to R$ for each letter, and a square root $\varpi^2=p$. The Boolean labels $\epsilon_s$ alternate according to $\epsilon_{s+1}=\neg\epsilon_s$. The adjacent maps satisfy $\iota_{s+1}(x)\equiv\iota_s(x)^{P_0}\bmod p$, and the residue field of $W$ has $P_0^L$ elements. [Lean source · The axioms of the twisting data](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=34#L23)

### L42 TwistingData.P

Write $P_0=p^{o_0}$ for the Frobenius power moving forward by one letter. [Lean source · Prime power for one step](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=42#L41)

### L45 TwistingData.q

Write $q=P_0^L$. This is the residue-field cardinality and the Frobenius power for a full circuit of the letters. [Lean source · Cycle length and residue-field cardinality](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=45#L44)

### L49 TwistingData.map

For a ring map $\phi:R\to R'$, postcompose each $\iota_s$ with $\phi$ and replace $\varpi$ by $\phi(\varpi)$. Since a ring map preserves powers and integer coefficients, the square-root identity and the Frobenius congruence modulo $p$ persist. The residue field and the labels still come from the same $W$ and letter set. [Lean source · Transporting the twisting data along a ring map](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=51#L47)

### L55 TwistingData.letterMatrix

For $g\in\mathrm{GL}_k(W)$, set $g_s=\iota_s(g)$ at an even letter $s$, and $g_s=\iota_s((g^{-1})^{\mathsf T})$ at an odd letter. Apply the ring maps entrywise. Inversion and transposition each reverse the order of multiplication, so their composition preserves products and each $s$ gives a matrix representation. [Lean source · Matrix and inverse transpose](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=56#L53)

### L60 TwistingData.polyAction

Apply the rule $x_{bs}\mapsto\sum_c(g_s)_{cb}x_{cs}$ to the variables $x_{bs}$ and extend to an algebra automorphism of the polynomial ring. Each variable is sent to a linear combination in its own letter. The matrix with one block per letter performs all substitutions simultaneously. Using the inverse group element gives the inverse substitution. [Lean source · Block diagonal linear substitution](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=61#L58)

### L65 TwistingData.letterRep

Restrict to forms of degree $n$ in each letter. In the tensor decomposition over the letters, the action at $s$ is $\operatorname{Sym}^n(g_s)$. The full matrix is the Kronecker product of these matrices. [Lean source · Tensor product of the letterwise symmetric powers](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=66#L63)

### L70 TwistingData.deepIndicator

At an even letter the variables in the second block $b\ge r$ are deep. At an odd letter the variables in the first block $b<r$ are deep. The indicator takes value $1$ on deep variables and $0$ on the others. [Lean source · The indicator from letter parity and coordinate block](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=70#L68)

### L74 TwistingData.depth

The depth of a monomial is the sum of its exponents on the deep variables, which is the dot product of its exponent vector with the indicator. [Lean source · Weighting exponents by the deep-variable indicator](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=74#L72)

### L77 TwistingData.rootVar

For a coordinate pair $(a,a')$, choose $(a',s)$ when $s$ is even and $(a,s)$ when $s$ is odd. Swapping $a,a'$ gives the other root variable. [Lean source · Choosing the coordinate by letter parity](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=77#L76)

### L81 TwistingData.excessWeight

Fix a letter $i$. Write $u_s$ and $\bar u_s$ for the variables chosen by $(a,a')$ and $(a',a)$, respectively. Let $[s-i]_L$ denote the least nonnegative representative of the cyclic difference. For a variable $x$ at letter $s$, the excess weight is

$$
\frac{P_0^{1+[s-1-i]_L}\mathbf 1_{x=u_s}
-P_0^{[s-i]_L}\mathbf 1_{x=\bar u_s}}{q}.
$$

When $s=i$, the positive exponent wraps around to $L$, so the positive term has weight $1$. [Lean source · Cyclic weights at the two root variables](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=82#L79)

### L86 TwistingData.translatesIn

Fix a Levi subgroup, an ideal $I$, and a set $B$ of monomials. Take the coefficient vectors $F$ such that for every Levi element $g$, all the $B$-coordinates of $\rho(g)F$ belong to $I$. These conditions express the vanishing of a family of linear coordinate maps into $R/I$, so the vectors form a submodule. [Lean source · Divisibility of coefficients after every Levi translate](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=87#L84)

### L91 TwistingData.excessCond

Take the Levi subgroup with a cut at $a'$. A monomial whose excess at some letter $i$ exceeds $h$ must have coefficient in $I$ after every Levi translate. Apply the preceding construction to this set of monomials. [Lean source · Coefficient conditions above the excess threshold](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=92#L89)

### L96 TwistingData.deepForms

A form of depth at least $d$ in this space has zero coefficients at all monomials of depth below $d$ in $\rho(g)F$, for every $g\in\mathrm{GL}_k(W)$. This is the translates submodule for the zero ideal and the Levi with one block containing all coordinates. [Lean source · Vanishing of low-depth coefficients in all frames](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=96#L94)

## Frobenius congruences and coordinate formulas

### L103 TwistingData.one_lt_P

The data give $P_0\ge5$. Regarding $P_0$ as a real number gives $P_0>1$. [Lean source · Strict inequality from the given lower bound](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L103)

### L105 TwistingData.one_lt_q

The cycle length $L$ is positive, and $P_0>1$ gives $q=P_0^L>1$. [Lean source · Positive powers of a number greater than one](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L105)

### L108 TwistingData.frobenius_pow_congr

Induct on the step count $n$. At $n=0$ the two expressions agree. Given $\iota_{s+n}(x)\equiv\iota_s(x)^{P_0^n}\bmod p$, take the $P_0$th power on both sides and apply the defining congruence for adjacent letters. This gives $\iota_{s+n+1}(x)\equiv\iota_s(x)^{P_0^{n+1}}\bmod p$. [Lean source · Iterating the Frobenius congruence](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=109#L107)

### L114 TwistingData.w_ne_zero

The prime $p$ has nonzero image in a characteristic-zero ring. If $\varpi=0$, then $\varpi^2=p$ would imply $p=0$. Hence $\varpi\ne0$. [Lean source · The square-root relation implies nonvanishing](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L114)

### L117 TwistingData.finite_residueField

The natural-number cardinality of the residue field equals the positive integer $P_0^L$. Lean assigns natural-number cardinality zero to an infinite type, so the residue field is finite. [Lean source · Positive natural-number cardinality implies finiteness](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L117)

### L119 TwistingData.p_dvd_letterMatrix_of_mem_parahoric

Let $g$ belong to the parahoric for the flag. At an even letter, the entry $x=g_{ij}$ in the specified off-diagonal block vanishes in the residue field of $W$. At an odd letter, use that $g^{-1}$ also lies in the parahoric and take the transposed entry $x=(g^{-1})_{ji}$. The block comparison reverses. The iterated congruence around a full cycle gives

$$
\iota_s(x)\bigl(1-\iota_s(x^{q-1})\bigr)\equiv0\bmod p .
$$

Since $x$ is in the maximal ideal and $q>1$, the element $1-x^{q-1}$ is a unit. Its image $1-\iota_s(x^{q-1})$ is a unit as well. Cancel this factor to get $p\mid\iota_s(x)$, which is the required divisibility of the twisted matrix entry. [Iterated Frobenius congruence](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l108-twistingdatafrobenius_pow_congr) · [Lean source · Flag condition and cancellation after a full Frobenius cycle](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=124#L119)

### L128 TwistingData.polyAction_X

Apply the block diagonal substitution to the variable $x_{cs}$. Only entries in the same letter block can be nonzero, which gives $\sum_b(g_s)_{bc}x_{bs}$. [Lean source · Expanding the action on one variable](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=129#L126)

### L131 TwistingData.diagonal_pow_depth

Scale each deep variable by $x$ and all other variables by $1$. On a monomial the scale factor is the product of the contributions of the deep variables, namely $x^{\mathrm{depth}}$. Factoring this calculation by letter gives the Kronecker product of the $n$th symmetric powers of the diagonal scalings. This agrees on every monomial coordinate, proving the matrix identity. [Lean source · Comparing the diagonal factors on each monomial](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=133#L131)

### L137 TwistingData.polyAction_polyOfCoeffs

Factor each monomial into its letter components. The substitution preserves each letter's degree, and on the degree-$n$ basis for a letter its matrix is $\operatorname{Sym}^n(g_s)$. Multiply these expansions to get the Kronecker product. Summing over the original coefficient vector shows that polynomial substitution corresponds to $F\mapsto\rho(g)F$. [Lean source · Factoring by letter and expanding in the homogeneous basis](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=140#L135)

### L142 TwistingData.letterRep_map

After base change, apply $\phi$ to each entry of $\iota_s(g)$ or $\iota_s((g^{-1})^{\mathsf T})$. The symmetric powers and Kronecker product use only addition and multiplication on entries, so the result is obtained by applying $\phi$ to the entries of the original representation matrix. [Lean source · Compatibility of the representation matrix with base change](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L142)

### L144 TwistingData.one_add_val_sub_one_sub

Let $d=[s-i]_L$. If $d>0$, then $[s-1-i]_L=d-1$. If $d=0$, subtracting one gives the representative $L-1$. Thus $1+[s-1-i]_L$ is $d$ in the first case and $L$ in the second. [Lean source · Least representatives in the two cases](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=145#L144)

### L147 TwistingData.five_mul_P_pow_le_q

From $5\le P_0$ and $[s]_L+1\le L$ it follows that $5P_0^{[s]_L}\le P_0^{[s]_L+1}\le P_0^L=q$. [Lean source · Comparing the exponent and the base](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=148#L147)

### L150 TwistingData.excessWeight_mem_Icc

The positive term in the excess weight lies between $0$ and $1$ because the power exponent is at most $L$. The term being subtracted lies between $0$ and $1/5$ by $5P_0^{[s-i]_L}\le q$. Subtracting puts the excess weight in $[-1/5,1]$. [Upper bound for five times a Frobenius power](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l147-twistingdatafive_mul_p_pow_le_q) · [Lean source · Bounding the two terms separately](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=152#L150)
