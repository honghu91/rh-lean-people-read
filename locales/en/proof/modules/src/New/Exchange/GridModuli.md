# Weight gaps for auxiliary lifts and the grid moduli

Verify matching for the one-dimensional source and the local Hecke root. Then compute the two parts of the archimedean weight and define the level moduli used on the grids.

### L14 LValueData.fitsParams_auxPair

Let the target rank be $N>1$, and at one archimedean place let $d$ be the order of differentiation. The source is a positive-definite line with parameter zero. The target shape is a single row of length $d$ and has zero determinant twist. Its decreasing Harish–Chandra parameters are $2d+N-1$ and $N-1-2i$ for $1\le i<N$. Both sign patterns are all positive, and the distinctness and parity of the parameters give the required gap condition.

For Fock matching, add $1$ to the target parameters to center them. The unique centered source parameter is $-2d-N$. The first centered target parameter $2d+N$ is its negative, has positive matching sign, and satisfies $2d+N>N-1$. The other centered target parameters $N-2i$ have absolute value strictly smaller than the rank difference $N-1$, so they are unmatched. The source has one entry and its index in decreasing order within the sign group is zero. All positive columns have height $1$ and the negative diagram is empty, giving both column-height conditions. [Lean source · Verify joint harmonic matching](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=18#L14)

### L24 AuxPair.heckePolyOnForms_testValue_eq_zero

Let $w$ be split with both $w,\bar w$ outside the support of the auxiliary level. Let $y$ satisfy the spherical Hecke eigenvalue relation for the lift. Write the rank difference as $t=\operatorname{rank}(V)-\operatorname{rank}(W)>0$, and let $\nu$ be the Frobenius value of the source character at $w$. The eigenvalue polynomial on the target contains the factor $\prod_{i=0}^{t-1}(1-q_w^i\nu X)$. At $X=(q_w^{t-1}\nu)^{-1}$ the last factor vanishes. The polynomial operator acts on the spherical vector $y$ by this scalar evaluation, so it kills $y$. [Lean source · Evaluate the Hecke polynomial at the last root](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=28#L20)

### L33 Data.nStar

Write $f$ for the number of archimedean places and $t=5r$ for the auxiliary rank increment. Define $N_*=2ft^3$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=33#L32)

### L35 Data.nStar_bounds

Compare the logarithmic upper scale of $2r$ with the lower scale of $b$ to obtain $2r\le b$. Compare the upper scale of $300(2ft^3)+t$ with the lower scale of $h_2=r^8$ to get $300N_*+t\le h_2$. Positivity of $f,r$ gives $N_*>0$. [Pass from logarithmic bounds to bounds on the numbers](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l125-datanat_le_of_haslogbound) · [Lean source · Bounds](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=36#L35)

### L42 Data.orderW

Let $a(c)$ be the index of a row of the auxiliary pair in decreasing order within its sign group. Assign order value $-1-a(c)$ to a positive row and $a(c)$ to a negative row. The former values are negative, so positive rows precede negative ones. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=43#L40)

### L47 Data.conjHolWeight

At an archimedean place $\tau$, use the signs of $W_j$ and doubled parameters $-\mathrm{paramW}(\tau)$ to form the Harish–Chandra parameter. Take the lowest $K$-type $\Lambda=\lambda+\rho-2\rho_c$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=47#L45)

### L51 Data.kernelWeight

The kernel weight on the smaller space $V^\circ$ uses the negative column data of the auxiliary pair and zero positive columns. Keep the row order $\mathrm{ord}$ and use the common shift $j-\lfloor m/2\rfloor$. Insert these data into the staircase-minor weight formula. [Weight formula for the staircase minors](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l183-staircaseweight) · [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=52#L49)

### L59 Data.rank_bounds_card_bigIndex

The scales in the data give $100m+9<k$, and the definitions give $k+m=r+1$ and $t=5r$. From $n_m=k+m(t+1)=r+1+mt$ and $m\ge1$ we get $6r\le n_m$. There are $r$ row indices, $j+2m+(m-j)=3m$ filling indices, and $6m+1$ flat indices. Thus $\#\mathrm{BigIndex}(j)=r+9m+1$. [Count the row indices](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l274-datacard_rowindex) · [Lean source · Rank and cardinality bounds](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=61#L59)

### L63 Data.two_mul_card_detIndex_add_le

The column-index count identifies $\#\mathrm{DetIndex}(j,\tau)+\mathrm{bigCharExp}(j)$ with $w_j(\tau)$. Using $w_j(\tau)\le2b$, $m\le r$, and $2r\le b$ gives $2(w_j(\tau)+m)\le5b$. [Count the column indices](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l136-datacard_detindex_add_bigcharexp) · [Upper bound for the integer weights](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l40-dataw_le_two_mul_b) · [Lean source · Combine the bounds](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=65#L63)

### L70 Data.conjHolWeight_eq_add_kernelWeight

Joint harmonic matching for the auxiliary pair expresses $\Lambda$ as a staircase weight from the positive and negative column counts. A positive row uses only the positive counts. A negative row uses only the negative counts and includes a vacuum term equal to the target rank. Decompose the target rank $r+t$ as $\#\mathrm{BigIndex}+\#\mathrm{SmallIndex}$ and the common shift into $w_j-\mathrm{bigCharExp}$ and $j-\lfloor m/2\rfloor$. The positive and negative column heights are bounded by their respective sign dimensions, so shortening the sums to the corresponding ranks removes only zero terms. Comparing the formulas in each sign group expresses $\Lambda$ as the sum of the positive-column weight from the larger space and the negative-column kernel weight from the smaller space. [Lowest type from the joint harmonic parameters](/proof/notes?file=src%2FNew%2FForms%2FAuxiliaryPair.lean#l120-auxpairfitsparamsexists_isjointharmonic) · [Lean source · Split the weight into its two parts](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=76#L67)

### L78 Data.conjHolWeight_kernelWeight_bounds

Let $\Lambda$ be the conjugate lowest type and $k$ the kernel weight from L51. The absolute value of each row parameter is at most $2w_{m+1}(\tau)$. The general lowest-type bound gives

$$
|\Lambda(c)|\le 2w_{m+1}(\tau)+r\le 4b+r\le5b.
$$

For two rows of the same sign, the range in the staircase sum shrinks as $\mathrm{ord}$ increases. On positive rows the sum enters with a minus sign and L42 reverses the order. On negative rows it enters with a plus sign and L42 keeps the order. The resulting weights are weakly decreasing in the order from L42, so $\Lambda$ and $k$ are $K$-dominant. [Lean source · Norm bounds and dominance](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=85#L78)

If negative rows occur, write their number as $s=m-j>0$. Every negative row index is smaller than $s$, so every such weight includes the count of negative columns of height $s$. Put $p=\mathrm{posRank}(j)$. The height $s$ count for the auxiliary pair is $\bigl(\min(\varsigma_{p-1},-w_j-\lfloor t/2\rfloor)-\varsigma_p-1\bigr)^+$. The parameter gaps give $\varsigma_{p-1}+w_j\ge h_2$ and $\varsigma_p+w_j\le-h_2$, so the count is at least $h_2-\lfloor t/2\rfloor-1\ge300N_*$. The difference between a negative-row and a positive-row kernel weight includes at least this contribution. The weight $\Lambda$ adds a nonnegative vacuum rank term on negative rows and subtracts a nonnegative positive-column sum on positive rows, so the same lower bound holds. With no negative rows the gap condition is vacuous. [Gap between row parameters and cutoffs](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l138-datavarsigma_add_w_gap) · [Lean source · Gap estimate](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=87#L86)

[Lean source](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=87#L78)

### L91 Data.isPosFirstOrder_orderW

In the positive sign group the auxiliary-pair order $\mathrm{ord}$ is the underlying index, and in the negative group it is the reverse order. Hence the map in L42 is injective on each sign group. Its negative values in the positive group and nonnegative values in the negative group make the images disjoint and put every positive row first. [Lean source · Check the order](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=92#L91)

### L94 Data.paramW_lt_of_orderW_lt

Within either sign group, the order value in L42 increases exactly when the original index decreases. Since $\mathrm{paramW}$ is twice the row parameter and is strictly decreasing in the original index, it is strictly increasing in the new order. [Lean source · Compare parameters in the new order](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=95#L94)

### L97 Data.instFactNeRingOfIntegersEHPowGbOfNat

The product of $\bar\pi_G$ and its conjugate is the nonzero integer $g_0g_1$, so $\bar\pi_G$ is nonzero. All its natural powers are nonzero in the domain. This supplies the required instance. [Lean source · Nonzero instance](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source#L97)

### L102 Data.places_modulus_eq_union

The modulus is the product of the ideals at the chosen places raised to the power $c$, times the product at the twist places. For $c>0$ the power preserves support, and multiplication of these ideals takes the union of their supports. Expanding the indexing set of chosen places gives $\{w:\mathrm{IsChosen}(w)\}\cup Q$. [Lean source · The support of the modulus](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=103#L99)

### L105 Data.isTameFor_of_hasWeight

Suppose $\nu$ has archimedean weight $\gamma$ and finite tame part $\psi\vartheta$, where the base factor $\psi$ is nontrivial precisely at the chosen places. The support of the modulus is nonempty. By L102, outside the modulus there are neither chosen places nor twist places in $Q$, so both tame factors are trivial there. On the modulus the combination of local factors via $\mathrm{charOfTamePart}$ is the specified residue-ring character. These facts give $\mathrm{IsTameFor}$. [Lean source · Verify tameness](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=108#L105)

### L113 Data.isTameFor_twistedChi

For $1\le j\le m$, the weight of $\chi^j\vartheta$ is zero. At a chosen place the base tame factor $\omega_w^j$ is nontrivial by the order of the chosen character and the range of $j$. The base factor is $1$ elsewhere. Apply L105 to get tameness at $\mathfrak m(\vartheta,c)$ and the residue-ring character formula. [Lean source · Tameness of the twisted power](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=115#L110)

### L117 Data.instNeZeroNatB₁

The scale comparison gives $1\le b_1$, the natural-number lower bound expressing that $b_1$ is nonzero. [Lean source · Nonzero instance](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source#L117)

### L120 Data.gridLevelGen

The ideal product at the chosen places is generated by $\bar\pi_G$. Its $b_1$th power is the generator defining the principal grid level. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=120#L119)

### L124 Data.gridModulus

The grid modulus is $M^{b_1}Q$, where $M$ is the product of the ideals at the chosen places and $Q$ is the product at the twist places. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=124#L122)

### L128 Data.gridModulus_one_ideal

For the trivial twist, $Q$ is the unit ideal and the modulus ideal is $M^{b_1}=(\bar\pi_G)^{b_1}=(\bar\pi_G^{b_1})$. This is the principal ideal generated in L120. [Lean source · Simplify the untwisted modulus](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=129#L126)

### L133 Data.triangleModulus

If $z$ is false, use exponent $1$ and keep the twist, giving $MQ$. If $z$ is true, use exponent $b_1$ and the trivial twist, giving $M^{b_1}$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=133#L131)

### L137 Data.reduceToTriangle

Define reduction from modulus $M^{b_1}Q$ to the modulus of L133. For $z$ false, $b_1\ge1$ gives $M^{b_1}Q\subseteq MQ$. For $z$ true, $Q\subseteq\mathcal O_E$ gives $M^{b_1}Q\subseteq M^{b_1}$. The ideal inclusion in each case induces the required quotient-ring map. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=140#L135)

### L142 Data.piGBar_dvd_gridLevelGen

Since $b_1\ge1$, the identity $\bar\pi_G^{b_1}=\bar\pi_G\bar\pi_G^{b_1-1}$ shows that $\bar\pi_G$ divides the grid level generator. [Lean source · Divisibility](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source#L142)
