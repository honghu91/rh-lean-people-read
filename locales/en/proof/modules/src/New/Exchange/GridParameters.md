# Ranks, signs, and matching parameters for the two grids

View the grid label $z$ as $0$ or $1$, with $z=0$ for $V$ and $z=1$ for $Z$. Fix one archimedean place, and write $w_l=w_l(\tau)$, $\varsigma_p=\mathrm{rowParameter}(\tau,p)$, and $h=2h_2$.

### L18 Data.GridIndex

Adjoin $z$ singleton indices to the row index set $R$ for the base block. Then adjoin $i$ blocks of size $t+z$ and $j$ blocks of size $t-z$. The node index set is the ordered disjoint union of these finite blocks. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=19#L16)

### L23 Data.gridNumber

For $z=0$ use the given enumeration $0,\ldots,r-1$ of $R$. For $z=1$ keep this enumeration and label the extra index by $r$. This gives the required bijections with finite ordinal sets. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=24#L21)

### L28 Data.gridBlockEquiv

Apply the disjoint-block decomposition at each of the two adjoining steps in L18. An index is then a base index, a block and position in the first new family, or a block and position in the second. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=28#L26)

### L32 Data.entrySign_eq

The sign is $(-1)^{o+a+\min((a-o)^+,j)}$. At $j=0$, the recursion changes the sign with each offset increment, agreeing with the increase of the exponent by $1$. In the other cases the power follows from the definition. Odd exponents give $-1$ and even exponents give $1$. [Lean source · Parity formula for the sign](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=33#L30)

### L37 Data.gridSigns

A base row indexed by $p$ has the sign in L32 with $a=(p+1-k)^+$. Both families of new blocks have positive sign. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=38#L35)

### L43 Data.gridParam

Use $2\varsigma_p$ in the base block. In block $l$ of the first family, entry $b$ is $2w_l+t-1-2b$. In block $l$ of the second, entry $b$ is $t-1-2(w_{o+l}+z)-2b$, with $l$ starting at $1$ and $b$ starting at $0$. Add $1$ throughout for $Z$. Subtract $(i+j)\bmod2$ throughout for $V$. The shifts give the required parity for the corresponding rank. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=46#L40)

### L50 Data.signsY

The space $Y_j$ is the zero-offset node $(0,j)$ of $V$. By L32, its base row indexed by $p$ is negative precisely when $p-k-j$ is a nonnegative even integer. The new blocks are positive. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=50#L48)

### L54 Data.paramY

Set $z=o=i=0$ in L43. The base block is $2\varsigma$, and the new blocks are arithmetic progressions centered at $-w_l$ before a common subtraction of $j\bmod2$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=54#L52)

### L60 Data.gridWeight

On an index set of size $n$, the grid character has weight $\lfloor(n+\mathbf1_{c=\mathrm{false}})/2\rfloor-w_{l+1}$. The two Boolean values correspond to rounding half the rank down or up. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=60#L58)

### L64 Data.gridHarmonic

At each archimedean place choose a joint harmonic polynomial using the endpoint signs, grid-character weight, and parameters, then take the product. For $d$ true, first negate the parameters at both endpoints. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=66#L62)

### L70 Data.card_gridIndex

Count by the decomposition in L28. The base contains $r+z$ indices and the two new families contain $i(t+z)$ and $j(t-z)$ indices. Their sum is the node rank. [Lean source · Count the indices](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=71#L68)

### L73 Data.card_neg_gridSigns_eq_sum

Under the enumeration in L28, neither new family has a negative sign. Count $1$ for each base row with sign $-1$. The negative dimension is therefore the sum of those indicators over $0\le p<r+z$. [Lean source · Count the negative signs](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=75#L73)

### L81 Data.card_neg_gridSigns

Put $o=0$. If $a\le j$, the exponent in L32 is $2a$. If $a>j$, the sign is negative exactly when $a-j$ is odd. Since $k+m=r+1$, the positive $a$ values for the base rows run from $1$ to $m-1+z$ once each. Count the odd numbers in $1,\ldots,m-1+z-j$. This gives $\lfloor((m-j)^++z)/2\rfloor$, which is zero for the empty range. [Lean source · Count the odd indices](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=83#L79)

### L86 Data.gridSigns_zero

At the origin $Z_{0,0}$ inherits the original indices and signs of $Y_0$. The extra row has index $r$, so $a=r+1-k=m$. Since $m$ is even, its sign is positive. [Lean source · The extra row at the origin](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=87#L85)

### L91 Data.gridDiagEquiv

By L70, $Z_{j,j}$ has one more dimension than $V_{j,j}$. Since $m$ is even, L81 shows that the negative dimensions differ by $1$ exactly when $\min(j,m)$ is odd. Adding a line of sign $(-1)^{\min(j,m)}$ to $V_{j,j}$ matches both sign dimensions with those of $Z_{j,j}$. Choose a bijection separately for each sign group. At $j=0$ use the specified identity enumeration. [Lean source · Construct the sign-preserving bijection](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=95#L89)

### L99 Data.gridDiagEquiv_spec

For $j\le m$, the new line's sign $(-1)^{\min(j,m)}$ is $(-1)^j$. The choice in L91 preserves signs coordinatewise, including the $j=0$ case by L86. The signs pulled back by the inverse bijection therefore equal those of $Z_{j,j}$. [Lean source · Verify preservation of signs](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=101#L97)

### L105 Data.card_gridIndex_mod_two

As $t=5r$ is odd, so is $r$. The base rank $r+1$ for $Z$ and each added block size $t\pm1$ are even. Modulo $2$, the rank $r+(i+j)t$ of $V$ is congruent to $1+i+j$ modulo $2$. [Lean source · Rank parities](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=106#L105)

### L108 Data.w_add_gap_le

At the fixed archimedean place, $w_b-w_a=(b-a)h$. For $a<b$ the multiplier is at least $1$. For $a+1<b$ it is at least $2$. Substitution gives the two gap bounds. [Lean source · Weight spacing](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=109#L108)

[Lean source](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=111#L108)

### L116 Data.gridSigns_eq_one

Take $o=0$ and $j\ge m$. Because $p<r+z$ and $k+m=r+1$, every base index gives $a=(p+1-k)^+$ at most $m$. Thus $a\le j$ and the exponent in L32 is $2a$. The base rows and all new rows are positive. [Lean source · All signs are positive](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=117#L116)

### L121 Data.hasGap_gridParam

Suppose $o=0$ or $i=0$. Before the common shift, the middle of the base block consists of successive even integers at spacing $2$. Its tail entries are $h-2w_{a+1}$ with $a=(p+1-k)^+$. Each new block also has spacing $2$, with center $2w_l$ or $-2w_{o+l}$ and maximal deviation at most $t+2$. Consecutive centers are $2h$ apart, with base tail entries midway between successive negative centers. The scale bounds give $h>t+2$ and separate the centers from the middle of the base block. Thus the progressions are disjoint and all parameters are distinct. After the common shift the parity agrees with the rank parity in L105.

To bound gaps between opposite signs, consider a negative base row. The tail range $o\le a\le o+j$ is positive since the exponent in L32 is $2a$. A negative base tail entry is at least $3h$ from the nearest added negative center, and after subtracting the maximum block deviation the distance is at least $2h$. Distinct base tail entries are separated by at least $2h$. The middle base entries all have the same sign, and the lower scale bound for $w_l$ gives their required separation from the centers and tail. The common shift preserves distances, yielding $\mathrm{HasGap}(h)$ for the doubled parameters. [Lean source · Parameter separation](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=124#L119)

### L128 Data.gridParam_interlace

Let $U$ be the parameter multiset of $-Z_{m,m}$ and $V$ that of $V_{m,m}$. Adjacent weights differ by $h$, while each added block has half-width at most $t+1<h-1$, so the intervals involved are disjoint. Merge the two multisets in decreasing order as follows.

- At positive center $2w_l$, the $V$ entries are $2w_l+t-1,2w_l+t-3,\ldots,2w_l-t+1$. The $U$ entries lie in the successive gaps. The block starts with $V$ and ends with $V$. Immediately above it lies the $U$ base tail entry $2w_l+h-1$ from index $a=l$ of $-Z$.
- In the middle the $V$ entries are $k-2,k-4,\ldots,2-k$, and the $U$ entries are these values minus $1$. The $U$ base tail entry $2w_1-h-1$ from $a=0$ lies above the middle.
- At negative center $-2w_l$, the $U$ entries are $-2w_l+t,-2w_l+t-2,\ldots,-2w_l-t$. The $V$ entries lie in the successive gaps. The block starts with $U$ and ends with $U$. Immediately above it lies the $V$ base tail entry $h-2w_l$.

The positive centers occur for $l=m,\ldots,1$ in that order, and the negative centers for $l=1,\ldots,m$. Joining the intervals and intervening tail entries gives a list beginning with $U$ and alternating strictly between $U,V$. For any threshold $x$, the entries greater than $x$ form an initial segment, so the count from $U$ exceeds that from $V$ by $0$ or $1$. Lean implements the same count blockwise using the truncated arithmetic-progression formula. [Lean source · Counting proof](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=140#L126)

### L142 Data.abs_gridParam_le

If $i,j\le m$ at zero offset, all weight centers and base tail terms use indices at most $2m$. By L43 their absolute values are bounded by $2w_{2m}+t+2$, and those in the middle by $k$. The scale bounds make both at most $10w_{2m}$. Then $w_{2m}\le2b$ and rounding up give the bound $\lceil20b\rceil$. [Upper bound on integer weights](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l40-dataw_le_two_mul_b) · [Lean source · Bound the doubled parameters](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=144#L142)

### L146 Data.card_gridIndex_le

Both indices are at most $m$, so L70 bounds the rank by $r+1+2mt$. Since $n_m=k+m(t+1)=r+1+mt$, this rank is at most $2n_m$. [Lean source · Bound the node rank](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=147#L146)

### L149 The node index set is nonempty

By L70 its cardinality is at least $r>0$. Every node index type is therefore inhabited. [Lean source · Nonemptiness instance](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source#L149)

### L154 Data.paramsCorrespond_grid

Consider an edge from an old node to a new node, with ranks $n_0,n_1$, and let $q=n_1-n_0$ be the added block size. For a horizontal edge add a block at a positive center, negate both parameters, and set $\epsilon=-1$. For a vertical edge add a block at a negative center, retain the parameters, and set $\epsilon=1$. Write $W$ for the $w_{l+1}$ used in the edge weight and define

$$
\delta(n)=n-2\left\lfloor\frac{n+\mathbf1_{c=\mathrm{false}}}{2}\right\rfloor .
$$

If the old and new grid parameters are $P_0,P_1$, the new centered parameter is $F_1=\epsilon P_1+2W+\delta(n_0)$ and the old one is $F_0=-\epsilon P_0-2W-\delta(n_1)$. Each old index has a corresponding new index. For $Z$ both ranks are even and the common shift is the same, so $F_1=-F_0$. For $V$ the parity changes by L105. Substituting the common shift from L43 and the Boolean $c$ in the hypotheses gives $\epsilon(P_1-P_0)=\delta(n_1)-\delta(n_0)$ and hence $F_1=-F_0$ again.

On a horizontal edge every old entry is below the new positive center $2W$ by a scale gap. Negation and centering thus give $F_1>q$ and the signs at the old index match. On a vertical edge the base sign flips exactly for $a>o+j$. Those rows use $w_{a+1}$, which exceeds the new block weight $W=w_{o+j+1}$ by at least $h$, giving $F_1<-q$. The other base entries and old added blocks have $F_1>q$ and retain their signs. The matching sign times $F_1$ is therefore greater than $q$ in each case.

Only the added block is unmatched. Substituting L43 gives centered parameters at spacing $2$ from $-(q-1)$ to $q-1$, all with absolute value strictly smaller than $q$. The endpoint $\mathrm{HasGap}$ bounds follow from L121. L146 and the scale inequalities make them at least as strong as required for joint harmonic matching. This verifies the conditions for both the matched entries and the unmatched block. [Lean source · Endpoint gaps](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=161#L151) · [Lean source · Match the indices](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=165#L162)

[Lean source](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=165#L154)

### L167 Data.paramsCorrespond_first_arrow

Suppose $i+j<m$. Compare the nodes $A$ at offset $i+1$ with $j$ negative-center blocks and $B$ at offset $i$ with $j+1$ such blocks, both in the first row. Set $W=w_{i+1}$ and $q=t-z$. The extra block of $B$ is centered at $-2W$. Match the remaining negative-center blocks by center and the base rows by index. Negate both parameters and use the complementary weight $\delta_n=n-\mathrm{gridWeight}(\neg z,i,n)$.

Write $\Delta(n)=n-2\lfloor(n+z)/2\rfloor$. In the matching from $A$ to $B$, the centered parameters of $B$ and $A$ are respectively $-P_B-2W-\Delta(n_A)$ and $P_A+2W+\Delta(n_B)$. By L105 and the two common shifts, corresponding values are negatives of one another. Base row signs flip exactly for $a\le i$, when the centered value of $B$ is below $-q$. For every other matched pair the signs agree and this value is above $q$. The extra first block has centered absolute values at most $q-1$. This gives matching from $A$ to $B$. Exchanging the endpoints preserves the signed inequalities and puts the same unmatched block on the other side, so the reverse matching holds. The endpoint gaps come from L154 and are preserved by negation. [Lean source · Match the first diagonal arrows in both directions](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=176#L167)
