# Volume of the cyclic interlacing cone

### L14 permStep

Given a coordinate permutation $\sigma_j$ and a sign $\epsilon_j\in\{1,-1\}$ at each letter, define the linear map $L_\sigma$ by
$(L_\sigma\nu)_{b,j}=\epsilon_j(P_0\nu_{b,j+1}-\nu_{\sigma_j(b),j})$. The successor of a letter uses addition by one in its letter set. [Lean source · Entrywise description of the linear map](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=15#L12)

### L18 slab

For real numbers $D_j$ at the letters, the slab $\Sigma$ consists of nonnegative arrays $\beta$ with $D_j-1\le\sum_b\beta_{b,j}\le D_j$ for every $j$. [Lean source · A sum constraint at each letter](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=18#L17)

### L22 pieriCone

For adjacent coordinates $b,b+1$, if $\epsilon_j=1$ require $P_0\nu_{b+1,j+1}\le\nu_{b,j}$. If $\epsilon_j=-1$ require $\nu_{b+1,j}\le P_0\nu_{b,j+1}$. These are half the interlacing inequalities for adjacent letters. On the region where $L_1\nu$ is nonnegative, the sign conditions for $L_1$ give the other half. [Lean source · Interlacing constraints between adjacent coordinates](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=23#L20)

### L27 det_interlacing_indicator

Suppose $x,y$ are both weakly decreasing, and put $M_{bc}=\mathbf1_{y_c<x_b}$. If some $b>0$ has $x_b>y_0$, then row $0$ and row $b$ both consist of entries $1$, so the determinant is zero. For this $b$, the inequality $x_1\ge x_b>y_0$ violates interlacing. Otherwise only the first entry of the first column can be nonzero. If $x_0\le y_0$, that column is zero and the first strict comparison fails. If $x_0>y_0$, expansion along the first column gives the minor deleting the first row and column, with $x_0>y_0\ge x_1$ already known. Inducting on length gives

$$
\det M=\mathbf 1_{x_0>y_0\ge x_1>y_1\ge\cdots\ge x_{k-1}>y_{k-1}} .
$$

For the empty matrix the determinant is $1$, corresponding to the empty list of comparisons. [Lean source · Equal rows or induction along the first column](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=36#L25)

### L40 isBounded_inter_slab

All coordinates in the slab are nonnegative, so $\beta_{b,j}\le\sum_c\beta_{c,j}\le D_j$ for each coordinate. The finite product of the resulting intervals is bounded, hence so is its intersection with any set. [Lean source · Bounding a coordinate by its letter sum](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=42#L38)

### L47 volume_inter_slab_eq_signed_sum

Let the number of letters be $L$, with $P_0>1$ and $q=P_0^L$, and suppose $L_1^{-1}(\Omega)$ is the interlacing cone. Compose the permutations around the cycle to get $\tau$ and put $\Delta(\tau)=|\det(I-q^{-1}A_\tau)|$, with $A_\tau$ the corresponding permutation matrix. We compute the volume of $\Omega\cap\Sigma$. [Lean source · Hypotheses and the volume identity](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=50#L44)

**Jacobian.** The equation $L_\sigma\nu=0$ gives the cyclic equations $P_0\nu_{j+1}=A_{\sigma_j}\nu_j$. Taking the largest coordinate modulus and using $P_0>1$ gives $\nu=0$, so $L_\sigma$ is invertible. Eliminate the first $L-1$ letters around the cycle. The final equation has coefficient $P_0(I-q^{-1}A_\tau)$. Thus the absolute determinant is $P_0^{kL}\Delta(\tau)$, since the diagonal signs $\epsilon_j$ do not affect the absolute value. We can require $\beta_{b,j}>0$ in changes of variables, as the coordinate walls have measure zero. [Lean source · Invertibility, null walls, and determinant factorization](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=77#L51)

**The pointwise signed sum.** Fix $\nu$ and order the coordinates at each letter weakly decreasingly. If a reordering makes $L_1\nu$ strictly positive and in $\Omega$, its strict comparisons together with the weak interlacing comparisons give strict decrease at every letter. Such a reordering is unique. For each adjacent pair of letters form the matrix with entries $0$ or $1$ recording the permitted strict comparisons. Expanding the product of their determinants by permutations gives $\sum_\sigma\operatorname{sgn}(\tau)\mathbf1_{L_\sigma\nu>0}$. Reordering one letter gives a row sign and a column sign in neighboring matrices, which cancel. Applying the interlacing determinant formula to the sorted coordinates gives the indicator of existence of the unique reordering. With tied coordinates strict interlacing fails and both the indicator and determinant product vanish. Coordinate sums are invariant under reordering, and the sum of the coordinates of $L_\sigma\nu$ at a given letter is independent of $\sigma$. Thus both sides can be multiplied by the same slab indicator. [Determinant indicator for interlacing](/proof/notes?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean#l27-det_interlacing_indicator) · [Lean source · Sorting and multiplying the interlacing determinants](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=106#L78)

**Integration.** Integrate the pointwise identity and apply linear changes of variables term by term. On the left the $k!$ reorderings at each letter give $(k!)^L$ copies of $\operatorname{vol}(\Omega\cap\Sigma)/(P_0^{kL}\Delta(1))$. On the right, fix the cyclic product $\tau$. The first $L-1$ permutations are arbitrary and the last is uniquely determined, so each $\tau$ occurs $(k!)^{L-1}$ times. Cancelling the common factors yields

$$
\operatorname{vol}(\Omega\cap\Sigma)
=\frac{\Delta(1)}{k!}\left(\sum_{\tau\in S_k}\frac{\operatorname{sgn}(\tau)}{\Delta(\tau)}\right)
\operatorname{vol}(\Sigma).
$$

[Lean source · Integrating and regrouping by the cyclic product](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=87#L78)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=106#L47)

### L111 prod_mul_volume_inter_slab

The preceding ratio depends only on $q=P_0^L$ and $k$, so compute it with one letter and parameter $q$. Use positive sign and the slab with sum in $[0,1]$. Then $L_1$ is multiplication by $q-1$, and the region in the slab is given by $\beta_b\ge q\beta_{b+1}$. Set $\beta_k=0$ and $d_b=(q^{b+1}-1)/(q-1)$ and define

$$
(F\beta)_b=d_b(\beta_b-q\beta_{b+1}).
$$

The matrix $F$ is upper triangular with diagonal $d_b$. The identity $d_b-q d_{b-1}=1$ and the initial entry one show that it preserves the total sum. Interlacing makes the image nonnegative, so the region maps into the slab. Given a vector in the slab, solve from the last coordinate backwards to obtain the unique nonnegative $\beta$, which satisfies interlacing and has the same sum. This maps the region bijectively to the slab. The change of variables gives the volume of the region times $\det F=\prod_bd_b$ as the slab volume. The slab has positive volume since it contains the box $[0,1/(k+1)]^k$. Cancelling that volume gives $1/\prod_b d_b$ for the general ratio. [Lean source · The one-letter triangular map and its inverse](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=138#L108)
