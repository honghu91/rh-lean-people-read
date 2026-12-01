# Lowest K-type weights at the grid origin

### L13 Data.exists_isSteep

Fix a grid choice $z\in\{0,1\}$ and an infinite place $\tau$. Use the grid numbering to order the $N=r+z$ coordinates at the origin. The first $k-1$ coordinates correspond to $\mathrm{InitIndex}(0)$, and the remaining $m+z=2\varrho+2+z$ coordinates follow the original numbering. This numbering is independent of $\tau$. The signs are all positive in the first block and alternate from $+1$ in the last block.

Write $l_a=2\mathrm{rowParameter}(\tau,a)+z$ for twice the Harish–Chandra parameter and $\Lambda_a$ for the lowest $K$-type weight. By its root-counting formula, $L_a=l_a-2\Lambda_a$ is the sum over the other coordinates of signed terms $\pm1$. Hence $|L_a|\le N$. In the first block, $l_a$ decreases strictly as the index increases, and all signs are positive. Thus same-sign coordinates with $b<a$ each contribute $-1$, while those with $a<b<k-1$ each contribute $1$. The alternating signs in the last block sum to $z$ because $m$ is even. It follows that

$$
L_a=k-2-2a+z=l_a \quad (a<k-1),
$$

The last equality uses evenness of $k$. Thus $\Lambda_a=0$ throughout the first block. [Root count for the lowest K-type weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l123-two_mul_lowestktype) · [Lean source · Grid indexing and the exact first-block correction](/?file=src%2FNew%2FExchange%2FSteepParameters.lean&view=source&end=27#L13)

In the last block let $j=a+2-k\ge1$. Then $\Lambda_a=h_2-w_j(\tau)+(z-L_a)/2$. Consecutive $w_j$ differ by at least $h$, whereas two correction terms differ by at most $N$. The rank bound gives strict decrease of $\Lambda_a$. Set $B=w_0(\tau)$. The bounds $w_1\ge B+h$, $h=2h_2$, and the bound on the rank give $\Lambda_a\le -B$. From $j\le h$, $w_h\le2B$, and $|L_a|\le N$, we obtain $\Lambda_a\ge-3B$. These bounds, monotonicity, signs, and the zero weights of the first block are all the conditions of $\mathrm{IsSteep}$. [Gap between weights](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l108-dataw_add_gap_le) · [Lean source · Verify the bounds and monotonicity](/?file=src%2FNew%2FExchange%2FSteepParameters.lean&view=source&end=29#L19)

[Lean source](/?file=src%2FNew%2FExchange%2FSteepParameters.lean&view=source&end=29#L13)
