# Descent along the first columns, level averaging, and the terminal period

Descend along the first column of each grid to the origin. Pull the point data back along reduction to a common residue ring and sum over cosets of the node levels. The square exchange law moves the resulting period to the last row, where it can be computed by algebraic class sums on positive-definite spaces. [Definitions of the grid period and terminal period](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l234-dataendperiod)

### L15 Reduction reflects invertibility

Reduce from the grid modulus $M^{b_1}Q$ to the modulus $MQ$ of the triangle for $V$. A representative of a unit modulo the latter is a unit at the primes supporting $M$ and $Q$. With $b_1>0$, a unit modulo $M$ is still a unit modulo $M^{b_1}$. Together with the condition at $Q$, this makes the original residue class a unit. [Lean source · The unit criterion modulo a power](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=18#L15)

### L22 Data.triangleOrder_eq_mul_levelIndex

Let $N$ be the rank of the first-column node. Reduction is surjective on residue rings, so all fibers of matrix reduction have the same cardinality. By L15 applied to determinants, a matrix is invertible exactly when its reduction is. Thus the average of the indicator of invertibility agrees over the two rings. The ratio of general linear group orders is the ratio of ring cardinalities raised to the power $N^2$. On the first column of $V$, the residual node level is the trivial subgroup of the matrix unit group, so the level index is the order of the general linear group over the grid ring. The common twist ideal $Q$ cancels from the ratio of ring cardinalities. This gives a constant $C$ independent of the twist. [Lean source · Compare finite averages along a surjection](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=30#L20)

### L35 Data.diagonalPeriodForm_formRep

In the diagonal period, right-translate the form on the smaller space by $u$ and the form on the larger space by $u\oplus1$. The finite action of $u$ commutes with the real action of $g$, so both translations in the integrand are effected by the same change of variables $x\mapsto xu$. Automorphy makes the integrand well defined on the rational quotient, and its measure is right invariant. The period is therefore unchanged. [Lean source · Compare the integrands and change variables](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=42#L32)

### L47 Data.exists_restrict_bordered

Fix a real point $g$ and a form $\phi$ on the larger space. The smaller-space entry is conjugated, so $y\mapsto P(\bar y,\phi)$ is a conjugate-linear period functional. On the finite-dimensional subspace fixed by the chosen smaller-space level, represent the functional by a vector $r\phi$ via the Petersson inner product. Taking the adjoint gives a map $r$ linear in $\phi$.

Given a form $y$ fixed at the twisted level, average it over the chosen compact level to project onto that finite-dimensional subspace. As $r\phi$ is fixed, replacing $y$ by its average preserves that inner product. To prove the same for the period, fix an element $u$ of the chosen level. Lift the inverse of its reduction modulo the untwisted grid modulus to an element $v$ supported away from $Q$. Then $uv$ lies at the principal grid level, while $v$ belongs to the chosen level. Since $v$ is trivial at the twist places, it fixes $y$. The block element $uv\oplus1$ fixes $\phi$. By L35, simultaneous translation preserves the period. Thus translating $y$ by $u$ leaves the period fixed, and averaging gives

$$
\langle y,r\phi\rangle=P(\bar y,\phi).
$$

[Lean source · Adjoint construction, compact averaging, and lifting the local inverse](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=70#L44)

### L79 Data.formRep_legDescents_tupleAction

Assume the node basis changes are the identity at both starting nodes $(0,m)$. Induct down to $b$. At $b=m$, descent and the prescribed translation are the identity. Above $m$ the descent is zero. In a descent step, take an integral lift of the preceding node's residual matrix. The Weil transformation formula for point data converts the basis changes at the ends of the edge into translations of the forms and a determinant character ratio. The induction hypothesis supplies the character product along the shorter path. Multiplication by the new edge factor gives the character along the path from $m$ to $b$. Thus translating the descent of the changed data by an integral lift of the bottom matrix gives the original descent multiplied by that character. [Lean source · Move finite translations through the descent one edge at a time](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=92#L75)

### L97 Data.diagonalPeriodForm_tupleAction

At the origin, the basis change for $Z$ extends that for $V$ by an identity block. Lift the basis change for $V$ integrally and extend it by the same block for $Z$. By L35, the two translations can be inserted simultaneously in the period. Apply L79 to each grid to obtain the product of edge characters along its first column. The two edge sets are disjoint, so multiplying gives the full character along $\mathrm{path}(0)$. [Lean source · Multiply the character factors after simultaneous translation](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=106#L94)

### L110 Data.gridPeriod_eq_endPeriod

At stage $m$ the path has no vertical part, and both grids lift along the last row. Fix one grid. Starting from the equivalence of its initial form spaces, use the algebraic comparison for positive-definite theta kernels at each edge to replace the lifts in the type spaces by lifts of algebraic forms on the standard spaces. Level normalization contributes a ratio of consecutive level indices, and rescaling the vacuum contributes factors independent of the twist. Multiplying through step $j$ telescopes to a fixed factor times the level index at the $j$th node divided by that at the initial node.

Pair the resulting forms at the two final nodes. Integral branching converts the Petersson-type period to an algebraic class integral. The initial level index of $V$ cancels its matching factor already present in $\mathrm{gridPeriod}$. The other terminal indices and the indices on the $Z$ side are independent of the twist. Combine the residual factors into a scalar $\beta$ depending only on the fixed data and the real point. Linearity in $\Lambda$ gives $\mathrm{gridPeriod}=\beta\,\mathrm{endPeriod}$. [Compare the theta kernels along the lift chain](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l58-exists_lift_ofalgform_eq_smul) · [Lean source · Inductively replace the lifts and use the branching pairing](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=134#L108)

### L138 Data.endPeriod_mem

Suppose both initial forms are fixed at their respective levels, and each node has a vector condition $S$. The initial vectors satisfy $S$, and each kernel step preserves $S$. At the two final nodes assume the pairing of any vectors satisfying the conditions, multiplied by the common factor $M$, has norm at most $R$ after applying $\sigma$.

First justify expanding the integrals into class sums. Choose a level element at each node of the last row. The translations at the final nodes must agree on the extra block. Reduction gives an admissible family of node basis changes. Along each edge the point data gain a character factor, which cancels with the equivariance factor of $\Lambda$. The terminal pairing is therefore invariant under the required level translations. Integral branching gives rational invariance of the final integrand, and smoothness gives open stabilizers. With trivial class stabilizers at these levels, expand the two lift chains and the final class integral as sums over class representatives. [Lean source · Cancel the edge characters using equivariance](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=168#L145) · [Lean source · Verify the conditions for the terminal class integral](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=193#L185)

Write $\Lambda$ as a short sum of $N$ terms with $N\le B^n$. Each nonzero coefficient is a root of unity and has norm one under $\sigma$. Each kernel matrix sends vectors satisfying $S$ to vectors satisfying the next condition, so each terminal pairing obeys the bound $R$. Expanding a chain uses one class sum for every source node level, and expanding the terminal integral uses one additional class sum at level $m$ of $V$. Hence the period is a sum of controlled terms, in number

$$
N\prod_z\prod_{j<m+\mathbf1_{z=V}}
\#\mathrm{StdClasses}(J_{z,j}).
$$

[Lean source · Expand and count the terms at each level](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=184#L169)

[Lean source](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=193#L138)

### L199 Data.exists_isLevelTidy_iotaPlus_eq

Induct downward on $b$. At $b=m$ there are no descent edges. Use evaluation at the zero matrix family, a short sum of order zero. Decreasing $b$ by one adds a vertical edge to each grid. On an added edge, sum point evaluations over residual matrices reducing to the standard inclusion in the corresponding triangle ring. There are at most $B$ choices per edge, each with coefficient $1$. On a twisted edge, multiply such a matrix on the left by the transpose of the standard inclusion. The product reduces to the identity, so L15 makes it invertible over the original ring. Composing its inverse with the transpose gives a left inverse of the original matrix.

The local level matrices reduce to the identity over the triangle ring, and the edge characters are trivial on their determinants. Thus a local basis change preserves the new indicator condition. Reindex the candidate matrices by the invertible basis changes and apply the old equivariance to preserve the short-data condition for the levels. Each of the two added edges costs one in the order, giving $2(m-b)$ in total.

The point datum for a triangle descent, pulled back by reduction, is the sum of the grid point data satisfying the indicator condition times the order of the triangle level group. Substitute this identity in the two bilinear pairings and use the induction hypothesis. The pairing of the first-column descents is the product of the level group orders times the new functional. [Lean source · Downward induction, left inverses, and the transformation law](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=228#L195) · [Lean source · Pull back and sum the descent data](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=237#L229)

[Lean source](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=237#L199)

### L242 Data.exists_isTidy_diagonalPeriodForm_eq

Start with the functional $\Phi$ for the levels at $b=0$ from L199. At each first-column node $i<m$ of each grid, choose representatives for the residual group modulo the node level. At $(0,0)$ use the identity-block extension of the $V$ representative on the $Z$ side. Set the remaining nodes to the identity and call the resulting tuple $t(x)$. For a test function, move the matrix tuple by $t(x)^{-1}$, evaluate with the corresponding test data, and weight by the edge character of $t(x)$. Summing over all choices defines $\Lambda$.

An admissible tuple $g$ permutes the coset indices from $x$ to $y$. The factors by which $g\,t(x)$ and $t(y)$ differ lie in the node levels. At the paired origin this follows from the trivial node level on the $V$ side and the compatible block extension on the $Z$ side. Use level equivariance of $\Phi$ to remove these factors and multiplicativity of the total character to get full equivariance of $\Lambda$. There are at most $B$ choices per coset index and $2m$ nodes, increasing the original order $2m$ by at most $2m$. Invertible basis changes preserve left invertibility, and products of roots of unity are roots of unity. This makes $\Lambda$ short data of order $4m$. [Lean source · Coset averaging, characters, and the order bound](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=266#L239)

In the period, L97 supplies the character of $t(x)^{-1}$, which cancels the character weight in the average. The sum therefore contributes the product of the numbers of cosets. By L22, the ratio of the triangle group order for $V$ to the grid level index is independent of the twist. The triangle group order for $Z$ is its untwisted level index. Substituting these relations into the products from the two first columns cancels the coset counts and the starting level index in $\mathrm{gridPeriod}$. The remaining common factor $C$ gives the period identity at the origin. [Lean source · Cancel the period characters and simplify the level indices](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=272#L267)

[Lean source](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=272#L242)
