# Finite data on the two grids, square exchange, and the terminal period

Each path edge carries point data specified by a residual matrix. We track their transformation under the finite groups and their support. After exchanging a square, the new data are still a controlled sum of point evaluations. At the terminal positive-definite nodes, a branching matrix computes the period. [Move the descent along the whole row](/proof/notes?file=src%2FNew%2FExchange%2FRowLadder.lean#l40-datadescent_past_gridpathmap)

### L21 Data.EdgeTuple

For each ordered node pair $e=(p,q)$, choose a residue-ring matrix $S_e$ with columns indexed by the basis of $p$ and rows by that of $q$. This family of matrices supplies the point data along the paths. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=22#L19)

### L26 Data.GridDatum

A grid datum is a complex-linear functional on complex-valued functions of these matrix families. Point evaluations and finite linear combinations of them are examples. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=26#L24)

### L30 Data.IsMuEdge

The edges carrying a twist are selected by grid and by the change in the first coordinate. In $Z$ the first coordinate changes. In $V$ it stays fixed. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=30#L28)

### L34 Data.edgeChar

If the first coordinate stays fixed, let $l$ be the second coordinate of the starting node plus one. Otherwise take the first coordinate plus one. Start with residual character $\omega^l$ and multiply by $\vartheta^l$ on a twisted edge. Combining the characters at the individual places gives a multiplicative character on the ring of the grid modulus. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=35#L32)

### L39 Data.IsAdmissibleFamily

Choose an invertible residue-ring matrix $g_p$ at each node. The matrices at $(0,m)$ in the two grids must lie in their respective levels. At the diagonal nodes $(a,a)$, the matrix for $Z$ extends the matrix for $V$ by the identity on the extra dimension. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=41#L37)

### L44 Data.tupleAction

After changing bases at the ends of edge $e=(p,q)$, its matrix becomes $g_q^{-1}S_e g_p$. Applying this to each edge gives the new family. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=44#L43)

### L48 Data.edgeCharProd

For an edge set $w$, evaluate the character of each edge on the determinant ratio $\det(g_q)/\det(g_p)$ and multiply the values to obtain the total character. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=49#L46)

### L53 Data.tupleBound

Write $R$ for the residue ring of the grid and let $B=|R|^{(2n_m)^2}$. Each node in the grid bounds has rank at most $2n_m$, so $B$ bounds the number of matrices that can be placed on any edge. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=53#L51)

### L57 Data.LeftInvOnMuEdges

For a given edge set impose left invertibility on the matrices on edges carrying a twist. This allows the complementary-block result for the partner kernel. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=58#L55)

### L62 Data.IsShortSum

A short sum of order $n$ is a linear combination of at most $B^n$ point evaluations. Each nonzero coefficient is a root of unity, and the matrices on the specified twisted edges in its tuple have left inverses. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=64#L60)

### L68 Data.GridDatum.bind

Replace each original matrix family $S$ by new families $t(S,x)$ with finite index $x$ and weight $\kappa(S,x)$. For a test function $f$, apply the old functional $\Lambda$ to the function of the original family given by $\sum_x\kappa(S,x)f(t(S,x))$. This defines the new functional. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=69#L66)

### L73 Data.IsTidy

The data must meet the short-sum condition and be equivariant. For an admissible node family $g$, pulling back a test function along $S_e\mapsto g_q^{-1}S_e g_p$ multiplies its functional value by the character product in L48. [Lean source · Structure](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=76#L71)

### L80 Data.IsLevelTidy

Require the same short-sum condition, with equivariance for node families satisfying the level conditions at $(0,i)$ in both grids. Pullback along each such family multiplies the functional by the edge character product. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=81#L78)

### L84 Data.verticalEdge

A vertical edge joins $(a,b)$ and $(a,b+1)$ on the same grid. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=84#L83)

### L88 Data.rowEdge

A horizontal edge joins $(a,b)$ and $(a+1,b)$ on the same grid. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=88#L86)

### L91 Data.legEdges

Take the consecutive vertical edges at first coordinate zero between levels $b$ and $m$. The descent chain traverses them in reverse. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=91#L90)

### L95 Data.gridPath

The edge set from $(0,m)$ to $(a,b)$ uses the vertical edges in the first column between $b$ and $m$, followed by the $a$ horizontal edges from $(0,b)$ to $(a,b)$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=95#L93)

### L99 Data.path

The stage-$n$ edge set is the union of the L95 paths to $(n,n)$ in the two grids $V,Z$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=99#L97)

### L104 Data.legDescents

Start at $(0,m)$. At $b=m$ use the identity. For $b<m$, first descend to $(0,b+1)$ and then descend once more using the data of the vertical edge. For $b>m$ use the zero map. [Lean source · Recursive definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=106#L102)

### L113 Data.gridPathMap

Use L104 to descend to $(0,b)$. Then lift using the data of the first $a$ horizontal edges on row $b$ in order. This is a linear map from $(0,m)$ to $(a,b)$. [Lean source · Recursive definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=114#L111)

### L118 Data.diagonalPeriodForm

At a diagonal node, $Z_{j,j}$ is the direct sum of $V_{j,j}$ and a signed line. Via this identification send $x\in U(V_{j,j})$ to $x\oplus u^j$, where $u$ is the finite scalar reversing the datum. The bilinear period of $f,F$ is the quotient integral $\int f(x)F((x\oplus u^j)g)\,dx$. The conjugate type kernels and the height bound for the direct sum ensure the pairing is defined. [The diagonal direct sum](/proof/notes?file=src%2FNew%2FSeesaw%2FPairTensorData.lean#l132-datagridspace_diag) · [Lean source · Period pairing](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=121#L116)

### L125 Data.gridPeriod

For the two starting forms at a given twist, multiply the form for $V$ by the level index at its node. Use a common matrix family $S$ along the two paths to $(j,j)$ and pair by the period in L118. Apply $\Lambda_\vartheta$ to this function of $S$ to get the stage-$j$ period. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=127#L123)

### L129 Data.edgeCharProd_mul

Node matrix families multiply pointwise, so the determinant ratios multiply edgewise. Each edge character is multiplicative. Rearranging the edge products proves multiplicativity of the total character. [Lean source · Multiplicativity](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=130#L129)

### L134 Data.legDescents_congr

Induct on the length of the descent. The identity and zero cases are independent of the data. Otherwise the current edge matrices agree, and the recursively constructed maps agree by induction, so the composites agree. [Lean source · Induction over the descent edges](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=135#L134)

### L137 Data.gridPathMap_congr

If two families agree on all edges in the L95 path, L134 identifies the first-column descents. Induct on the number of horizontal lifts. At each step the data on the last edge agree, so the path maps agree. [Lean source · Dependence on the path edges](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=138#L137)

### L143 Data.IsShortSum.bind

Write $\Lambda$ as a sum of at most $B^n$ point evaluations and apply L68. Each new index consists of an old index and a replacement index, giving at most $B^nB^k$ terms. In a nonzero term the old and replacement coefficients are roots of unity, hence so is their product. The replacement hypotheses preserve the required left inverses, giving order at most $n+k$. [Lean source · Combine the two finite sums](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=147#L140)

### L149 Data.card_matrix_le_tupleBound

There are $|R|^{uv}$ residue matrices of size $u\times v$. The two endpoints are within the grid bounds, so $u,v\le2n_m$. This bounds the number by $B$ from L53. [Node rank bound](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l146-datacard_gridindex_le) · [Lean source · Count the matrices](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=152#L149)

### L156 Data.EndIndex

Fix a grid and the last row $b=m$. Use the basis indices of $(a,m)$ as the $a$th index set of the terminal lift chain. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=156#L154)

### L161 Data.endWeightData

Let $N_j$ denote the rank at $(j,m)$, increasing in steps of $t+z$. Above $N_0$ prescribe columns only at the ranks $N_j$, with count $h-t-z$. At the first node the negated grid parameters have gaps. The positive matching sign on the first edge bounds the chosen base exponent $\mathrm{gridWeight}(z,0,N_1)$ above by half the first-node parameter plus half the rank at each entry, with the rounding in Lean. Recover the columns below $N_0$ from consecutive first-node parameter differences. Use columns at height $N_0$ to adjust the base exponent to the actual first-node exponent $e_0$. The prescribed columns above $N_0$ are unchanged. [Recover the diagram from the parameters](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l98-exists_ishcparam_of_le) · [Lean source · Construct the first-node weight](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=170#L158)

There are no columns of intermediate height between successive ranks, giving the rank condition for a lift. The target exponent is $\mathrm{gridWeight}(z,j,N_j)$. For $j\ge1$, the rank increment and the gap between consecutive weights $w_j$ give the difference between the source exponent and the edge exponent as $h-t-z=\kappa(N_j)$. This is the required exponent relation. Apply edge matching and the positive-definite lift-weight criterion inductively. For $j\le m$ the negated grid parameters are therefore the Harish–Chandra parameters determined by these columns and $e_j$. [Parameter criterion for a positive-definite lift](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l39-ishcparamparamscorrespond_iff) · [Lean source · Induct along the nodes](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=174#L171)

[Lean source](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=174#L161)

### L178 Data.endDetExp

Take the family of determinant exponents $e_j$ from L161. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=178#L176)

### L182 Data.endLevel

In the finite integral group take the inverse image of the residual node level under reduction modulo the grid modulus. The kernel is compact and open, and its finite union of cosets is the required node level. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=183#L180)

### L185 Data.endLevel_le_principalLevel

By definition of the node level, forgetting the twist part sends a residual node matrix to the identity. Composing with reduction of the finite integral group shows that the matrix reduces to the identity modulo $\mathrm{gridLevelGen}$. Thus the terminal level is contained in this principal congruence level. [Lean source · Factor the reduction homomorphism](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=188#L185)

### L192 Data.endKernel

For consecutive terminal nodes, use the lift weight in L161, the corresponding grid characters and levels, and jet scale $\mathrm{per}$ to construct the theta kernel. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=193#L190)

### L195 Data.boxes_endWeightData_le

The ranks satisfy the bound used in L149. By L161 the negated grid parameters are the doubled Harish–Chandra parameters of the corresponding weights and have absolute value at most $\lceil20b\rceil$. Bound the number of boxes by summing the local parameter bounds times rank over the places. The smallest parameter gives the same absolute-value bound for the determinant exponent. Substituting the rank and scale inequalities bounds the number of boxes by $b_1r^4$. [Bound the number of boxes of a weight](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l92-boxes_le_of_ishcparam) · [Lean source · Substitute the parameter and rank bounds](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=200#L195)

### L204 Data.endBranching

At $(m,m)$ both grids are positive definite, and $Z$ has one more dimension than $V$. The terminal parameters interlace and L161 supplies their weights. The integral branching-pairing theorem gives an integer pairing matrix for those weights. [Integral branching pairing](/proof/notes?file=src%2FNew%2FSeesaw%2FPairTensorData.lean#l22-exists_branching_pairing) · [Lean source · Choose the pairing matrix](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=206#L202)

### L209 Data.endPairing

Regard the integral branching matrix $B$ as complex. The bilinear pairing of column vectors is $(v',v)\mapsto (v')^{\mathsf T}Bv$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=209#L208)

### L211 Data.endBlockPoint

Extend the group element $h$ at the last node of $V$ to the last node of $Z$, using scalar $u^m$ on the extra line and reindexing by the diagonal identification. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=211#L211)

### L213 Data.isStd_gridSpace

The signs along the last row are all positive. The node $(0,m)$ of $V$ is already the standard space $Y_m$, and the other nodes are standard diagonal spaces with all positive signs. This gives the standard-space instance for each node. [Lean source · Check the branches](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=215#L213)

### L219 Data.endToAlgForm

Identify the type-kernel forms at $(0,m)$ with smooth algebraic forms on the standard positive-definite space. Use the weight and exponent supplied by L161 at $j=0$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=219#L217)

### L222 Data.FixedByEndLevels

On each grid, require that the form at $(0,m)$ correspond to an algebraic form fixed by the terminal level at that node. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=223#L221)

### L227 Data.endDatum

On the edge of the last row from node $j$ to node $j+1$, pair the indicator of its residual matrix with the vacuum vector to obtain a datum. Multiply by the vacuum scale $\kappa_0^{N_jN_{j+1}}$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=228#L225)

### L230 Data.endChain

Convert the starting form to an algebraic form. Successive lifts using the kernels in L192 and point data in L227 give the form at node $j$ on the last row. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=230#L230)

### L234 Data.endPeriod

Fix the matrix family and take the final algebraic lifts of both grids. Evaluate at $h$ on the $V$ side and at the block embedding of L211 on the $Z$ side. Pair by L209 and integrate over the classes at the terminal level of $V$. Applying $\Lambda$ to the resulting function of the matrix family gives the terminal period. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=235#L232)

### L242 Data.IsTidy.exists_square_move

Let the old edges be $(p,v),(Q,U)$ and the new edges $(U,R),(v,r)$, and let $w$ be the additional edges kept fixed. Assume a finite-ring square relation for the old and new paths. The character $\chi$ is the inverse of the product of the two old edge characters, and opposite edges have the same characters. Admissible node changes respect the block inclusions and allow simultaneous changes at $p$ and the first block of $Q$. The left-inverse condition ensures that an old block is eligible for the partner-kernel identity.

For an original family $S$, write the column blocks of $S_{Q,U}$ as $(C_1,C_2)$ using the prescribed split, and set $y=(S_{p,v};C_1)$. For new matrices $A,B$, split $A$ into row blocks $(A_1;A_2)$ and set $x=(B,A_1)$. The new family $t(S,A,B)$ retains $S$ along $w$ and uses $A,B$ on the new edges. Define the new functional by

$$
\Phi(f)=\Lambda\left(S\mapsto
\sum_{A,B}\delta_\chi(x,y)\,
\psi(\operatorname{tr}(A_2C_2))\, f(t(S,A,B))\right).
$$

Here $\delta_\chi$ is the finite-ring partner kernel. It relates the old stacked blocks to the new adjoining blocks. [Finite-ring partner kernel](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l171-exists_partner_kernel) · [Lean source · Construct the new functional](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=261#L242)

**Equivariance and the short-sum bound.** For an admissible node family, choose a further invertible matrix $k$ at the old endpoint $p$ and embed it in the first block of $Q$. The old stacked matrix is right-multiplied by $k$ and transformed on the left by the block diagonal matrix at $v,U$. The partner kernel's equivariance gives the determinant characters. Reindex the new matrices $A,B$ by the invertible basis changes. The endpoint inverse factors cancel in the trace of the Fourier character. Original equivariance and equality of the opposite-edge characters yield the total character of the new edges. Taking $k=1$ gives equivariance of $\Phi$. [Lean source · Change bases and cancel trace and character factors](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=275#L262)

Weight the partner kernel by an orbit-representative function $d(y)$ so that each nonzero weighted coefficient is a root of unity. Averaging the kernel with $d(yk)$ over the auxiliary $k$ recovers the original kernel. Apply the transformation identity at the identity node family and take that average to see that the functional weighted by $d$ still equals $\Phi$. Each new matrix has at most $B$ choices, so L143 bounds the order by $n+2$. If a new edge is twisted, its corresponding old block has a left inverse, and the partner kernel passes this condition to the complementary new block. Edges kept fixed use the old matrices. The Fourier character also takes values in roots of unity, verifying the short-sum condition. [Lean source · Orbit averaging, counting, and complementary left inverses](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=286#L276)

**Compare the paths.** For every $S$ with nonzero old coefficient, at least one row block of $y$ has a left inverse. The partner-kernel identity expresses $M(y)$ as $C$ times a kernel-weighted sum over $x$. Sum over the additional Fourier matrix on the old path. Combine it with the column blocks of $x$ to recover $A,B$, making the phase $\psi(\operatorname{tr}(A_2C_2))$. The outer test depends only on $w$, so replace the old $S$ by $t(S,A,B)$, which agrees along $w$. Rearranging the finite sums expresses the old path as $C$ times the new path evaluated by the new functional. [Lean source · Apply the square relation and reorder finite sums](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=293#L287)

[Lean source](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=293#L242)
