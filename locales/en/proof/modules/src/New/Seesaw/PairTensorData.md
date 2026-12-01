# Integral branching pairings for interlacing weights and the two grids

Interlacing splits the columns of the larger weight into two sets. One set shortens each column by one on restriction to the smaller rank. The other keeps its columns, with the full-height contributions absorbed into a determinant twist. Composing the integral branching matrix with the dual-weight pairing writes the positive-definite period as a weighted class mean. [Integral branching matrix](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Integral pairing of dual weights](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean#l14-exists_dual_pairing_of_ishcparam)

The finite character of each successive lift comes from the ratio of determinants at its two endpoints. The principal congruence levels on the grids come from the product of the chosen-place and twist ideals. [Determinant character of a successive lift](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l111-dataalgformrep_iota) · [Grid moduli and reduction](/proof/notes?file=src%2FNew%2FExchange%2FGridModuli.lean#l137-datareducetotriangle)

At the terminal nodes, the two grids' arithmetic progressions interleave term by term and give interlacing. Comparing block centers also verifies the joint harmonic conditions on adjacent edges. [Interlacing at the terminal nodes](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l128-datagridparam_interlace) · [Parameter matching along an edge](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l154-dataparamscorrespond_grid)

### L22 exists_branching_pairing

Let the ranks be $m$ and $m+1$ with $m>0$. The larger Harish–Chandra parameter is $l'$ and its paired smaller parameter is $-l$. The signs under the block embedding give the all-positive pattern in the larger rank, so the smaller block and added line are positive definite. Interlacing compares $l'$ with $l$. At every place and threshold $x$, the number of entries in $l'$ exceeding the threshold minus the corresponding count for $l$ must lie between $0$ and $1$.

**Read the columns from interlacing.** Since $-l$ is a Harish–Chandra parameter, $l$ also corresponds to a weight $(\kappa_0,e_0)$. At one place, list $l'$ in decreasing order as $p_0,\ldots,p_m$ and $l$ as $q_0,\ldots,q_{m-1}$. If $q_i>p_i$, the count difference at threshold $p_i$ is negative. If $q_i<p_{i+1}$, at threshold $q_i$ it is at least $2$. Thus $p_i\ge q_i\ge p_{i+1}$. The ranks have opposite parameter parities, so both inequalities are strict. Set

$$
d_i=\left\lfloor\frac{q_i-p_{i+1}}2\right\rfloor,\qquad
q_i=p_{i+1}+2d_i+1.
$$

From $p_i-p_{i+1}=2(\kappa(i+1)+1)$ we get $0\le d_i\le\kappa(i+1)$. At height $h$, split the larger diagram's columns into counts $\kappa_b(h)=d_{h-1}$ and $\gamma(h)=\kappa(h)-\kappa_b(h)$. Comparing $q_{h-1}-q_h$ with $p_h-p_{h+1}$ gives $\kappa_0(h)=\kappa_b(h)+\gamma(h+1)$ for $0<h<m$. Comparing the lowest entries gives $e_0=e+d_{m-1}=e+\kappa_b(m)$. These are the conditions for the integral branching matrix at every place. [Lean source · Derive the column counts from interlacing and adjacent gaps](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=44#L33)

**Construct and bound the integral pairing.** Take an integral branching matrix $b:\Delta_\kappa\to\Delta_{\kappa_0}$ and an integral pairing matrix $A$ for opposite parameters, and set $B=Ab$. Under $\operatorname{diag}(g,u)$ the map $b$ intertwines the larger action with the smaller action times $\prod_\tau\det(u_\tau)^{N_\tau}$, where $N_\tau=e_\tau+\sum_{0<h\le m}\gamma_\tau(h)$. Invariance of $A$ cancels the smaller action and gives the transformation of the pairing by $B$. This holds over any characteristic-zero field, including after applying the placewise coefficient maps to the matrices. Since $\gamma\le\kappa$, we have $|N_\tau|\le |e_\tau|+\operatorname{boxes}(\kappa)$. [Lean source · The pairing and the bound on its exponent](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=52#L42)

To apply the branching norm bound, write $\lambda_\kappa(i)=\sum_{i<h\le m}\kappa(h)$ for the larger row length. The corresponding smaller row length is $\lambda_{\kappa_0}(i)=\sum_{i+1<h\le m}\kappa(h)+d_i-d_{m-1}$. Using $d_i\le\kappa(i+1)$ and $d_{m-1}\ge0$ gives $\lambda_{\kappa_0}(i)\le\lambda_\kappa(i)$. Summing over the rows and places bounds the smaller number of boxes by the larger one. If the latter is at most $M$, the Gram operator norm of the branching matrix is at most $(M^M)^3$. Duality expresses the pairing with $b(v)$ as a Gram pairing with a vector of the same norm. Cauchy–Schwarz gives

$$
|v'^{\mathsf T}Bv|\le (M^M)^3\|v'\|_{\kappa'}\|v\|_\kappa .
$$

[Lean source · Box counts and norms](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=58#L53)

**Express the period as a class mean.** Use duality to express the smaller scalar form by pairing its algebraic value with $\rho_0(x)v_l^+$. After right translation by the fixed archimedean element, the larger form still comes from a fixed linear functional applied to its algebraic value. Form the rank-one matrix from the larger functional and smaller vector and average over the smaller archimedean compact group. Multiplicity one makes the average a scalar multiple of $b$. Composing with $A$ gives finite integrand $\eta(h)^{\mathsf T}B\phi(\operatorname{diag}(h,u))$. Changing from the standard measure to the one giving level $K$ volume $1$ extracts $\operatorname{stdLevelIndex}(K)^{-1}$. This expresses the original period as a constant times the class mean divided by the level index. [Proof of the compact-group average](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l151-integral_algformcoeff_blockemb) · [Lean source · The period formula](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=50#L47)

[Lean source](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=58#L22)

## Spaces, levels, and arrows on the grids

### L68 Data.gridSpace

The Boolean grid label selects $V$ when false and $Z$ when true. At offset zero, $V$ uses $Y_j$ at $(0,j)$, and $Z$ at $(0,0)$ is $Y_0$ plus a positive standard line, reindexed to its grid signs. At the origin an increment in offset negates the previous space. Other nodes use the standard diagonal space of the specified signs. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=71#L65)

### L75 Data.gridKernel

Apply $\mathrm{kernelPair}$ to the zero-offset parameters and signs of node $(z,i,j)$ for its pair of type kernels. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=75#L73)

### L79 Data.GridForm

On the unitary group at node $(z,a,b)$ take the forms of type with doubled parameter the negative of the grid parameter. This is the true component of the node's kernel pair. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=79#L77)

### L83 Data.gridChar

Let $n$ be the current index set. The lift character at step $l+1$ has twist $\vartheta^{l+1}$ if $c$ is true and the trivial twist if $c$ is false. Multiply by the one-dimensional character $\upsilon$ to the powers $\lfloor|n|/2\rfloor$ and $\lceil|n|/2\rceil$, respectively. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=84#L81)

### L88 Data.gridTamePart

Take the tame factors of the character from L83 at the finite places. At chosen place $w$ the base factor is $\omega_w^{l+1}$, with a factor $\vartheta_w^{l+1}$ included when $c$ is true. The tame-part construction for the lift supplies the family. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=88#L86)

### L92 Data.triangleOrder

Take the triangle modulus of grid $z$ and the basis indices of node $(0,n)$. The number $\mathrm{triangleOrder}$ is the order of the general linear group with these indices over the residue ring of that modulus. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=92#L90)

### L96 Data.Node

A node is indexed by $(z,a,b)\in\{\mathrm{false},\mathrm{true}\}\times\mathbb N\times\mathbb N$, corresponding to $V_{a,b}$ or $Z_{b,a}$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=96#L94)

### L99 Data.NodeIndex

Read $\mathrm{GridIndex}$ from the three components of the node. This is the index type of its matrices and basis vectors. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=99#L98)

### L103 Data.nodeLevel

Write the grid modulus as $\mathfrak b Q$. Use the trivial subgroup at nodes of $V$ with first coordinate zero. At every other node, use the kernel of reduction from the general linear group over the grid modulus to that modulo $\mathfrak b$. Its matrices are congruent to the identity modulo $\mathfrak b$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=104#L101)

### L108 Data.levelIndex

Take the index of the subgroup in L103 inside the general linear group over the grid modulus and regard the result as a complex number. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source#L108)

### L112 Data.gridLevelForms

The node $(\mathrm{true},0,i)$ is $Z_{i,0}$. In its space of forms take the subspace fixed by the principal congruence level defined by $\mathrm{gridLevelGen}$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=113#L110)

### L115 Data.isConjKernelPair_gridKernel

When $i,j\le D.m$, the node parameters have the gap provided by the data. The node rank bound and scale hypotheses imply the threshold needed for the kernel conjugation criterion. This gives the conjugate kernel-pair condition. [Lean source · Verify the conjugate-kernel condition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=117#L115)

### L119 Data.gridChar_hasWeight

The lift character has the specified weight and tame part. Multiplying by the specified power of $\upsilon$ shifts the weight by that exponent and keeps the tame part from L88. The resulting weight is $\mathrm{gridWeight}$. [Lean source · Weight instance](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=120#L119)

### L125 Data.isEdgeFamily_grid

Suppose adjacent nodes differ by one step in the direction $d$, with terminal indices bounded by $D.m$. The grid parameter matching lemma gives the joint harmonic match. Applying $\mathrm{isEdgeFamily\_of\_paramsCorrespond}$ to the lift characters with arbitrary twists gives the arrow family. [Lean source · Construct the edge family](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=128#L122)

### L132 Data.gridSpace_diag

At $j=0$, the space $Z_{0,0}$ is $V_{0,0}$ plus a positive line by definition. For $j>0$ each node has the standard diagonal form of its signs. Adjoin the one-dimensional block of sign $(-1)^j$ to the Gram matrix of $V_{j,j}$ and reindex by $\mathrm{gridDiagEquiv}$. The result is the diagonal Gram matrix and integral frame of $Z_{j,j}$. [Lean source · Diagonal block identification](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=136#L130)

### L140 Data.gridSpace_subdiag

At $Z_{j+1,j}$ and $V_{j+1,j}$, the rank formula and oddness of $D.t$ give the same total rank. The negative-sign count also agrees, hence the positive counts agree. Match basis vectors separately by sign. The spaces are standard diagonal, so this reindexing identifies them. [Lean source · Match the standard diagonal spaces by sign](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=143#L138)

### L148 Data.pointDescent

For the edge from $(0,b+1)$ to $(0,b)$, use the positive-definite descent with the indicator of the standard inclusion modulo the triangle modulus. Multiply by the target-node general linear group order of L92. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=150#L145)

### L154 Data.iotaPlus

Start at $(0,D.m)$ and compose the descents of L148. For $b<D.m$, first descend to $b+1$ and then apply the descent $b+1\to b$. At $b=D.m$ use the identity, and at $b>D.m$ use zero. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=155#L152)

### L161 Data.descentMove

Given a matrix $y$ modulo the grid modulus, descend from $(a,b+1)$ to $(a,b)$ using the point indicator at $y$ as finite datum. Use the archimedean polynomial and character of that vertical edge. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=163#L159)

### L167 Data.liftMove

Given a matrix $y$ modulo the grid modulus, lift from $(a,b)$ to $(a+1,b)$ using the point indicator at $y$ as finite datum. Use the archimedean polynomial and character of that horizontal edge. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=169#L165)

### L173 Data.gridChar_det

Let $k\in K_0$. The weight and tame part from L119 imply that the finite determinant character depends on the determinant modulo the modulus once its local factors outside the modulus are trivial. The support of the grid modulus consists of the chosen places and twist places $Q$. Outside them the base character and twist both have trivial tame part. Thus applying L88 to $\det(k\bmod\mathfrak m)$ gives the value of the original lift character at $\det k$. [Lean source · Compute the character on an integral determinant](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=177#L171)

### L181 Data.levelIndex_eq_untwisted

If $z$ is true or $a\ne0$, the level in L103 is the kernel of reduction modulo $\mathfrak b$. This reduction is surjective, since any invertible matrix modulo $\mathfrak b$ lifts to $K_0$ and then reduces modulo $\mathfrak bQ$ to a preimage. The kernel index is the order of the general linear group modulo $\mathfrak b$. This is the untwisted grid modulus, giving independence of $\vartheta$. [Lean source · Compute the index by surjective reduction](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=184#L179)

## Local lattices and finite data

### L188 Data.absNorm_piGBar

By $\mathrm{span\_piGBar}$, the ideal $(\bar\pi_G)$ is the product of primes at the chosen places. Its norm is the product of their residue-field cardinalities. Combining the cardinalities over $g_0,g_1$ gives $(g_0g_1)^f$. [Lean source · Norm of the chosen ideal](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source#L188)

[Lean source](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=189#L188)

### L191 Data.v_chosenIdele

The chosen finite idèle generates $(\bar\pi_G)$ locally. Its local multiplicative valuation agrees with that of $\bar\pi_G$, namely $\exp(-\operatorname{ord}_w(\bar\pi_G))$. [Lean source · Compare the local valuations](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=193#L191)

### L195 Data.valuation_shift_const_eq_ideleA_norm

Write $\mathfrak D$ for the different, $\varpi$ for its generator, and $g=g_0g_1$. The grading constant is $c=-(j_{\mathrm{Weil}}g\varpi)^{-1}$. Self-duality of the local Weil datum gives $v_w(j_{\mathrm{Weil}}\alpha\bar\alpha)=\exp(\operatorname{ord}_w\mathfrak D)$. Since $v_w(\varpi)=\exp(-\operatorname{ord}_w\mathfrak D)$, the product of the valuations is $1$. Hence $v_w(\alpha\bar\alpha)=v_w(j_{\mathrm{Weil}}\varpi)^{-1}$.

The idèle $\mathrm{ideleA}$ is $\alpha$ divided by the conjugate of the chosen idèle. Using L191 and $\bar\pi_G\pi_G=g$, the local valuation of its product with its conjugate is $v_w(\alpha\bar\alpha)/v_w(g)=v_w(c)$. [Lean source · Compare the idèle norm with the grading constant](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=202#L195)

### L204 Data.spansLattice_gradingY

The grading of $Y_k$ uses indices $\mathrm{indexEquivY}$, and its graded Gram matrix is the one defining that space. The actual finite frame is the graded lattice basis built from $\mathrm{ideleA}$, the principal idèle of $\pi$, and $\mathrm{latticeScale}(k)$, followed on the right by an integral invertible matrix. This matrix and its integral inverse preserve the lattice, so both frames span the same lattice. [Construction of the space's frame](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l80-dataexists_spacey) · [Lean source · The frames span the same lattice](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=205#L204)

### L207 Data.chosenLevel_inf_trivialOn_le

Take an element in both $\mathrm{chosenLevel}$ and the subgroup trivial at $Q$. The first condition gives identity reduction at the chosen places in $\mathrm{levelPlaces}$. The second already gives identity components at the twist places and hence identity reduction. Together these give membership in the joint principal congruence level. [Lean source · Combine the chosen and twist components](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=209#L207)

### L215 Data.reducedVacuum

For every $0\le i\le\varrho$, take the two adjacent vacuum data prescribed by translation parameter $t$. Apply $\mathrm{pairTranslates}$ at the finite places dividing $\pi$ to form the paired datum. Take the pure tensor of the resulting $\varrho+1$ factors in order. [Definition of the paired translations](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l264-datapairtranslates) · [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=216#L213)
