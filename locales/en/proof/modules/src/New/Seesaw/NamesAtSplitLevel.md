# Finite Fourier expansion and paired lifts at a split level

## From local integers to residue matrices

### L25 IsSplitLevel

For a prime $N$, a split level specifies a finite set of places $P$. The set $P$ is disjoint from its conjugate. For each $w\in P$ the residue field has cardinality $N$ and the additive valuation of $N$ at $w$ is $1$. The finite places whose prime ideals contain $N$ are exactly $P\cup\bar P$. [Lean source · The four split-level conditions](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=29#L23)

### L33 residueOverN

For a residue family $y\in(\mathbb Z/N)^P$, choose its least nonnegative representative $\widetilde y_w$ at $w\in P$ and set the component at $w$ of the finite adele to $\widetilde y_w/N$. Set all other components to zero. [Lean source · Construct the finite adele from the local representatives](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=34#L31)

### L37 residueOverN_apply

Taking component $w$ in the construction gives $\widetilde y_w/N$ inside $P$ and zero outside $P$. [Lean source · Evaluate the definition at a place](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=38#L36)

### L41 idem_mul_residueOverN

The idempotent $\mathbf1_P$ equals $1$ on $P$ and zero elsewhere. Since $\operatorname{residueOverN}(y)$ vanishes outside $P$, multiplication by $\mathbf1_P$ fixes it. [Lean source · The support idempotent fixes the adele](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=41#L40)

### L48 IsSplitLevel.diagN

Given a set of places $S$, take $\operatorname{diag}(1,\ldots,1,N)$ on $P\cap S$ and the identity on $P\setminus S$. Since $N\ne0$, these matrices are invertible over the local fields and define an element of the general linear group over their product. [Lean source · Select the final diagonal entry locally](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=49#L45)

### L56 IsSplitLevel.residueEquiv

For $w\in P$ the residue field has prime cardinality $N$, so it equals its prime field. The prime-field isomorphism identifies it with $\mathbb Z/N$. [Lean source · Identify the residue field using its prime cardinality](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=57#L54)

### L61 IsSplitLevel.reduction

Reduce each integral local component at $P$ and use the isomorphisms with $\mathbb Z/N$. The product of the resulting ring homomorphisms is $\operatorname{red}:\prod_{w\in P}\mathcal O_w\to(\mathbb Z/N)^P$. [Lean source · Assemble the local reduction maps](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=61#L59)

### L64 IsSplitLevel.reduction_eq_iff

The reduction of $x_w$ equals $c_w$ precisely when $x_w-\widetilde c_w$ is in the maximal ideal at $w$. Since $N$ has local valuation $1$, $N$ generates that ideal. This is equivalent to integrality of $(x_w-\widetilde c_w)/N$. Checking each place gives the product reduction criterion. [Lean source · Equality of reductions via the uniformizer](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=67#L63)

### L69 Reduction reflects units

A local integer is a unit precisely when its residue is nonzero. A product-ring element is a unit precisely when each component is a unit. Applying these facts placewise shows that $\operatorname{red}$ reflects units. [Lean source · Verify the local homomorphism instance](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source#L69)

### L72 IsSplitLevel.inclGL

Embed $\prod_{w\in P}\mathcal O_w$ into $\prod_{w\in P}E_w$ and apply the inclusion entrywise. A matrix and its integral inverse remain inverse after inclusion, defining the embedding on general linear groups. [Lean source · Lift the inclusion of rings to matrix groups](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=73#L71)

### L77 IsSplitLevel.reductionGL

Reduce the entries of an integral invertible matrix modulo $N$. Its product with its integral inverse reduces to the identity, so the reduced matrix is invertible. This gives reduction on the general linear group. [Lean source · Reduce on the general linear group](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=77#L75)

### L80 IsSplitLevel.liftGL

The least nonnegative representative lifts each residue, so scalar reduction is surjective. Lift an invertible residue matrix entrywise. The determinant of the lift reduces to a unit and is a unit by reflection of units. Hence matrix reduction is surjective and admits a set-theoretic section. [Lean source · Surjectivity of reduction and choice of a section](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=81#L79)

### L87 IsSplitLevel.diagNInv

Write $u_0$ for $\operatorname{diag}(1,\ldots,1,N^{-1})$ at all places of $P$. This is the inverse of $\operatorname{diagN}(P)$. [Lean source · Invert the diagonal matrix on the full support](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=87#L85)

### L91 IsSplitLevel.psiN

For residues $y$, the finite character $\psi_N(y)$ is the value of the standard-lattice additive character $\psi_0$ at $-\operatorname{residueOverN}(y)$. [Lean source · Argument of the additive character](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=91#L89)

### L94 IsSplitLevel.lastBasisVector

The final basis vector $e_*$ has zero initial coordinates and final coordinate $1$ in the residue ring. [Lean source · Put the unit in the final coordinate](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=94#L93)

### L98 IsSplitLevel.exists_GL_last_col_and_row

Let the final coordinate $u$ of $y$ be a unit. Replace the final column of the identity by $y$ to get $C$, whose determinant is $u$, so $C$ is invertible. Put $K=u^{-1}CC^{\mathsf T}$, invertible and symmetric. Since $C^{\mathsf T}e_*=u e_*$, we obtain $Ke_*=Ce_*=y$. By symmetry the final row of $K$ is the transpose of $y$. [Lean source · Construct the symmetric matrix and check its final row and column](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=102#L96)

### L106 IsSplitLevel.fourierOp

For each residue vector $y$ with unit final coordinate, lift the matrix just constructed to an integral invertible matrix $\widetilde K_y$. Define
$F_\rho=\rho(u_0)\sum_{y:\,y_*\in((\mathbb Z/N)^P)^\times}\psi_N(y_*)\rho(\widetilde K_y)$。
This Fourier operator will be transferred to the column side in the paired lift. [Lean source · Form the additive-character sum and then apply $u_0$](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=107#L104)

### L111 IsSplitLevel.mirabolic

Take the subgroup of integral invertible matrices whose reductions fix $e_*$ and include it in the local-field matrix group. Fixing $e_*$ says its final column is $e_*$ modulo $N$. [Lean source · Pull back the stabilizer of the final basis vector](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=112#L109)

### L116 IsSplitLevel.ramified

A form $\phi$ is ramified here if for each $w\in P$ there is an integral unit scalar $x$ with residue $1$ at the other places of $P$ and with $\phi$ in the image of $1-\rho(xI)$. Equivalently, at each $w$ there is a difference presentation $\phi=\psi-\rho(xI)\psi$. [Lean source · Impose a central-translation difference at each place](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=117#L114)

### L121 IsSplitLevel.liftFn

Lift a residue-matrix function $f$ to local matrices by evaluating $f$ on the reduction of an integral matrix and using $0$ elsewhere. This is linear in $f$. [Lean source · Extend the residue function by zero](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=121#L119)

[Lean source](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=123#L121)

### L127 IsSplitLevel.lastRowDatum

Take the indicator of integral matrices with last row $e_*^{\mathsf T}$ modulo $N$. [Lean source · Indicator of the reduced last row](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=128#L125)

### L132 IsSplitLevel.lastColDatum

Given residue vector $y$, use the indicator $\mathbf b_y$ of integral matrices with last column $y$ modulo $N$. [Lean source · Indicator of the reduced last column](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=132#L130)

### L136 IsSplitLevel.charDatum

For a residue vector $y$, reduce the last row $r$ of an integral matrix and evaluate $\psi_N(r\cdot y)$. Set the value to zero on nonintegral matrices and call the function $\mathbf c_y$. [Lean source · Apply the additive character to the dot product of the last row with $y$](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=136#L134)

### L141 IsSplitLevel.LiftLaw

Let $L$ be a bilinear lift and $\gamma$ a constant. For integral invertible source and target matrices $a,b$, the first law substitutes $\operatorname{red}(b)S\operatorname{red}(a)$ in the residue function and applies $a,b$ in the source and target actions, composing to recover $L[f]$. The second law is $\rho'(u_0)L[\mathbf e]=\gamma L[\mathbf b_{e_*}]\rho(u_0)$ for the standard last-row indicator $\mathbf e$. It relates the last-row and last-column data under $u_0$ translation. [Lean source · Integral equivariance and the row-to-column transformation](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=146#L138)

## Fourier identities for the last row and column

### L161 IsSplitLevel.lastRowDatum_conj_u₀

Write $S$ in blocks $\begin{pmatrix}A&b\\c&u\end{pmatrix}$ at the final coordinate. Use $u_0$ with the relevant rank on each side. The blocks of $u_0^{-1}Su_0$ are $A,b/N,Nc,u$. This matrix is integral with standard last row modulo $N$ exactly when $A,c,u$ are integral, $b$ is divisible by $N$, and $u\equiv1\bmod N$. This is the condition that $S$ be integral with standard last column modulo $N$, giving equal indicators. [Lean source · Read the congruences after multiplying by $N$ and dividing by $N$](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=165#L158)

### L167 IsSplitLevel.exists_inclGL_eq

If the lifted residue functions are nonzero at $g$ and $g^{-1}$, both matrices are integral. Thus $g$ comes from an integral invertible matrix $k$. A lifted residue function on an integral matrix evaluates on its reduction, so $f(\operatorname{red}k)\ne0$. [Lean source · Nonvanishing forces integrality of the matrix and its inverse](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=168#L167)

### L170 IsSplitLevel.lastColDatum_ne_zero

If $g$ lies in the mirabolic subgroup, it comes from an integral invertible matrix whose reduced last column is $e_*$. Its column indicator is $1$ and thus nonzero. [Lean source · Unpack the integral lift defining the mirabolic subgroup](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=171#L170)

### L178 IsSplitLevel.mirabolic_fix_fourierOp

Suppose $g$ lies in the mirabolic subgroup and $\rho(a)T\rho(b)\phi=\phi$ whenever $agb$ does. Apply the diagonal conjugation identity for rows and columns to $g,g^{-1}$. Then $u_0^{-1}gu_0$ comes from an integral invertible matrix $k$ whose reduction fixes the last row. The map $y\mapsto\operatorname{red}(k)y$ permutes vectors $y$ with unit last coordinate and preserves that coordinate and the Fourier coefficient. [Lean source · Recover an integral matrix from the two conjugated indicators](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=185#L175)

Let $q_y=u_0\widetilde K_y$ and $y'=\operatorname{red}(k)y$. Then $q_{y'}^{-1}gq_y$ comes from the integral matrix $\widetilde K_{y'}^{-1}k\widetilde K_y$, which fixes the last basis vector after reduction and thus belongs to the mirabolic subgroup. The hypothesis gives $T\rho(q_y)\phi=\rho(q_{y'})\phi$. Sum over $y$ with the original weights and reindex by $y\mapsto y'$ to get $TF_\rho\phi=F_\rho\phi$. [Lean source · Reindex the Fourier sum via the reduced matrix](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=188#L181)

[Lean source](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=188#L178)

### L191 IsSplitLevel.liftFn_comp_eq_sum_smul

Let $r$ be a map from residue matrices to a finite set. Pointwise $g(r(S))=\sum_y g(y)\mathbf1_{r(S)=y}$, since only $y=r(S)$ contributes. By linearity of lifting residue functions and of $L$, apply the formula termwise under $L$ and evaluate at $\phi$. [Lean source · Expand in single-point indicators](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=193#L190)

### L198 IsSplitLevel.LiftLaw.eq_zero_of_smul_invariant

Use the ramified difference $\phi=\psi-\rho(xI)\psi$ at place $w$. Reduction of $x$ is $1$ at the other places and a unit at $w$. If the component of residue vector $y$ at $w$ is zero, then $ct=y$ is equivalent to $t=y$ for the reduction $c$ of the scalar. If the residue function $f$ is invariant under this scalar multiplication, the lift law gives $L[f]\rho(xI)\psi=L[f]\psi$. Subtract to get $L[f]\phi=0$. [Lean source · Support at one place and cancellation of the ramified difference](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=202#L197)

### L205 IsSplitLevel.LiftLaw.inclGL_lastColDatum

Left multiplication by the integral matrix $k$ on $S$ transforms the last column by $\operatorname{red}(k)$. Since the reduction of $k$ is invertible, $\mathbf b_{\operatorname{red}(k)y}(\operatorname{red}(k)S)$ equals $\mathbf b_y(S)$. Integral equivariance then gives $\rho'(k)L[\mathbf b_y]\phi=L[\mathbf b_{\operatorname{red}(k)y}]\phi$. [Lean source · Apply equivariance to the last-column indicator](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=207#L204)

### L212 IsSplitLevel.LiftLaw.u₀_charDatum_eq_fourierOp

Set $\mathbf b=\mathbf b_{e_*}$ and $\mathbf c=\mathbf c_{e_*}$. On integral matrices its value is the $\psi_N$ value of the final diagonal entry. Expand by the residue of this entry. A nonunit has a zero component at some place. Its fixed-entry indicator is invariant under the corresponding central translation and contributes zero on ramified $\phi$. Only vectors with unit last coordinate need appear in the expansion. [Lean source · Group by diagonal entry and remove nonunit terms using ramification](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=221#L209)

Expanding by last column $y$, the terms of $\mathbf c$ are $\psi_N(y_*)\mathbf b_y$. Lift a matrix with last column $y$ to $\widetilde K_y$. Target equivariance gives $L[\mathbf b_y]\phi=\rho'(\widetilde K_y)L[\mathbf b]\phi$. Sum after applying $\rho'(u_0)$ to obtain $\rho'(u_0)L[\mathbf c]\phi=F_{\rho'}L[\mathbf b]\phi$. In the expansion by last row $y^{\mathsf T}$, use the last row of the same matrix. Source equivariance rewrites $L[\mathbf e_y]\phi$ as $L[\mathbf e]\rho(\widetilde K_y)\phi$. Then use $\rho'(u_0)L[\mathbf e]=\gamma L[\mathbf b]\rho(u_0)$ and sum to get the second expression $\gamma L[\mathbf b]F_\rho\phi$. [Lean source · Expand along columns and rows and move the $u_0$ action](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=225#L217)

[Lean source](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=225#L212)

### L233 IsSplitLevel.compUpTo_pairs_eq_smul

Group successive lifts into pairs. The operator for pair $i$ is $d_i\rho_{2i+2}(u_0)\sum_yL_{2i+1}[\mathbf c_y]L_{2i}[\mathbf b_y]$. Ramification passes through the lifts because $L_j[\mathbf b]$ is equivariant for central scalars and the Fourier operator commutes with those translations. Thus the difference presentations pass through at each place. [Lean source · Definition of the paired operator and preservation of ramification](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=244#L229)

If the component of $y$ at some place is zero, $\mathbf b_y$ is invariant under the corresponding central scalar and the term vanishes. For every remaining $y$ the component at each place is nonzero, so complete it to the final column of an integral invertible matrix $k_y$. Target equivariance rewrites $L_{2i}[\mathbf b_y]$ as $\rho_{2i+1}(k_y)L_{2i}[\mathbf b]$. Since $\mathbf c_y(S)=\mathbf c_{e_*}(S\operatorname{red}(k_y))$, source equivariance at the second lift cancels $\rho_{2i+1}(k_y)$. Each remaining $y$ gives the same value, multiplied by the number $o_i$ of occurrences. [Lean source · Remove zero local columns and complete the remaining columns to bases](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=255#L249)

The preceding calculation gives the paired result $d_i o_i F_{\rho_{2i+2}}L_{2i+1}[\mathbf b]L_{2i}[\mathbf b]$. After each pair, move its $F$ back through the $2i+2$ lifts with data $\mathbf b$ already composed. Moving it past lift $j$ contributes $\gamma_j$, and the Fourier operator then acts on the initial form. Induction to $q$ pairs gives the ordinary $2q$-step $\mathbf b$ chain on $F_{\rho_0}^q\phi$ with total scalar $\prod_{i<q}(d_i o_i\prod_{j\le2i+1}\gamma_j)$. [Lean source · Move through all preceding lifts and multiply scalars](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=250#L238)

[Lean source](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=255#L233)

## Equivariance and class sums for lift chains

### L269 chain

The chain up to stage $j$ composes the linear lifts with data $\Phi_0,\ldots,\Phi_{j-1}$ in order from stage zero to stage $j$. For zero length use the identity. [Lean source · Define the chain by successive composition](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=269#L267)

### L275 chain_equivariant

Choose a level element $a_j\in K_j$ at every stage. Replace datum $j$ by $\omega(a_j,a_{j+1})\Phi_j$. At stage zero, $a_0$ fixes the input. If the modified output at stage $j$ is right-translated by $a_j$, equivariance at the next lift transfers translation by $a_j$ from the source to $a_{j+1}$ on the target. Induction shows the modified prefix output is the original output right-translated by $a_j$. [Lean source · Start from level invariance and move the action through each lift](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=277#L273)

### L281 chain₂

Pair the lifts at steps $2i$ and $2i+1$ and use the tensor product of the two datum spaces as input. A pure tensor gives the composition of the two lifts, and this extends to the whole tensor product. Composing the first $q$ pairs gives a chain from stage zero to stage $2q$. [Lean source · Tensor each pair of lifts and compose the prefix](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=281#L279)

### L285 twoKernelAction

On pair $i$, apply $\omega(a_{2i},a_{2i+1})$ to the first factor and $\omega(a_{2i+1},a_{2i+2})$ to the second. Their tensor product gives the joint action of the two adjacent kernels. [Lean source · Tensor the actions on adjacent data](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=285#L283)

### L290 chain₂_equivariant

First check a pure tensor in one pair. An input right-translated by $a_{2i}$ gives the intermediate translate by $a_{2i+1}$ by equivariance, and the second lift gives the translate by $a_{2i+2}$. Linearity extends this to every tensor datum. Inducting on the number of pairs leaves only right translation by $a_{2q}$ at the terminal stage. [Lean source · Induction on tensors and the number of pairs](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=293#L287)

### L295 exists_linear_chain_eq_pure

Fix input $\phi$ and terminal point $g$. Each lift is linear in its own datum, so evaluation at the end is linear in every datum separately. The tensor-product universal property gives a linear map $\beta$. Its value on $\Phi_{j-1}\otimes\cdots\otimes\Phi_0$ is the original chain evaluated at $g$. [Lean source · Compose the tensor lift with point evaluation](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=296#L295)

### L300 IsJointlyInvariant

Give coefficient maps $L_x$ and data $\Phi_{x,j}$ for each stage. For any family of level elements $a_j\in K_j$ set $a_j=1$ at $j\ge m$. Replace every pure tensor factor at once by $\omega(a_j,a_{j+1})\Phi_{x,j}$. Apply any linear test $\beta$, then the corresponding $L_x$, and sum over $x$. The combination is jointly invariant if the result always equals the sum without these translations. [Lean source · Quantifiers and the two finite sums defining joint invariance](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=302#L298)

### L307 IsJointlyInvariant.sum_chain_mem_nsmul

Let stage $j$ have a pointwise property $\mathcal P_j$. Assume that each input value satisfies $\mathcal P_0$ and that each kernel in the support sends $\mathcal P_j$ to $\mathcal P_{j+1}$. Assume also that for a common test $\beta$, if every tensor test value indexed by $x$ satisfies the terminal property, its sum under the $L_x$ is in $A$. We show the combined lift lies in the sum of $\prod_{j<m}\#\mathrm{StdClasses}(K_j)$ copies of $A$. At length zero evaluation is the linear tensor test, so this follows from the hypothesis on $A$. [Lean source · Propagation of the properties, the set-sum conclusion, and the initial case](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=314#L304)

For positive length expand the final stage as a class integral. Use a family of level elements nontrivial only at the last integration variable. Joint invariance and chain equivariance give right-level invariance of the integrand. Left rational invariance follows from the kernel and preceding form. Trivial class stabilizers make the integral a sum with one term per double-coset representative. Fix the final representative and absorb its kernel into the pure-tensor test $T_g\beta$. This transfers the terminal property of the prefix to that of the full chain. By induction the term is in the repeated sum of $A$ with the prefix class count. Summing over the last classes multiplies the count by the final class number. [Lean source · Expand the class integral, verify invariance, and induct on the prefix](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=323#L315)

[Lean source](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=323#L307)

## Finite data from functions at split places

### L334 scalarFin_atPlace

Every diagonal entry of the finite scalar matrix is the same finite adele $\nu$. Taking component $w$ entrywise gives the local scalar matrix with diagonal entry $\nu_w$. [Lean source · Evaluate a diagonal matrix at each place](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=335#L333)

### L337 pairWeilFinite_scalarFin

Acting by $\nu I,\nu'I$ at the source and target sends a Hom matrix by left multiplication with $\nu'I$ and right multiplication with $(\nu I)^{-1}$, hence by the scalar $\nu'/\nu$. The Weil action has an additional product of the two specified automorphic characters. After extracting it, the remaining operator is the Weil action with trivial characters, identity source action, and target action by $(\nu'/\nu)I$. [Lean source · Combine the two scalar actions on Hom](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=340#L337)

### L345 translateSum

For each residue vector family $y$ modulo $N$, translate the last column of the first Hom datum by $-\operatorname{residueOverN}(y)$ and the last row of the second by its conjugate. Tensor the two finite Heisenberg operators and sum over $y$. [Lean source · Translate the last column and the conjugate last row](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=347#L342)

### L351 Space.projOnFinPart

Project the local components at $S$ onto the vacuum. The projection preserves the finite part and hence restricts to an endomorphism of the finite datum space. [Lean source · Restrict vacuum projection to the finite part](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=352#L349)

### L358 IsSplitLevel.detCharAt

For local matrices $g$, take each determinant and apply the local character and norm power. This gives $\prod_{w\in P}\chi_w(\det g_w)|\det g_w|_w^{-k/2}$, a character by multiplicativity of its factors and determinants. [Lean source · Compose determinants with the local factors](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=358#L356)

### L366 IsSplitLevel.embedGL

Given local invertible matrices at $P$, use their given components at $w\in P$, their conjugate inverse transposes at $\bar w$ as required by unitarity, and identity elsewhere. The disjointness of $P$ and its conjugate allows these data to assemble into a finite unitary point. [Lean source · Assemble the local matrices on disjoint split pairs](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=367#L364)

### L370 IsSplitLevel.atPlaces_embedGL

Reading the components at $P$ of the assembled point recovers the original matrix at each $w$. Thus the composite of embedding and component extraction is the identity, checked at every $w$. [Lean source · Recover each embedded local matrix](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=371#L369)

### L374 IsSplitLevel.embedGL_mem_supportedOn

The embedding multiplies the local insertion maps for $w\in P$. Each insertion can be nontrivial only at $w,\bar w$, so the resulting point is supported in $P$ and its conjugate. [Lean source · Use the support of each split insertion](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=375#L373)

### L383 IsSplitLevel.disjoint_star

The split-level condition gives $\bar w\notin P$ for each $w\in P$. This is precisely disjointness of $P$ from its conjugate set. [Lean source · Disjointness under conjugation](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source#L383)

### L385 IsSplitLevel.natCast_mem

Every $w\in P$ belongs to the union of the two halves of the split level. The criterion for membership in the corresponding prime ideal gives $N$ in that ideal at $w$. [Lean source · Apply the prime-ideal membership condition](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source#L385)

### L387 IsSplitLevel.mem_integralAbove_of_inclGL_eq

Suppose the components of $g$ at $P$ come from integral invertible matrices. For $w\in P$, both $g_w$ and its inverse are integral. At $\bar w\in\bar P$, the unitary relation expresses the components and inverses as conjugate transposes of those integral matrices. All places above $N$ lie in the two halves, so $g$ is integral everywhere above $N$. [Lean source · Check $g$ and its inverse on the two halves](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=390#L387)

### L395 IsSplitLevel.reduction_eq_iff_idem_mul_mem

When $x$ equals $Nu$ on $P$, the reduction condition is integrality of $(Nu_w-\widetilde c_w)/N$ everywhere there, or integrality of $u_w-\widetilde c_w/N$. Multiplying by $\mathbf1_P$ makes the other components zero, so this is equivalent to integrality of the finite adele $\mathbf1_P(u-\operatorname{residueOverN}(c))$. [Lean source · Substitute $x=Nu$ in the reduction criterion](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=396#L394)

### L402 IsSplitLevel.exists_embedGL_scalar_eq_scalarFin

Let $x$ be the local components of $\nu$ at $P$. These are integral and $\nu$ has norm one, so its inverse $\bar\nu$ is integral and $x$ is an integral unit. For $v\in P$ with $v\ne w$, disjointness excludes $v=\bar w$ and the support condition gives $x_v=1$. Embed $xI$ into the finite unitary group. It recovers $\nu I$ on $P$, has the forced components on $\bar P$ by norm one, and is the identity elsewhere. Its value is therefore $\nu I$. [Lean source · Use conjugation for an integral inverse and compare all components](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=408#L399)

### L414 IsSplitLevel.name

Read matrix coordinates at $P$ of a finite vector and pull back the local matrix function to such vectors. Apply the resulting Schrödinger operator to the original finite datum. This is linear in each input and preserves the finite part. [Lean source · Pull back local matrix functions and act on the datum](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=416#L412)

### L419 IsSplitLevel.liftFn_eq_residueDatum

At a finite vector with integral matrix coordinates at $P$, both functions read $f$ after entrywise reduction and the residue-field identification. Otherwise both are zero. Thus the pullback of the lifted residue function by these coordinates equals the general residue datum. [Lean source · Compare the integral and nonintegral cases](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=421#L418)

### L423 IsSplitLevel.isSchwartzBruhat_liftFn

The residue datum depends only on matrix coordinates at $P$, is constant on residue classes, and has support at $P$ in the compact product of local integral matrix spaces. It is therefore Schwartz–Bruhat at $P$. The preceding equality transfers these properties to the lifted function. [Lean source · Obtain the Schwartz–Bruhat instance from the residue datum](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=425#L423)

### L430 IsSplitLevel.pairWeilFinite_name

Let $g,k$ be the finite source and target points embedded from local matrix families at $P$. Component extraction recovers $g,k$ at those places. The finite Weil formula takes the local function at $k^{-1}Sg$ with a scalar given by the inverse source determinant character times the target one. Expressing both factors as $\operatorname{detCharAt}$ for the relevant ranks gives the local equivariance. [Lean source · Apply the local Weil formula on the conjugate split pairs](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=436#L427)

### L441 IsSplitLevel.detCharAt_inclGL

If a matrix and its inverse are locally integral, the determinant is a local unit. Each absolute value factor is then $1$. The unramified base-change character and the norm factor are trivial on local units, so the entire determinant character equals $1$. [Lean source · Evaluate the unramified character at unit determinants](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=445#L438)

### L451 IsSplitLevel.norm_detCharAt_diagN_anti

On the support of the diagonal change the determinant is $N$, with local absolute value $N^{-1}$. The real norm power for parameter $k$ is $N^{k/2}$, and its $N$-adic absolute value under $\iota_N$ is $N^{-k/2}$. Increasing $k$ only decreases that factor. The character value is the same for both parameters and all other places have identity matrices, giving monotonicity of the product. [Lean source · Compute the $N$-adic norm by squaring the diagonal factor](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=455#L447)

### L460 IsSplitLevel.diagN_eq_sdiff_mul

The disjoint parts $P\setminus S$ and $P\cap S$ cover $P$. Put a diagonal factor on each part. At every $w\in P$, one factor has final diagonal entry $N$ and the other $1$. Their product is the diagonal factor on all of $P$. [Lean source · Compare the diagonal entries at each place](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=461#L457)

### L467 IsSplitLevel.exists_sub_residueOverN_mem_iff

If $z-y/N$ is integral at $P$, multiply by $N$ and add the integral representative of $y$ to see that $Nz$ is integral at $P$. In that case choose $b=\operatorname{red}(Nz)$. Then $z-y/N$ is integral at $P$ precisely when $y=b$. If $Nz$ is nonintegral there, choose any $b$. Both sides of the asserted equivalence fail. [Lean source · Prove integrality of $Nz$ and use uniqueness of the residue](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=472#L463)

### L479 IsSplitLevel.translateSum_eq_sum_name

Let $P,S$ be two choices of representatives for the same conjugate pairs above $N$. Let $D$ put $N$ in the last diagonal entry on $P\cap S$, and let $D'$ put $N$ in that entry on $P\setminus S$. We express the pairwise translation sum after vacuum projection at $S$ by data named at $P$ by $\mathbf b_z(\,\cdot\,D)$ and $\mathbf c_z(D'\,\cdot\,)$. Since $\mathbf1_P+\mathbf1_{\bar P}=\mathbf1_S+\mathbf1_{\bar S}$, the two descriptions use the same conjugation closure. Expand the finite Heisenberg translations and vacuum projection and compare the tensor of the two functions pointwise in the Schrödinger model. [Lean source · Reduce to an identity of Schrödinger tensors](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=497#L476)

**Integrality selects the unique term.** Take test matrices $T,R$, with $t_i$ the last column of $T$ and $s_i$ the last row of $R$. On the left the other entries must be integral at $P$, and $t_i-x_i$ and $s_i-\bar x_i$ must be integral at $P$, where $x_i=\operatorname{residueOverN}(y_i)$ is supported in $S$. At $P\cap S$ these conditions require integrality of $Nt_i,s_i$ and prescribe $y_i$ as the residue of $Nt_i$. At $P\setminus S$ they require integrality of $t_i,Ns_i$ and prescribe $y_i$ at the conjugate place by $Ns_i$. Exactly one $y$ survives when $TD,D'R$ are both integral. The last-column indicator on the right also leaves just $z=\operatorname{red}(\operatorname{col}_*(TD))$. [Lean source · Check integrality pairwise and fix the residue vector](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=515#L499)

**Check the remaining additive character.** The Schrödinger factor on the left is $\psi_0(-\mathbf1_P\sum_i(\bar x_i t_i+x_i s_i))$, since $x_i\bar x_i=0$. In every surviving term $(t_i-x_i)(s_i-\bar x_i)$ is integral at $P$, so the factor equals $\psi_0(-\mathbf1_P\sum_i s_i t_i)$. On the right the dot product modulo $N$ is the reduction of $N\sum_i s_i t_i$, since exactly one diagonal factor provides $N$ at each $w\in P$. Applying $\psi_N$ and the reduction criterion yields $\psi_0(-\mathbf1_P\sum_i s_i t_i)$ again. Thus the integrality conditions and phases give equal pointwise values. [Lean source · Compare the phases modulo integral adeles](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=521#L511)

[Lean source](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=521#L479)
