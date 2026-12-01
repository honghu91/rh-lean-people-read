# Final branching, the level-prime Fourier operator, and integrality

## Estimates at finite and infinite places after branching

### L20 Data.GaugeLe.restrictToY_of_diag

Fix an embedding above a prime $p$. Let $d$ be a finite unitary point whose image under each weight embedding is diagonal, with all entries $1$ except possibly the last. The last entry is $N$ when $\overline{l(\tau)}$ belongs to the support of $\pi$, and otherwise $1$. Suppose the gauge of $\phi$ in the lattice translated by $d$ is at most $c$. To compute the restriction at $g$ on $Y_m$, embed $g$ as a block diagonal point of $X_m$ and move $d^{-1}$ through the branching matrix by the intertwining formula. At $\tau$ this contributes the inverse last entry raised to the exponent $\operatorname{branchExp}(\tau)$. When $\overline{l(\tau)}$ divides $\pi$, the local norms of $\Phi_\tau(\bar\pi)$ and $N$ agree under the $p$-adic embedding. Otherwise the former local norm equals $1$. The scalar from the intertwining formula therefore has the same norm as $\Phi_\tau(\bar\pi)^{-\operatorname{branchExp}(\tau)}$ in the definition of restriction. The remaining branching matrix has integral entries and operator gauge at most $1$. Thus the restricted form has gauge at most $c$ in the untranslated lattice. [The restriction map and its normalization](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l93-datarestricttoy) · [Intertwining formula for the integral branching matrix](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Lean source · Branching, comparison of local valuations, and the integral matrix bound](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=33#L20)

### L37 Data.GaugeLe.restrictToY

If $p\ne N$, neither a place induced by an embedding above $p$ nor its conjugate lies in the support of $\pi$. Every required last diagonal entry is $1$, so the preceding lemma applies with $d=1$ and preserves the gauge bound on the original lattice. [Lean source · The hypothesis $p\ne N$ rules out a nontrivial diagonal factor](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=39#L35)

### L41 Data.weylNormSq_restrictToY_le

Every complex embedding gives the squared modulus $N$ for $\bar\pi$, since $\pi$ belongs to the imaginary quadratic field and $\pi\bar\pi=N$. The scaling in the definition of restriction thus multiplies the squared norm by $N^{-\sum_\tau\operatorname{branchExp}(\tau)}$. The integral branching matrix keeps its coefficients under complex embeddings. If $L$ bounds the total number of boxes in columns of height at least $k$ of the target weight, the squared operator norm is at most $L^{6L}$. The column counts, the ranks and the data bounds give $6L\log L\le x^{70}$. Combining the factors bounds the restricted squared norm by the squared norm of the original value times $\exp(x^{70}-(\sum_\tau\operatorname{branchExp}(\tau))\log N)$. [Norm bound for the integral branching matrix](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Lean source · Counting boxes in tall columns and taking the logarithm of the scaling factor](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=51#L41)

## The column level in terms of conjugate places

### L55 Data.nonInducedPlaces

Under the chosen $p$-adic embedding, take the conjugate of the induced finite place $l(\tau)$ for each $\tau$ in the CM type. This gives a finite set. In the subsequent case $p=N$, denote it by $S_N=\{\overline{l(\tau)}:\tau\in\Phi\}$. [Finite place induced by the weight embedding](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l73-datainducedplace) · [Lean source · Taking the conjugates of the induced places](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=55#L53)

### L57 Data.isSplitLevel_nonInducedPlaces

Specialize to the $N$-adic embedding. By $N\equiv1\bmod N_1d$, the prime $N$ splits completely in $E$. Each $w\mid N$ has residue field $\mathbb F_N$, and $N$ has order one at $w$. The induced places from the CM type together with their conjugates exhaust the places above $N$, so $S_N\cup\bar S_N$ contains all the places above $N$. Two directly induced places cannot be conjugate to each other. Their restrictions to the imaginary quadratic subfield coincide, whereas $N$ splits in that subfield and the two conjugate places have distinct restrictions. Thus $S_N$ and its conjugate are disjoint, satisfying the split-level conditions. [Local conditions for a split level](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l25-issplitlevel) · [Lean source · Covering the places and checking the residue fields and conjugate disjointness](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=61#L57)

### L67 Data.diagPointN

Define the finite unitary point $d_j$ at stage $j$. At places in $S_N$ dividing $\pi$, use $\operatorname{diag}(1,\ldots,1,N)$. Use $1$ at the other places of $S_N$. The unitary condition determines the components at the conjugate places, and every component away from $N$ is $1$. [Lean source · Embedding the local diagonal matrix into the finite unitary group](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=67#L65)

### L71 Data.conjEmbedGL

Embed a family of invertible matrices at the places of $S_N$ into the finite unitary group of $X_j$, then conjugate by $d_j$ via $g\mapsto d_jgd_j^{-1}$. [Lean source · Composing the local embedding with conjugation](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=71#L69)

### L75 Data.nonInducedRep

Restrict the right-translation representation on smooth forms of stage $j$ along the conjugated embedding. This gives the representation of the local general linear group at $S_N$ on the forms of that stage. [Lean source · Restriction of the smooth representation](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=76#L73)

### L78 Data.adeleExtension_map_diagN

The weight embedding at $\tau$ includes conjugation, so it reads the component of the finite point at $\overline{l(\tau)}$. This place belongs to $S_N$. The last diagonal entry is $N$ if it also belongs to the specified diagonal support $S$, and is $1$ otherwise. All other diagonal entries are $1$. [Lean source · Computing the split component under the weight embedding](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=82#L78)

### L84 Data.lastColDatum_conj_ne_zero_iff

Fix $w\in S_N$. If $w\mid\pi$, write the blocks of $k_w$ as $A,b,c,u$, with $u$ the last diagonal entry. After conjugation the matrix becomes

$$
d_{j,w}^{-1}k_wd_{j,w}=
\begin{pmatrix}A&Nb\\c/N&u\end{pmatrix}.
$$

When $w\mid\pi$, the displayed matrix is integral with last column reducing to the last basis vector modulo $N$ exactly when $A,b,c,u$ are integral and the last row $(c,u)$ reduces to the standard last row modulo $N$. If $\bar w\mid\pi$, then $d_{j,w}=1$ and the condition is that $k_w$ be integral and satisfy the last-column congruence. The unitary identity converts that congruence into the last-row congruence on $k^{-1}_{\bar w}$. Exactly one place in each conjugate pair divides $\pi$, so these local conditions together are equivalent to nonvanishing of the indicator. [Lean source · Testing the diagonal conjugate, its reduction, and the unitary inverse entrywise](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=95#L84)

### L97 Data.atPlaces_conj_mem_mirabolic

If $k$ belongs to the column level, then so does $k^{-1}$. Applying the local indicator criterion to both shows that the conjugated local matrix and its inverse are integral, and the matrix fixes the last basis vector modulo $N$. It therefore lies in the specified mirabolic subgroup. [Lean source · Checking the conjugated matrix and its inverse](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=101#L97)

### L103 Data.mem_ramified_of_mem_ramifiedColumns

Fix $w\in S_N$. Exactly one place $v$ in the pair $w,\bar w$ divides $\pi$. A ramified column is a difference $\psi-z_v\psi$, where $z_v$ is a central scalar translation that can be nontrivial only at $v,\bar v$. This scalar comes from a local unit at $S_N$ that is trivial outside $w$. It commutes with $d_0$, so it gives the same difference in the conjugated local representation. Applying this at each $w$ gives the ramification condition for the local representation. [Decomposition as a central translation difference at each place](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l207-dataexists_eq_sub_centralgen) · [Lean source · Choosing a place in the conjugate pair and identifying the scalar action](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=108#L103)

### L112 Data.fourierOp_mem_column

Suppose $\phi$ is fixed by the column level, and take a column-level element $k$. Its components at $S_N$, conjugated by $d_0^{-1}$, belong to the mirabolic subgroup. Let $a,b$ be the local elements in the Fourier change-of-variables lemma, and $g_a,g_b$ their global images under the conjugated embedding. Suppose the conjugated local components of $g_a k g_b$ still lie in the mirabolic subgroup. We must show that $g_a k g_b$ fixes $\phi$. The correction $g_a k g_b k^{-1}$ is supported above $N$, and its conjugated local components and their inverses lie in the mirabolic subgroup. Apply the last-column indicator criterion to both to deduce that the correction is integral invertible above $N$ and satisfies the column-level congruence at the places dividing $\pi$. The chosen places are disjoint from the places over $N$, so the correction also satisfies the chosen level. The correction belongs to the column level, so $g_a k g_b$ fixes $\phi$. The change-of-variables lemma now gives that $k$ fixes $F\phi$. This holds for every $k$, so the Fourier operator preserves the column space. [Fourier change of variables for the mirabolic subgroup](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l178-issplitlevelmirabolic_fix_fourierop) · [The chosen level condition for elements supported at the level prime](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l166-datamem_chosenlevel_of_supportedon) · [Lean source · Checking membership of the correction in the column level](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=123#L110)

### L128 Data.exists_indexDvd_fourierOp_pow

Write $\mathcal A_d$ for the integral lattice in the column space relative to right translation by $d$. For each initial coordinate $a$, let $t_a$ be the sum of the weight at coordinate $a$ over all double cosets, Weyl basis indices, and infinite places. Write $a_*$ for the last coordinate, $D=d_0$, and $d_S$ for the finite point with inverse last diagonal entry at $S_N\cap S$. First we show

$$
\operatorname{IndexDvd}(\mathcal A_{D d_S},\mathcal A_D,N^{t_{a_*}}).
$$

Choose rational normalizing points for the double coset representatives so that the gauge condition for the lattice becomes integrality of each Weyl coefficient. Multiply each coefficient by a power of $N$ whose exponent is the total weight at the last coordinate of that basis index. The Weyl representation on diagonal matrices acts by tableau weights, so the scaling absorbs the change of last diagonal entry from $D d_S$ to $D$. The scaling matrix is diagonal, with determinant $N^{t_{a_*}}$. It supplies the index witness. [A determinant gives an index witness](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l68-indexdvdof_det_dvd) · [Lean source · Normalizing the class representatives and computing the diagonal weights](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=151#L132)

Take $S$ to be the support of $\pi$ for the initial index bound from $\mathcal A_1$ to $\mathcal A_D$. For $\phi\in\mathcal A_D$, expand one application of $F$. Each additive character value has norm $1$, the integral translations do not increase the Weyl gauge, and the common diagonal factor puts the result in $\mathcal A_{D d_{S_N}}$. The operator $F$ also preserves the column space. By the preceding bound, requiring that one application of $F$ have output in $\mathcal A_D$ adds at most $t_{a_*}$ to the exponent after pulling the condition back to the input. Compose the index witnesses successively. By induction the index-divisibility condition for recombining elements of $\mathcal A_1$ into the preimage of $\mathcal A_D$ under $F^{\varrho+1}$ holds with bound $N^\ell$ for $\ell=(\varrho+2)t_{a_*}$. [Index divisibility by integral recombination](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l20-indexdvd) · [Lean source · Initial change of lattice, repeated pullbacks, and expansion of the Fourier operator](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=161#L152)

Permutation matrices swapping two coordinates conjugate the diagonal Weyl actions, so all the $t_a$ are equal. Summing over $a$ gives the total number of boxes of the tableaux with their multiplicities, bounded by $\dim_{\mathbb C}\mathcal C\cdot fa$, where $a$ on the right is the data's height parameter. Since the initial rank is $k$, we get $t_{a_*}\le\dim\mathcal C\cdot fa/k$. Then the size condition $(\varrho+2)a/k\le4mb$ gives $\ell\le4mfb\dim\mathcal C$. [Lean source · Averaging by coordinate symmetry and applying the size bound](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=169#L162)

[Lean source](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=169#L128)

### L171 Data.charUnramifiedAt_rankTwist_of_N_mem

Let $w\mid N$. Neither that place nor its conjugate is chosen, and the supplementary level of the twist is coprime to $N$. Thus the tame part of the lift character is trivial on local units there. The norm character introduced by the rank twist is also trivial on units. It follows that the finite part after base change is unramified at $w$. [Lean source · Excluding the chosen places and the twist level and using the weight formula](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=174#L171)

### L178 Data.spaceChar_rankTwist

The rank $n_j=k+j(t+1)$ of $X_j$ is even. For any chain index $i$, twist the chain character by that rank and then take the space character in the same rank. The half-rank exponent introduced by the rank twist cancels in forming the space character, since the rank is even. The result is the base change $x\mapsto\nu(x/\bar x)$ of the original chain character. [The space character cancels the rank twist in even rank](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean#l16-spacechar_ranktwist) · [Lean source · Using evenness of the rank in the rank-twist identity](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=180#L176)
