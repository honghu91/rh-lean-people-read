# Successive lifts on $Y_j$, level transformations, and gradings

The finite datum for the step from $Y_j$ to $Y_{j+1}$ is the residue-ring indicator of the standard column inclusion. After successive lifts, block upper triangular action factors into action on the starting form and the characters on the added diagonal blocks. This gives the level and character of the terminal algebraic form.

### L23 Data.inclY

The indices of $Y_{j+1}$ are the disjoint union of those of $Y_j$ and the next block. The index embedding from $Y_j$ into $Y_{j+1}$ is the first inclusion. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=23#L22)

### L25 Data.liftTamePart_eq_of_mem_Q

If $w$ is in the twist set $Q$, the chosen places are disjoint from $Q$, so the base lift character has value $1$ at $w$. Expanding the tame part leaves only the local factor of $\vartheta$ at $w$. [Lean source · Tame character at a twist place](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=26#L25)

### L30 Data.levelY

In the finite lattice stabilizer of $Y_j$, require identity residual matrices both at the chosen places over $g_0,g_1$ and at all places of $Q$. This defines the principal congruence level $\mathrm{levelY}(\vartheta,j)$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=30#L28)

### L32 Data.levelY_le_chosenLevel

An element of $\mathrm{levelY}$ reduces to the identity throughout the joint set of places. Restricting to the chosen-place summand gives the condition for $\mathrm{chosenLevel}$. [Lean source · Inclusion in the chosen level](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=33#L32)

### L37 Data.upsilonY

At the joint modulus $\mathfrak m(\vartheta,1)$, write the index embedding in L23 as $(I;0)$ and take its point indicator. The vacuum construction makes it a finite Weil datum on $\operatorname{Hom}(Y_j,Y_{j+1})$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=38#L35)

### L42 Data.thetaKernelY

Put $\nu=\mu_{j+1}^0\vartheta^{j+1}$ for the chain character at step $j+1$. Multiply $\nu$ by $\upsilon^{\lfloor \mathrm{rank}/2\rfloor}$ using the ranks of $Y_j,Y_{j+1}$, respectively. Use the two resulting characters for the theta kernel. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=43#L40)

### L47 Data.liftTame

Take the residue-field characters of the base lift character at step $j+1$ multiplied by the twist power $\vartheta^{j+1}$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=47#L45)

### L52 Data.thetaKernelY_omega_upsilonY

Suppose two integral group elements reduce to $g,g'$ and satisfy $g'I_{\mathrm{incl}}=I_{\mathrm{incl}}g$ at each place. The Weil action on residue matrices moves the support to $g'I_{\mathrm{incl}}g^{-1}$, which equals $I_{\mathrm{incl}}$. Equality modulo the modulus follows from the equality at each place. The only factor left in the action is the determinant character, with an inverse factor from the first group and a direct factor from the second. The product is

$$
\prod_w\frac{\psi_w(\det g'_w)}{\psi_w(\det g_w)},
\qquad \psi_w=\mathrm{liftTame}(\vartheta,j)_w.
$$

The tame part of the one-dimensional rank-twist character is trivial on these integral determinants. Thus the scalar is the stated product of characters, which multiplies the original finite datum. [Lean source · Compute the action on the datum](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=62#L49)

### L66 blockNumber

Give the original block $R$ index $0$. On adjoining a new block $T$, retain the existing indices via the standard embedding of $\operatorname{Fin}(j+1)$ and assign the new block the final index $j+1$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=67#L64)

### L69 blockNumber_eq_zero

Induct on the number of added blocks. With no added blocks every index belongs to the original block and has number zero. The added block in a successor step has positive number, and old indices keep their number. The induction hypothesis identifies precisely the image of the original block. [Lean source · Identify the original block](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=70#L69)

### L72 Data.instNonemptyY

The original block of $Y_j$ has an index. Its inclusion in $Y_j$ gives the required inhabitant. [Lean source · Nonemptiness instance](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source#L72)

### L76 Data.FormY

Use the signs of $Y_j$ and $\mathrm{paramY}(j)$ to form its type kernel and take the corresponding space of automorphic forms with the Petersson inner product. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=76#L74)

### L80 Data.datumY

Convert the joint harmonic polynomial for edge $j+1$ to an archimedean polynomial vector and combine it with the finite datum in L37 in the data space for the integral lift. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=81#L78)

### L86 Data.isArrow_datumY

For $j<D.m$, parameter matching at neighboring nodes gives the joint harmonic condition for the edge. Combine this with the finite datum of L37 and apply the arrow theorem for joint harmonic data. The upward lift sends the type space for $Y_j$ to that for $Y_{j+1}$. Exchanging the sides gives descent from the conjugate type of $Y_{j+1}$ to the conjugate type of $Y_j$. The arrow condition also supplies moderate growth and the required rapid decay. [Lean source · Joint harmonic lift and descent](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=89#L83)

### L93 Data.liftY

Form the theta lift between type spaces with the kernel and datum of edge $j+1$, then multiply by $[K_0:\mathrm{levelY}(\vartheta,j)]$. This factor normalizes the measure to the chosen principal congruence level. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=94#L91)

### L98 Data.lastResLevel

At each place in the joint modulus, require the residual matrix to be block upper triangular for the numbering in L66. At the chosen places of $g$ also require the identity matrix. At the places of $Q$ keep the block upper triangular condition alone. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=99#L96)

### L103 Data.liftChainY

Include the principal-level forms on $Y_0$ into its type space, then compose the first $j$ lifts from L93 in order. At $j=0$ this is the original inclusion. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=104#L101)

### L107 Data.ι

Apply the whole lift chain to $Y_{D.m}$. This terminal space is standard and positive definite. The isomorphism for its parameters identifies its type space with its algebraic forms, giving the algebraic lift. [Isomorphism with algebraic forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l71-spacetoalgform) · [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=107#L106)

### L111 Data.algFormRep_iota

Suppose the joint residual matrix $g$ of $k$ is block upper triangular, with original block $s$ at the chosen places. Transfer the finite action on the final algebraic form to translation on its type space. Induct on the number of lifts. At the initial step this is the residual action on the original block.

On the final edge take the top-left block of $g$ as residual matrix $g_0$ for the preceding stage. The block upper triangular condition gives $gI_{\mathrm{incl}}=I_{\mathrm{incl}}g_0$. The determinant identity $\det(g)=\det(g_0)\det(g_{\mathrm{last}})$ and invertibility of $\det(g)$ make both diagonal determinants units, so $g_0$ lifts to the preceding integral group. By L52 and equivariance, the action of $k$ becomes action by the lift of $g_0$ together with the character $\psi_w(\det(g_w)_{\mathrm{last,last}})$ of the final block. Apply induction to the top-left block and multiply the factors of all added blocks to obtain

$$
k\cdot\iota_\vartheta(y)=
\left(\prod_w\prod_{l\ge1}\psi_{l,w}(\det(g_{w,ll}))\right)
\iota_\vartheta(s\cdot y).
$$

The determinant is unchanged by reindexing a block, so the final identity uses the original indexing of the terminal space. [Lean source · Induction and determinant ratios](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=131#L109)

### L135 Data.lastLevelChar

On multiplying block upper triangular matrices, the diagonal blocks multiply separately. Taking the determinant of each added block and applying the tame residue-field character gives a multiplicative function. The product over all places in the joint modulus and all added blocks is the terminal level character. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=137#L133)

### L141 Data.iotaAtLevel

In the residual matrices of L98, the original block at the chosen places is the identity. Taking $s=1$ in L111 shows that $\iota_\vartheta(y)$ transforms under the integral level by the character in L135. Thus $\iota_\vartheta$ takes values in algebraic forms of this level and character. [Lean source · Level and character of the lift](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=145#L139)

### L149 Data.groupLift

At every chosen place embed $s$ as the first block and make all remaining blocks identity. At every place in $Q$ use the identity matrix. Choose an integral lift of this residual family to obtain $\mathrm{groupLift}(\vartheta,s)$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=150#L147)

### L154 Data.iota_principalRep

The residual matrix from L149 is block diagonal, with identity on each added diagonal block. In L111 all tame character factors become $1$ and the original block is $s$. Hence $\iota_\vartheta(s\cdot y)$ is the translate of $\iota_\vartheta(y)$ by $\mathrm{groupLift}(\vartheta,s)$. [Lean source · Equivariance at the chosen places](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=161#L152)

### L163 card_parabolic_blockNumber

Induct on the number $j$ of added blocks. With none, the parabolic is $\mathrm{GL}(R_0)$ and there are no free off-diagonal entries. After adjoining block $j+1$, write the upper triangular matrix uniquely as $\begin{pmatrix}A&B\\0&D\end{pmatrix}$. Its determinant $\det A\det D$ is a unit exactly when both determinants are units. Thus $A$ is in the preceding parabolic, $D\in\mathrm{GL}(T)$, and $B$ is arbitrary. This multiplies the group order by $\#\mathrm{GL}(T)\,(\#R)^{|T||\mathrm{BlockIndex}(R_0,T,j)|}$. Iteration gives $\#\mathrm{GL}(R_0)(\#\mathrm{GL}(T))^j(\#R)^k$, where $k$ counts all free off-diagonal positions. Lean uses natural-number cardinalities. [Lean source · Count the block parabolic](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=173#L163)

### L175 LevelPlaces.ker_reductionK₀_eq

When the joint modulus uses exponent one, the residual matrix is determined by its reductions at the chosen and twist places. Coprimality supplies this criterion. Thus it reduces to $I$ exactly when each local component is $I$, and the two reduction kernels coincide. [Lean source · Compare the reduction kernels](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=177#L175)

### L179 LevelPlaces.card_levelModulus_resRing

The cardinality of the residue ring is the absolute ideal norm of the modulus. Norms multiply over products of ideals. Each chosen place occurs $e$ times, and each twist place once, giving $(\prod_i q_{\mathrm{chosen},i})^e\prod_j q_{\mathrm{twist},j}$. [Lean source · Norm of the joint modulus](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=181#L179)

### L183 LevelPlaces.card_GL_levelModulus

By L175 the principal congruence level is the kernel of joint reduction. This reduction surjects onto the general linear group over the residue ring. Its order is therefore the kernel index, which is $\mathrm{stdLevelIndex}$. [Lean source · Index of the principal level](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=185#L183)

### L193 Data.gradingY

For $k\le 2\varrho+1$, index the basis of $Y_k$ by the basis of $X_k$ and the remaining string indices. The construction gives the graded Gram matrix in these indices with constant $c=-(j_{\mathrm{Weil}}g\varpi)^{-1}$, where $g=g_0g_1$ and $\varpi$ generates the different. All factors are nonzero and $j_{\mathrm{Weil}}\varpi$ is fixed by conjugation. Thus $c$ is nonzero and conjugation invariant, as required for the grading. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=196#L191)

### L200 Data.lastGrading

For $M=D.m$, put all indices of $Y_M$ in degree zero via the terminal bijection. There is no remaining string, and the space and graded Gram matrix are standard. The grading constant can be $1$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=202#L198)

### L206 Data.pairEvalY

Consider the adjacent arrows $Y_{2i}\to Y_{2i+1}\to Y_{2i+2}$. For $i<\varrho$, use the three gradings from L193 and the finite evaluation for the interior arrow pair. For $i=\varrho$, use L200 at the last node and $\pi\bar\pi=N$ for the hypothesis of the terminal pair. For $i>\varrho$ use the zero map. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=209#L204)

### L212 Data.cutBound

Let $g=g_0g_1$, let $f$ be the number of archimedean places, and put $n_m=\mathrm n(D.m)$. The truncation parameter is $g^{fn_m^2}$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=212#L211)

### L216 Data.translatedUpsilon

Given finite adelic group elements $y_k$ at all $Y_k$, act on the data in L37 by the finite Weil action twisted by the chain character of step $k+1$, using the endpoint pair $(y_k,y_{k+1})$. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=217#L214)

### L221 Data.evaluatedDatum

Take the arrow product of the finite data on adjacent edges after the translations of L216. Apply the $i$th finite evaluation from L206 to it. [Lean source · Definition](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=222#L219)
