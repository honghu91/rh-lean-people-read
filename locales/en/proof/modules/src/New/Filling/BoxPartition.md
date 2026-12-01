# Link lattices, agreeing characters, and counts in frame boxes

Put $o=\varrho$, $n=o+1$, $k=|\kappa|$, $X=\langle e_0,\ldots,e_{o-1}\rangle$, and $M=X_0\oplus Ez$. Write $J$ for the standard Gram matrix of the ambient space and $T=\operatorname{diag}(I_k,-N)$ for the Gram matrix of $M$. Let $F$ be the frame $(e_0,\ldots,e_{o-1},z)$ written as columns, and write $\widehat{\mathcal O}$ for the integral finite adèles. For a finite idèle $a$, write $[a]$ for its generalized index. [Definitions of the frame, class levels, and cutoffs](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean)

The frame count uses algebraic integrality from finite-place congruences, and the fact that two terms with the same frame have the same right class. [Algebraic integrality of frame pairings](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l315-fillingisintegral_frameproducts) · [Equality of the right classes](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l309-fillingtermsovereq_and_mem_classunip₀)

## Lattices and discriminants on link spaces

### L45 Filling.liouville_gram

Suppose $Q$ is positive definite Hermitian at every infinite place, $A,B$ have the same number of columns, and $\det(A^*QB)\ne0$. At an infinite place $w$, pull $Q$ back along the matrix $(A,B)$. The resulting block Gram matrix is positive semidefinite. Its cross block satisfies

$$
|\det(A_w^*Q_wB_w)|^2
\le \det(A_w^*Q_wA_w)\det(B_w^*Q_wB_w).
$$

Multiply the inequalities over the infinite places using the absolute norm formula for a CM field. This bounds the squared absolute field norm of the cross Gram determinant by the product of the absolute field norms of the two self-Gram determinants. [Lemma · Determinant inequality for a positive semidefinite block matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l78-norm_det_sq_le_of_possemidef) · [Lean source · Apply the Gram inequality at each infinite place](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=55#L50)

Given invertible finite-adelic matrices $v,v'$, the adjusted cross determinant $\delta=\det(v^*(A^*QB)_fv')$ is a finite idèle. The generalized index is multiplicative and invariant under conjugation. On the diagonal embedding of $E$ it is the absolute field norm, so

$$
[\delta]^2=[\det v]^2\,|\mathrm N_{E/\mathbb Q}\det(A^*QB)|^2\,[\det v']^2 .
$$

Square $0\le x\le[\delta]$ and use the bound from the first step. [Lean source · Factor the generalized index and bound its square](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=52#L45)

[Lean source](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=55#L45)

### L59 Filling.linkMetric

Let $L$ pair each component of $M\oplus M$ against $z$. Define the matrix of the positive definite form by

$$
Q_1=\tfrac12\operatorname{diag}(T,T)+N^{-1}L^*L .
$$

The second term acts only on the two $z$ coordinates. [Lean source · The two terms of the positive definite form](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=60#L57)

### L64 Filling.linkDiscSq

For a column matrix $v$ over the number field and a finite-adelic basis change $e$, the lattice with adelic basis $ve$ has squared discriminant

$$
|\mathrm N_{E/\mathbb Q}\det(v^*Q_1v)|\,[\det e]^2.
$$

The first factor comes from the Gram determinant over the field. The second comes from the finite basis change and its conjugate transpose. [Lean source · Squared discriminant of a link lattice](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=65#L62)

### L72 Filling.framePair_last_eq_zFormPair_mul

Applied to $x$, the two rows on the left give $h(z,x)$ and $h(kz,x)$. The second equals $h(z,k^{-1}x)$. Both depend only on the $M$ coordinates, so first take the middle coordinates of $x,k^{-1}x$ to obtain $\mathrm{linkMatrix}(k)x$, then apply $L$. [Lean source · Use unitarity to move $k$ to the other side of the second pairing](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=74#L72)

### L76 Filling.classCoord_eq_fromBlocks

The change to class lattice coordinates is the identity on the two hyperbolic blocks. In the middle block, the block of columns indexed by $X_0$ is $\mathrm{classCoordX}_0(c)$, and the $z$ column is the standard unit column. Putting the columns together gives the block matrix of $\mathrm{classCoord}(c)$. [Lean source · Expand the change of basis for the class lattice](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=78#L76)

### L86 Filling.HasIntegralLifts

A finite-adelic column matrix $m$ admits integral lifts if there is a matrix $t$ over the number field and a finite-adelic coefficient matrix $w$ such that every column of $t$ is orthogonal to $X+\gamma X$, every column of $tw$ belongs to the finite-adelic class lattice $h_c\Lambda_0$, and $\mathrm{linkMatrix}(\gamma)tw=m$. In the last two conditions the matrices over the field are understood through their finite-adelic images. [Lean source · Orthogonality, integrality in class coordinates, and the prescribed image](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=88#L84)

### L90 Filling.finrank_link

Let the columns of $V$ be a basis of the link $W=\mathrm{link}(\gamma)$, and put $\dim W=d$ and $J_{\mathrm{link}}=\operatorname{diag}(T,-T)$. The map $p\mapsto V^*J_{\mathrm{link}}p$ surjects onto $E^d$ since the form matrix is invertible and the independent columns of $V$ give $V^*$ full row rank. Its kernel is the orthogonal complement of $W$ for $J_{\mathrm{link}}$, namely $W^\perp=W$. Rank–nullity gives $2(k+1)=d+d$, so $d=k+1$. [Proof · A link equals its own orthogonal complement](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Lean source · Compute the dimension using the kernel of a surjection](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=96#L90)

### L98 Filling.gram_classCoordX₀

The full change to class coordinates $C_c$ satisfies $C_c^*J_{\mathrm{lat}}C_c=J$. Restrict to the rows and columns for $X_0$. The block form makes the left side $\mathrm{classCoordX}_0(c)^*T_{\mathrm{lat}}\,\mathrm{classCoordX}_0(c)$, where the lattice form in that expression acts on the full middle block of the columns. The right side is $I_k$. [Lean source · Extract the middle positive definite block from the full Gram identity](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=100#L98)

### L102 Filling.classCoord_gram

For column matrices $t,t'$ over the number field, the pairing in finite-adelic class coordinates is $(C_ct_f)^*J_{\mathrm{lat}}C_ct'_f=t_f^*Jt'_f$. Since the embedding preserves products and conjugation, the right side is the finite-adelic image of the original Gram matrix. [Lean source · Combine the basis changes with the lattice form](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=104#L102)

### L106 Filling.linkMetric_posDef

On the two copies of $X_0$, the diagonal entries of $Q_1$ are $1/2$. In the two $z$ directions the entries contributed by $L$ are $-N$, so the corrected diagonal entry is $-N/2+N^{-1}N^2=N/2$. The other entries vanish. Since $N>0$, the diagonal is strictly positive at every infinite place. [Lean source · Inspect the diagonal entries of the form](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=108#L106)

### L110 Filling.gram_linkForm_eq_zero_of_le_link

If the column spaces of $v,u$ are both contained in $\mathrm{link}(\gamma)$, the link is isotropic for the form. Thus each pair consisting of one column of $v$ and one of $u$ has zero $J_{\mathrm{link}}$ pairing. Entry by entry, $v^*J_{\mathrm{link}}u=0$. [Lemma · Isotropy of the link](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Lean source · Evaluate each entry of the pairing matrix](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=113#L110)

### L115 Filling.det_gram_linkMetric_ne_zero

The left inverse of $v$ remains a left inverse after embedding at any infinite place. Pulling the positive definite matrix $Q_1$ back along the embedded $v$ gives a positive definite Gram matrix with strictly positive determinant. Hence the determinant over the number field is nonzero. [Lean source · Embed the left inverse and apply positivity](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=118#L115)

### L121 Filling.card_eq_finrank_colSpan

The matrix $v$ has a left inverse, so its column map is injective. Its image is the column space, whose dimension is the dimension of the domain, namely the number of columns. [Lean source · The dimension of the image of an injective linear map](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=123#L121)

### L125 Filling.gram_linkMatrix_mul

Suppose the columns of $t,t'$ are orthogonal to $X+\gamma X$ and $X+\gamma'X$, respectively. Then the $e_a^*$ coordinates of $t,\gamma^{-1}t,t',\gamma'^{-1}t'$ vanish. The $J$ pairing of two such columns depends only on their middle coordinates. Thus pairing the two middle blocks of the links by $\operatorname{diag}(aT,-cT)$ gives

$$
a\,t^*Jt'-c\,(\gamma^{-1}t)^*J(\gamma'^{-1}t')
=a\,t^*Jt'-c\,t^*J\gamma\gamma'^{-1}t'.
$$

The last equality uses the unitarity of $\gamma$. [Lean source · Remove the hyperbolic contributions and move $\gamma^{-1}$ across the pairing](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=134#L125)

### L136 Filling.classCoord_mul_framePair

Put $C_c=\mathrm{classCoord}(c)$. Both $C_c$ and $C_{c'}^{-1}$ fix the frame columns $F$, and the finite relative position is $C_c\gamma_f C_{c'}^{-1}$. Multiplying $(F,\gamma_f F)$ by $C_c$ gives the frame pair $(F,C_c\gamma_f C_{c'}^{-1}F)$ of this relative position. [Lean source · Identify the frame columns in the relative position](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=138#L136)

### L142 Filling.classCoord_mul_isotropicFramePair

In each of the two groups of frame columns retain only the $o$ isotropic basis vectors. Column selection commutes with left multiplication by the basis change, giving the same identity for the isotropic frame pair. [Lean source · Restrict the frame pair to the isotropic columns](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=143#L142)

### L145 Filling.isIntMatrix_framePair

The first group of columns of the frame pair consists of standard unit columns, and the second comes from $k$. When the entries of $k$ belong to the subring $\mathcal O$, both groups have entries in $\mathcal O$. [Lean source · Integrality of unit columns and columns of the original matrix](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=146#L145)

## The determinant index forced by agreement of characters

### L158 Filling.le_genIndex_det_of_fixesNormAtLeast

Let $k\in K$ have residue satisfying $\mathrm{Agrees}$. Let two integral linear forms $\ell_1,\ell_2$ annihilate $X$ and $kX$. Write $\delta$ for their two-by-two pairing determinant on $z,kz$, using the conjugate-transpose convention of the source, and assume $\delta$ is an idèle. Suppose the product of the norms of a set $A$ of selected places above the level primes or their conjugates is at least $x$, and at every $p\in A$ the residue fixes a nonzero vector in the span of $F$. We prove $x\le[\delta]$. We may use the forms as rows, since conjugating the determinant preserves the generalized index. [Lean source · The integral pairing matrix and the selected places](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=170#L158)

Fix $p\in A$ and write $K_p$ for the reduction of $k$ there. Suppose the pairing determinant of the last two columns is nonzero in the residue field. Apply the two forms to any shared vector written as $F\xi=K_pF\eta$. Only the coefficients of $z,K_pz$ can contribute. Invertibility of the two-by-two matrix forces $\xi_o=\eta_o=0$. We now show, by descending induction on the frame index, that $\xi_a$ vanishes for every shared vector. [Lean source · Start the induction by eliminating the last coordinates](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=183#L174)

For $a<o$, let $D$ shift coefficients by one, with $(D\xi)_0=0$ and $(D\xi)_{b+1}=\xi_b$. Take any residue-field linear form $m$ vanishing on the first $a+1$ columns of $F$ and the first $o$ columns of $K_pF$. Choose integral-adelic lifts supported in the specified residue coordinate $p$ and zero in its conjugate residue coordinate. Use $\xi,m$ and $\eta,mK_p$ to construct Eichler unipotents $u,u'$ with an arbitrary integral scalar $r$ on both sides. On the first side the vector has coefficients only at indices $<a+1$ by induction. On the second side the coefficients occur only at indices $<o$, since $\eta_o=0$. Together with the vanishing of the forms, these are the flag conditions for the two Eichler maps. [Lean source · Lift the residue-field data and construct the two Eichler elements](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=206#L184) · [Proof · The simple-root sum of an Eichler element](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l165-exists_mem_besselu_eq_eichlermap)

In the chosen conjugate direction, the two elements can differ from the identity in reduction only at $p$. There they are the rank-one corrections $I+\bar r F\xi m$ and $I+\bar r F\eta mK_p$, since the conjugates of the lifts vanish under this reduction. The equality $F\xi=K_pF\eta$ gives $\bar u\,\bar k=\bar k\,\bar u'$. If $p$ lies in the conjugate direction, use the group automorphism given by inverse transpose conjugated by the Gram matrix to express the same equality in the chosen residue coordinates. [Lean source · The intertwining relation at each residue coordinate](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=212#L197) · [Conversion between the two conjugate directions](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l130-intgl_map_reduceaboveg)

Character agreement gives $\psi_f(-rA/(g\varpi))=1$ for every $r$, where $A$ is the difference of the lifted simple-root sums with the common scalar $r$ removed. Self-duality of the integral ring gives $A/g\in\widehat{\mathcal O}$, so $A$ vanishes under reduction at $p$, which lies above a prime dividing the level. The formula for the simple-root sum at $p$ now gives $mF D\xi=mK_pF D\eta$. This holds for every $m$ vanishing on the indicated leading columns. The annihilator lemma therefore gives coefficient vectors $(\xi',\eta')$ of a shared vector, with $\xi'$ agreeing with $D\xi$ at indices $\ge a+1$ and $\eta'$ agreeing with $D\eta$ at indices $\ge o$. Apply the induction hypothesis to $\xi'$ to get $\xi_a=\xi'_{a+1}=0$. [Lean source · Use self-duality to obtain the linear identity in the residue field](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=192#L186) · [Lemma · Recover a shared vector using the annihilator of the leading columns](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l37-exists_mulvec_eq_of_annihilator)

The induction shows that every shared vector is zero, contradicting the nonzero fixed vector at $p\in A$. Hence the determinant vanishes under reduction at each place in $A$. The map $\widehat{\mathcal O}\to\prod_{p\in A}\kappa(p)$ is surjective and factors through the quotient by the determinant, which vanishes in each factor. The cardinality of that quotient is the generalized index, so $[\delta]\ge\prod_{p\in A}|\kappa(p)|\ge x$. [Lean source · Cardinalities of the residue quotient and monotonicity of index](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=178#L164)

[Lean source](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=212#L158)

## Integral Eichler transformations at the class level

### L227 Filling.exists_mem_classUnip

Let the columns of $X_p$ be $e_{p(b)}$, and suppose the columns of $U$ lie in $h_c\Lambda_0$ with vanishing $e_a^*$ coordinates of $U$ for all $a\le\max_b p(b)$. Let $s$ be an integral skew-Hermitian matrix. The flag conditions give $X_p^*JX_p=X_p^*JU=0$, and the columns of $X_p$ themselves lie in the class lattice. Choose an integral element $\tau_0$ with $\tau_0+\bar\tau_0=1$ and put

$$
D=g\tau_0\,U^*JU-s,\qquad A=X_pU^*J-(U+X_pD)X_p^*J,\qquad M=I+gA .
$$

[Lean source · Use integral columns and an integral trace-one element](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=238#L227)

We have $D+D^*=gU^*JU$. In $M^*JM$, the linear term is $-gJX_p(D+D^*)X_p^*J$ and the quadratic term is $g^2JX_p(U^*JU)X_p^*J$. They cancel, so $M$ is unitary. In the first term $X_pU^*J$, outer product $b$ has row at level $p(b)$ and its nonzero columns can occur only at strictly higher flag levels because the $e_a^*$ coordinates of $U$ vanish for $a\le p(b)$. In the second term, $X_p^*J$ picks out the $e_{p(b)}^*$ columns. The nonzero rows of $U+X_pD$ are all below their corresponding flag levels. Hence $M$ belongs to $\mathcal U(E)$. [Lean source · Expand the unitary identity and check the unipotent entries](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=245#L237)

In class coordinates, $X_p,U$ are integral and the Gram matrix is integral unimodular. Each entry of $D$ is integral. Hence $M-I$ is divisible by $g$ in those coordinates, putting $M$ in the principal level and giving $M\in\mathcal U_c(g)$. If $U^*J$ also annihilates the whole frame, both terms of $A$ annihilate it since $X_p^*J$ already does so. Then $M\in\mathcal U_c^0(g)$. The lemma's coefficient $\tau$ is $g\tau_0$. [Lean source · Check the principal congruence in class coordinates](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=250#L242)

[Lean source](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=250#L227)

### L252 Filling.exists_eichler_classUnip

Fix a row $a$ and a form $\ell$ supported on the free columns in that row and taking integral values on the class lattice. Invertibility of $J$ lets us write it as $\ell=U^*J$. The class lattice Gram matrix and its inverse are integral, so the integral form corresponds to a vector $U$ in the class lattice. The free-column condition supplies the flag hypothesis of the preceding lemma. Set $X_p=e_a$, view the integral skew-adjoint scalar $s$ as a one-entry matrix, and apply the multicolumn Eichler construction. [Lean source · Use the unimodular form to represent an integral functional by an integral vector](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=262#L252)

At a column $j\ne e_a^*$ the correction term involving $h(e_a,\cdot)$ vanishes. In the upper hyperbolic rows only row $a$ changes, by $g\ell_j$. If $\ell=0$, then $U=0$ and the only increment is $gs$ in entry $(e_a,e_a^*)$. These give the two entrywise formulas. [Lean source · Compute the entries of the specified row](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=263#L253)

[Lean source](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=263#L252)

## Grouping weighted sums and packing integral vectors

### L270 Filling.tsum_le_of_encard_range_le

Group the terms by $\phi:A\to B$. Suppose the image has cardinality at most $N$ and two terms in the same group satisfy $R$. Each nonempty fiber has weight at most $x$. Sum the nonnegative series by fibers, giving at most $N$ groups of weight at most $x$ and hence total weight at most $Nx$. [Lean source · Sum the series by fibers](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=274#L267)

### L276 Filling.tsum_le_of_colouring

For each $a\in A$, record the residue of each of its $|\iota|$ components in $K'$ modulo $K\cap K'$. The nonzero relative index makes the quotient finite, so there are at most $[K':K\cap K']^{|\iota|}$ possible records. Equality of records means exactly that the componentwise differences belong to $K$. Apply the preceding grouping lemma. [Lean source · Group by the product of the quotient groups](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=282#L276)

### L287 Filling.encard_integral_le

Embed each component of $f(a)$ at every infinite place, and use the maximum of the component norms on $\mathbb C^{|\iota||\Sigma_\infty|}$. Each point has norm at most $r$. If two points are at distance less than one, each component of their difference is an algebraic integer of absolute value less than one at all the infinite places. Any nonzero algebraic integer has absolute field norm a positive integer, so every difference component vanishes. Since $f$ is injective on $A$, distinct points are separated by at least one. The real dimension is $2|\iota||\Sigma_\infty|$, and the packing bound gives cardinality at most $(1+2r)^{2|\iota||\Sigma_\infty|}$. [Lemma · Bound the number of separated points in a ball](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l118-encard_le_of_separated) · [Lean source · Use the norm of an algebraic integer to prove separation](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=292#L284)

### L296 Filling.submoduleIndex_smul_intVectors

For an integral finite idèle $a$, the scaled lattice $a\widehat{\mathcal O}^{\iota}$ is the column lattice of $aI$. The determinant index formula gives

$$
[\widehat{\mathcal O}^\iota:a\widehat{\mathcal O}^\iota]
=[\det(aI)]=[a]^{|\iota|}.
$$

[Lean source · Present the scaled lattice by a scalar matrix](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=298#L296)

### L300 Filling.submoduleIndex_smul_ne_zero

The generalized index of an idèle is strictly positive, and its $|\iota|$th power is positive as well. The preceding formula gives a nonzero index for the scaled lattice. [Lean source · Positivity of the scalar index](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=302#L300)

## Indices and weights used in the count

Write a relative lattice index as $[B:B\cap A]$, with the value zero when the relative index is infinite, as in the source. [Column lattices and relative indices](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean#l33-submoduleindex_collattice_div)

### L305 Filling.IndexBelow

The set $\mathrm{IndexBelow}(j)$ consists of indices with $0\le a<o$ and $a<j$. It has $\min(j,o)$ elements. [Lean source · Select the initial indices of the hyperbolic frame](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=305#L305)

### L313 Filling.xRows

The matrix $xRows(Z)$ retains the first $o$ rows and all columns of $Z$. For the frame pairing over the number field, these rows pair $\gamma F$ with the standard basis vectors of $X$. [Lean source · Take the first block of the frame matrix](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=314#L311)

### L318 Filling.paddedLeading

For a square matrix $Z$, keep its rows indexed by $a<j$ and replace the others by the corresponding rows of the identity. Denote the resulting square matrix by $P_j(Z)$. [Lean source · Complete the leading block with identity rows](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=318#L316)

### L320 Filling.det_paddedLeading

Partition the indices after the first $j$. The lower left block of $P_j(Z)$ is zero and the lower right block is the identity. Expanding along these identity rows leaves the leading principal minor of order $j$, so $\det P_j(Z)=D_j(Z)$. This includes $j=0$ and $j=n$. [Lean source · Padding with identity rows preserves the leading minor](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=323#L320)

### L327 Filling.frameMiddle

Take the columns of $\gamma$ with frame indices and project them to the rows of $M$. The resulting matrix consists of the middle parts of $\gamma f_a$. [Lean source · Middle coordinates of the frame image](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=327#L325)

### L331 Filling.latticeDisc

For $V\subseteq X_0$, let $L_c$ be the part of the class lattice in $X_0$. Take the discriminant of $L_c\cap V$ with the metric given by the Gram identity for $\mathrm{classCoordX}_0(c)$. [Lean source · Apply the sublattice discriminant to the specified class lattice](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=331#L329)

### L335 Filling.frameValueIndex

Let $B$ be the image of the finite completion of $L_c\cap V$ under the map pairing each column with the frame $kF$ of the relative position $k$. Let $A$ be the integral column lattice of $xRows(Z(k))^*$ scaled by the idèle $a$. The relative index of the frame values is $[B:B\cap A]$. [Lean source · The two lattices of pairing values and their relative index](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=337#L333)

### L341 Filling.xRowsIndex

Let $B$ be the integral column lattice obtained by conjugate transposing the first $o$ rows of $Z(k)$, and let $A$ be the column sublattice from the first $\min(j,o)$ rows. The index is $[B:A]$, with the same convention for an infinite index. [Lean source · Index of the lattice generated by the leading rows](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=342#L339)

### L348 Filling.saturationIndex

Take the isotropic columns of $F$ and $kF$. Let $A$ be their integral span and $B$ the lattice of all integral vectors in their finite-adelic span. The saturation index is their relative index. [Lean source · Intersect the span with the integral vectors to obtain the saturation](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=349#L347)

### L353 Filling.pairInvariant

Take the intersection of the links for $\gamma,\gamma'$, restrict to pairs with both last coordinates zero, and project to the first copy of $X_0$ to obtain $V$. Put $k=h_c^{-1}\gamma_fh_{c'}$. Multiply the discriminant of $L_c\cap V$, the frame-value index with $a=1$, and the saturation index of $k$. [Lean source · Product of the three factors](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=354#L351)

### L357 Filling.termElem

For a fixed left class $c$, send the pair $p=(c',\gamma)$ to its finite relative position $h_c^{-1}\gamma_fh_{c'}$. [Lean source · Relative position of a term](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=357#L356)

### L361 Filling.minorNorm

Take the absolute field norm of the leading principal minor of order $j$ of $Z(\gamma)$ and divide by $N^{2f(j-o)_+}$. The denominator is $N^{2f}$ at $j=o+1$ and one at all lower levels. [Lean source · Normalize the full frame minor](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=362#L359)

### L366 Filling.classGauge

The numerator is the maximum of the product of the infinite-place absolute values of the global discriminant and $N^f\mathrm{minorNorm}(j,\gamma)$. The denominator is the product of the two $\mathrm{xRowsIndex}$ values for $k$ and $k^{-1}$. [Lean source · The gauge of a term in a residue class](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=367#L364)

### L371 Filling.IsNearRep

Require $\gamma$ to be near and equal to the chosen representative of its double coset $\mathcal U_c^0(g)\gamma\mathcal U_{c'}^0(g)$. Nearness means there is an infinite-adelic group element $y$ such that both $y$ and $\gamma_\infty^{-1}y$ satisfy the frame box and cutoff conditions at every place. [Definition of a near term](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l106-fillingboxedpoints "Starts at the first subsection for these definitions or lemmas") · [Lean source · The double coset representative condition](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=371#L369)

### L375 Filling.invPowWeight

For a natural-valued function $m$, the weight of a term $p$ is the real reciprocal of $m(\mathrm{termElem}(p))^k$, viewed as an extended nonnegative real. The real reciprocal at zero is defined to be zero. [Lean source · Inverse power of an index function on relative positions](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=375#L373)

### L380 Filling.termWeight

Given a level $j$, codimension index $i$, terms $p,p'$, and subspace $V$, let $O$ be the frame-value index of $p$ and $D$ the saturation index of $p'$. The weight is

$$
M_i^{-1}\operatorname{disc}(L_c\cap V)^{-k-1}
\bigl([\widehat{\mathcal O}:g\widehat{\mathcal O}]^{\min(j,o)}O\bigr)^{-k}D^{-k},
$$

Here $M_i=\mathrm{countWeight}(i)$, and the reciprocals use the preceding convention. [Lean source · The four reciprocal factors of the weight](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=383#L377)

### L387 Filling.pairWeight

If $\gamma,\gamma'$ belong to the same residue over the same ordered pair of classes and are both chosen near representatives of level $j$, use the preceding weight for the common-link projection $V$ just defined, with $i=k-\dim_E V$. For other pairs the weight is zero. [Lean source · Conditions for applying the weight](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=389#L385)

### L393 Filling.IsLabelledTerm

The term $(c',\gamma)$ must be a chosen near representative at level $j$. It must also lie over a residue $s$, with the second coordinate of $s$ equal to the specified $t$ in the set decomposition of $G_q$ as the product of $G_q/\overline{\mathcal S}$ and $\overline{\mathcal S}$ from the chosen coset representatives. [Lean source · Nearness, level, and Bessel coordinate of the residue](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=395#L391)

### L401 Filling.HasLevel.minorNorm_pos

Level $j$ implies that the leading principal minor of order $j$ is nonzero. Its field norm is nonzero and therefore has positive absolute value. The denominator $N^{2f(j-o)_+}$ is positive as well. [Lean source · Nonvanishing of the minor gives a positive normalized norm](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=402#L401)

### L404 Filling.HasLevel.inv

The inversion lemma for normal forms gives the same normal form level for $\gamma^{-1}$. Unitarity gives $Z(\gamma^{-1})=Z(\gamma)^*$, so the leading minors are conjugated. This preserves their nonvanishing and the discriminant formed from the two squared absolute values in the field. Hence the inverse also has level $j$. [Inversion preserves normal form](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l34-isnormalforminv) · [Lean source · Check the minors and discriminant under inversion](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=405#L404)

### L407 Filling.HasLevel.paddedLeading_mul_inv

The padded determinant formula gives $\det P_j(Z(\gamma))=D_j(Z(\gamma))\ne0$. Thus the matrix is invertible and its product with its inverse is the identity. [Lean source · Obtain the inverse using the level's nonvanishing condition](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=408#L407)

### L413 Filling.HasLevel.exists_shared_frame_vector

Suppose $b\ge j$. The shared-vector lemma for normal form lets us prescribe the coefficients on the right at indices $\ge j$. Choose the tail of the unit column $\mathbf e_b$ to get $Fx=\gamma Fy$. Pair against the first $j$ vectors $e_a$ of the frame. The left side vanishes, so the first $j$ entries of $Z(\gamma)y$ are zero. The remaining rows of the padded matrix read the tail of $y$, giving $P_j(Z(\gamma))y=\mathbf e_b$. Invertibility gives $y=P_j(Z(\gamma))^{-1}\mathbf e_b$, so this column combination is the shared vector. [Lemma · Prescribe the trailing coordinates of a shared vector in normal form](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l38-fillingexists_frameimage_eq_of_isnormalform) · [Lean source · Identify the vector with column $b$ of the padded inverse](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=418#L410)

### L425 Filling.xRows_conjTranspose_mul_eq

Let the column matrix $B$ satisfy the two orthogonality conditions. The first makes the $e_a^*$ rows of $B$ zero and makes $B$ orthogonal to the $ke_a$. The second, via the two $z$ pairing formulas, also makes $B$ orthogonal to $kz$. The pairing $h(k f_b,B)$ has only the contribution from the upper hyperbolic coordinates of $B$ and that from the middle coordinates. Moving the upper contribution to the other side gives

$$
xRows(Z(k))^*(-B_{\mathrm{top}})
=(kF)_{\mathrm{mid}}^*T B_{\mathrm{mid}}.
$$

[Lean source · Separate the upper and middle coordinates using orthogonality](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=429#L422)

## Box partitions and separation of frames

### L443 Filling.frameVector_sub_eq_sum

Suppose $\gamma F,\gamma'F$ agree away from the upper hyperbolic rows. Their difference in column $b$ is a linear combination of the $e_a$. Embedding the matrix at $v$ and changing basis makes the coefficient $\Phi_v((\gamma-\gamma')_{e_a,f_b})s_{v,b}/s_{v,a}$. Left multiplication by $y^{-1}$ sends each $e_a$ to $\mathrm{frameVector}(y,a)$, giving the expansion of the frame difference. [Proof · Rescale the matrix entries at infinity](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l323-fillingrattoinf_apply) · [Lean source · Expand the difference in the upper frame columns](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=447#L442)

### L453 Filling.isBoxPartition_epsilon

Fix the class $c$. First show that for any tuple of unipotent elements $t=(t_v)_v$ at infinity there is a rational $u\in\mathcal U_c(g)$ for which every frame entry of $t_vu_{\infty,v}$ has absolute value at most $b^{60o+91}$. Process the entries in descending order of row index. On and below the diagonal the bound already holds. To adjust entry $(a,j)$ with $a<j$, use the preceding single-row Eichler transformation with a form supported at $f_j$ and taking value $-Nx$ there, for a suitable $x\in E$. If $x$ is integral, the form is integral on the class lattice. In the case $f_j=z$, one lattice basis vector has $z$ coordinate $1/N$, and the factor $N$ preserves integrality. [Lean source · Induct on the entries by row and verify integrality of the single-row form](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=467#L454)

At $v$, right multiplication by the Eichler transformation subtracts $r_v\Phi_v(x)$ from entry $(a,j)$, where $r_v=gN s_{v,j}/s_{v,a}\ne0$. The other columns are unchanged, as are the entries of column $j$ in rows $>a$, since the previous frame matrix is upper unitriangular. The entries already processed are among those preserved. Divide the entry to be canceled by $r_v$ to get the approximation target at each infinite place. The adelic approximation lemma gives one integral $x$ with error at most $(2f)^2|\Phi_v(\varpi)|$ at each place. By $|s_{v,j}/s_{v,a}|\le1$, $g\le b^{22}$, $N\le b^{60n}$, $|\Phi_v(\varpi)|\le b$, and $2f\le b$, the corrected entry is at most $b^{60o+91}$ in absolute value. [Proof · Adelic approximation with an integrality condition](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l116-exists_rat_near_of_mem_differentideal) · [Lean source · In the new basis the transformation is a single column operation](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=479#L468)

Let $\theta$ map elements of $\mathcal U_c(g)$ to their frame matrices at all infinite places. The unipotent elements preserve the span of the frame, making $\theta$ a homomorphism with kernel $\mathcal U_c^0(g)$, the subgroup fixing each frame vector. Write $q$ for a quotient element and $u$ for a representative. For a given $y$, let $I_y(q)$ indicate the condition

$$
\|y_v^{-1}u_{\infty,v}f_j\|\le b^{60o+92}\,\mathrm{besselSize}(y_v)
\qquad\text{for all }v,j .
$$

The condition depends only on $q$. For fixed $q$, continuity of the norm and Bessel size makes $I_y(q)$ measurable as a function of the infinite-adelic point. [Lean source · The indicator on the quotient and its measurability](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=491#L480)

For each $y_v$ choose $t_v\in\mathcal U$ with $\|t_v y_v\|\le\mathrm{besselSize}(y_v)$. The preceding construction gives one common $u$. Each $(t_vu_{\infty,v})f_j$ is a combination of the $n$ frame vectors with coefficients bounded by $b^{60o+91}$. Apply $(t_v y_v)^{-1}$ and use $n\le b$ and equality of the operator norms of a unitary-group element and its inverse for the normalized form. This gives a $q$ with $I_y(q)=1$. Conversely, $I_y(q)=1$ bounds every entry of $\theta(q)$ after applying $y_v$ to the bounded vectors. The matrices belong to a compact set, so the finiteness lemma for frame matrices in compact sets leaves only finitely many such $q$. [Lemma · Choose a unipotent element realizing the Bessel-size bound](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le) · [Proof · Finiteness of class frame matrices in a compact set](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l332-fillingfinite_classunip_inter_compact) · [Lean source · The sum of the indicators is positive and finite](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=504#L496)

Set $\omega(y)=I_y(1)/\sum_q I_y(q)$. The denominator is finite and at least one, so $\omega$ is measurable and $0\le\omega\le1$. If $\omega(y)\ne0$, then $I_y(1)=1$. When $y_v$ also lies in the cutoff region, $\mathrm{besselSize}(y_v)\le b^{6n+2}$. Each frame norm at that place is therefore bounded by $b^{60o+92+6n+2}\le b^{2n^2}$, using $o\ge10^5$. Left multiplication by the frame-fixing unipotent subgroup or by $\mathcal H$ preserves Bessel size and fixes $u_{\infty,v}f_j$, which is in the frame span. Thus it preserves the indicators. [Lean source · Box support inside the cutoff and left invariance](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=505#L486)

For $u_0\in\mathcal U_c(g)$, the indicators satisfy $I_{(u_0)_\infty y}(q)=I_y(u_0^{-1}q)$. The denominator is invariant under this permutation. So $\omega((u_0)_\infty y)$ has numerator $I_y(u_0^{-1})$. Given any nonnegative weights summing to one in each $\mathcal U_c^0(g)$ coset, group the sum over the whole group by cosets to obtain $\sum_q I_y(q^{-1})/\sum_q I_y(q)=1$. Thus $\omega$ satisfies all the box partition conditions, and the function picked by the choice operator satisfies them as well. [Lean source · Reindex the sum by cosets of the kernel](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=495#L486)

[Lean source](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=505#L453)

### L507 Filling.tsum_classCutoff_eq_one

The class cutoff is the product of the box partition and the counting cutoff of $\mathcal U_c^0(g)$. Fix $y$ and let $a(u)$ be the counting cutoff at $u_\infty y$. Its sum over each coset $\mathcal U_c^0(g)u$ is one by the defining property of the counting cutoff. Use $a$ as the weight in the box partition identity to get total class cutoff one over $\mathcal U_c(g)$. [Lean source · Use the counting cutoff as the coset weight](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=508#L507)

### L513 Filling.tsum_classCutoff_box_le

For every $p$ in the weight support, let $k_p$ be its right class, $c$ the common left class, and $s$ the common residue, with $\delta_p^{-1}\gamma_p\in\mathcal U_{k_p}(g)$. Write $F_p$ for the tuple of frames $y_v^{-1}(\gamma_p)_{\infty,v}F$ at infinity and put $R=b^{2n^2}$. By hypothesis each component norm is at most $R$, all differences $F_p-F_q$ lie in the real subspace $V$, and $w_p\le x\beta_{k_p}((\delta_p)_\infty^{-1}y')$. [Lean source · The hypotheses on weights, frames, and their differences](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=518#L510)

First show that $\|F_p-F_q\|<1/(NR)$ implies $F_p=F_q$. Put $\eta=\gamma_p^{-1}\gamma_q$, a term over $(k_p,1,k_q)$. Each frame-pairing difference $Z(\eta)_{ab}-Z(1)_{ab}$ is an algebraic integer. At an infinite place its image, multiplied by $s_{v,a}s_{v,b}$, is the Hermitian pairing of column $a$ of $F_p$ with column $b$ of $F_q-F_p$. Since $J_1$ has operator norm one and $|s_{v,a}s_{v,b}|\ge1/N$, each original pairing difference at infinity has absolute value less than $NR/(NR)=1$. The norm of an algebraic integer then gives $Z(\eta)=Z(1)$. [Lemma · An algebraic integer small at every embedding is zero](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l18-eq_zero_of_norm_%CF%86) · [Lean source · Bound each pairing difference strictly below one](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=556#L535)

These pairing identities show that the $e_a^*$ and $z$ rows of $\eta F-F$ vanish. Unitarity preserves each frame column's Hermitian self-pairing. Once the $e_a^*$ and $z$ coordinates are fixed, the positive definite norm of the remaining $X_0$ component must vanish. Hence the frame difference is supported on the $e_a$ rows. Its entries in these rows are algebraic integers because the relative position is integral and the two class changes of basis preserve the rows and frame columns being read. [Lean source · Use the Gram identities and positive definiteness to eliminate the other rows](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=556#L540)

Proceed downwards through the remaining $e_a$ rows. Put $z_v=(\gamma_p)_{\infty,v}^{-1}y_v$. By the cutoff condition choose $t_v\in\mathcal U$ with $\|t_vz_v\|\le b^{6n+2}$. Apply $t_vz_v$ to $F_q-F_p$. Since $t_v$ acts on the frame by an upper unitriangular matrix, the larger rows already eliminated make no contribution to row $a$, and the diagonal coefficient is one. Undo the change of basis scales to bound the original entry by

$$
b^{6n+2}\,b^{23o}\,\|F_q-F_p\|\le R\,\|F_q-F_p\|<1 .
$$

Here $b^{23o}$ bounds the inverse scale ratio, and $6n+2+23o\le2n^2$. The algebraic integer norm again forces the difference in this row to vanish. Induction proves equality of the frames. [Lean source · Eliminate the small differences one row at a time by triangularity](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=549#L540)

Group by $F_p$. For two terms with the same frame the class-level criterion gives $k_p=k_q$ and $\gamma_p^{-1}\gamma_q\in\mathcal U_{k_p}^0(g)$. Fix a representative $p$ of the group. Then $u_q=\delta_q^{-1}\gamma_p\in\mathcal U_{k_p}(g)$, and $q\mapsto u_q$ is injective since $(k_q,\delta_q)$ is injective on the index set. Each weight is bounded by $x\beta_{k_p}((u_q)_\infty(\gamma_p)_\infty^{-1}y')$. The cutoff sum over the entire class unipotent group is one, giving group weight at most $x$. [Lemma · Equal frames force equal classes and a quotient fixing the frame](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l309-fillingtermsovereq_and_mem_classunip%E2%82%80) · [Lean source · Inject into the unipotent group and use cutoff normalization](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=532#L521)

For nonempty support, subtract one fixed frame. The distinct frames now lie in the ball of radius $2R$ in $V$ and are separated by at least $1/(NR)$. The packing bound gives at most $(1+4NR^2)^{\dim_\mathbb R V}$ of them. By $N\le b^{60n}$, $R=b^{2n^2}$, $b\ge1000$, and $n\ge10^5+1$, we have $1+4NR^2\le b^{6n^2}$. Multiply the group count by the bound per group. If the support is empty the total weight is zero. [Lean source · Bound the packing constant and obtain the final power](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=534#L520)

[Lean source](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=556#L513)

### L558 Filling.exists_classUnip_mul_mem_boxedPoints

If every place satisfies the cutoff, the sum of the class cutoffs is one, giving some $u\in\mathcal U_c(g)$ with $\beta_c(u_\infty y)\ne0$. The box partition factor is then nonzero. Unipotent left multiplication preserves Bessel size, so $u_\infty y$ still satisfies the cutoff, and support of the box partition puts it in the frame box at each place. [Lean source · Choose a nonzero term in the sum](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=561#L558)

### L563 Filling.measurable_classCutoff

The two factors of the class cutoff are the measurable counting cutoff and the measurable box partition function. Their product is measurable. [Lean source · Measurability of the product](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=564#L563)
