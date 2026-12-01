# Group orders, lattices, and projections for apt labels

### L15 g_pow_sub_one_dvd_chosenGroupOrder

For $1\le d\le D.rD.t$, the integer $M_k=D.\mathrm{chosenGroupOrder}$ is divisible by the product of the $\mathrm{GL}_d$ orders at the chosen places. Fix one chosen place above $g_i$, whose residue field has size $g_i$. The $j=0$ factor of $|\mathrm{GL}_d(\mathbb F_{g_i})|=\prod_{j=0}^{d-1}(g_i^d-g_i^j)$ gives $g_i^d-1\mid M_k$. [Lean source · A factor of the order of a finite general linear group](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=20#L14)

### L24 ellVal_le_crudeUnit

Divisibility gives $v_\ell(g_i^d-1)\le v_\ell(M_k)$. Adding the nonnegative term $2^{-\ell}$ in the budget gives the desired bound. [Lean source · Taking valuations of the divisibility relation](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=26#L22) · [Divisibility of the group order](#l15-g_pow_sub_one_dvd_chosengrouporder)

### L28 card_le_of_subset_placesAboveG

Every place above a designated prime is either chosen or the conjugate of a chosen place. Two copies of the chosen places, mapped by the identity and conjugation respectively, therefore cover $T$. There are $2D.f$ chosen places, so $|T|\le4D.f$. [Lean source · Covering by two copies of the chosen places](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=31#L28)

### L33 exists_chosen_notMem_placesDividing

The two designated rational primes are distinct, so choose one different from $\ell$, so $g_i\ne\ell$ and take a chosen place $w$ above it. The residue characteristic is $g_i$, so the place lies off $\ell$. Splitting gives $q_w=g_i$. [Lean source · Choosing a place away from the coefficient prime](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=36#L33)

### L44 IsLatticeIn.exists_algHom

The lattice condition gives a single matrix $P$ whose conjugation takes each scalar extension of $u(g)$ to $R(g)$. Compose the entrywise inclusion $M_n(O)\to M_n(\overline{\mathbb Q}_\ell)$ with this conjugation, giving an injective $O$-algebra map $F$ with $F(u(g))=R(g)$. Trace and determinant commute with the coefficient inclusion and are invariant under conjugation, so $F$ preserves both. [Lean source · Coefficient inclusion followed by conjugation](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=48#L41)

### L50 IsLatticeIn.continuous

The topology on $O$ is induced by its inclusion into $\overline{\mathbb Q}_\ell$, and the same is true entrywise for matrices. A fixed change of basis of the continuous representation $R$ is continuous and gives the entrywise inclusion of $u$. Hence $u$ is continuous. [Lean source · Checking continuity in the induced topology](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=51#L50)

### L53 IsLatticeIn.eq_one

Use the injective map $F$ constructed above. If $R(g)=I$, then $F(u(g))=I=F(I)$, hence $u(g)=I$. [Lean source · Descending the identity matrix to the lattice](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=54#L53) · [Construction of the injective map $F$](#l44-islatticeinexists_alghom)

### L56 IsLatticeIn.trace_eq

Take the injective map $F$ for the stable lattice. Since $F$ preserves trace and $F(u(g))=R(g)$, the image of $\operatorname{tr}u(g)$ in $\overline{\mathbb Q}_\ell$ is $\operatorname{tr}R(g)$. [Matrix-algebra inclusion for a stable lattice](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l44-islatticeinexists_alghom) · [Lean source · Equality of traces after extending coefficients](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=57#L56)

### L64 IsApt.card_le

Aptness of the auxiliary pair gives $\#n=\#r+O.\mathrm{rankDiff}\le D.r+D.t$. The data satisfy $D.r+1=D.k+D.m$ and $D.m\ge1$, so $D.r+D.t\le D.k+D.m(D.t+1)=D.n(D.m)$. This implies the required upper bound $2D.n(D.m)$. [Lean source · Comparing the ranks and the rank difference](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=65#L64) · [Definition of the rank function](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l116-datan)

### L67 IsApt.isSymmetric_tupleProj

The tuple of labels defines a central projection in the finite group algebra. The finite group acts unitarily for the inner product summed over classes, so the action of this central projection, $\operatorname{tupleProj}(O,c)$, is self-adjoint. [Lean source · Applying self-adjointness of a central projection to the label tuple](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=68#L67) · [Adjoint formula for the action of a finite group projection](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l86-auxpairinnerat_groupalgaction)

### L70 IsApt.tupleProj_eq_self_of_mem_range

The group-algebra action is multiplicative, so the action $e_c$ of the label idempotent satisfies $e_c^2=e_c$. Every $y$ in its range has the form $y=e_cx$, and therefore $e_cy=e_c^2x=y$. [Lean source · An idempotent fixes its range](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=71#L70)

### L73 IsApt.range_tupleProj_mem_invtSubmodule

At a place off the level, the spherical Hecke operator uses translations only at that place. The lifts of the label group elements are supported at the chosen level places. The supports are disjoint, so the translations commute. The Hecke operator consequently commutes with the label group action and with its linear combination $e_c$. If $y=e_cx$, then $H_w(X)y=e_cH_w(X)x$ is still in the projection range. [Lean source · Commutation for disjoint supports and invariance of the range](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=77#L73)

### L79 frequently_isSplit_notMem_places

Places of prime norm occur frequently in the cofinite filter. Deleting the finitely many level places of the auxiliary pair and their conjugates preserves this property. In this field a place fixed by conjugation has square norm, so a place of prime norm is split. This gives infinitely many split places off the specified level places. [Lean source · Applying the prime-norm result in the cofinite filter](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=81#L79) · [Frequency of places of prime norm](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l274-frequently_prime_q) · [Square norm for a place fixed by conjugation](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean#l23-stablyunramexists_sq_eq_q_of_inert "Starts at the first subsection for these definitions or lemmas")
