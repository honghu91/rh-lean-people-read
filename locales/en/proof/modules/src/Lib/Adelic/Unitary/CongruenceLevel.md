# Adelic congruence levels and local Iwahori decomposition

Let $E$ be a number field, $\widehat{\mathcal O}_E$ its ring of integral finite adeles, and $K_f$ the standard integral unitary subgroup. We construct levels from global moduli and finitely many residue conditions and compare their indices. Over a discretely valued field $F$, row elimination gives the local Iwahori decomposition and the operator product for dominant diagonal elements.

The global level construction uses the decomposition by support of local components. The local operators use an averaging identity that removes factors in a compact subgroup. [Support decomposition of the finite adelic unitary group](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l108-gfexists_supportedon_mul_trivialon) · [Removing subgroup factors in compact averaging](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean#l59-map_compactmean_of_factor)

## Global moduli and reduction at several places

### L34 GL_map_surjective

Suppose $f:R\to S$ is a surjective ring homomorphism that reflects units. Lift each entry of an invertible matrix over $S$ to $R$, giving a matrix $A$. The image of $\det A$ is the original determinant and is a unit. Reflection of units makes $\det A$ a unit, so $A$ is the required invertible lift. [Lean source · Lifting the entries and using the determinant criterion for invertibility](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=36#L34)

### L39 reduceGL

Apply the ring homomorphism from the local integers to the residue field to the entries of the invertible matrix. This gives $\operatorname{GL}_n(\mathcal O_w)\to\operatorname{GL}_n(k_w)$. [Lean source · Defining entrywise reduction of invertible matrices](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=39#L38)

### L41 reduceGL_surjective

The quotient map from the ring of integers to its residue field is surjective and reflects units. By L34 any invertible residue matrix lifts. Regard the lift as a local-field matrix invertible over the local integers to get the desired preimage. [Lean source · Applying the lifting result and passing to the local field](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=42#L41)

### L44 isUnit_algebraMap_finAdele

A nonzero algebraic integer $a$ has an inverse in the field $E$. Map the unit along $E\to\mathbb A_{E,f}$. The image of its inverse is the inverse of $a$ in the finite adeles. [Lean source · Mapping a nonzero number-field element as a unit](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=45#L44)

### L49 mem_span_iff_valuation_le

A finite adele $y$ belongs to $a\widehat{\mathcal O}_E$ exactly when $v(y_u)\le v(a_u)$ at every finite place $u$. This is the componentwise condition that $y_u=a_u x_u$ with $x_u$ integral. Since all $v(a_u)\le1$, this implies that $y$ is integral. At a place not dividing $a$ we have $v(a_u)=1$, so integrality of $y$ already gives the inequality there. It remains to impose $v(y_u)\le v(a_u)$ at the places dividing $a$. [Lean source · Splitting global ideal membership into local conditions](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=52#L47) · [The componentwise divisibility criterion for finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l107-exists_eq_mul_iff_v_le)

### L56 Kf.map_apply

The elements of $K_f$ have integral entries. When mapping the matrix to the target ring, its $(i,j)$ entry is the result of applying $f$ to the corresponding integral entry. [Lean source · Expanding the map on integral invertible matrices](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L56)

### L58 Kf.map_eq_one

The image matrix is $I$ exactly when the image of each entry equals the corresponding identity entry. Since $f$ is a ring homomorphism, this is equivalent to $f$ killing every difference $g_{ij}-I_{ij}$. [Lean source · Expressing equality to the identity entrywise](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=59#L58)

### L63 principalLevel

Define $K(a)$ to consist of the elements of $K_f$ with $g-I\in M_n(a\widehat{\mathcal O}_E)$. It is the inverse image of the integral general linear congruence subgroup in the finite adelic unitary group. [Lean source · Restricting the congruence subgroup to the unitary group](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=64#L61)

### L68 map_eq_one_of_principalLevel

If $g\in K(a)$ and $f(a)=0$, every difference entry is a multiple of $a$ and therefore maps to zero under $f$. By L58 the image matrix is the identity. [Lean source · Using closure of the kernel of a ring homomorphism under taking multiples](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=69#L68)

### L72 isOpen_congruenceGL_span

If $a\ne0$, multiplication by $a$ is a homeomorphism of the finite adele ring by L44. The image $a\widehat{\mathcal O}_E$ of the open subring $\widehat{\mathcal O}_E$ is open. Applying the finitely many matrix-entry conditions gives an open congruence subgroup in the general linear group. [Lean source · Using multiplication by a unit to send the integral ring to an open set](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=74#L72)

### L76 isOpen_principalLevel

The subgroup $K(a)$ is the preimage of the open congruence subgroup of L72 under the unitary group inclusion. This inclusion is continuous, so $K(a)$ is open. [Lean source · Taking the preimage of the open congruence subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=77#L76)

### L79 principalLevel_le_Kf

Membership in $K(a)$ requires membership in $K_f$, so $K(a)\subseteq K_f$. [Lean source · Reading the first condition in the principal level definition](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L79)

### L81 Principal congruence level for a nonzero modulus

If $a\ne0$, L76 gives openness and L79 gives containment in $K_f$. These give the level structure of the principal congruence subgroup. [Lean source · Combining openness with containment in the integral subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=82#L81)

### L84 principalLevel_le_of_dvd

If $b=ac$, then $b y=a(cy)$ and $cy$ is integral whenever $c$ and $y$ are integral. Thus a matrix difference entry divisible by $b$ also belongs to $a\widehat{\mathcal O}_E$, giving $K(b)\subseteq K(a)$. [Lean source · Multiplying an integral entry by the integral quotient of the moduli](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=86#L84)

### L89 exists_principalLevel_subset

Given an identity neighborhood in the finite adelic unitary group, choose a general linear neighborhood whose preimage in the unitary group is contained in it. The sets $M\widehat{\mathcal O}_E$ form a neighborhood basis at zero. Thus for some nonzero integer $M$ the general linear congruence subgroup lies in the chosen neighborhood. Its unitary preimage is $K(M)$, giving the required containment. [Lean source · Pulling back the general linear congruence neighborhood basis](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=92#L88) · [Congruence neighborhoods of the finite adelic general linear group](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l17-exists_congruencegl_subset)

### L94 Non-Archimedean group structure of the finite adelic unitary group

By L89 every identity neighborhood contains a principal congruence subgroup. By L76 this subgroup is open. The open subgroups therefore form a neighborhood basis at the identity. [Lean source · Choosing an open principal level in each identity neighborhood](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=95#L94)

### L97 Kf.reduceAt_eq_of_atPlace

If the component of $k$ at $w$ comes from the integral invertible matrix $t$, global entrywise reduction is the same as first taking that component and then reducing $t$. Both compute the residue of the same local integer in each entry. [Lean source · Identifying global reduction with reduction of the local component](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=98#L97)

### L100 Kf.reduceAt_eq_one_of_atPlace

Take $t=I$ in L97. Reducing the identity matrix gives the identity matrix. [Lean source · Substituting the identity local component](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=101#L100)

### L107 IsConjApart

For the family $w_i$, require the index-to-place map to be injective and every $\bar w_i$ to differ from every $w_j$. In particular each $w_i$ differs from its own conjugate. [Lean source · Recording injectivity and disjointness from the conjugate family](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=109#L105)

### L113 Kf.reduceFamily

Combining the reductions at the places gives $K_f\to\prod_i\operatorname{GL}_n(k_{w_i})$. Its $i$th component is reduction at $w_i$. [Lean source · Combining all the reduction homomorphisms](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=113#L111)

### L117 levelOf

Fix a subgroup $H$ in the product of residue groups. Take the inverse image of $H$ by reduction in $K_f$, then use the inclusion into the finite adelic unitary group to view the inverse image as a subgroup there. [Lean source · Constructing the level cut out by a residue subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=117#L115)

### L121 levelOf_le_Kf

The image in L117 is taken along the inclusion of $K_f$, so the level is contained in $K_f$. [Lean source · Bounding the image of the subgroup inclusion](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L121)

### L123 mem_levelOf

Expanding the image and inverse image in L117, an element $g$ belongs to the level exactly when $g$ can be regarded as an element of $K_f$ and its family of reductions belongs to $H$. [Lean source · Expanding subgroup image and inverse image](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L123)

### L127 levelOf.reduction

Include the level in $K_f$, then take the family of reductions. By L123 the image lies in $H$, so the codomain can be restricted to $H$. [Lean source · Restricting the domain and codomain of the reduction map](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=128#L126)

### L130 inf_trivialOn_le_levelOf

If $g\in K_f$ and every component at $w_i$ is $I$, L100 gives $I$ for each reduction. This family is the identity and belongs to every subgroup $H$. By L123 $g$ lies in the level. [Lean source · Sending local triviality at the designated places into the reduction kernel](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=131#L130)

### L133 principalLevel_le_levelOf

If the modulus $a$ lies in each prime ideal $w_i$, every reduction sends $a$ to zero. By L68 the family of reductions of any matrix in $K(a)$ is the identity and thus belongs to $H$. [Lean source · Passing from the global congruence to the reduction kernel at each place](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=134#L133)

### L138 isOpen_levelOf

For a finite index set, $\mathcal O_E/\bigcap_i w_i$ embeds into the product of the finite residue fields and is therefore finite. Its additive order $M$ is nonzero, and $M\cdot1=0$ in the quotient. Take $a=M$. It lies in each $w_i$, so by L133 the subgroup $K(a)$ is contained in the level. Since $K(a)$ is open, the level is a union of open cosets and is open. [Lean source · Taking the absolute norm of the intersection ideal and using openness of the principal level](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=140#L138)

### L142 A level cut out by finitely many residue conditions

L121 gives containment in $K_f$, and L138 gives openness. Thus the subgroup defined by the residue conditions is a level of the finite adelic unitary group. [Lean source · Combining the two conditions for a level](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L142)

### L144 relIndex_ne_zero_of_isLevel

The level $K$ is open in the compact group $K_f$. The open cosets cover $K_f$ and have a finite subcover, so only finitely many cosets occur. The identity coset occurs, so the relative index is nonzero. [Lean source · Using finite index for an open subgroup of the compact integral unitary group](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=145#L144)

### L150 reduceFamily_atSplit

Embed a local integral element $k$ at the split place $w_i$ and its inverse conjugate transpose at $\bar w_i$. Injectivity and disjointness from the conjugate family give components $I$ at all the other chosen places. Hence the $i$th reduction is $\bar k$ and the remaining reductions are $I$. [Lean source · Evaluating the split embedding at the designated place and all the others](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=152#L150) · [Definition of the split component embedding](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit)

### L154 exists_reduceFamily_eq

Given a residue family $s=(s_i)$, use L41 to choose a local integral invertible lift of each $s_i$ and embed it by L150. The family is finite, so take the product of the embedded elements. Each is supported at $w_i,\bar w_i$, so the product has the prescribed support and the residue family is exactly $s$. [Lean source · Lifting each component to prove surjectivity with the prescribed support](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=156#L154)

### L159 relIndex_levelOf

Pulling the level defined by $H$ back to $K_f$ gives the inverse image of $H$ under reduction. L154 makes reduction surjective. Cosets of the inverse image in $K_f$ therefore correspond bijectively to cosets of $H$ in the product of residue groups, giving equality of indices. [Lean source · Using the subgroup index of a preimage under a surjection](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=160#L158)

## Local reduction subgroups and Iwahori decomposition

Write $\mathcal O$ for the local valuation ring, $\mathfrak p=\{x:v(x)<1\}$, and $k=\mathcal O/\mathfrak p$. Here $v$ is the multiplicative valuation.

### L174 permGL

Associate to the permutation $\sigma$ the matrix $P_\sigma$ with $P_\sigma e_i=e_{\sigma(i)}$. Composing permutations corresponds to matrix multiplication, and the inverse matrix comes from the inverse permutation. [Lean source · Mapping permutations to invertible permutation matrices](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=174#L172)

### L176 permGL_mem_intGL

A permutation matrix and its inverse have entries only $0$ and $1$. These lie in any given subring $O$, giving integral invertibility. [Lean source · Using the same permutation matrix over the subring](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L176)

### L178 diagGL_mul_permGL

Both sides send $e_i$ to $t_{\sigma(i)}e_{\sigma(i)}$. Hence $D(t) P_\sigma=P_\sigma D(t\circ\sigma)$. [Lean source · Evaluating the diagonal and permutation actions on each basis vector](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L178)

### L187 permGL_mul_transvectionGL

The matrix $I+a E_{ij}$ adds $a$ times basis vector $i$ to basis vector $j$. Conjugating by the permutation matrix sends the affected indices to $\sigma(i),\sigma(j)$. Thus $P_\sigma(I+aE_{ij})=(I+aE_{\sigma(i),\sigma(j)})P_\sigma$. [Lean source · Reindexing the entries of the elementary matrix](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=188#L187)

### L190 The local ring structure of the valuation ring

The nonunits of the valuation ring are precisely the elements of valuation strictly below one, forming its unique maximal ideal. This gives the existing local-ring structure. [Lean source · Using the valuation ring's local-ring instance](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L190)

### L192 residue_eq_zero_iff_lt

The residue is zero exactly when the element lies in the maximal ideal. For the multiplicative valuation this says $v(a)<1$. [Lean source · Expressing vanishing of the residue as a valuation condition](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=193#L192)

### L195 residue_eq_one_iff_lt

The residue is $1$ exactly when $a-1$ has zero residue. By L192 this is $v(a-1)<1$. [Lean source · Applying the criterion to the difference from $1$](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=196#L195)

### L202 The residue field of a compact ring of integers is finite

The open cosets of the maximal ideal cover the compact valuation ring. A finite subcover gives finiteness of the residue field. Lean obtains this from the structure and finiteness instances for compact valuation rings. [Lean source · Using the compact valuation ring structure and residue-field finiteness](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L202)

### L206 residuePreimage

Suppose the property $P$ for integral invertible matrices is equivalent to membership of the reduction in a residue subgroup $H$. Take the inverse image of that subgroup. It contains the principal congruence subgroup reducing to $I$. The latter is open by the conditions $v(g_{ij}-I_{ij})<1$, so the subgroup containing it is open. [Lean source · Constructing the residue preimage and using the open principal congruence subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=210#L204)

### L214 blockParahoric

Give each index its block number $b(i)$. When $b(j)<b(i)$, require the $(i,j)$ entry of the integral matrix to belong to $\mathfrak p$. After reduction these are exactly the block upper triangular conditions. The subgroup is therefore the inverse image of the residue parabolic. [Lean source · Taking the residue preimage of the block parabolic subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=215#L212)

### L222 dominantTorus

The dominant diagonal monoid consists of $t\in(F^\times)^n$ with $i\le j\Rightarrow v(t_i)\le v(t_j)$. The identity tuple satisfies this property, and multiplying the valuations of two such tuples preserves the inequalities. [Lean source · Preserving valuation monotonicity under multiplication](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=223#L220)

### L226 isCompact_residuePreimage

The complement of an open subgroup is a union of other open cosets, so the subgroup is closed. The group in L206 lies in the integral invertible group, which is compact when the local ring of integers is compact. Its closed subset is therefore compact. [Lean source · Taking a closed subgroup inside the compact integral general linear group](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=228#L226)

### L230 Compactness of the block parabolic preimage

L214 is a special case of L206. With the subspace topology, the compactness in L226 gives a compact space. [Lean source · Obtaining the compact space structure on the block level](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L230)

### L234 proIwahori

Define $I_1$ as the preimage of the upper unitriangular residue group. Its matrices and inverses are integral, their entries below the diagonal reduce to zero, and the diagonal entries reduce to $1$. [Lean source · Defining $I_1$ by the upper unitriangular residue group](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=235#L232)

### L237 Compactness of the pro-p Iwahori subgroup

The subgroup $I_1$ is a residue preimage as in L206. By L226 it is compact when the ring of integers is compact. [Lean source · Applying compactness of residue preimages to $I_1$](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L237)

### L240 isOpen_proIwahori

Apply L206 to the upper unitriangular residue group to obtain openness. [Lean source · Obtaining openness of this residue preimage](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L240)

### L244 IsExponent

Write $P$ for averaging over $I_1$. A linear form $\ell$ satisfies the exponent relation if $\ell(\rho(D(t))P x)=\xi(t)\ell(x)$ for each dominant $t$ and vector $x$. The case $t=1$ gives $\ell P=\ell$, which is equivalent to $I_1$-invariance of the form by invariance of averaging. On fixed vectors the condition is the eigenvalue relation for the diagonal action. [Lean source · Defining the exponent identity with $I_1$ averaging](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=245#L242)

### L249 IsIwahoriEigen

The vector $x$ is required to be nonzero and fixed by $I_1$. For every dominant $t$, applying $\rho(D(t))$ and then averaging must give $\xi(t)x$. [Lean source · The three requirements on a common eigenvector](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=250#L247)

### L254 normAbsChar

Let $q$ be the order of the residue field. The normalized local absolute-value character sends $x\in F^\times$ to the complex unit $q^{-\operatorname{ord}(x)}$. The identity $\operatorname{ord}(xy)=\operatorname{ord}(x)+\operatorname{ord}(y)$ gives multiplicativity. [Lean source · Applying the integer-power addition law to the valuation exponent](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=255#L252)

### L259 torusChar

Index the coordinates by $i=0,\ldots,N-1$. Twist each character $\theta_i$ by $|\cdot|^{N-1-i}$ and form the product character $t\mapsto\prod_i\theta_i(t_i)|t_i|^{N-1-i}$. The coordinate twists can be inverted. The product character recovers its factors by restriction to single coordinates. Thus the assignment is bijective. [Lean source · Twisting the component characters and applying the product-character equivalence](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=260#L257)

### L262 torusChar_mulSingle

If only coordinate $i$ is $x$, all other characters take value $1$ at the identity. The product therefore reduces to $\theta_i(x)|x|^{N-1-i}$. [Lean source · Eliminating the factors at the identity coordinates](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=264#L262)

### L267 exists_proIwahori_coe_eq

Suppose every entry of $M$ is integral, its entries below the diagonal belong to $\mathfrak p$, and its diagonal entries are $1$ modulo $\mathfrak p$. Then $\bar M$ has determinant $1$. By the local unit criterion, $\det M$ is an integral unit. Hence $M$ is invertible over the ring of integers and its reduction satisfies L234, giving the required element of $I_1$. [Lean source · Recovering integral invertibility from the upper triangular reduction with unit determinant](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=270#L267)

### L273 mem_proIwahori

If $g\in I_1$, the definition gives integral entries, entries below the diagonal in $\mathfrak p$, and diagonal differences from one in $\mathfrak p$. Conversely L267 gives an element of $I_1$ with the same matrix from these three conditions. The underlying matrix determines the group element. [Lean source · Passing between the three entrywise conditions and subgroup membership](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=275#L273)

### L281 mem_proIwahori_iff_of_unitriangular

If $g$ is already upper unitriangular, the conditions below the diagonal and on the diagonal hold automatically. The integrality condition in L273 only needs to be checked strictly above the diagonal. [Lean source · Removing the known zero entries and diagonal ones](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=282#L281)

### L284 transvectionGL_mem_proIwahori

The elementary matrix $I+aE_{ij}$ changes only the off-diagonal entry at $(i,j)$. If $v(a)<1$, its reduction is $I$. If $v(a)\le1$ and $i<j$, its reduction is upper unitriangular. Both conditions give membership in $I_1$. [Lean source · Checking the valuation at the single modified entry of the elementary matrix](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=285#L284)

### L288 diagGL_mem_intGL

If every diagonal entry has valuation $1$, it and its inverse are integral units. Thus the diagonal matrix and its inverse are both integral. [Lean source · Checking integrality of the diagonal matrix and its inverse entrywise](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L288)

### L290 v_diag_eq_one_of_mem_proIwahori

For $g\in I_1$, write $g_{jj}=1+\delta$ with $v(\delta)<1$. The unequal-valuation case of the non-Archimedean inequality gives $v(g_{jj})=1$. [Lean source · Using the valuation of $1$ plus a term of strictly smaller valuation](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=291#L290)

### L298 exists_iwasawa_bruhat

For $g\in\operatorname{GL}_n(F)$, eliminate rows from the largest row index upward. In the current row $i$, take a nonzero pivot of maximal valuation, breaking ties by the smallest column index $p(i)$. Earlier pivot columns already vanish in the current row. The current row is nonzero by invertibility, so the pivot uses a new column index. In each row $r<i$, subtract $M_{r,p(i)}/M_{i,p(i)}$ times the current row to clear this column. Each operation multiplies on the left by an upper unitriangular matrix. It preserves the cleared entries above earlier pivots because the current row has zeros in those earlier columns. [Lean source · Inducting from the last row with the leftmost pivot of maximal valuation](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=310#L301)

The resulting matrix is $M=u^{-1}g$ with $u$ upper unitriangular. Let the $i$th diagonal entry of $D$ be $M_{i,p(i)}$, and let $P$ be the permutation matrix of $p^{-1}$. The row of $k=P^{-1}D^{-1}M$ indexed by $p(i)$ is row $i$ of $M$ divided by its pivot. Maximality of its valuation gives integral entries, the pivot on the diagonal is $1$, and the entries to its left have valuation strictly less than $1$. Hence $k\in I_1$ and $g=uDPk$.

If the original $g\in I_1$, then at each step the diagonal entry has valuation $1$ and the entries to its left have valuation strictly less than $1$. Thus the pivot in each row is its diagonal entry. The elimination coefficients are integral, and the elementary operations are in $I_1$ since their off-diagonal entries are strictly above the diagonal. The intermediate matrices therefore stay in the subgroup. It follows that $u\in I_1$ and all strictly upper entries of $u^{-1}g$ have been cleared. [Lean source · Moving the pivots to the diagonal and proving lower triangularity for the $I_1$ case](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=313#L311)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=313#L298)

### L315 diagGL_conj_mem_proIwahori

Suppose $g\in I_1$ and $g_{ij}=0$ when $v(t_i)>v(t_j)$. The $(i,j)$ entry of $D(t)gD(t)^{-1}$ is $t_i g_{ij}t_j^{-1}$. At every nonzero entry the scaling factor has valuation at most $1$. This preserves integrality and the strict bound below the diagonal. The diagonal entries are unchanged, so the conjugated matrix lies in $I_1$. [Lean source · Preserving the Iwahori conditions entrywise under diagonal conjugation](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=318#L315)

### L320 exists_unipotent_conj_mem_proIwahori

For $g\in I_1$, the additional conclusion of L298 gives $u^{-1}g$ lower triangular and still in $I_1$, with $u$ upper unitriangular in $I_1$. If $t$ is dominant and $v(t_i^{-1})>v(t_j^{-1})$, then $i<j$. That entry of $u^{-1}g$ is zero. Hence L315 with $t^{-1}$ gives $D(t)^{-1}(u^{-1}g)D(t)\in I_1$. [Lean source · Applying inverse diagonal conjugation to the remaining lower triangular factor](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=323#L320)

### L325 conj_unitriangular_mem_proIwahori

Let $t$ be dominant and $g\in I_1$ upper unitriangular. If $v(t_i)>v(t_j)$, then $i>j$, so $g_{ij}=0$. By L315, $D(t)gD(t)^{-1}\in I_1$. [Lean source · Applying dominant diagonal conjugation to the upper triangular factor](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=327#L325)

### L333 iwahori_operator_mul

Write $P$ for averaging over $I_1$, let $x$ be fixed by $I_1$, and let $t,t'$ be dominant. By L320 every $k\in I_1$ is $k=uD(t')aD(t')^{-1}$ for an upper unitriangular $u$ in $I_1$ and $a\in I_1$. By L325, $D(t)uD(t)^{-1}\in I_1$. Thus

$$
P\rho(D(t)kD(t'))x
=P\rho(D(t)uD(t)^{-1})\rho(D(tt'))\rho(a)x
=P\rho(D(tt'))x.
$$

The right-hand side is independent of the inner averaging variable $k$. Averaging over $k$ gives $P\rho(D(t))P\rho(D(t'))x=P\rho(D(tt'))x$. [Lean source · Removing the subgroup factors under compact averaging](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=338#L331) · [The identity for removing factors in the average](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean#l59-map_compactmean_of_factor)

### L342 iwahoriHeckeHom

The image of $U_t=P\rho(D(t))$ lies in the $I_1$-fixed space, so it restricts to a linear endomorphism there. L333 gives multiplicativity, and averaging $P$ is the identity on fixed vectors, giving the identity condition. Hence $t\mapsto U_t$ is a monoid homomorphism. [Lean source · Restricting the averaged action to the invariant space](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=344#L340)

## Open kernels and index bounds for congruence levels

### L358 char_eventually_eq_one

For a continuous circle character on a non-Archimedean group, take the open semicircle $\{e^{i\theta}:|\theta|<\pi/2\}$ centered at the identity. Continuity and the open-subgroup neighborhood basis give an open subgroup $K$ whose image lies in this arc. For $k\in K$, the values $\chi(k)^r=\chi(k^r)$ are in the arc for all positive integers $r$. If the initial argument has nonzero absolute value $\alpha>0$, choose the least $r$ with $r\alpha\ge\pi/2$. Then $r\alpha<\pi$, contradicting membership in the arc. Hence $\chi$ is identically $1$ on $K$. [Lean source · Using an open subgroup and the condition that all powers stay in a small arc](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=361#L356)

### L363 card_GL_le

For a finite commutative ring $R$, the map from invertible matrices to their underlying matrices is injective. There are $|R|^{n^2}$ matrices of size $n\times n$, giving the upper bound for the order of the invertible group. [Lean source · Counting finite matrix coordinates and using injectivity of the underlying matrix map](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=364#L363)

### L366 dvd_iff_reduceAt_eq_zero

Suppose $a$ has discrete order $1$ at each place dividing it and $y$ is an integral finite adele. By L49, $a\mid y$ is equivalent to $v(y_w)\le\exp(-1)$ at these places, which by discreteness is $v(y_w)<1$. This is exactly vanishing of the residue of $y$ at that place. [Lean source · Turning the valuation exponent of the modulus into vanishing of reduction](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=369#L366)

### L371 mem_prod_finPlace_iff

If the place family is injective, each pair of different prime ideals consists of distinct maximal ideals and is coprime. A finite product of pairwise coprime ideals equals their intersection. Membership is therefore equivalent to membership in every prime ideal in the family. [Lean source · Using equality of product and intersection for pairwise coprime ideals](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=372#L371)

### L376 dvd_iff_Ô

If a nonzero algebraic integer $a$ divides an integer $b$ in $\widehat{\mathcal O}_E$, the quotient in the finite adeles must be the image of $b/a$ in $E$. That image is integral at every finite place, so $b/a\in\mathcal O_E$ and $a$ divides $b$ in $\mathcal O_E$. Conversely the ring homomorphism preserves divisibility. [Lean source · Canceling $a$ in the finite adeles and testing integrality of the number-field element](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=377#L376)

### L381 bijective_quot_Ô

Let $I$ be an ideal of the integral finite adeles with contraction $J\subseteq\mathcal O_E$. Suppose $J$ contains a nonzero $a$. The map $\mathcal O_E/J\to\widehat{\mathcal O}_E/I$ is injective because the contraction is exactly $J$. For any integral finite adele $x$, congruence approximation gives a global integer $b$ such that the difference $b-x$ belongs to $a\widehat{\mathcal O}_E\subseteq I$. The class of $b$ maps to the class of $x$, giving surjectivity. [Lean source · Using contraction for injectivity and approximating each residue class by a global integer](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=383#L379) · [Approximation modulo a nonzero ideal](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l118-exists_dvd_sub_algebramap)

### L387 map_under_Ô

Extending the contraction gives an ideal contained in $I$. Conversely, for $x\in I$ choose a global integer $b$ with $b-x\in a\widehat{\mathcal O}_E$. Since the image of $a$ is in $I$, the difference lies in $I$ and $b$ lies in the contraction. Its extension contains both the image of $b$ and the ideal $a\widehat{\mathcal O}_E$, so it contains $x$. [Lean source · Using an integral representative whose difference lies in the extended ideal](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=389#L385)

### L391 card_Ohat_quot_span

By L376 the contraction of $a\widehat{\mathcal O}_E$ is $(a)$. L381 gives the quotient bijection. Thus the integral finite-adele quotient has cardinality $\left|\mathcal O_E/(a)\right|$, the absolute norm of $(a)$. [Lean source · Identifying the contraction of the principal ideal and counting the quotient](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=392#L391)

### L397 relIndex_principalLevel_le

Put $R=\widehat{\mathcal O}_E/a\widehat{\mathcal O}_E$. Reduce entries on $K_f$ to $\operatorname{GL}_n(R)$. By L58 the kernel consists of matrices with $g-I\in M_n(a\widehat{\mathcal O}_E)$, namely $K(a)$. The relative index is the cardinality of the image of reduction and at most $\left|\operatorname{GL}_n(R)\right|$. L363 and L391 give

$$
[K_f:K(a)]\le |R|^{n^2}
=\operatorname{N}((a))^{n^2}.
$$

[Lean source · Applying the kernel index and the cardinality bound for the general linear group](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=402#L394)
