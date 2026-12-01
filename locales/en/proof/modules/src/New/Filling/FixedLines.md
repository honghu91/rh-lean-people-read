# Bounds on the finite-place phase integral when frame vectors are fixed

Let $K_T$ be the integral unitary group at the finite places $T$, with principal congruence subgroup $C_T=K_T(g)$. For any $C_T\le Z\le K_T$, write $M(Z)$ for its volume in the Haar measure of the level. Set

$$
Q(Z)=\int\left|\int_Z\chi_g(yxy^{-1})\,dM(y)\right|^2dM(x).
$$

Here $\chi_g$ is the additive character of the simple-root sum on $\mathcal U K_T(g)$, extended by zero. Fixing a specified nonzero frame vector at one chosen place yields a factor $b^{-6k}$ in the upper bound for $Q(Z)/M(Z)$, where $k=|\kappa|$. [The phase function](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l23-integralplacephase) · [Intermediate subgroups and the bottom-level phase integral](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l69-levelintermediategroup "Starts at the first subsection for these definitions or lemmas")

Haar measure at the finite lattice levels is computed by convolution through the levels. The volume bounds for the integral unitary group enter the phase estimates below. [Lower bound for the integral unitary group volume](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l240-integralplaceisstdlevelle_stackmeasure_boxset)

### L19 Filling.volume_nonunits_le

Suppose each place in $T$ is a chosen place or its conjugate. Put $R_T=\prod_{w\in T}\mathcal O_w$, of additive volume one. A nonunit has at least one nonunit local component, so the nonunit set is contained in the union

$$
\bigcup_{w\in T}\left(\varpi_w\mathcal O_w\times\prod_{j\ne w}\mathcal O_j\right),
$$

Here $\varpi_w$ is a uniformizer at $w$. The set for $w$ has volume $q_w^{-1}$ as an additive subgroup of index $q_w$. [Lean source · Covering the nonunits by local maximal ideals](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=27#L19) · [Lean source · Computing the volumes using the local residue cardinalities](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=34#L32)

Each of the two auxiliary primes has $f$ chosen places, so $|T|\le4f$. The norms of these places and their conjugates are at least $b^{10}$. By subadditivity of volume and $f\le b/1000$ we obtain

$$
M_{\mathrm{add}}(R_T\setminus R_T^\times)\le4f\,b^{-10}\le b^{-9}.
$$

Also $b\ge1000$ implies $b^9\ge2$. [Lean source · Summing over the places and bounding their number](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=31#L28)

[Lean source](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=34#L19)

### L40 Filling.IsFillingLevel.exists_intermediateGroup_one_prime

Suppose $g^{-1}$ is integral outside $T_0$. With no designated place, take $Z=K_T$ and the bound is equality. If $w$ is designated, let $q_0$ be its residue field cardinality and suppose $T=T_0\cap\{w,\bar w\}$. Since $g$ has positive additive order at $w$, its inverse $g^{-1}$ is nonintegral there. Thus $w\in T_0$ and $w\in T$. The projection from the global integral lattice stabilizer $K$ to the components in $T$ is a surjection $p:K\to K_T$, since each local integral unitary element extends by identity matrices at the other places. [Extending a local unitary element by the identity](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l78-exists_toplaces_eq) · [Lean source · The image and the selected place](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=58#L40)

Let $H\le K$ be the subgroup fixing the indicated nonzero vector in the prescribed reduction at $w$. For the conjugate direction, convert the reduction by the inverse transpose followed by Gram matrix conjugation. Since $w\in T$, the matrices in $p^{-1}(C_T)$ reduce to the identity at $w$, so $p^{-1}(C_T)\subset H$. Set $Z=p(H)$. Then $C_T\le Z\le K_T$ and it contains the $T$-components of all global matrices satisfying the fixed-vector condition. [Converting between the two reduction directions](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l119-idorinvadjoint) · [Lean source · Constructing the intermediate subgroup as the image of the stabilizer](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=61#L52)

Since $H$ contains $\ker p$, we have $[K_T:Z]=[K:H]$. Surjectivity of reduction and the automorphism for the conjugate direction identify the index with the stabilizer index of one nonzero vector in $\mathrm{GL}_r(\mathbb F_{q_0})$. The inclusion of frame coordinates is injective, so the given coordinates do specify a nonzero vector. The general linear group acts transitively on nonzero vectors, making the index $q_0^r-1$. Thus

$$
M(Z)=\frac{M(K_T)}{q_0^r-1}.
$$

[Stabilizer index of a nonzero vector](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l103-index_stabilizer_gl_vector) · [Lean source · Subgroup index and Haar volume](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=80#L73)

Write $n=o+1$, $D=10^{10}n^4$, and $t=k-D$. The parameter bounds give $k\ge3D+12$. The bottom-level phase bound and the nonunit volume estimate give

$$
Q(Z)\le M(Z)M(C_T)\bigl(M(Z)+b^{-9(t+1)}2^{-n}\bigr).
$$

For $K_T$, retain only the part $x\in C_T$ of the outer integral. The subgroup $C_T$ is normal in $K_T$, so the phase in the inner integral is always one there. Thus $Q(K_T)\ge M(K_T)^2M(C_T)$. Also $M(K_T)\ge2^{-n}$. [Upper bound for the bottom-level phase integral](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l387-integralplaceisstdlevelfloorzeroform_le_main_term) · [Exact integral on the principal congruence subgroup and the full volume lower bound](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l133-integralplaceisstdlevelfloorzeroform_on_conggroup) · [Lean source · Applying the nonunit estimate and the principal-layer integral](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=69#L63)

The dimension for the general linear group is $r=k+2o+1$, and $q_0\ge b^{10}$. Since $q_0^r-1\ge q_0^{r-1}\ge b^{10k}$, we have $b^{6k}M(Z)\le b^{-4k}M(K_T)\le M(K_T)/2$. Also $9(t+1)-6k=3k-9D+9\ge1$, giving $b^{6k-9(t+1)}2^{-n}\le M(K_T)/2$. Add the two estimates and substitute in the upper and lower bounds for the phase integrals. This gives $Q(Z)M(K_T)b^{6k}\le Q(K_T)M(Z)$. [Basis indices of the whole space](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l51-shapebesselindex) · [Lean source · Using the exponent and size bounds on the two terms](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=81#L70)

[Lean source](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=81#L40)

### L86 Filling.IsFillingLevel.exists_intermediateGroup_lines

Partition $T$ according to the places at which vectors must be fixed. Each designated $w$ gives a block $T\cap\{w,\bar w\}$, and one more block contains the other places. The chosen places are distinct and none is the conjugate of another, so the blocks are disjoint and conjugation-stable. Apply the preceding lemma to each block. Use the single-place stabilizer on a designated block and the full integral group otherwise, yielding the groups $Z_i$. [Lean source · Partitioning into conjugation-stable blocks and choosing a subgroup on each](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=100#L86)

Taking components gives a unitary group isomorphism $G_T\simeq\prod_iG_{T_i}$. The inverse assembles matrices on their original places, with the unitary identity holding block by block. Integrality, principal congruence, and unipotence are all componentwise conditions. The global additive character is the product of the block characters, since the zero-extended blocks add up to the original adele. The support condition $x\in\mathcal U K_T(g)$ holds exactly when it holds in every block. On the support, the simple-root sum and the character factorize. Hence $\chi_{g,T}(x)=\prod_i\chi_{g,T_i}(x_i)$. [Lean source · Decomposing the groups, principal level, and phase](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=127#L101)

Let $Z$ be the preimage of the product of the $Z_i$. Under the isomorphism the global Haar measure is a positive scalar $a$ times the product of the block Haar measures. Thus $M(Z)=a\prod_iM_i(Z_i)$. The inner phase integral factors into the product of the inner block integrals and has the same scalar $a$. Its squared modulus contributes $a^2$, and the outer integral contributes a further $a$. Therefore $Q(Z)=a^3\prod_iQ_i(Z_i)$. The same formulas hold for $K_T$. [Lean source · Factoring volumes and the two integrations](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=140#L128)

Multiply the block inequalities. To recover the global $Q$ and $M$, multiply both sides by $a^4$. Each designated block contributes $b^{6k}$ and the other block contributes $1$. Thus

$$
Q(Z)M(K_T)b^{6k|S_g|}\le Q(K_T)M(Z).
$$

Each $Z_i$ contains its principal level and the corresponding components of the global points satisfying the fixed-vector conditions. Thus $Z$ has the required inclusions. [Lean source · Multiplying the block estimates and verifying membership](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=143#L141)

[Lean source](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=143#L86)
