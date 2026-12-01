# Line comparison, height of untwisted lifts, and detection of good forms

## Conjugation and the flat comparison pair

### L29 cmSign_star

Each infinite place corresponds to the embedding chosen in the CM type and its conjugate. The sign is $1$ on the chosen embedding and $-1$ on the other one. Complex conjugation interchanges them, so $\operatorname{cmSign}(\bar\sigma)=-\operatorname{cmSign}(\sigma)$. [Lean source · The two embeddings at each infinite place](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=30#L29)

### L35 isRowType_auxPair

Fix $1\le j\le m$. At the embedding $\sigma$ the $q$-th jump is $u=\lfloor t/2\rfloor-\operatorname{cmSign}(\sigma)(\varsigma_q+w_j)$, with $0\le q<r$. If $q+1<k$, then $\varsigma_q=\lfloor k/2\rfloor-1-q$. Substitute this and use $k\le t$ to get $|\operatorname{cmSign}(\sigma)u+w_j|\le t$, the high-window condition. The remaining $q$ correspond to $i=q+2-k\in[1,m]$. For these, $\varsigma_q=h_2-w_i$ and hence $\varsigma_q+w_j=h_2+(j-i)h$. The half-gap and the size bounds give $h_2/2\le |u|\le h_2^2$, the low-window condition. The high window lies at distance greater than $2h_2^2$ from zero. Thus each embedding has at most $r+1-k=m$ jumps of absolute value at most $2h_2^2$. Multiplication by $k\le r$ gives the required low-jump bound $rm$. Finally, the jumps at $\sigma$ and $\bar\sigma$ for the same $q$ sum to $2\lfloor t/2\rfloor\ge0$, so at most one of each pair is negative. Counting the $r$ pairs bounds the total number of negative jumps by $r$. [The low and high jump windows and their count conditions](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l64-isrowtype) · [The two formulas for the row parameters](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l126-datarowparameter) · [Lean source · Bounds from the two cases of the row parameter](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=41#L32)

### L44 Data.eSign

The exponent for the positive sign is $e_+=m$, and for the negative sign it is $e_-=\lfloor m/2\rfloor$. [Lean source · Definition of the exponents](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=44#L43)

### L47 Data.heckeCount

The point for the unsigned term is $7\lfloor m/2\rfloor+\lfloor k/2\rfloor$. Since $m,k$ are even, it is $(7m+k)/2$. [Lean source · Definition](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=47#L46)

### L51 Data.linePair

Fix the lift index $j$. Form three pairs of a character and an evaluation point. The unsigned pair has $\nu=\mu_j^0\upsilon^n$ and $z=\mathrm{heckeCount}$, with $n=j+\lfloor(t-11m-1)/2\rfloor$. The negative weight parameter of $\nu$ is $w_j(\tau)-n$. For a sign $s$, take $\nu=\upsilon^{-e_s}\chi^{sj}$ and $z=e_s$, with negative weight parameter $e_s$ at every place. Their tame parts are trivial away from the chosen places. The data bounds give $1\le z\le t$ and place each negative weight parameter between $z$ and $4b$, so all three pairs satisfy the definition. [Lean source · The three pairs and the parameter bounds](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=59#L49)

### L63 Data.heckeValueProd

For each $(\nu,z)$ from L51, take $\mathrm{lValueProd}((\nu\vartheta^{s})^{-1},z)$ with the chosen and twisting places removed. Multiply the three values. Only the negatively signed term uses $s=-1$, and the other two use $s=+1$. [Lean source · The product of three terms](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=65#L61)

### L73 Data.exists_isFlat

Let the finite index set $n$ have size $2z$ with $4\le2z\le t_D$. Take a character $\chi$ of infinite weight zero whose tame part is supported at the chosen places. Put $\nu=\chi\,\upsilon^{-z}$, where $\upsilon=\mathrm{upsilonU1}$ has weight $1$ at every infinite place and trivial tame part. Then $\nu$ has weight $-z$ everywhere and has the same tame part as $\chi$. Taking $z$ as the evaluation point and each negative weight parameter gives $\mathrm{rankTwist}(\nu,n)=\nu\upsilon^z=\chi$. The condition $2z=|n|$ and the rank bounds give the required lift rank. Having negative weight parameter $z$ at each place gives flatness. The remaining weight bound follows from $z\le t_D$ and the size of the data. [Lean source · Adjusting the infinite weight by a character of weight one](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=78#L71)

## Height gain from the untwisted lift

### L83 Data.heightLe_norm_trivialLift_sq

**Claim.** For a rank-one pair $p$ at stage $j$, the squared norm of the untwisted lift $u_p$, taken as a constant family, has height bounded above by

$$
B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau)).
$$

Choose a flat pair $q$ with the same lift rank as $p$ and trivial rank-twisted character. Set $I_q=\mathrm{intAlgPart}_q(1)$. It is nonzero, and the squared norm of the trivial lift is nonzero. Take the common auxiliary factor $H=I_q/\|u_p\|^2$. At every finite embedding, $H\|u_p\|^2=I_q$. The integral measure lemma bounds the local absolute value of $I_q$ by $1$, so every local logarithmic bound can be zero. [Construction of a flat pair](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l73-dataexists_isflat) · [Integral measure bound at the trivial character](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l40-datatamecharisintegralmeasurenorm_apply_one_le) · [Nonvanishing of the normalized algebraic part](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l137-datapairintalgpart_ne_zero) · [Lean source · Choice of the flat pair and the common auxiliary factor](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=89#L80)

Consider any complex field automorphism. If its restriction to the base imaginary quadratic field $K$ is the conjugate embedding, compose on the left with complex conjugation. The resulting automorphism fixes $K$ and has the same absolute value on every image. Thus we can compute the trivial lift norms for $p,q$ with the same automorphism fixing $K$. Their lift ranks agree, so the common constant in the norm formula cancels. The flat pair has zero weight difference and error at most $4f$. The rank-one pair has error at least $-4f$. Therefore

$$
\log|\sigma(\|u_q\|^2)|-\log|\sigma(\|u_p\|^2)|
\le 8f-\sum_\tau \operatorname{jetSize}(c_p(\tau)-p.z).
$$

The normalization of $I_q$ adds $\log(\mathrm{chosenGroupOrder})+8fq.z\log g_{\mathrm{Prod}}$ to the conjugate logarithmic bound. The rank-one condition and size bounds give $w_0(\tau)\le c_p(\tau)-p.z$. Apply the jet size comparison with zero additional shift to bound $\operatorname{jetSize}(w_0(\tau))$ by the corresponding subtracted term. Since $\log(\mathrm{chosenGroupOrder})+8f q.z\log g_{\mathrm{Prod}}+8f\le B_0$, the logarithm of the absolute value of each conjugate of the same $H$ satisfies the required height bound. [Logarithmic norm formula for untwisted lifts of equal rank](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean#l52-datapairlog_norm_map_norm_sq_triviallift) · [Computing absolute values using automorphisms fixing the imaginary quadratic field](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l37-parametersexists_algequiv_norm_eq) · [Comparison of jet sizes](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l55-datajetsize_le_add) · [Lean source · Normalization and comparison of jet sizes](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=95#L87)

[Lean source](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=95#L83)

## The twisted kernels lie on one line

### L107 Data.cosetKernelSum_eq_fNatural

Fix a choice $i$ and factor its residue matrix as $i_1=uw$ modulo the common squared modulus, where $w$ is the row-fixing matrix. Relabel the carrier and the padded $W_j$ by their positive and negative indices to obtain the signature decomposition. The characters satisfy

$$
\mathrm{bigChar}(\vartheta,j)\upsilon^m
=\mathrm{twistedChi}(\vartheta,j)\,\mathrm{carrierChar}(j).
$$

The cardinality of $\mathrm{DetIndex}$ supplies the infinite weight needed for the complementary-rank exchange. Use the short rows selected by $i$ as the upper block in the explicit matching. This supplies the class sum on the stacked side and the matching polynomial on the other side. In the relabeled variables, the negative-negative block gives the negative factor of $\mathrm{linePoly}$ and the positive-positive block gives its positive minors and paired determinants of the short rows. Together they give the polynomial in $F_i^\natural$. The common carrier class sum and the block summation identity then express its period as a double class sum on the definite side. [Explicit complementary-rank matching](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l112-explicit_matching) · [Lean source · Multiplying the characters and checking the matching polynomial](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=125#L101)

The remaining finite datum on the definite side is a sum of trace characters over a general linear group. If $A$ fixes $w$, then $i_1A=uwA=uw$. Cyclic invariance $\operatorname{tr}(AB)=\operatorname{tr}(BA)$ gives left invariance of this datum under $A$. The row-stabilizer change of level transfers the class sum to the row-fixing level for $w$ and transfers the character into the column datum. Expand the stacked polynomial in the positive Weyl basis. Each term has a positive basis polynomial and a complementary coefficient, the latter being $\mathrm{linePolyCoords}$. The direct-sum kernel formula identifies the constant kernel of the added negative block, the flat block, and the carrier class sum as the coordinates of $\mathrm{lineMultiplier}$. The remaining outer sum is $\mathrm{cosetKernelSum}$ at the row-fixing level. [Change of level by a row stabilizer](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l80-stdclasssum_rowstabilizer_eq) · [Expansion of the stacked polynomial in its leading-column coordinates](/proof/notes?file=src%2FNew%2FFilling%2FFillingData.lean#l26-datastdclasssum_carrierxi_eq_linemultiplier) · [Lean source · Changing the level and recombining the three kernel blocks](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=148#L126)

The squared-modulus factor has three $L$-value denominators. Two come from the common carrier and correspond to the two signs by the character identity above. The third comes from the explicit matching and corresponds to the unsigned pair. Substituting the evaluation points, infinite weights, and tame supports identifies them with L51 and L63. The other factors are independent of the twist. Thus there is one common $C$ and a scalar $c_\vartheta$ for each twist whose squared modulus is $C/\mathrm{heckeValueProd}(j,\vartheta)$, and $F_i^\natural=c_\vartheta\,\mathrm{cosetKernelSum}(w,\mathrm{lineMultiplier}_{\vartheta,i})$. [Lean source · Identifying the three $L$-value factors](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=155#L149)

[Lean source](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=157#L107)

## Detecting good forms with products of kernels

### L163 Data.goodForms_mem_rapidOfLevel

Good forms belong to a type space with cuspidal kernels, so they are rapidly decreasing. If $a$ is a multiple of $\bar\pi_G$, the principal congruence level modulo $a$ lies in the chosen level and fixes the form. These two properties put the form in the required space of rapidly decreasing forms of fixed level. [Lean source · Cuspidal kernels and the inclusion of principal levels](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=165#L163)

### L169 Data.mul_fNatural_mem_rapidOfLevel_and_hol

Take the trivial twist and apply L107 with $u=I,w=i_1$. This expresses $F_i^\natural$ as a linear combination of kernels from the definite space. For each kernel times a good form $F$, the kernel-product decay lemma gives rapid decay and invariance under the common principal level $\bar\pi_G^2$. Thus $F F_i^\natural$ has both properties. For holomorphy, the positive Fock polynomial of the highest weight vector has the required type by the matching parameters. Its compact-group translates span the weight space, and the Weil action is compatible with substitution of the Fock letters. Hence the full kernel sum is holomorphic, with weight $\mathrm{conjHolWeight}-\mathrm{kernelWeight}$ at the infinite places. [Lean source · The trivial-twist identity, highest weight vectors, and the type kernels](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=182#L167)

### L190 Data.tableTheta

For each double coset on the small definite space at principal level modulo $\bar\pi_G^2$, use the standard inclusion datum at its representative. Conjugate the table entry and form its polynomial in the negative Fock letters. Conjugate the resulting kernel value and sum over the classes to define $\theta^\circ(\zeta)$. [Lean source · Theta function of a table](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=193#L188)

### L199 Data.eq_zero_of_integral_fNatural_tableTheta

Suppose a good form $F$ satisfies the following identity for every $i,\zeta$

$$
\int \overline{F F_i^\natural}\,\theta^\circ(\zeta)=0.
$$

Injectivity of the auxiliary lift implies that its composition with its adjoint on the source level space is injective. That level space is finite dimensional, so the composition is surjective. Thus every $F$ can be obtained by auxiliary descent from a form on the target. Compatibility of the harmonic polynomials in the descent with the holomorphic data shows that $\bar F$ has holomorphic weight $k=\mathrm{conjHolWeight}$. Put $w=\mathrm{kernelWeight}$. By L169, each $F_i^\natural$ has holomorphic weight $k-w$. The two weights satisfy the dominance, gap, and size conditions for isolation. [Injectivity of the auxiliary lift](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l147-dataauxlift_injective) · [Gap and size bounds for the two weights](/proof/notes?file=src%2FNew%2FExchange%2FGridModuli.lean#l78-dataconjholweight_kernelweight_bounds) · [Lean source · Obtaining the conjugate form's holomorphic weight via auxiliary descent](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=214#L195)

Suppose $F\ne0$. Choose a nonzero near-maximum point of $\bar F$. Twice its absolute value bounds the function globally. At any point $z$ where the absolute value is at least the near-maximum value, the first minimum meets the threshold for the carrier approximation. Hence a combination $K=\sum_i c_i F_i^\natural(z\,\cdot)$ with coefficients depending on $z$ approximates the fixed function $K_0$. Let $M_w$ be the product of holomorphic principal minors for the weight. To use isolation we must prove $\int\overline{\bar F(z u)}K(u)M_w(u)\,du=0$. The global functions are linear combinations of products of $F$ with the $F_i^\natural$, each rapidly decreasing at the common principal level. The stable-range reproducing formula for the small space expresses the convolution at infinity as finitely many global kernel periods. For each class and basis polynomial, choose a table supported at that class that gives the prescribed Weyl basis polynomial. Conjugating the hypothesis makes that period vanish. Every term is integrable, so the finite sum and hence the convolution vanish. [First-minimum bound at points above a near maximum](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean#l27-exists_near_max) · [Stable-range reproducing formula for the small-space theta kernel](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean#l100-reproducing_formula_modkernel) · [Lean source · Near maxima, approximation, and stable-range reproduction](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=229#L215) · [Lean source · Single-class tables and vanishing periods](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=236#L230)

The isolation lemma gives $|K_0(1)|\le(4(5b)^{7\nu}+1)\epsilon$, contrary to the strict reverse inequality from the carrier approximation. Therefore $F=0$. [Isolation at a near maximum](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l62-isolation) · [Strict bound in the carrier approximation](/proof/notes?file=src%2FNew%2FRows%2FNaturalFormNear.lean#l65-dataexists_fnatural_approx)

[Lean source](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=236#L199)
