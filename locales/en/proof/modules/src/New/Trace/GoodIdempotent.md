# Graded spaces, principal congruence level, and the good idempotent

To construct $Y_j$, give the rational Hermitian form by an explicit Gram matrix. Then adjust the finite lattice frame to obtain the specified reduction at the chosen places. Projecting the principal-level forms on $Y_0$ by the good idempotent of the finite group algebra gives the row space.

On an odd string, the lattice basis pairs its middle coordinate with the last coordinate outside the string in an integral Gram block. In the local group, the adjoint of Hall multiplication by a rank-one determinant character shows that the reflection average annihilates the row space. [Unimodularity of the graded lattice](/proof/notes?file=src%2FNew%2FSeesaw%2FFramesForY.lean#l15-isunimodular_gradedlatticebasis_gram) · [Annihilation by the reflection average](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l77-reflectionsum_mul_labelidem)

### L16 Shape.besselIndexEquiv

Keep the indices outside the string. Map its indices $0,\ldots,2\varrho$ in order to $e_0,\ldots,e_{\varrho-1},z,e_{\varrho-1}^*,\ldots,e_0^*$. The two sides and the middle go to disjoint parts of the index set. The numbering of each part is invertible, giving the bijection. [Lean source · The index bijection](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=19#L14)

### L27 Data.m_eq_two_mul_varrho_add_two

The data have $m=2^{a+1}\ge2$, an even number. In $\varrho=m/2-1$, the natural-number subtraction can be undone since $m/2\ge1$. Thus $m=2\varrho+2$. [Lean source · The relation between the lift count and string parameter](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=27#L25)

### L29 Logarithmic bounds on the string parameter

The scale makes $m$ at least $4$, hence $m/4\le\varrho\le m$. Put $X=\log x$. The bounds $e^{X/2}\le m\le2e^{X/2}$ give lower bound $e^{X/2-4}$ and upper bound $e^{X/2+2}$. These are the required logarithmic bounds. [Scale of the number of lifts](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l137-datale_m) · [Lean source · The lower and upper logarithmic bounds](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=30#L29)

### L34 Data.levelNorm_mem_and_notMem_of_mem_Q

Write $q_Q=\prod_{v\in Q}q_v$. If $w\in Q$, the integer $q_w$ belongs to the prime ideal of $w$, so $q_Q$ does as well. If $\bar w\in Q$, the same argument uses $q_{\bar w}=q_w$. By the assumed coprimality of $gN$ and $q_Q$, neither $g$ nor $N$ belongs to this prime ideal. Since $\bar\pi_G\pi_G=g$, the element $\bar\pi_G$ also lies outside it. [Lean source · Norms at conjugate places and the coprimality condition](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=36#L34)

### L40 Data.levelPlaces

Join the chosen places over $g_0,g_1$ with $Q$. The chosen family and $Q$ are each disjoint from their own conjugates. The preceding lemma makes $Q$ and its conjugate avoid the support of $\pi_G\bar\pi_G$. Therefore the union is disjoint from its conjugate and the combined indexing has no repetitions. Use the two index sets and their inclusion maps to define $\mathrm{LevelPlaces}$. [Lean source · Combining the two families of level places](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=42#L38)

### L46 Data.𝔪

Let $M$ be the product of the ideals of the chosen places. The modulus is $M^c$, multiplied by the ideal product $Q$ for the tame twist when the Boolean parameter is true. [Lean source · The modulus at both settings of the Boolean parameter](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=46#L44)

### L48 Data.nonempty_modulus_places

Take a chosen place $w$ above $g_0$. The product of chosen-place ideals satisfies $M\subseteq w$. For $c>0$ we have $M^c\subseteq M$. An additional integral ideal factor preserves containment in $w$. Hence $w$ is in the support of the modulus. [Lean source · A chosen place in the support](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=50#L48)

### L54 Data.chosenIdele

Use $(\bar\pi_G)$ as a modulus with support disjoint from its conjugate. At each place of the support take the specified power of a uniformizer to generate the local ideal, and take $1$ elsewhere. The resulting finite idèle generates the same modulus ideal in the integral adeles. [Lean source · Local generators of the chosen modulus](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=55#L52)

### L59 Data.ideleA

Set $a=\alpha/\overline{\mathrm{chosenIdele}}$, with $\alpha$ from the Weil data. The denominator generates the conjugate ideal $(\pi_G)$, so $a$ generates the fractional ideal of $\alpha$ divided by $(\pi_G)$. [Lean source · Definition of the idèle for the fractional ideal](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=59#L57)

### L62 Data.piIdele

Since $\pi\bar\pi=N>0$, the element $\pi$ is nonzero. Take its principal finite idèle, with each local component the natural image of $\pi$. [Lean source · Definition of the principal finite idèle](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=62#L61)

### L64 Data.piIdele_spec

The principal idèle map preserves multiplication and conjugation, so $N=\pi_{\mathrm{idele}}\overline{\pi_{\mathrm{idele}}}$. At a place of $\pi$, the additive valuation of $N$ is $1$, and the positive valuation of $\pi$ plus the nonnegative valuation of $\bar\pi$ equals it. Thus the valuation of $\pi$ is $1$. Elsewhere $\pi$ is a unit. The multiplicative valuations are therefore $\exp(-1)$ and $1$, respectively. The places of $\pi$ are disjoint from their conjugates, giving the split squarefree conditions. [The level prime at the split places](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l30-dataissplitlevel_piplaces) · [Product of the conjugate level integers](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l182-dataπ_mul_star) · [Lean source · The valuations of the principal idèle](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=66#L64)

### L70 Data.latticeScale

For the idèle $a$, raise the norm-one quotient $a/\bar a$ to the power $\lceil(m-j)^+/2\rceil$. Its product with its conjugate is $1$, so the factor gives a norm-one scaling of the string lattice. For $j\ge m$ the exponent is zero. [Lean source · Definition of the lattice scale](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=70#L68)

### L74 Data.indexEquivY

For $j<m$, add $2\varrho+1-j$ string indices to the index set of $X_j$. At $j=0$ use the explicit string bijection above. For $j>0$, use $n_j=k+j(t+1)$, $m=2\varrho+2$, and $r=k+m-1$ to get

$$
n_j+(2\varrho+1-j)=r+jt=|Y_j|.
$$

Choose a bijection using the equal finite cardinalities. [Lean source · Construction of the index bijection](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=75#L72)

### L80 Data.exists_spaceY

If $j\ge m$, all grid signs are positive, so take the standard diagonal space. Suppose $j<m$. With the index identification above, use the rational Gram matrix $J=\mathrm{gradedGram}(N)$. The negative dimension of $Y_j$ is the negative dimension of the string of the indicated length. At each infinite place the explicit complex frame takes $J$ to the prescribed sign matrix, supplying the required infinite frames. [All grid signs are positive](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l116-datagridsigns_eq_one) · [Infinite-place frame](/proof/notes?file=src%2FNew%2FSeesaw%2FFramesForY.lean#l29-exists_frame_gradedgram) · [Lean source · The cases of a positive-definite space and a graded Gram matrix](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=84#L77)

At the finite places let $S$ be the graded lattice basis constructed from $a,\pi_{\mathrm{idele}},\mathrm{latticeScale}(j)$. The equality $\pi_{\mathrm{idele}}\overline{\pi_{\mathrm{idele}}}=N$ gives unimodularity of $S^*JS$ over the integral adeles. Integral orthogonalization gives an invertible integral $l$ making $Sl$ orthonormal. Lift the inverse reduction of $l$ at the chosen split places to an integral unitary matrix $u$. The lift $u$ preserves orthonormality, so take $k=lu$. The final finite frame is $Sk$, with $k$ reducing to $I$ at the chosen places. Together with the infinite frames it gives the specified Hermitian space and lattice. [Integral orthogonalization](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l83-exists_orthonormal_ô) · [Lean source · Correcting the finite frame at the chosen places](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=91#L85)

[Lean source](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=91#L80)

### L95 Data.spaceY

Choose a space from the preceding existence result, with its specified Gram matrix and finite frame. [Lean source · Choice of the graded space](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=95#L93)

### L97 Data.isStd_spaceY

Apply the chosen space's properties at $j=m$. The standard case applies, so the final space is standard. [Lean source · The standard-space instance at the final stage](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source#L97)

### L101 Data.spaceW

Take the diagonal Hermitian space on the row index set with diagonal entries $\mathrm{signsW}(j)$. Use the integral frame of that diagonal space. [Lean source · The signed space on the row indices](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=101#L99)

### L105 Data.principalForms

The signs of $V$ and the doubled parameter $2\varsigma$ determine the type kernel. Take the subspace fixed by the chosen principal congruence level acting with trivial level character. [Lean source · Type kernel and principal-level forms](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=106#L103)

### L111 Data.principalRep

The integral group preserves the principal-level forms, and its principal congruence kernel fixes them. Thus the action factors through reduction. The quotient is $\prod_w\mathrm{GL}_r(\kappa(w))$ at the chosen places, giving the complex representation. [Lean source · Action of the finite quotient group](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=111#L108)

### L115 Data.goodForms

Extend the finite group representation linearly to the group algebra. The good-form space is the image of the resulting linear operator for the good idempotent $e_0$. [Lean source · Image of the good projector](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=115#L113)

### L118 Data.rows

Apply the good-form construction to $Y_0$. The resulting subspace is the row space. [Lean source · Definition of the row space](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=118#L117)

### L121 Data.rowDim

The row dimension is the complex dimension of $\mathrm{rows}$. [Lean source · Definition of the row dimension](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=121#L120)

### L125 Data.auxPair

Use source $W_j$ and the positive-definite target obtained by adjoining $t$ rows. The positive source indices use their original order and the negative source indices use reverse order. At a fixed infinite place write $w=w_j(\tau)$. At height $h$, the positive column count is $\bigl(\varsigma_{h-1}-\max(\varsigma_h,\lfloor t/2\rfloor-w)-1\bigr)^+$ and the negative count is $\bigl(\min(\varsigma_{r-h-1},-w-\lfloor t/2\rfloor)-\varsigma_{r-h}-1\bigr)^+$. These formulas truncate successive differences of the row parameters by the two weight cutoffs. Use the combined level places and the product of the stage-$j$ lift character and $\vartheta$. Their tame parts are trivial off the combined support, and $t>0$ gives strict increase of rank. [Lean source · Source, target, weights, and tame support of the auxiliary pair](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=130#L123)

### L134 The final row space is standard

Since $k+m=r+1$, the positive cutoff for $W_m$ is $k+m-1=r$. Every basis index is less than $r$, so all signs are positive. The diagonal space is therefore standard. [Lean source · All signs are positive at the final stage](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source#L134)

### L138 Data.varsigma_add_w_gap

If $p+1<k$, then $\varsigma_p=\lfloor k/2\rfloor-1-p$. From $w_j\ge h=2h_2$ and $k<h_2$ we get $\varsigma_p+w_j\ge h_2$. These indices lie in the positive range.

For the remaining indices put $a=p+2-k$, so $\varsigma_p+w_j=h_2+w_j-w_a$. If $p<k+j-1$, then $a\le j$ and this is at least $h_2$. If $p\ge k+j-1$, then $a\ge j+1$. The gap $w_a-w_j\ge h$ gives an upper bound of $-h_2$. [Differences of the weights](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l108-dataw_add_gap_le) · [Lean source · The gap in the two index ranges](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=141#L136)

[Lean source](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=143#L138)

### L145 Data.hasGap_signsY_paramW

Apply the grid gap lemma at the original space $V$ with offset and both vertex indices zero. The base signs are $\mathrm{signsY}(0)$ and the doubled parameter is $\mathrm{paramW}$, giving the gap $h$. [Gap in the grid parameters](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l121-datahasgap_gridparam) · [Lean source · The gap for the initial signs](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=146#L145)

### L148 Data.hasGap_paramW

Distinctness and rank parity come from the preceding instance, since they depend only on the parameters. If two signs in $\mathrm{signsW}(j)$ differ, the row-weight bound gives one $\varsigma$ at least $-w_j+h_2$ and the other at most $-w_j-h_2$. The doubled parameters differ by at least $4h_2=2h$, satisfying the opposite-sign gap condition. [Lean source · Moving the gap bound to the row signs at each stage](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=149#L148)

### L154 Data.isCuspKernel_paramW

Assume each infinite-place parameter has gap $h$ for its specified signs. In rank $r$ the cusp-kernel criterion of order $h_2$ needs a gap at least $500r^3+h_2$. The data give $500r^3\le h_2$ and $h=2h_2$. The product of type kernels is therefore a cusp kernel of order $h_2$. [Cusp-kernel criterion](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l84-iscuspkernel_typekernel) · [Lean source · Applying the criterion to the type kernel](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=155#L151)

### L157 Finite-dimensionality at principal level

The principal congruence level is open, and the type kernel is cuspidal by the preceding lemma. The finite-dimensionality theorem for a fixed open level and cusp kernel gives finite dimension of $\mathrm{principalForms}$. [Lean source · Applying finite-dimensionality at the open principal level](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=158#L157)

### L166 Data.isCentralProj_e₀

The good idempotent $e_0$ is the sum of the tensor idempotents of the good tuples. Each is central and self-adjoint. Products between distinct tuples vanish, so only the individual squares remain when expanding $e_0^2=e_0$. Centrality and self-adjointness are inherited term by term. [Sum of orthogonal tensor idempotents](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l112-iscentralproj_tupleidem "Starts at the first subsection for these definitions or lemmas") · [Lean source · Central, self-adjoint idempotence](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=166#L164)

### L171 Data.reflectionSum_mul_e₀

Assume $\chi^{M_\omega}=1$ and that the linear form $l\ne0$. Its finite-field label root satisfies the same power condition, so the polynomial at that place of a good tuple excludes the root. The local reflection lemma gives $\mathrm{reflectionSum}(\chi,l)e_c=0$. For every good pure tensor, the product in the specified factor is zero, making the tensor product zero. Expand $e_0$ as the sum of these tensors to get the annihilation. [Roots excluded by good tuples](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l55-goodtuples) · [Local reflection annihilation](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l77-reflectionsum_mul_labelidem) · [Lean source · Annihilation of each tensor summand](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=174#L168)
