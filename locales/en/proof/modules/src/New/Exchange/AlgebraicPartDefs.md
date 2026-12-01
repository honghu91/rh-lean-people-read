# Weights of auxiliary lifts, rank-one theta kernels, and algebraic normalization

We first verify the parameters of the row spaces and terminal weights. We then lift the trivial character of the rank-one group using a theta kernel whose integral is a class sum. [The conjugate norm of the rank-one lift](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean#l52-datapairlog_norm_map_norm_sq_triviallift)

### L20 Data.card_Y_le

The space $Y_j$ adds $j$ blocks of $t$ coordinates to the original $r$ row coordinates, giving rank $r+jt$. Using $r=k+m-1$ and $j\le m$ gives $r+jt\le k+m(t+1)=n_m$. [Lean source · Count the rank](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=21#L20)

### L25 Data.isHCParam_Y

Set $k_0=k-1$ and $N=r+mt=k_0+m(t+1)$. Fix an archimedean place and write $\varsigma_p=\mathrm{rowParameter}(\tau,p)$. For decreasing-order position $p$ define the candidate parameter by

$$
L_p=2\bigl(\varsigma_{\min(p,k_0)}-(p-k_0)^+\bigr)
-(h-t-1)\left(2\left\lfloor\frac{(p-k_0)^+}{t+1}\right\rfloor
+\min\!\left((p-k_0)^+\bmod(t+1),1\right)\right).
$$

To identify the Harish–Chandra parameter for the terminal column counts $\kappa_Y$ and determinant exponent $e_m$, compute the successive differences. For $p\ge k_0$, each block of length $t+1$ has an extra drop of $h-t-1$ at the first step and at the transition to the next block. Elsewhere the drop is $2$. The two jumps come from columns kept at the original height and columns moved down from the next height. In the initial segment use the formula for $\varsigma$. This gives $L_p-L_{p+1}=2+2\kappa_Y(p+1)$ throughout. The last entry is $1-t-2w_m$, equal to $2e_m+1-N$. The differences and the last entry determine the whole sequence. [Terminal column counts and determinant exponent](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l85-datalastentry "Starts at the first subsection for these definitions or lemmas") · [Recover parameters from their successive differences](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l25-hcparameter_eq_of_steps)

Place the grid indices of $Y_m$ in the sequence. Keep the initial indices in place. In block $j$, put its original row index first and its $t$ new indices in the remaining positions. Substituting the grid parameters gives $L_p$ block by block. The grid gap lemma ensures distinct parameters, giving the conditions in $\mathrm{IsHCParam}$. [Lean source · Compare the parameters block by block](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=38#L23)

### L40 Data.card_V

The auxiliary coordinates are the disjoint union of the $r$ original row coordinates and the $t$ new ones. Its rank is $r+t$. [Lean source · Rank calculation](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=40#L40)

### L42 Data.card_filter_basisNumber

The basis numbering is a bijection with $\{0,\ldots,r-1\}$. If the selection condition restricts the number to $[a,b)$ with $b\le r$, the reindexed set is exactly that integer interval and has cardinality $b-a$. [Lean source · Count via the basis numbering](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=44#L42)

### L46 Data.varsigma_strictAnti

In the initial segment before $k-1$, the value is $\varsigma_a=\lfloor k/2\rfloor-1-a$, decreasing by $1$ at each step. In the tail $\varsigma_a=h_2-w_{a+2-k}$ is strictly decreasing as well. The scale bound for $w_1$ makes the first tail entry smaller than the last entry in the initial segment. The successive strict inequalities give strict decrease throughout. [Lean source · Check both pieces and their boundary](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=47#L46)

### L49 Data.paramW_lt_iff

The doubled parameter of $W_j$ is the value of $\varsigma$ at the basis number multiplied by $2$. Positive multiplication preserves order, and L46 identifies strict increase of the parameters with strict decrease of the indices. [Lean source · The order equivalence](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=50#L49)

### L53 Data.card_neg_signsW

Set the positive cutoff to $a=\mathrm{posRank}(j)=k+j-1$. The negative indices form $[a,r)$, and L42 gives their count as $r-a=m-j$. [Lean source · Count the negative signs](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=54#L52)

### L58 Data.fitsParams_auxPair

Fix the positive cutoff $a$ for $W_j$. The positive-definite auxiliary target has rank $r+t$. Its decreasing parameter sequence inserts $t$ entries at position $a$. An old index $i$ moves to $p=i$ if $i<a$, and to $p=i+t$ if $i\ge a$. Its entry is $r+2(\varsigma_i+w_j-a)$. For $a\le p<a+t$ the entry is $r+2(\lfloor t/2\rfloor-p)$. The truncation formulas for the positive and negative column counts give the successive differences within the old blocks, across their boundaries, and within the inserted block. They equal the respective $2+2\kappa(p+1)$. After checking the determinant exponent at the prescribed position, use the successive-difference lemma to identify the target sequence. [Lean source · Identify the target parameters after insertion](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=64#L56)

Negate the source parameters and center both sides by their Weil weights. The two entries at a matched old coordinate are negatives of each other, with target value $2(\varsigma_i+w_j)$. A positive source coordinate satisfies $\varsigma_i+w_j\ge h_2$, and a negative one satisfies $\varsigma_i+w_j\le-h_2$. Multiplying by the matching sign gives a value greater than the rank difference $t$. An inserted entry has centered value $t-1-2(p-a)$ with absolute value less than $t$, making it unmatched. The parameter construction supplies the gaps on both sides.

Within each sign group the basis numbers are ordered by decreasing $\pm\varsigma$. Count from the smallest indices for positive signs and the largest for negative signs. The count in L42 gives $\mathrm{ord}$. The truncation formulas give zero columns of either sign at heights exceeding the corresponding sign dimension. This gives the conditions of $\mathrm{FitsParams}$. [Weight bounds in both sign groups](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l138-datavarsigma_add_w_gap) · [Lean source · Signed matching and the column-height bounds](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=71#L65)

[Lean source](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=71#L58)

### L76 LevelPlaces.LevelForm.inner_eq_petersson

Convert the two level-fixed algebraic forms to type-kernel forms on the standard space. Expand their Petersson pairing over the finite-level classes. Matrix-coefficient orthogonality on the archimedean compact group gives the Weyl Gram pairing divided by the dimension of the weight representation. Changing the finite normalization from the maximal integral level to the actual level supplies the relative index. The algebraic inner product is therefore the Petersson product times the weight-space dimension and the index in the maximal compact group. [Lean source · Relate the class integral and Gram inner product](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=82#L73)

### L86 chosenIndexEmb

Pick a coordinate in the nonempty finite set and send the unique point of the rank-one index set to it. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=86#L84)

### L91 LValueData

The data give the level places, the natural-number jet degree $d_\tau$ at each archimedean place, the unitary character $\mu$, and its tame part. The target rank is $N>1$ and the required archimedean weight is $-(d_\tau+\lfloor N/2\rfloor)$. The tame part is trivial outside the level support. [Lean source · Structure](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=96#L88)

[Lean source](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=98#L91)

### L101 LValueData.auxPair

Use the embedding in L86 from a positive-definite line to the standard positive-definite space of dimension $N$. At each archimedean place take $d_\tau$ positive columns of height one and no negative columns. Keep the original finite level and character. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=103#L98)

### L110 LValueData.kernelValue

Apply the finite points $(g,h)$ on both sides of the Weil datum $f$ and take the jet at scale $c$. The Schur operator for the target weight extracts the appropriate homogeneous component. Evaluating on the constant source coordinate $1$ gives the target weight vector. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=111#L108)

### L117 LValueData.isLiftWeight

The target diagram has one row of length $d_\tau$, with zero remaining row lengths. The source has rank one and the target rank is $>1$, and the columns have the required height one. A lift weight requires $e=e_b+\kappa(1)$. Substituting $\kappa(1)=d_\tau$ and $e_b=-d_\tau$ gives $e=0$, completing the check. [Lean source · Check the one-row shape and the ranks](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=118#L116)

### L120 LValueData.a_hasWeight

The source character is a specified integer power of $\upsilon$. Apply the weight formula for $\upsilon$ and take that power. The resulting weight is the source determinant exponent and the finite tame part is trivial. [Lean source · Weight instance](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=121#L120)

### L123 LValueData.b_hasWeight

The target character is the rank twist of $\mu$. It adds $\lfloor N/2\rfloor$ to the weight $-(d_\tau+\lfloor N/2\rfloor)$, giving $-d_\tau$. The finite tame part is still $\psi$. [Lean source · Weight instance](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=124#L123)

### L128 LValueData.liftKernel

Use the verified lift weight and character weights to construct the theta kernel at scale $1$, with the full finite group as source level. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=129#L126)

### L132 LValueData.conjWeylRep_eq_one

The source has rank one. Its weight representation uses only columns of height less than the rank, leaving only the Weyl coordinate of the empty diagram. The determinant exponent is zero, so the conjugate Weyl representation at infinity is identically $1$. [Lean source · Reduce to the rank-one Schur formula](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=133#L131)

### L137 LValueData.kernelForm

Fix a finite source point $g$. At each finite target point $h$, evaluate L110 on the auxiliary datum at scale $1$. The finite Weil transformation of this datum gives the target level character and smoothness at the open level. The rational transformation of the theta kernel gives invariance under the target rational group. This yields an algebraic form with the given weight, level, and character. [Lean source · Check smoothness, the level condition, and rational invariance](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=142#L135)

### L146 LValueData.chosenLevel

In the integral finite points on the positive-definite source line, require reduction to $1$ at every chosen place. This gives the principal congruence level used for the class sum. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=146#L144)

### L150 LValueData.trivialLift

Over the classes of the rank-one source group at the level in L146, form the standard class sum of the target algebraic forms $\operatorname{kernelForm}(g)$. The source form has constant value $1$, so this lifts the trivial character. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=150#L148)

### L155 LValueData.kernelForm_invariant

The rational transformation law of the kernel preserves its jet under left multiplication by a rational point on the source. Right multiplication by an integral element reducing to the identity at the chosen places gives Weil character factor $1$. Thus $\operatorname{kernelForm}$ has the corresponding left and right invariances on the source. [Lean source · Verify both group invariances](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=159#L152)

### L161 LValueData.trivialLift_eq_stdClassSum_translate

The rank-one unitary group is abelian, so right translation normalizes the chosen level. By L155 the kernel is defined on the double-coset set. Translation permutes that set and preserves each stabilizer weight, so it leaves the class sum unchanged. [Lean source · Change variables in the class sum](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=164#L161)

### L170 LValueData.toPoly_eq_rename_harmonicPoly

The source has one row, so reindex the harmonic polynomial variables by the target rows and the sole column. Both polynomial realizations of the target weight intertwine the Schur action. At the highest vector the columns have height one, and the leading term of the Cartan embedding and the polynomial row substitution give the same variable monomial. The highest vector generates the representation, so the intertwining maps agree everywhere. [Lean source · Highest term and uniqueness of the intertwiner](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=175#L166)

### L178 LValueData.harmonicPoly_eq_schurCoeffPoly

For any values of the variables, use L170 to evaluate the harmonic polynomial through its Weyl polynomial. A height-one minor is the corresponding variable. The one-row Schur evaluation expresses the polynomial using Schur coefficients with source coordinate $1$. Pair the coordinate vector against the Weyl Gram matrix. Symmetry writes the pairing as the row vector $\eta$ times that matrix, giving the asserted Schur coefficient polynomial. [Lean source · Evaluation and Gram symmetry](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=183#L177)

### L185 LValueData.theta_pairWeil_fockDatum

Split the two Weil actions into finite and archimedean parts. By definition the finite part gives the Schur jet in L110, and the real part applies the appropriate Weyl action to the Schur coefficient polynomial in L178. The theta coefficient pairing then gives the Gram pairing of $\overline\eta$ with the kernel vector transformed by $\operatorname{conjWeylRep}(y^{-1})$. [Lean source · Separate the Weil actions and extract the Schur jet](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=190#L185)

### L195 LValueData.kernelForm_of_jetDeg_eq_zero

If every archimedean jet degree is zero, the target diagram is empty and Schur extraction keeps the constant term. The degree-zero jet is the ordinary theta sum, and the empty-diagram Fock polynomial is $1$. Expand the auxiliary finite datum as the residual determinant function modulo $M^2Q$ to obtain $\operatorname{modKernel}$ with endpoint characters $1,b$. [Lean source · The empty diagram and zero-degree jet](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=202#L192)

### L204 LValueData.theta_eq_inner_kernelForm

Expand the theta descent pairing as a class sum at the target level. By L185 the integrand is the Gram pairing of the kernel vector with the specified algebraic form. Substituting the conjugated kernel gives the conjugate on the kernel side required by the inner-product convention. Hence the descent at $(x,g')$ is $\langle\operatorname{kernelForm}(g'),y\rangle$. [Lean source · Express the descent as a class-sum inner product](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=206#L204)

### L211 LValueData.inner_trivialLift

By L161 write the rank-one lift as a class sum of the translated kernel. Pair term by term with the other argument fixed. Each kernel pairing is the theta descent by L204, giving the standard class sum of the descent at finite source point $ug$. [Lean source · Move the pairing into the class sum](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=213#L208)

### L218 LValueData.hookNumber_eq_prod_factorial

At each archimedean place the diagram has one row, and the highest polynomial is the first variable to the power $d_\tau$. The variables at different places are distinct. The Fock squared pairing of a monomial is the product of the exponent factorials. Thus the hook constant of the highest term is $\prod_\tau d_\tau!$. [Lean source · Compute the Fock norm of the highest monomial](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=222#L215)

### L227 Data.Pair.HasLiftRank

For a pair $(\nu,z)$ require target rank $N=2z$ and $z\ge2$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=227#L226)

### L231 Data.Pair.IsFlat

In addition to L227, require weight parameter $c_\tau=z$ at every archimedean place. Then every jet degree $c_\tau-z$ is zero. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=231#L229)

### L235 Data.Pair.denomBound

Write $D_{\mathrm{jet}}=\sum_\tau(c_\tau-z)$ for the total jet degree, $g$ for the chosen-level norm, and $f$ for the number of archimedean places. Take the denominator-clearing integer $g^{4fz}(gd)^{D_{\mathrm{jet}}}$, where $d$ is the integer in the data. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=236#L233)

### L242 Data.Pair.lValueData

At the combined level for the twist $\vartheta$, use jet degrees $c_\tau-z$ and character $\nu\vartheta$. The degrees are natural numbers since $z\le c_\tau$. The relation $N=2z$ gives the required weight $-((c_\tau-z)+\lfloor N/2\rfloor)$ in L91. The original data supply the finite tame support and $N>1$. [Lean source · Construct the datum and check its conditions](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=244#L240)

### L249 Data.Pair.trivialLift

On the data from L242, take the trivial-character lift at scale $1$. Multiply by

$$
\kappa_0^N(\bar\pi_G\,\mathrm{per})^{D_{\mathrm{jet}}},
$$

Here $\kappa_0$ is the vacuum scale and $\mathrm{per}$ is the jet scale. This gives the lift vector for arithmetic comparison. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=250#L246)

### L254 Data.Pair.intAlgPart

Take the squared norm of the vector in L249. Multiply by the order of the chosen finite group and the square of the denominator factor in L235. Divide by the twist-level norm to the power $N-1$. This is the normalization used to compare rank-one lifts across twists. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=255#L252)
