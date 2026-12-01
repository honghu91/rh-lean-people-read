# Auxiliary unitary pairs, local levels, and stacked determinants

The auxiliary pair puts the twist characters on prescribed blocks of residual matrices. At the archimedean places, positive and negative Fock variables express the weight vectors as polynomials. The final lemmas give the transformation laws for stacked determinants and their coordinates. [Arithmetic kernel bounds and point forms](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l143-exists_modkernel_integral_bound)

### L33 LevelPlaces.ChosenGL

At each chosen place $w\mid M$ take $\mathrm{GL}_r(k_w)$ over its residue field. Take the direct product of these finite groups. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=33#L32)

### L40 firstBlockHom

At the $M$-places extend $g_w\in\mathrm{GL}_r(k_w)$ to $\operatorname{diag}(g_w,1)$ using the embedding of indices $u$. At the $Q$-places take the identity. Each block extension preserves multiplication, giving a homomorphism to the product of the residual groups at all the places. [Lean source · Block extension](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=41#L38)

### L45 auxLevel

At the $M$-places take the pointwise stabilizer of the columns of the standard inclusion matrix. At the $Q$-places take the parabolic preserving the span of the complementary indices. Their direct product is the auxiliary residual level. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=47#L43)

### L58 AuxPair

An auxiliary pair records the two families of finite places, a smaller Hermitian space $W$, its signs and basis numbering, an embedding into the indices of the larger rank $n$, and positive and negative column counts. It also records a character $\mu$ with archimedean weight whose tame part is trivial outside the two families. The smaller rank $r$ is strictly less than $n$. [Lean source · The data of an auxiliary pair](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=66#L54)

### L76 AuxPair.levelGroup

In the finite maximal compact subgroup $K_0$, take the inverse image of the residual level in L45. Its elements fix the specified columns at $M$ and preserve the complementary block span at $Q$. [Lean source · Pullback of the level](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=76#L74)

### L80 AuxPair.resDetDatum

For a family of $n\times r$ residual matrices $X$, set the datum to zero if any $M$-component differs from the standard inclusion. Otherwise take, at the $Q$-places, the determinant of the square submatrix of $X$ in the embedded rows, evaluate the tame character on it, and multiply over the places. [Lean source · The residual determinant datum](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=81#L78)

### L84 AuxPair.κ

At archimedean place $\tau$ and height $i$, the mixed column count is $k_\tau^+(i)+k_\tau^-(n-i)$. Complementing the heights of the negative columns gives the diagram of the dual weight. [Lean source · The mixed weight](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=84#L83)

### L88 AuxPair.detExp

The determinant exponent of the mixed weight is $e_\tau=-\sum_{i=1}^{n-1}k^-_\tau(i)$. Together with the column counts of L84, this specifies the Weyl representation on the large side. [Lean source · The determinant exponent](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=88#L86)

### L92 AuxPair.auxLevelChar

At a $Q$-place write $g_{00}$ for the diagonal block on the embedded rows and columns. Apply $\psi_w^{-1}(\det g_{00})$ and multiply over those places. On the chosen parabolic, the indicated block of a product is the product of the indicated blocks, so the resulting function is multiplicative. [Lean source · The parabolic block and its character](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=94#L90)

### L98 AuxPair.levelChar

Reduce an element of the finite level to the residual level of L45 and apply the character of L92. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=98#L96)

### L102 AuxPair.FormV

On the standard large space $I_n$ take the algebraic forms of weight and determinant exponent given by L84 and L88, at the level and finite character given by L76 and L92. [Lean source · Algebraic forms at the auxiliary level](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=102#L100)

### L106 AuxPair.chosenGLRep

On the auxiliary level-character space of $\pi$, act by an integral lift of the block extension in L40 and multiply by $\prod_{w\mid M}\psi_w(\det g_w)$. At the $M$-places the block extension normalizes the subgroup fixing the prescribed columns. At the $Q$-places it is the identity, so it preserves the level and the character. The quotient of two lifts lies in the principal congruence kernel, on which the level character is trivial, so the lifts have the same action. The action on the level space and the determinant character both preserve multiplication, giving a representation. [Action of the residual group on the level space](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l205-levelrep) · [Lean source · Preservation of the level and the representation law](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=111#L104)

### L115 AuxPair.formAction

Apply the construction of L106 to the representation on algebraic forms of the large side. This gives the action of $\mathrm{ChosenGL}$ on auxiliary-level forms. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=115#L113)

### L119 AuxPair.tensorPoly

Use pairs of Weyl basis indices for the positive and negative weights as the tensor-product basis. Send each basis pair to the product of its positive and negative Fock polynomials and extend linearly. [Lean source · Linear combination on the tensor-product basis](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=121#L117)

### L124 AuxPair.tensorPoly_vecMulVec

Expand $a$ and $b$ in coordinate basis vectors. The outer product tensor has coefficients $a_i b_j$. Its image under L119 is $\sum_{i,j}a_i b_j P_i^+P_j^-$, which factors by distributivity as $\operatorname{letterPoly}_+(a)\operatorname{letterPoly}_-(b)$. [Lean source · Expanding the finite sums](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=127#L123)

### L131 AuxPair.harmonicPoly

The integral Cartan matrix sends the mixed Weyl vector to the tensor product of the positive and negative weights. Then L119 expresses it as a Fock polynomial. [Lean source · Composing the two linear maps](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=131#L129)

### L134 AuxPair.a

Take the $r_-$th power of the fixed unitary character $\upsilon$, where $r_-$ is the number of negative signs of $W$. [Lean source · Definition of the character](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=134#L133)

### L138 AuxPair.b

Use the character $\mu\upsilon^{\lfloor n/2\rfloor}$ on the large side, the rank-$n$ twist of $\mu$. [Lean source · Definition of the character](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=138#L136)

### L142 AuxPair.pairThetaKernel

Construct the theta kernel for $W$ and the standard large side $I_n$ with the characters from L134 and L138. [Lean source · Definition of the kernel](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=142#L140)

### L146 AuxPair.auxDatum

Further reduce the matrix modulo $M^2Q$ to the residue fields of the individual places. Apply the datum of L80 to the finite vacuum to obtain the finite datum on the Hom space. [Lean source · Finite data on the Hom space](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=147#L144)

### L151 AuxPair.fockDatum

Combine the archimedean Fock vector from the polynomial of L131 with the finite datum of L146 to form the global datum of the theta kernel. [Lean source · Global Fock datum](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=151#L149)

### L155 AuxPair.conjKernel

At the small-side adelic point $g$ and the large-side finite point $h$, conjugate the coordinate vector, form the L151 datum, evaluate theta, and conjugate the result. The two conjugations cancel the conjugate linearities, yielding a complex linear functional of the vector. [Lean source · Linearity of the conjugate kernel](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=156#L153)

### L160 AuxPair.θ

Take each double coset of the auxiliary level on the large side. Apply the functional of L155 at its representative $h$ to $\Xi(h)$ and sum, obtaining theta descent to the small side. The finite sum is linear. [Lean source · Class sum at auxiliary level](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=161#L158)

### L167 AuxPair.heckePolyOnForms

At a split place with both conjugate places away from the auxiliary level, use the operator polynomial $\sum_{i=0}^n(-X)^i q^{i(i-1)/2}T_{w,i}$. The local spherical operators preserve the auxiliary level-character space, so the polynomial restricts to $\mathrm{FormV}$. [Lean source · Spherical operators on the level space](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=170#L165)

### L173 AuxPair.heckePolyOnForms_eq_smul

If $y$ has spherical Hecke polynomial $p(X)$, the Hecke polynomial acts on its underlying vector by $p(X)y$ in the right regular representation. The subspace inclusion commutes with Hecke action, so the same equality holds in the restricted form space. [Lean source · Restricting the spherical identity](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=175#L172)

### L178 AuxPair.rankDiff

The rank difference is $t=n-r$, computed by natural-number subtraction. The strict rank inequality for the pair gives $t>0$. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=178#L177)

### L182 AuxPair.testValue

At place $w$ let $q$ be its norm and let $\nu=a.\mathrm{frobValue}(r,w)$. The test value for the Hecke polynomial is $(\nu q^{t-1})^{-1}$. [Lean source · The test value](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=182#L180)

### L186 AuxPair.Lifts

At every split place for which both it and its conjugate lie outside the auxiliary level, require the form $y$ to be spherical with Hecke polynomial

$$
\left(\prod_{j=0}^{t-1}(1-q^j\nu T)\right)
H_{z(w)}(q^t\nu T/\nu') ,
$$

Here $\nu'$ is the Frobenius value of the large-side character. The first factor comes from the extra $t$ dimensions. The second is the small-side polynomial rescaled by the two kernel characters. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=188#L184)

### L199 LevelPlaces.chosenModulusSq

Square the basic modulus $M$ supported on the chosen places to obtain the modulus object for $M^2$. [Lean source · The chosen modulus squared](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=199#L198)

### L201 map_block_eq_blockGL

Take the block direct sum of the finite compact group matrices and reindex by the equivalence $\varepsilon$. The reduction homomorphism acts entrywise, preserving the zero blocks and reducing the diagonal blocks separately. The determinants remain units, so the result is the reindexed block direct sum of the reduced general linear group elements. [Lean source · Comparing the entries](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=203#L201)

### L205 levelModulus_ideal_le

The ideal $M^2Q$ is the product of $M^2$ with an integral ideal, giving $M^2Q\subseteq M^2$. [Lean source · Inclusion of ideal products](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=206#L205)

### L208 places_levelModulus_false

For $c>0$, the prime ideal support of $M^c$ is the same as that of $M$. By primality applied to powers and products of ideals, a prime contains the modulus ideal precisely when it is one of the chosen places. [Lean source · Comparing the prime supports](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=210#L208)

### L213 reduceToR₀

The inclusion in L205 gives the map from $R_1=\mathcal O_E/M^2Q$ to $R_0=\mathcal O_E/M^2$. It sends a representative to its residue class modulo $M^2$. [Lean source · Quotient-ring homomorphism](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=214#L212)

### L216 liftMod_mem_supportedOn

For an invertible matrix over $R_0$, the finite unitary lift is the identity outside the support of $M^2$ and its conjugate support. By L208, the support of the modulus is precisely the chosen $M$-places. [Support condition in the finite unitary group](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l170-gfsupportedon) · [Lean source · The support of the lift](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=217#L216)

### L224 atPlace_twistPlace_eq_one

The finite unitary element has identity component outside the chosen $M$-places and their conjugates. The twist places avoid both families, so its local component at every twist place is the identity. [Lean source · Disjointness of the supports](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=225#L224)

### L229 DividedSplitting

Record an index decomposition $\varepsilon:N\sqcup m\simeq n$ which sends the image of the embedding $z:r\hookrightarrow m$ in the $m$ block to the original prescribed indices. Record two embeddings into the $N$ block. Require the positive and negative diagrams to fit the ranks of $N$ and $m$, with no columns of effective height at or above their respective block ranks. [Lean source · Conditions for the block splitting](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=232#L227)

### L236 AuxPair.genIdele

Take the standard finite idèle generating $M$. At the $M$-places it is a local uniformizer and at the other places it is the identity. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=236#L234)

### L240 AuxPair.genIntAdele

Every local component of the generator in L236 is integral. Regard it as the integral finite adele $\gamma_M$. [Lean source · The integral adele](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=240#L238)

### L244 genIdele_apply_of_notMem

The modulus generator has value $1$ outside the support of the modulus. By L208 that support is the family of chosen places. [Lean source · Generator outside its support](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=245#L244)

### L247 reduction_levelModulus_eq_zero_iff

The integral finite adele $x$ reduces to zero modulo $M^c$ exactly when each valuation is at least the local multiplicity of the modulus. The valuations of $\gamma_M$ are one at $M$ and zero elsewhere. Thus the required inequalities are exactly the condition that $x/\gamma_M^c$ is integral everywhere. [Lean source · Comparing local valuations](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=250#L247)

### L256 DividedSplitting.genResidue

Reduce the integral generator $\gamma_M$ to $R_0$, giving $\bar\gamma_M$. It depends on the chosen places of the auxiliary pair and is independent of the block splitting. [Lean source · Definition by reduction](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=256#L254)

### L258 DividedSplitting.genResidue_smul_eq_iff

Choose integral adelic representatives for the entries of $S-\operatorname{inc}(u)$, forming the matrix $X$. The identity $\bar\gamma_M(S\bmod M^2)=\bar\gamma_M\operatorname{inc}(u)$ is equivalent to the vanishing of $\gamma_M X$ modulo $M^2$. By L247 this holds exactly when $X/\gamma_M$ is integral, or equivalently $X$ is zero modulo $M$. Because $M$ is squarefree, this means that $S$ reduces to the standard inclusion at each chosen place. [Lean source · Choosing representatives and canceling one factor of the modulus](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=266#L258)

### L277 stackedDet

Stack the constant matrix $\eta$ above the variable matrix $X_\tau$ and select the columns in the order of the index map $j$. The determinant of this square matrix is the polynomial. [Lean source · A stacked determinant](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=277#L275)

### L280 unitModulus

Use the whole ring of integers as the modulus ideal. This is the modulus $1$ with empty finite support. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=280#L279)

### L289 carrierForm

Lift the constant form $1$ on negative-definite $I_m^-$ to the unitary group of signature $(2m,m)$. Use characters $\upsilon^m,1$, the unit modulus, and constant finite data. The archimedean polynomial is the product over the places of the determinants of the negative Fock blocks raised to power $2m$. [Lean source · The theta lift giving the carrier](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=291#L287)

### L297 carrierXi

Fix the finite target point $h$. Take the class sum over double cosets on $I_m$ at maximal compact level of theta values with characters $c,1$, unit modulus, constant datum, and polynomial $1$. This gives the function used as a weight in the sums. [Lean source · The carrier class sum](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=298#L295)

### L304 exists_det_fromCols

Let $Z$ have $N$ columns and let $X$ have $a$ columns, each with $a+N$ rows. Choose an invertible matrix $U=[U_1\ U_2]$ with $U_1$ having $a$ columns and $U_1^*Z=0$. By rank-nullity, $\ker Z^*$ has dimension at least the required number of columns. Choose the columns of $U_1$ there and extend to a basis. Left multiplication by $U^*$ makes $[X\ Z]$ block lower triangular. Set $Y=U_1^*$ and let $\gamma$ be $\det(U_2^*Z)/\det(U^*)$ times the sign of the column permutation. Then

$$
\det([X\ Z]_e)=\gamma\det(YX)=\gamma\det((YX)^{\mathsf T}).
$$

Take $X=U_1$. The two sets of columns are orthogonal, so the squared modulus of the left-hand side is $\det(U_1^*U_1)\det(Z^*Z)$, and the right-hand side gives $|\gamma|^2\det(U_1^*U_1)^2$. Since the columns of $U_1$ are independent, $\det(U_1^*U_1)>0$. Divide by it to get $|\gamma|^2\det(YY^*)=\det(Z^*Z)$, hence the Gram bound, including when $Z$ is rank deficient. [Clearing columns by an invertible change of basis](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l85-isvaluationpairexists_mul_clear_cols) · [Lean source · Block determinants and the Gram computation](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=313#L304)

### L317 twoSidedSubst

At each place make the substitution $X_\tau\mapsto c_\tau^{\mathsf T}X_\tau g_\tau^{\mathsf T}$. Specifying the image of each variable extends to a complex algebra homomorphism. [Lean source · Entrywise substitution](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=318#L315)

### L322 inFirstCols

Split the columns into the first $p$ columns and their complement. Keep the entries of the first $p$ columns as variables and regard the remaining entries as variables in the coefficient ring. This expresses the original polynomial as a polynomial in the first-column variables. [Lean source · Splitting the variables between the two rings](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=323#L320)

### L327 stackedDetProd

At each place $\tau$, for every prescribed upper block $M_{\tau k}$ form the L277 determinant. Multiply all the determinants. [Lean source · Definition](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=327#L325)

### L332 twoSidedSubst_stackedDetProd

In each factor the upper block is $M_{\tau k}g_\tau^{\mathsf T}$ and the substituted lower block is $c_\tau^{\mathsf T}X_\tau g_\tau^{\mathsf T}$. Thus the stacked square matrix is $[M_{\tau k};X_\tau]$ multiplied on the left by $\operatorname{diag}(1,c_\tau^{\mathsf T})$ and on the right by the reindexed $g_\tau^{\mathsf T}$. Its determinant gains the factor $\det c_\tau\det g_\tau$. There are $|\iota(\tau)|$ factors at that place, giving the overall factor $\prod_\tau(\det c_\tau\det g_\tau)^{|\iota(\tau)|}$. [Lean source · Block multiplication and determinants](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=337#L329)

### L342 firstColsCoord

Write $F$ as a polynomial in the first-column variables by L322. Take its bilinear Fock pairing with the Weyl basis polynomial $b_l$ and divide by the hook number. This gives a coefficient polynomial in the remaining columns. [Lean source · Fock coordinates](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=343#L339)

### L345 twoSidedSubst_firstColsCoord

Suppose the full matrix substitution on $F'$ has column substitution $\operatorname{diag}(1,g)$ and result $sF$. Split off the first columns. The two-sided substitution on the complementary columns defines a coefficient-ring map $T$, while the first columns undergo only the row substitution $c^{\mathsf T}$. Fock pairing commutes with the coefficient-ring map. By transpose adjointness, the row substitution $c^{\mathsf T}$ moves to the Weyl basis side as $c$. On this basis the action of $c$ is expanded by the Schur matrix. Linearity and the same hook number give

$$
T\!\left(\sum_{l'}S_\kappa(c)_{ll'}\,\operatorname{coord}_{l'}(F')\right)
=s\,\operatorname{coord}_{l}(F).
$$

[Fock pairing under ring maps and transposed substitutions](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l49-map_jet "Starts at the first subsection for these definitions or lemmas") · [Lean source · Comparison of the first-column coordinates](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=353#L345)
