# Comparison forms, adjoints, and a single twist factor

Comparison forms turn tables on the smaller space into algebraic forms on the larger space. They preserve integrality under the local hypotheses below. Composing with the adjoint of the good lift makes the twist enter through a single scalar controlled by a product of Hecke $L$-values. [Integrality and conjugate bounds for the line coefficients](/proof/notes?file=src%2FNew%2FRows%2FLineArithmetic.lean#l30-datalinemultiplier_integral_and_small) · [Denominators in the Cartan product](/proof/notes?file=src%2FNew%2FRows%2FCartanIntegrality.lean#l56-dividedsplittingweylgauge_cartanproduct_le)

[Why the twisted kernels lie on one line](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l107-datacosetkernelsum_eq_fnatural) · [Why the detecting integrals force a good form to vanish](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l199-dataeq_zero_of_integral_fnatural_tabletheta)

### L17 smallHookNumber

Use the rank of the small space $V^\circ$ and the negative column weight $k^-$ of the untwisted auxiliary pair at each infinite place. Write $H^\circ$ for the hook number computed from these data. [Lean source · Definition](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=17#L15)

### L21 SmallFormValues

A form value on the small space is a complex vector indexed by the Weyl basis of weight $k^-$. [Lean source · Definition](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=22#L19)

### L24 Norm on the small-space values

The positive definite Gram matrix for the weight $k^-$ defines the norm on the coordinate space. [Lean source · Positive definite Gram norm](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=24#L24)

### L26 Inner product on the small-space values

The same Gram matrix gives the Hermitian inner product and hence defines orthogonality and adjoints. [Lean source · Inner product instance](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=26#L26)

### L28 Finite-dimensionality of the small-space values

The index set of the Weyl basis is finite, so the complex coordinate space is finite dimensional. [Lean source · Finite-dimensional instance](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=28#L28)

### L32 Data.Tables

Each entry $\zeta(i,c)$ is a Weyl vector for the small space. The index $i$ runs through the choices in the common carrier construction, and $c$ runs through the double cosets at the small space's principal congruence level modulo the square of the chosen ideal. The inner product on tables is the sum of the Hermitian inner products at all entries. [Lean source · Inner product on the finite product](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=32#L30)

### L38 splittingV

Split the larger space of the auxiliary pair into $V''\oplus V^\circ$, of total rank $r+t$. Put the standard embedding of $W_j$ into the small block and the fixed row embedding into the large block. Choose $3m$ coordinates in the large block for the division. The positive and negative column heights lie below the ranks of the large and small blocks respectively, giving the required splitting datum. [Lean source · Ranks, embeddings, and column-height conditions](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=42#L36)

### L46 classAut_rowFixingLevel_eq_bot

Stack the matrix $s$ above $\bar\varpi I$ to form the row-fixing level. The lower block condition forces each level element to reduce to the identity at every chosen place. The row-fixing level thus lies in the chosen level. Its rank also satisfies the freeness bound, so every rational double coset stabilizer is trivial. [Inclusion of the row-fixing level](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l219-rowfixinglevel_le_levelof) · [Lean source · Freeness](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=49#L44)

### L53 glueLattice

Choose a glued lattice using the untwisted splitting and the residue matrix of $i$. The gluing conditions use only the common chosen places and reduction modulo $M^2$. Use that same lattice and its conditions for every twist. The point $\gamma_{L_i}$ is therefore independent of the twist. [Lean source · Choosing the glued lattice at the trivial twist](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=54#L51)

### L59 lineScale

Use the integrality lemma for the line coefficients to choose a single nonzero scalar $\beta_1$. For every twist, at primes coprime to its conductor, the scaled and conjugated line vectors have gauge at most one under every corresponding local embedding. When the twist support is empty, the squared norm of each scaled and conjugated vector under any automorphism of the complex field is at most $e^{rB_0}$. [Local integrality and conjugate norm bound for the line coefficients](/proof/notes?file=src%2FNew%2FRows%2FLineArithmetic.lean#l30-datalinemultiplier_integral_and_small) · [Lean source · Choice and properties of the scaling](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=59#L56)

### L70 comparisonForm

For an entry $\zeta(i,c)$, take its small-block class representative $c$ and a large-block class $h$. Take the Cartan product of the scaled conjugate line vector $\overline{\beta_1 L_{\vartheta,i}(h)}$ with $\zeta(i,c)$. Form the associated point form at the glued block point, take the class sum over $h$ at the row-fixing level, and sum over $(i,c)$. Multiply by the common factor $g_{\rm prod}^{\mathrm{loss}}$. The Cartan product is linear in the table vector, as are point-form construction and class summation. This gives the linear map $\mathrm{gl}_\vartheta$. [Lean source · Point forms, two sums, and linearity](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=75#L64)

### L81 inner_adjoint_comparisonForm

Write $u_\vartheta=\mathrm{goodLift}(\vartheta,j)$. Fix a good form $F$ and a table $\zeta$. Assume that for each $i$, $F_i^\natural$ is $\kappa$ times the kernel class sum of the corresponding line vector at the row-fixing level. To compute $\bar\kappa\langle F,u_\vartheta^*\mathrm{gl}_\vartheta\zeta\rangle$, move the adjoint across the inner product and express the lift pairing as an auxiliary descent integral on $W_j$. Substitute the class sums of L70. The gluing formula factors the descent into the large-block line sum and the small-block kernel, with Weil scalar $\beta_{L_i}$. The large-block factor times $\kappa$ is $F_i^\natural$. Conjugating accounts for the $\bar\kappa$ on the left. The small-block row condition is expressed by summation over the finite group $\Gamma=\{Y\in\operatorname{GL}_r(\mathcal O_E/M^2):Y\equiv I\bmod M\}$. [Inner product formula relating the lift and the descent](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l105-datainner_auxlift) · [Decomposing the theta class sum using the gluing datum](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l372-dividedsplittingtheta_stdclasssum_productform) · [Lean source · Moving the adjoint and using the gluing formula](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=107#L77)

The level of $F$ makes it invariant under the integral lifts of all elements of $\Gamma$. In each term change variables on the quotient to remove the translations on the other two factors. Rapid decay of $F F_i^\natural$ and of its product with the small-block kernel justifies integration term by term. Every group element therefore contributes equally, and summing over $c$ produces the small-space theta function $\theta^\circ(\zeta_i)$. Thus

$$
\bar\kappa\langle F,u_\vartheta^*\mathrm{gl}_\vartheta\zeta\rangle
=|\Gamma|g_{\rm prod}^{\mathrm{loss}}\,\bar\beta_1
\sum_i \bar\beta_{L_i}\int_{[U(W_j)]}
\overline{F(g)F_i^\natural(g)}\,\theta^\circ(\zeta_i)(g)\,dg .
$$

All the data on the right are independent of the twist. [Lean source · Rapid decay, translation of variables, and summation in the small block](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=111#L87)

[Lean source](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=111#L81)

### L116 comparisonForm_mem_integralForms

Let $p$ be prime with $p\nmid q_\vartheta$. Assume that the conjugates of the table values have gauge at most one at their class representatives under the $p$-adic embedding precomposed with complex conjugation. L59 gives the same bound for the line factor at the original embedding. Since $g_{\rm prod}$ lies in the basic modulus, the Cartan product at the glued point has gauge at most $|g_{\rm prod}|_p^{-\mathrm{loss}}$. The scalar power in L70 clears this denominator. The level character takes values in local units, so the point form is integral throughout its supporting class. The rational stabilizers at the row-fixing level are trivial, giving weight one in the class sum. The finite sum of integral point forms is integral. [Cartan product gauge at the glued point](/proof/notes?file=src%2FNew%2FRows%2FCartanIntegrality.lean#l56-dividedsplittingweylgauge_cartanproduct_le) · [Gauge bound for a point form](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l107-weylgauge_deltaform_le) · [Lean source · Clearing denominators and summing the integral terms](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=126#L113)

### L131 normSqAt_comparisonForm_le

Take the trivial twist. Under each complex field automorphism $\sigma$, the line vector has squared norm at most $e^{rB_0}$. The Cartan product has squared norm at most the product of the two squared input norms. Write $M_k$ for the order of the chosen finite level group. The point-form norm grows by at most the order of the double coset stabilizer, which divides $M_k$. Each point form term thus has squared norm at most $M_k^2 e^{rB_0}\sum_a\|\sigma\zeta(a)\|^2$. [Lean source · The Cartan product bound for a single point form](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=163#L159)

At each output point, use the triangle inequality over the table entries and the row-level classes, then sum the squared pointwise bounds over the output classes. Bound each class count using the principal congruence levels contained in the corresponding levels. Bound the number of choice matrices by the size of the residue ring, and the exponent in $g_{\rm prod}^{2\mathrm{loss}}$ by the positive and negative column counts. Including the box-count bound for $H^\circ$ and the factor $M_k^2$, the sum of the logarithms of these factors is at most $rB_0$. This gives

$$
H^\circ\|\mathrm{gl}_1\zeta\|_\sigma^2
\le e^{2rB_0}\sum_a\|\sigma\zeta(a)\|_{\rm Weyl}^2 .
$$

[Lean source · Triangle inequality, counting bounds, hook number, and data scales](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=158#L128)

[Lean source](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=163#L131)

### L170 tableTheta_adjoint_eq_zero

Suppose $\Xi$ lies in the image of the good central projection, is killed by a Hecke polynomial at a split place off the level with the prescribed test value, and is orthogonal to the image of the good lift. The product of each reflection sum required by the block-period lemma with the good idempotent is zero, so the reflection sum kills $\Xi$. Use adjointness of theta descent and lift, self-adjointness of the good projection, and compatibility of the projection with lifting to express the squared norm of the descent as an inner product of $\Xi$ with a good lift. It is zero, so the descent vanishes. These are the three vanishings required by the block-period lemma. [The product of a reflection sum and the good idempotent is zero](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l171-datareflectionsum_mul_e%E2%82%80) · [Lean source · Checking the reflection, descent, and Hecke conditions](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=183#L165)

Fix $i,g$. Form a table supported on row $i$, whose entries are conjugates of the small-kernel coordinates. Its inner product with $\mathrm{gl}_\vartheta^*\Xi$ evaluates $\theta^\circ$ on that row. Moving the adjoint gives the inner product of the comparison form of this table with $\Xi$. Expand by L70. For each large-block class, the remaining small-block class sum vanishes by the block-period lemma. The small-block class stabilizers are trivial, so the principal-level class sum is the table sum used here. Thus $\theta^\circ$ vanishes identically on each row $i$. [Vanishing of the block class sum](/proof/notes?file=src%2FNew%2FRows%2FMemberOrthogonality.lean#l126-dividedsplittingstdclasssum_inner_productform_eq_zero) · [Lean source · Testing with a single row and moving the adjoint](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=192#L184)

[Lean source](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=192#L170)

### L200 exists_comparison_forms

**The scalar and the common operator.** The line identity writes $F_i^\natural$ as $\kappa_\vartheta$ times the twisted line kernel sum, with $|\kappa_\vartheta|^2=C/\Gamma(\vartheta)$, where $\Gamma$ denotes $\mathrm{heckeValueProd}$. If some $\kappa_\vartheta=0$, then all $F_i^\natural$ vanish. The detection lemma would force the good space to be zero, contrary to its nonzero dimension. Thus all these scalars are nonzero, and the squared-modulus formula gives $C\ne0$ and $\Gamma(\vartheta)\ne0$. Take $A=u_1^*\mathrm{gl}_1$ and $\gamma_\vartheta=\overline{\kappa_1/\kappa_\vartheta}$. The right side of L81 is independent of the twist. Compare it for each input table and every good test form $F$ and use the squared-modulus formula to obtain

$$
u_\vartheta^*\mathrm{gl}_\vartheta=\gamma_\vartheta A,
\qquad
|\gamma_\vartheta/\gamma_1|^2=\Gamma(\vartheta)/\Gamma(1).
$$

[The line identity](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l107-datacosetkernelsum_eq_fnatural) · [Lean source · Comparing the adjoints and the ratio of $L$-values](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=221#L194)

**Surjectivity and the testing property.** If a good form $F$ is orthogonal to the image of $A$, take in L81 a table supported on any specified row $i$. Its detecting integral is zero, since the Weil scalar of the lattice, the common scaling, and the other prefactors are nonzero. The detection lemma gives $F=0$, so finite-dimensionality gives surjectivity of $A$. For each allowed split place, if $\Xi$ belongs to the intersection of the three subspaces in L170, all the row theta functions of $\mathrm{gl}_\vartheta^*\Xi$ vanish. Use that table as the input in L81 at the trivial twist to obtain $A\,\mathrm{gl}_\vartheta^*\Xi=0$. Moving the two adjoints shows that $\mathrm{gl}_\vartheta(A^*F)$ is orthogonal to every such $\Xi$. This holds at each allowed place, giving the testing property. L116 and L131 provide the integrality and conjugate norm bounds. [Detection of good forms](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l199-dataeq_zero_of_integral_fnatural_tabletheta) · [Orthogonality conditions for testing](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l39-auxpairistested) · [Lean source · Single-row detection and orthogonality to the test vectors](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=227#L217)

[Lean source](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=227#L200)
