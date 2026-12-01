# Finite cuts and induction for the seesaw identity

Write $m=2(\varrho+1)$, let $q=\prod_{w\in Q}q_w$ be the level of the twist $\vartheta$, and put $K_*=g^{f n_m^2}$ for the cut bound. The aim is to express the chain of lifts through $Y_0,\ldots,Y_m$, after a common nonzero scalar rescaling, as a finite linear combination of lifts through the positive definite spaces $X_0,\ldots,X_m$. We first construct a finite cut at each stage, then prove the chain identity by induction using Bessel periods. [The final identity and the definitions of the two chains](#l135-dataseesaw)

The reciprocal weights in the finite cuts come from covering multiplicities. They compensate for overlap in the integrals and control the denominators away from the twist level. [The finite integral formula from covering multiplicities](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l67-gradingexists_integral_eq_sum_over_cut)

Finitely many valuation patterns suffice to choose representatives for the cut, because equal valuations on the graded lines give the same Bessel orbit. [Constructing a Bessel translation from equal valuations](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l84-gradingisadaptedatexists_mem_besselfin) · [Zero valuation change for the standard lattice and the integral embedding of the column level](/proof/notes?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean)

In the stagewise unfolding, central translation differences of ramified columns force certain local values at the last stage to vanish. The nonzero support is thus confined to finitely many valuation patterns. [Ramification vanishing and nonzero support](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l72-datahasnearlines_of_unfoldstage_ne_zero)

The inner product at the last stage also uses the restriction of the weight space from the definite space to $Y_m$. [Normalization of the last-stage pairing](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l18-dataexists_last_stage_map)

## Constructing the cut at each stage

### L39 Data.exists_stage_cut

Fix $k<m$. Write $Y=Y_k$ with its given grading, $S=Y.\operatorname{besselFin}$, and $J=\operatorname{levelY}(\vartheta,k)$. The cut lemma requires a compact open level $A$ containing $J$, a subgroup of elements integral away from the twist level and containing $A$, and a compact set $D_0$ in this subgroup. Every relevant point where the unfolding is nonzero must be carried into $D_0$ by left multiplication by some element of $S$. For every $x\in D_0$ there must be an $r\ge0$ such that $(x u x^{-1})^{q^r}\in A$ for all $u\in J$. These conditions give a finite set $T\subset G_f(Y)/J$ stable under $S\cap A$, with representatives integral away from the twist level. The covering multiplicity counts cosets $r(S\cap A)$ in $S/(S\cap A)$ for which the translate $rT$ contains the given point, with value zero if there are infinitely many. It divides a power of $q$ on $T$ and at every relevant point where the unfolding is nonzero. [A finite cut from compactness and a conjugation-power condition](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l26-exists_cut_covermultiplicity_dvd)

**Stage zero.** Take $A=D_0=K(g)$, the principal congruence level at the chosen places. The level $J$ lies in $K(g)$. The elements of $K(g)$ are everywhere integral and conjugate this group to itself, so one can take exponent $r=0$. The filling support result ensures that, when the initial point $y_0\in K(g)$, each nonzero Poincaré term can be moved into $K(g)$ by $S$. The image of the stage-zero column level in $Y_0$ is contained in $A$, so the cut lemma applies. [Lean source · Embedding the stage-zero column level and controlling the nonzero support](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=51#L44)

**The compact set at a positive stage.** Take $A=K_f(Y)$, the stabilizer of the standard integral lattice. The column level embeds into this stabilizer. For each finite point $x$, choose a block triangular basis adapted to its lattice and write $\beta_i(x)$ for the diagonal idele along the corresponding graded line. The local component determines the local valuation of each diagonal idele. Compared with the base point $1$, record the integer differences at the twisting places and their conjugates

$$
\Phi(x)_{i,w}=\operatorname{logval}_w(\beta_i(x))-\operatorname{logval}_w(\beta_i(1)).
$$

At a nonzero point these differences lie in $[-k,k]$ and vanish away from the twisting places and their conjugates. There are only finitely many relevant patterns. For each realized pattern, choose a representative and keep its components on $Q\cup\bar Q$, replacing the others by the identity. This truncated representative has the same line valuations as the corresponding nonzero point at every place. The orbit lemma for adapted bases says that equality of these valuations lets an element of $S$ carry the point into the right $K_f(Y)$-coset of the truncated representative. Let $D_0$ be the finite union of these cosets. It is compact, and its representatives are integral away from $q$. [Bounded changes in the line valuations at the twisting places](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l72-datahasnearlines_of_unfoldstage_ne_zero) · [Equal valuations determine the Bessel orbit](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l84-gradingisadaptedatexists_mem_besselfin) · [Lean source · Compact representatives for the finite valuation patterns](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=72#L52)

**The conjugation-power condition at a positive stage.** For $x\in D_0$, outside the twisting places and their conjugates both $x$ and the elements of $J$ are integral invertible, so the conjugates are already integral there. At $w\in Q$, the components of $J$ lie in the local principal congruence subgroup. Since the local residue characteristic divides $q$, raising to $q^r$ sends this subgroup into any prescribed deeper congruence neighborhood for sufficiently large exponent. Choose the depth so that conjugation sends the resulting neighborhood into the local integral lattice stabilizer, and choose a common $r$ for the finitely many places. The unitary relation gives the same integrality at the conjugate places. Thus $(x u x^{-1})^{q^r}\in K_f(Y)$ for every $u\in J$. Apply the cut lemma with these data to obtain $T$. [Lean source · Powers in the principal congruence groups and the open condition after conjugation](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=75#L63)

[Lean source](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=75#L39)

## Writing the successive period integrals as finite combinations

### L81 Data.exists_isAdmissibleComb_unfolding

Fix $k\le m$ and its grading. Let $a$ be a coefficient function of the infinite variables and $S_0(y)$ a vector-valued function on tuples of finite cosets. Let $\phi$ be a ramified column, $z$ a test form of the corresponding weight, and $L$ a linear functional. Suppose that when the initial point belongs to $K(g)$ and the final point is the identity, the product of $z$ and the unfolded function, whenever integrable, has Bessel period $a(\xi)L(S_0(y))$. The pairing integral for the stage-$k$ lift is then $\kappa L(w)$, where $\kappa$ depends only on the fixed data and $a$, independently of the twist and $S_0$. The vector $w$ is an admissible combination of values of $S_0(y)$ taken at coset representatives integral away from $q$. Its denominator parameter is $1$. When the twist support is empty, the sum of absolute values of the coefficients under every complex automorphism is bounded by $K_*^k$. Every linear map that acts on these values as the column levels of the first $k$ stages fixes $w$. [Lean source · The hypothesis on the periods and the conclusions about coefficients and invariance](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=89#L77)

**Base case.** At $k=0$, use $w=S_0(1)$ and $\kappa=a(1)$. The Poincaré integral formula reduces the pairing to the initial Bessel period. At the identity, it is the expression in the hypothesis. The single term has coefficient $1$, giving the denominator and size conditions and invariance under the empty family of levels. [Lean source · The Poincaré period and the single-term combination at stage zero](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=94#L90)

**Inductive step.** Pass from stage $k+1$ to stage $k$ by interchanging the theta lift and the test form in the pairing, using the arrow laws on both sides. Use the cut $T_\vartheta$ at stage $k$ and its covering multiplicity $\nu(t)$. The finite cut formula for the Bessel integral replaces the finite-parameter function by

$$
S_1(y)=\sum_{t\in T_\vartheta}\nu(t)^{-1}\,S_0\bigl(y[k\leftarrow t]\bigr).
$$

Integration over the infinite variables gives a new coefficient function depending only on those variables and the fixed open level. Here $y[k\leftarrow t]$ denotes replacement of just the $k$-th coset. Stability of the cut and nonzero covering multiplicity on the nonzero support justify the cut formula. Each coset in the cut has a representative integral away from $q$, so the replaced tuples still give generators for the admissible combination. Unfolding the inner Bessel period gives the period identity required by induction. Applying the induction hypothesis to $S_1$ gives the desired pairing integral. [Interchanging the theta lift and the test form in the pairing](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l80-isarrowintegral_mul_formlift_swap) · [Finite cut formula for the Bessel period](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l67-gradingexists_integral_eq_sum_over_cut) · [Lean source · Replacing coordinate $k$ and applying induction to the inner period](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=114#L95)

Since $\nu(t)$ is positive and divides a power of $q$, its reciprocal $\nu(t)^{-1}$ is integral away from $q$. When $Q=\varnothing$, the cut consists of cosets in the integral lattice stabilizer and injects into matrix classes modulo $(\bar\pi_G)$. The residue ring has $g^f$ elements and the square matrices have side length at most $n_m$, so the cut has size at most $(g^f)^{n_m^2}=K_*$. Each reciprocal weight is at most $1$, so this stage raises the size bound from $K_*^k$ to $K_*^{k+1}$. The image of column level $k$ lies in $S\cap A$, acts as a permutation of $T_\vartheta$, and preserves covering multiplicities. Reindexing the sum gives equivariance of $S_1$ for just the preceding $k$ levels, so induction proves the required invariance. [Integrality away from the level when the denominator divides a power of it](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean#l21-div_mem_integralaway) · [Bessel invariance of the covering multiplicity](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l19-covermultiplicity_smul) · [Lean source · Counting by the principal congruence index and reindexing the cut sum](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=126#L115)

[Lean source](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=126#L81)

## The final stage

### L135 Data.seesaw

The last space has a linear restriction map $R$. The last Bessel period is the inner product of the test vector with the restricted form given by $R$, multiplied by an infinite-place scalar independent of the twist. The even-stage unfolding lemma expresses the restriction of the last Bessel integrand as a matrix coefficient of a paired chain of lifts with datum $\operatorname{evaluatedDatum}$. Composing these two identities gives the period hypothesis of the preceding lemma. For the finite variables take

$$
S_0(y)=\bigotimes_{i=0}^{\varrho}\operatorname{evaluatedDatum}(\vartheta,y,i).
$$

Each $S_0(y)$ depends only on the finite cosets. Apply the preceding lemma to get a combination $w_\vartheta$ of those data with denominator parameter $1$ and size parameter $K_*^m$, and a scalar $a$ independent of $\vartheta$. The last-stage pairing is then $a$ times the inner product of any test vector with the restricted form computed using $w_\vartheta$. [Last-stage restriction and pairing](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l18-dataexists_last_stage_map) · [Even-stage unfolding and independence of the coset representatives](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l38-dataunfoldstage_even "Starts at the first subsection for these definitions or lemmas") · [Lean source · Combining the last matrix coefficient and restriction pairing as inputs for induction](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=141#L135)

The admissibility of the paired evaluations gives a uniform constant $C$ such that every $S_0(y)$ is a combination of the generators $C\,\mathrm{reducedVacuum}(t)$ with denominator parameter $K_*^{2m}$ and size parameter $1$. Substitute these expansions into $w_\vartheta$. Choose the nonzero unit

$$
c=\operatorname{normUnit}\!\left(\frac{a C}{K_*^{2m}}\right).
$$

After composing the two combinations, $w_\vartheta$ is generated by $C\,\mathrm{reducedVacuum}(t)$ with denominator parameter $K_*^{2m}$ and size parameter $K_*^m$. In the combination for $c a w_\vartheta$, multiply the coefficients by $K_*^{2m}$. The remaining common factor is the normalization of $a C/K_*^{2m}$. It is zero or of finite order, so it preserves integrality away from the level and has absolute value at most one under each complex automorphism. The resulting combination uses the unscaled $\mathrm{reducedVacuum}(t)$ with denominator parameter $1$ and size at most $K_*^{3m}$. This $c$ is common to every twist. [Uniform denominators and constant for the paired evaluations](/proof/notes?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean#l43-dataexists_isadmissiblecomb_reducedvacuum) · [Absorbing the denominator with a normalizing unit](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l79-isadmissiblecombnormunit_smul) · [Lean source · Composing the expansions and using a common rescaling](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=145#L137)

Equivariance of the paired evaluations transfers the column-level action on finite cosets to the paired kernels. Hence the invariance from induction also fixes $c a w_\vartheta$. The good-datum existence lemma gives $\Psi$ such that the paired lifting of $c a w_\vartheta$ equals the combination of definite lifts with datum $\Psi$. For an arbitrary test vector, use the inner product identity and linearity of the Poincaré map to move $c$ into the input $\mathcal P(c\phi)$. Testing against all vectors gives equality of the forms at the final stage. Applying the definition of the restriction $R$ gives

$$
\iota_\vartheta\bigl(\mathcal P(c\phi)\bigr)=B_\vartheta^\Psi(\phi)
\qquad\text{for all ramified columns }\phi.
$$

[Equivariance of paired evaluation under the column level](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l211-arrowpairfineval_inclxfin) · [Extracting $\Psi$ from an invariant vacuum combination](/proof/notes?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean#l121-dataexists_isgooddatum_of_invariant) · [Lean source · Checking the common invariance and obtaining equality by inner product testing](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=154#L142)

[Lean source](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=154#L135)
