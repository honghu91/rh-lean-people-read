# Integral measures from rank-one lifts and ratios of L-values

## Two operations on integral measures

### L25 Data.TameChar.IsIntegralMeasure

Let $\vartheta$ be a tame twist and let $Q$ be its set of ramified places. The function $F$ gives an integral measure at this level if a fixed finite family $(c_a,u_a)$ gives $F(\vartheta')=\sum_a c_a\vartheta'(u_a)$ for every $\vartheta'$ with this same $Q$. The $u_a$ are adelic points of $U(1)$. Each $c_a$ is integral under every local embedding at each prime not dividing the level norm. [Lean source · Definition of integral measure](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=27#L23)

### L31 Data.TameChar.IsIntegralMeasure.norm_sq

If $F(\vartheta')=\sum_a c_a\vartheta'(u_a)$, complex conjugation inverts a character value because it lies on the unit circle. Thus

$$
|F(\vartheta')|^2=\sum_{a,b}c_a\bar c_b\,\vartheta'(u_a u_b^{-1}).
$$

At each finite place, integrality of $\bar c_b$ under a given embedding follows by applying integrality of $c_b$ to the embedding composed with conjugation. Hence $c_a\bar c_b$ belongs to each required local integer ring, and the double sum defines an integral measure for the squared absolute value. [Lean source · Expand the double sum and use the conjugated embedding](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=34#L29)

### L40 Data.TameChar.IsIntegralMeasure.norm_apply_one_le

The trivial twist has level norm $1$, so the integral measure coefficients are integral at all primes. The trivial character takes value $1$ at each $u_a$, and $F(1)=\sum_a c_a$. Local integer rings are closed under finite sums, so the absolute value under each local embedding is at most $1$. [Lean source · Evaluate at the trivial twist and use local integrality](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=44#L36)

## Integrality of the point kernel and the rank-one lift

### L48 Logarithmic upper bound for the point

For $(\nu,z)$ the definition gives $z\le t_D$. By monotonicity for nonnegative quantities, every logarithmic upper bound for $t_D$ also bounds $z$. This is the instance `hasLogUpper_of_le`. [Range of the point](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l115-datapair) · [Lean source · Logarithmic bound instance](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source#L48)

### L55 Data.Pair.pointDatum

Take vacuum data on integral vectors indexed by the product of the target index set and the rank-one set. At the chosen level places its finite part prescribes reduction to a standard basis vector. At the twist places it requires the distinguished coordinate to reduce to $1$. Multiply by the vacuum scale $\kappa_0^{\#(n\times\mathrm{Unit})}$ to get the point datum. [Lean source · Level indicator and vacuum scaling](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=56#L52)

### L61 Data.Pair.pointKernel

For the rank-one data and twist, form the kernel with that vacuum point datum and jet scale $\overline{\pi_G}\,\mathrm{per}$, where $\mathrm{per}$ is the fixed global jet period. The resulting function takes finite adelic points of $U(1)$ and the target group as inputs. [Lean source · The point kernel and its scale](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=62#L58)

### L67 Data.Pair.trivialLift_apply

Assume $|n|=2z\ge4$. The unscaled lift of the trivial character is the class sum of the kernel forms over $U(1)$. The chosen-level stabilizers are trivial, so this becomes an ordinary finite sum over class representatives $u$. Expand the twist-level datum into a sum over the tuples of unit-group elements $A$ at the twist places. The corresponding finite points are $u k_A$, with $k_A$ a lift of those units. Move both finite sums outside the linear jet operator and insert the vacuum scale $\kappa_0^{|n|}$ and the fixed jet scale. At each finite target point $h$ this gives

$$
u_\vartheta(h)=\sum_{u,A}\operatorname{pointKernel}_{\vartheta}(u k_A,h).
$$

[Lean source · Absorb the class indices and normalizations into the point kernel](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=75#L64)

### L80 Data.Pair.weylGauge_pointKernel_le_one

Fix $\ell$ coprime to the twist-level norm. Put $L=\sum_\tau(c_\tau-z)$ for the total jet degree. Multiply the point kernel by

$$
d_0=g_{\rm Prod}^{\,2f|n|}(g_{\rm Prod}d)^L
$$

to give Weyl gauge at most $1$ under any $\ell$-adic embedding. The local integrality lemma for the scaled vacuum puts the point datum, after multiplication by $g_{\rm Prod}^{2f|n|}$, in the standard datum module for $g_{\rm Prod}$. The additional kernel scale $\overline{\pi_G}$ is an algebraic integer and has local absolute value at most $1$. The kernel divisibility theorem needs the further factor $(g_{\rm Prod}d)^L$, the second factor of $d_0$. After multiplication by $d_0$, the operator sends an input of gauge at most $1$ to an output of gauge at most $1$. The rank-one source Weyl vector $1$ meets this input bound, proving the bound on the point kernel. [Lean source · Point datum, scale, and multiplier](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=86#L76) · [Divisibility keeps the Weyl gauge from increasing](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l148-parametersmem_raises_of_dvd)

### L94 Data.Pair.isIntegralMeasure_intAlgPart

Fix $Q$. The point-kernel expansion of $u_{\vartheta'}$ uses the same finite points $g_x=u k_A$ for every twist character. In the squared norm, the two character factors combine into $\vartheta'(u_{xy})$ with $u_{xy}=\det(1,g_y)/\det(1,g_x)$. The finite Weil action depends on the twist character only through these factors. The remaining pairings and class weights depend on $Q$ and can be chosen uniformly for all $\vartheta'$ at that level. This gives $\mathrm{intAlgPart}(\vartheta')=\sum_{x,y}c_{xy}\vartheta'(u_{xy})$. [Lean source · Uniform coefficients from the point-kernel expansion](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=107#L88)

At a prime not dividing the level norm, the preceding bound shows that multiplying each point kernel by $\mathrm{denomBound}$ gives integral vectors in the two embeddings, one composed with conjugation. Their Gram pairing is integral. The factor $\mathrm{chosenGroupOrder}$ in the class sum cancels the stabilizer denominators. Division by $\mathrm{levelNorm}(Q)^{|n|-1}$ is division by a local unit. Thus every $c_{xy}$ is integral, and the finite expression is an integral measure. [Lean source · Denominators, Gram pairing, and local units](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=101#L94)

## Normalized L-values and their ratios

### L115 Data.Pair.intAlgPart_eq_mul_L

For $|n|=2z\ge4$, the rank-one Rallis formula gives the squared norm of the unscaled lift as

$$
C\,\left(\prod_{w\ {\rm chosen}}(q_w-1)\right)\,
(\text{hook constant})\,(\text{dimension of the weight space})\,
L^S(z,(\nu\vartheta)^{-1})\,\mathrm{levelNorm}(Q)^{|n|-1},
$$

Here $S$ is the union of the chosen places and $Q$, with the corresponding conjugate places omitted from the Euler product, and $C\ne0$. The constant $C$, the chosen places, and the weight space are independent of the twist. Scaling the lift in `trivialLift` by the fixed vacuum and jet factors, squaring the norm, and multiplying by $\mathrm{chosenGroupOrder}\cdot\mathrm{denomBound}^2$ still only modify a nonzero twist-independent constant. The denominator in `intAlgPart` cancels $\mathrm{levelNorm}(Q)^{|n|-1}$. Thus $\mathrm{intAlgPart}(\vartheta)=A\,L^S(z,(\nu\vartheta)^{-1})$ with $A\ne0$ independent of $\vartheta$. [Rallis squared-norm formula](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l191-lvaluedatainner_triviallift_self_eq_l) · [Definition of the normalization](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l249-datapairtriviallift "Starts at the first subsection for these definitions or lemmas") · [Lean source · Cancel the level norm](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=121#L112)

### L125 Data.Pair.ratio_ne_zero_and_real

The ratio $\rho_p(\vartheta,s)$ is defined as the ratio of absolute values of the two $L$-values and is real. Since $z\ge1$ and the weight satisfies $c_\tau\ge z$, the weight is nonzero. The twist has zero archimedean weight. Taking $s=\pm1$ or passing to the inverse character preserves the hypotheses of the lemma asserting that the $L$-values are nonzero. Both $L$-values are therefore nonzero and the ratio is strictly positive. [Definition of the ratio](/proof/notes?file=src%2FNew%2FExchange%2FLValueRatio.lean#l47-datapairratio) · [Nonvanishing of the $L$-values here](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l68-autcharhasweightl_ne_zero) · [Lean source · Reality and nonvanishing](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=127#L123)

### L131 Data.Pair.ratio_eq_intAlgPart_div

Apply the formula $A\,L^S$ to `intAlgPart` for the trivial and twisted characters and divide. The constant $A$ cancels. Both normalized values are nonnegative reals and the $L$-values are nonzero, so the quotient equals its complex absolute value. This is the ratio of the absolute values of the $L$-values, namely $\rho_p(\vartheta)$. [Lean source · Divide and take absolute values](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=133#L129)

### L137 Data.Pair.intAlgPart_ne_zero

If the twisted `intAlgPart` were zero, the preceding identity would force $\rho_p(\vartheta)$ to vanish, a contradiction. This also applies to the trivial twist. [Lean source · Nonvanishing of the ratio excludes a zero numerator](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=138#L135)

### L142 Data.Pair.trivialLift_ne_zero

A zero rank-one lift has zero squared norm and thus zero `intAlgPart`, contrary to the preceding lemma. [Lean source · Squared norm and normalization](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=142#L140)

## L-values at neighboring points and the twist-level factor

### L151 Data.IsFitFamily.heightLe_of_eq_zpow_mul

For each $\iota$, if $y'_\iota\ne0$, it is $y_\iota$ times an integer power of the twist-level norm. This norm is coprime to the prime of $\iota$, so it has absolute value $1$ there. Thus $y_\iota,y'_\iota$ have the same local absolute value in that case, and if $y'_\iota=0$ its absolute value is still bounded by that of $y_\iota$. By monotonicity of the height, the upper bound $c$ for $y$ also bounds $y'$ after enlarging it to $c'\ge c$. [Lean source · Coprimality and monotonicity of height](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=154#L148)

### L160 Data.Pair.lowerPoint

For a proposed point $u$, put $u'=\max(1,\min(u,z))$ and keep the character and weights. Since the original point satisfies $z\in[1,t_D]$, we have $1\le u'\le z\le t_D$, verifying `z_mem`. At every place $u'\le z\le c_\tau$, verifying `le_c`. The remaining fields come from the original pair. [Lean source · Check the two inequalities](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=161#L158)

### L166 Data.Pair.lValueProd_eq

Write $\Pi_S(\eta,z)=(\prod_{w\in S}q_w)^{z^2}\prod_{u=1}^z|L^S(u,\eta)|^2$. The twist enlarges the chosen set $S$ by the disjoint set $Q$, adding a factor $\mathrm{levelNorm}(Q)^{z^2}$ to the product of prime norms. For each $1\le u\le z$, lower the point to $u$ with the same character and weights. The squared ratio $\rho_u$ gives the quotient of squared absolute values of the twisted and untwisted $L$-values at that point. Multiplying the pointwise identities yields

$$
\Pi_{S\cup Q}((\nu\vartheta^s)^{-1},z)
=\mathrm{levelNorm}(Q)^{z^2}\,
\Pi_S(\nu^{-1},z)\prod_{u=1}^z \rho_u(\vartheta,s)^2 .
$$

[Definition of the product](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l24-lvalueprod) · [Lean source · Disjoint union, lowering the point, and multiplying the ratios](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=173#L163)

### L175 Both length parameters are nonzero

The Boolean parameter selects $1$ or $D.b_1$. The first is nonzero and the second has a nonzero instance. Case analysis on the Boolean gives the desired nonzero instance. [Lean source · Case analysis for the nonzero instance](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source#L175)
