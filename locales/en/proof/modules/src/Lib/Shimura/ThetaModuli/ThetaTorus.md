# Period lattices and canonical theta coordinates of PEL tori

### L15 Type class instance

Take the line bundles with coordinates from the two projective embedding witnesses. `LineBundle.IsProjEmbedding.mul` multiplies their coordinates to give a projective embedding for the composite structure map. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=16#L15)

### L21 HasProjEmbedding.pi

For every $A_i/S$, choose a projective embedding with coordinates. The projections are jointly monic, so isProjEmbedding_pi gives an embedding of the finite fiber product using the product line bundle. Compose with the closed immersion $i$ to obtain a projective embedding of $W/S$. [Projective embedding of a finite product](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l91-linebundleisprojembedding_pi) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=25#L21)

### L29 PeriodMap.isSignedFrameFor

The frame identity is part of the period-map data. To prove the sign condition at an infinite place $v$, use vectors supported only at $v$ in the polarization formula, so only that summand survives. Alternation of the Riemann form and compatibility with the complex structure give Hermitian symmetry of the resulting local matrix, since the factor $D.\xi$ is purely imaginary. Check the entries by using two standard basis vectors and arbitrary complex scalars. A nonzero local vector $u$ stays nonzero under its one-place inclusion followed by $Q$. Positivity of the Riemann form applied there gives strict positivity of the local quadratic form with the sign determined by $\operatorname{Im}(D.\xi)>0$ and the reflection factor at $v_0$. Applying of_dotProduct_mulVec_pos at each place completes the IsSignedFrameFor condition. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=40#L29)

### L46 PEL.rescaledBeta

Define $\beta_1=|T|\beta-\lfloor |T|/2\rfloor$ in the ring of integers, using the natural-number inclusion for the second term. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L46)

### L48 PEL.lagrangian_le_T

For a class in the Lagrangian, choose a representative and apply mem_lagrangian. Its adelic pairing is trivial against every representative of a class in the Lagrangian. In particular it is trivial against the representatives of the zero class, so mem_T places the class in the required subgroup. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=49#L48)

### L52 PEL.rTorsion

Pull back the zero subgroup under the additive endomorphism of multiplication by $r$. This kernel consists exactly of the torsion classes killed by $r$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L52)

### L58 ratLift

Use surjectivity of frameTorsionClass to choose a representative $\sigma$ for each class. Replace the chosen representative by $\sigma(s)-\sigma(0)$ to normalize the representative of the zero class to zero. [Surjectivity of the frame torsion-class map](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l26-frametorsionclass_surjective) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L58)

### L60 frameTorsionClass_ratLift

The additive map frameTorsionClass sends $\sigma(s)$ to $s$ and $\sigma(0)$ to zero, so their difference still represents $s$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=61#L60)

### L65 PeriodMap.intAction

Include $\mathcal O_E$ in $E$ and use the multiplication operators given by the CM embeddings. Transport the operators to $V$ through the period map. The composite is a ring homomorphism. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L65)

### L70 ThetaTorus

The polarised period map comes with a reflection, and the actions of $c$ and $\bar c$ must be adjoint for $B$. There must also be a complex-linear isomorphism to the standard ball fiber that sends the integer-ring action to scalar multiplication by the distinguished CM embedding, its conjugate, and the chosen embeddings at the other places on their respective components. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=74#L70)

### L80 PeriodMap.latticeOver

Take the vectors in $E^n$ whose frame torsion classes lie in $S$. Their image under the real embedding and period map is the lattice in $V$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L80)

### L84 PeriodMap.periodLattice

Use the zero subgroup in latticeOver. The resulting lattice is the period image of the vectors with integral frame coordinates. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L84)

### L88 PeriodMap.multiplier

Take the canonical multiplier of $B$ for the integral action operator $F(\beta_1)$, defined by exponentiating the Riemann form with this operator. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L88)

### L92 PeriodMap.periodPoint

Use toRealVectors to place the rational vector $y$ in the real vector space, then apply the period map $Q$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L92)

### L96 PeriodMap.torsionLift

Choose a representative of the torsion class in $E^n$ by ratLift and send it to $V$ by periodPoint. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L96)

### L106 PeriodMap.torsionLift_zero

At the zero class ratLift gives $\sigma(0)-\sigma(0)=0$. Both linear maps preserve zero, so the period lift is zero. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L106)

### L108 PeriodMap.mem_latticeOver

Expand the lattice as the image of the inverse image subgroup. Both toRealVectors and $Q$ are injective, so a given period point belongs to that image exactly when the original vector's frame torsion class belongs to $S$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=109#L108)

### L111 PeriodMap.latticeOver_mono

If $S\subseteq S'$, their inverse images under the torsion-class map have the same inclusion. Taking the period images preserves it. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L111)

### L113 PeriodMap.dualLattice_inf_latticeOver_top

Every element of $x.\operatorname{latticeOver}(\top)$ is the period image of some $y\in E^n$. By riemannForm_eq and fourierChar_polarisationForm, the condition that its Riemann phase with the lattice over $S$ be $1$ becomes the condition that the adelic pairing in frame coordinates have Fourier character $1$. The unit in the frame identity preserves the test of equality to $1$. To extend the test from rational to adelic coordinates, note that membership in the preimage of the torsion subgroup is open, and the character equation with value $1$ defines a closed set by continuity. Therefore the implication from membership to the character equation is closed. Rational frame coordinates are dense, so isClosed_property extends the implication to all adelic coordinates. By the hypothesis, this says exactly that the frame torsion class of $y$ lies in $S'$. Apply mem_latticeOver to identify membership on both sides. [Comparison of the polarization form and the adelic character](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean#l116-fourierchar_polarisationform) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=121#L113)

### L123 PeriodMap.intAction_mem_periodLattice

Represent a period lattice element by a vector of $E^n$. The integer-ring action commutes with toRealVectors and the period mapping, and multiplication by an integer of the field preserves integral frame coordinates. Its image therefore stays in the period lattice. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=124#L123)

### L126 PeriodMap.nsmul_mem_latticeOver

In characteristic zero multiplication by $m$ on $E^n$ is invertible when $m\ne0$. If $mu$ lies in the lattice, divide a rational representative of it by $m$ to obtain a rational representative of $u$. The torsion-class map is additive, so the torsion class of the representative multiplied by $m$ is computed by multiplication in the torsion module. Hence membership is equivalent to the original class lying in the inverse image of $S$ under multiplication by $m$. The same calculation on representatives proves the reverse implication. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=128#L126)

### L130 PeriodMap.relIndex_latticeOver

The image under the injective real embedding followed by $Q$ has the same relative index. For the inverse image under the frame torsion-class map, its surjectivity and relIndex_comap identify the index with the index of $S$ relative to $S'$ in the torsion module. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=132#L130)

### L134 PeriodMap.card_nsmul_mem_periodLattice

By relIndex_latticeOver, the period lattice has index $[T:0]=|T|$ in the lattice over $T$. Each element of the finite quotient is killed by its cardinality, so multiplying by that integer takes an element into the period lattice. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=135#L134)

### L137 PeriodMap.intAction_rescaledBeta_mem_latticeOver

The vector $u$ is also in the lattice over $T$, so $|T|u$ belongs to the period lattice. Applying $\beta$ leaves it in the period lattice and hence in the lattice over $S$. The term $\lfloor|T|/2\rfloor u$ already lies in the lattice over $S$. The action of $\beta_1$ is the difference of these two terms, so it stays in the lattice. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=141#L137)

### L143 PeriodMap.riemannForm_intAction_rescaledBeta

Write $|T|=2m+1$. The identity $\bar\beta=1-\beta$ gives $\bar\beta_1=1-\beta_1$. In the polarization formula the action of $\beta_1$ on the first argument can be transferred to the second argument as the conjugate action. Substituting the conjugate identity and expanding the difference gives the asserted Riemann form identity. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=147#L143)

### L149 PeriodMap.isAppellHumbert_of_le

Apply the Appell–Humbert criterion for a canonical multiplier. Its adjoint identity follows from riemannForm_intAction_rescaledBeta, and re_symm gives the condition on the real part. For a point of $L$, the action of $\beta_1$ stays in the lattice over the Lagrangian by lagrangian_le_T and intAction_rescaledBeta_mem_latticeOver. By dualLattice_inf_latticeOver_top and D.mem_lagrangian, that lattice equals the intersection of its dual with the full rational period image. Hence the required Riemann phase for these two points is $1$, which verifies the remaining condition. [The Appell–Humbert criterion for canonical multipliers](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean#l45-isappellhumbert_canonicalmultiplier) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=152#L149)

### L154 PeriodMap.isAppellHumbert_periodLattice

The zero subgroup lies in D.lagrangian, so the period lattice lies in the lattice over the Lagrangian. Apply isAppellHumbert_of_le to this inclusion. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=155#L154)

### L157 PeriodMap.isAppellHumbert_latticeOver_lagrangian

Apply isAppellHumbert_of_le to the inclusion of the lattice over the Lagrangian in itself. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=158#L157)

### L160 PeriodMap.dualLattice_le_latticeOver_top

The lattice over $S$ contains the period lattice, so a point of its dual also belongs to the dual of the period lattice. The finite-order property of the Appell–Humbert dual lattice takes a nonzero integer multiple of the point into the period lattice. By nsmul_mem_latticeOver, the point already belongs to the lattice over a torsion subgroup, hence to the lattice over the entire torsion module. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=163#L160)

### L165 PeriodMap.dualLattice_periodLattice

By L160, intersecting the period dual lattice with the lattice over the full torsion module leaves it unchanged. Apply dualLattice_inf_latticeOver_top with D.mem_T to identify this intersection with the lattice over $T$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=166#L165)

### L168 PeriodMap.discreteTopology_latticeOver_lagrangian

The lattice over the Lagrangian lies in the lattice over $T$, identified in L165 with the dual of the period lattice. The latter is a full-rank lattice with the discrete topology, and its subspace is also discrete. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=170#L168)

### L172 PeriodMap.sub_mem_periodLattice_iff

By additivity of periodPoint the difference of the period points is the period of the difference vector. Now apply mem_latticeOver with the zero subgroup. Its torsion class is zero exactly when the original classes coincide. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=173#L172)

### L175 PeriodMap.torsionLift_mem

The chosen representative has the given class $s\in T$. By mem_latticeOver its period image lies in the lattice over $T$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L175)

### L177 PeriodMap.riemannPhase_rescaledBeta_eq

Put $N=|T|$ and $m=\lfloor N/2\rfloor$. The term $F(\beta)(Nu)$ belongs to the period lattice, so its phase with $\operatorname{periodPoint}(y)$ in the lattice over $T$ is $1$. Expanding $F(\beta_1)u=F(\beta)(Nu)-mu$ leaves only the negative term, whose sign is canceled by swapping the two arguments of the Riemann form. The vectors $y,z$ have the same torsion class, so the difference of their period points lies in the period lattice. Its phase with $u$ is $1$. The same holds after multiplying the argument by the integer used in the phase, so replacing $y$ with $z$ gives the claimed result. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=184#L177)

### L188 PeriodMap.bicharacter

The zero class has zero lift and hence phase $1$. For $s+t$, the sum of the chosen representatives is another representative of the same class. The identity riemannPhase_rescaledBeta_eq permits this replacement, and additivity in the argument turns the phase of the sum into the product of phases. This defines an additive character. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=191#L188)

### L193 PeriodMap.bicharacter_neg_eq_swap

The value of the character at $-t$ is the inverse of its value at $t$. By L177 both sides are phases between the lifts, with one argument multiplied by $m=\lfloor|T|/2\rfloor$. Interchanging the lifts in the alternating form inverts the phase, giving the equality. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=195#L193)

### L199 PeriodMap.mem_lagrangian_of_bicharacter_sq

Let $u$ be the lift of $s$. For a point $l$ of the lattice over the Lagrangian, use a representative of its class in L177 to evaluate the square of the character. Since $2\lfloor|T|/2\rfloor=|T|-1$, the hypothesis says that the phase between $l$ and $(|T|-1)u$ is $1$. But $|T|u$ lies in the period lattice and $l$ belongs to its dual, so the phase for that multiple is also $1$. Dividing the two phases gives that the phase between $l$ and $u$ is $1$. Thus $u$ is in the dual of the lattice over the Lagrangian. The lift $u$ also lies in the lattice over the full torsion module, so dualLattice_inf_latticeOver_top with the Lagrangian condition puts $u$ in the lattice over the Lagrangian. Its class is $s$, as required. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=206#L199)

### L210 PeriodMap.exists_thetaSpace_lagrangian_le_span

By L113, L160 and self-annihilation of the Lagrangian, the lattice over the Lagrangian equals its dual. By finrank_sq_eq_relIndex the square of the complex dimension of the associated theta space is $1$, so the dimension is $1$. Apply finrank_eq_one_iff' to choose a nonzero generator whose complex multiples give all the elements. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=213#L210)

### L218 PeriodMap.thetaCoord

Take the normalized translate of the chosen generator of the theta line by the period lift of $t$. This is the $t$th coordinate function. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=219#L218)

### L221 PeriodMap.thetaCoord_mem_thetaSpace

Restrict the chosen generator's transformation rule to the period lattice. The lift of $t$ belongs to the period dual lattice. By thetaShift_mem_of_dual the twisted translate stays in the theta space for the period lattice. The normalizing scalar multiple is in the same subspace. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=223#L221)

### L225 PeriodMap.thetaCoord_mem_thetaSpace_lagrangian

Apply thetaShift_mem to the lattice over the Lagrangian. At $l$, translating multiplies the original multiplier by the additional phase $B.\mathrm{riemannPhase}(l,a_t)$. Normalizing by a scalar preserves the transformation law, giving membership in the indicated theta space. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=227#L225)

### L229 PeriodMap.thetaCoord_ne_zero

Apply the reverse twisted translation. By thetaShift_thetaShift, the result is the chosen generator times a nonzero scalar, because the exponential and the canonical multiplier are nonzero. The generator is nonzero, so the translated coordinate function is nonzero. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=231#L229)

### L233 PeriodMap.thetaCoord_eq_of_mem_lagrangian

When $s$ belongs to the Lagrangian, its lift lies in the corresponding lattice. By mem_thetaSpace_iff_normalizedShift, normalized translation along this lattice fixes the generator of the theta line. This coordinate therefore equals the one at the zero lift. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=235#L233)

### L239 PeriodMap.thetaCoord_eq_normalizedShift

The period points of the given and chosen representatives differ by $l$ in the period lattice. By L221 and the theta transformation rule, normalized translation by $l$ fixes the current theta coordinate. Use normalizedShift_normalizedShift to combine the two translations. Its phase pairs $F(\beta_1)l$ with the chosen lift. The first point remains in the period lattice and the second is in its dual, so the phase is $1$. This proves that the given representative yields the same coordinate. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=247#L239)

### L249 PeriodMap.thetaShift_thetaCoord

Write the usual twisted translation as normalized translation times the canonical multiplier. The composition formula for two normalized translations contributes a phase pairing $F(\beta_1)\operatorname{periodPoint}(y)$ with the lift of $t$, namely the bicharacter. The combined representative is $y+\operatorname{ratLift}(t)$, whose class is $s+t$. Now apply thetaCoord_eq_normalizedShift. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=254#L249)

### L258 PeriodMap.exists_thetaCoord_sign_smul

The integer units are $1,-1$. For $1$ take $\varepsilon=1$. For $-1$, compose the chosen generator with $z\mapsto-z$. The canonical multiplier formula and the lattice transformation rule show that it belongs to the same theta line, so it is the original generator times some $\varepsilon$. For each coordinate, replace the representative of $-t$ by the negative of the original representative. Expand the normalized translations and use bilinearity to see that the same $\varepsilon$ works for all $t,z$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=263#L258)

### L267 PeriodMap.valuation_multiplier_mul_bicharacter

The point $u$, the lift of $t$, and $F(\beta_1)u$ all lie in the lattice over $T$. Multiplying each by $|T|$ takes it into the period lattice. By exp_riemannForm_pow_eq_one, the canonical multiplier and pairing phase formed from these vectors are roots of unity. A multiplicative field valuation is $1$ on roots of unity, so the valuation of their product is $1$. [Finite order of the Riemann form exponential](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l179-isappellhumbertexp_riemannform_pow_eq_one) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=271#L267)

### L276 PeriodMap.hasGoodReduction_trivial

The Appell–Humbert identity and positivity come from the period data. The canonical multiplier squares to $1$ on the period lattice because $\beta_1$ preserves it and the Riemann form is integral there. Some nonzero natural number kills the quotient of the dual by the period lattice, and that number has value $1$ for the trivial valuation. The PEL degree condition gives $r>1$, and its value is also $1$.
 
With the trivial valuation the size at a point is $1$ if the value is nonzero and $0$ otherwise. By eq_zero_of_torsionPoints a nonzero theta function must have a nonzero value at a torsion point, so its supremum norm is $1$. The zero function has norm zero. The product of two nonzero entire functions is nonzero by eq_zero_of_entire_mul_eq_zero, proving multiplicativity for two nonzero factors. If one factor is zero, multiplicativity also follows from sizeAt_mul. This gives HasGoodReduction. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=284#L276)

### L286 PeriodMap.thetaNorm_thetaCoord

Shift the zeroth coordinate along the $i$th lift. By thetaShift_thetaCoord the result is the $i$th coordinate times the canonical multiplier and character factors, whose product has value $1$. Independently, thetaNorm_thetaShift preserves the theta norm under translation by a dual-lattice element. The two equalities give the same norm for the $i$th coordinate and the zeroth coordinate. [Translation invariance of the theta norm](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l113-isampletypethetanorm_thetashift) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=290#L286)

### L292 PeriodMap.formSpan_eq_normBall

First consider degree one. All coordinates are in the theta space and have the same norm as the reference coordinate, so their span over the valuation ring lies in the norm ball. For the reverse inclusion, mem_of_mem_normBall only requires that the span contain all translates of the reference coordinate along the dual lattice. The dual lattice is the lattice over $T$. By thetaShift_thetaCoord each translate is a coordinate times a scalar of valuation $1$, so that scalar belongs to the valuation ring. Thus the ball is exactly the span of the coordinates. For degree $r^j$, apply normBall_pow_pow. The condition on the shifted dual lattice follows from the inclusion of the $r$-torsion subgroup in the Lagrangian and nsmul_mem_latticeOver. L225 gives the transformation rule on the lattice over the Lagrangian. The resulting norm ball is the span of the coordinate products of degree $r^j$. [Generation criterion for the norm ball](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l160-hasgoodreductionmem_of_mem_normball) · [Powers of the norm ball](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l190-hasgoodreductionnormball_pow_pow) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=301#L292)

### L305 PeriodMap.thetaCoord_vector_ne_zero

By exists_apply_ne_zero there is a degree $r$ theta function for the period data that is nonzero at $z$. Under the trivial valuation, exists_eq_smul_normBall writes it as a scalar multiple of a function in the norm ball, with the nonzero $\theta_0^r$ as a reference function. By formSpan_eq_normBall, the ball is spanned by degree $r$ products of coordinates. If every $\theta_t(z)=0$, all these positive-degree products vanish at $z$, as do their linear combinations and scalar multiples. This contradicts the choice of theta function. [A theta function nonvanishing at a prescribed point](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l24-isappellhumbertexists_apply_ne_zero) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=312#L305)
