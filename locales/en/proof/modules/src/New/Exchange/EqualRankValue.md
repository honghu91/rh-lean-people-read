# Hyperbolic-plane descent and the equal-rank theta constant

First establish the complementary-rank theta exchange on larger spaces using standard data. Then use adapted splittings to remove the hyperbolic planes one at a time. Two exchanges between a positive-definite space and the rank-zero space determine the equal-rank value in the normalization. [Final complementary-rank exchange](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem)

[Construction of real data in the larger space](/proof/notes?file=src%2FNew%2FExchange%2FRealPair.lean#l59-exists_stdexchange_top) · [Compare periods and central coefficients](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l111-stdexchange_of_periods) · [Extend the exchange from standard data to all partners](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l29-partner_mem_of_stdcoldatum) · [Preimages of determinant vectors under the cone integral](/proof/notes?file=src%2FNew%2FExchange%2FDeterminantVectors.lean#l88-surjon_cone_integral_detvectors)

### L24 exists_isBaseAdapted

Suppose the target sign vector has length greater than the rank of $W$ by $2|p|$ and has $|p|$ more negative entries. Adding $|p|$ hyperbolic planes to $W$ gives the required numbers of both signs. Reindex by a sign-preserving bijection. The splitting of the hyperbolic direct sum retains its Gram identities under reindexing, as well as orthogonality and integrality of the finite frame. This gives a space of the target signature with the adapted splitting. [Lean source · Reindex the space and preserve integral adaptedness](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=29#L22)

### L31 slice_zero_congr

Suppose the isotropic frames $k$ of the two splittings agree up to reindexing and the residual embedding $i$ is the same. These are the parts of the splitting used in the mixed-model zero term. Reindexing preserves the relevant Gram identities, giving equal zero slices. [Lean source · Compare the zero terms of the mixed models](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=33#L31)

### L35 slice_zero_comp

In the composite splitting, the mixed-model zero term is the composite of the outer and inner zero terms in that order. Apply the formula for the zero term of an integrated vector, checking the normalization by the value of the first stage on the vacuum vector. This gives $\operatorname{slice}_{A\circ B}(0)=\operatorname{slice}_B(0)\circ\operatorname{slice}_A(0)$. [Zero term for a composite splitting](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean#l44-spacesplittingzeroterm_comp) · [Lean source · Compose the two zero terms and check the vacuum normalization](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=39#L35)

### L44 exists_stdExchange_removing_planes

Suppose $W'$ splits in adapted fashion as $W$ plus $|p|\ge1$ hyperbolic planes, with $W$ of even rank. The comparison space $V'$ has $|p|$ more positive and $|p|$ more negative signs than $V$. We seek a map $f$ on the real data carrying a standard exchange on the large spaces to one on the smaller spaces. Use the zero slice along the splitting for the right-hand datum and retain the equal-rank normalization $\ell$.

**Remove one plane.** Reindex the splitting by a single coordinate and choose an adapted model adding one plane to the comparison space. The large-side constant term gives the cone-integral operator $f$ and a nonzero factor $\gamma$. With $e=\operatorname{rk}V-\operatorname{rk}W/2$ it gives $|\gamma|^2\Pi(e)=C\Pi(e+1)$. Moving the larger comparison space to its prescribed model multiplies the value by a factor $a$ of modulus $1$. [Derivation of the large-side constant term](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l63-exists_constant_term_thetalarge) · [Lean source · Construct and compare the larger models](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=63#L49)

Take the source constant term on the right as well. Rapid decay and the bound for standard column data allow interchange of the target integral with the constant-term expansion. A nonzero contributing index would give a nonzero isotropic column in the comparison space, which can be included in a splitting. The constant-term formula for that splitting expresses the contribution as a target zero term. Translation along the frame fixes the relevant local standard datum, while the zero-term evaluation acquires a nontrivial phase. Thus the contribution vanishes. Only the index-zero term remains, the pairing on the smaller space with standard column data times the vacuum factor $v_{\mathrm{vac}}$. If the old exchange factor is $c$, the new one is $c\,v_{\mathrm{vac}}a/\gamma$. Write $D$ for the old exchange normalization. The formula for the squared modulus of $\gamma$ gives new normalization $DC/|v_{\mathrm{vac}}|^2$, replacing $\Pi(e+1)$ by $\Pi(e)$. The cone integral also maps onto the determinant vectors after descent under the specified parameter, rank and weight conditions. [Interchange the target integral and source constant term](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l64-integral_thetaintegral_lineradical) · [Constant term of a nonzero isotropic column](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l51-consttermat_smul_k) · [Vanishing from local invariance and a nontrivial phase](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l60-name_eq_zero_of_invariant) · [Lean source · Interchange integrals, cancel the nonzero indices and identify the zero term](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=82#L61) · [Surjectivity of the cone integral on determinant vectors](/proof/notes?file=src%2FNew%2FExchange%2FDeterminantVectors.lean#l88-surjon_cone_integral_detvectors)

**Induct on the number of planes.** With at least two planes, take an adapted intermediate splitting and descend in two stages on both the original and comparison spaces. Compose the two data maps. The zero slices are compatible with reindexing and composition by L31 and L35. Composing the two surjections gives surjectivity on determinant vectors. [Lean source · Insert an intermediate splitting and compose](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=87#L83)

[Lean source](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=87#L44)

### L97 exchange_of_partners

Let $W$ have even rank and let the rank and signature of $W$ be the sums of those of the comparison spaces $U,V$. Fix an adapted higher-rank splitting, rapid equal-rank datum $z$, and rapid datum $y$ on the $U$ side. Reverse the signs of $U$ and the corresponding Weil coordinates. The coordinate change preserves the vacuum and norm, and the weighted norm formula preserves rapid decay. Use a smooth, nonnegative compactly supported function to extend the vector to the higher-rank model with prescribed reverse zero slice. The standard exchange at higher rank produces a pair of data, with ratio controlled by the equal-rank value of $z$. Descend along the adapted splitting by L44. By L35 the resulting right-hand datum is the original sign-reversed datum. [Lean source · Extend to higher rank, apply standard exchange and descend](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=119#L106)

This gives the identity for standard partner data. For a fixed character, write the difference of the two theta expressions as an equivariant linear map of the second datum alone. Its kernel is stable under the relevant local group action. It contains the standard column data, so generation by those data extends vanishing to all locally constant partner column data. Undo the coordinate reversal and change the quotient integral back to $U$. Transposition of the data and conjugation of the support contribute $\chi(t)^{\operatorname{rk}U}$ and a kernel reversal factor, both of modulus $1$. Thus the new exchange factor satisfies

$$
C|c|^2=\Pi\!\left(\operatorname{rk}V-\tfrac12\operatorname{rk}W\right)
\operatorname{equalRankThetaRatio}(z),
$$

The comparison identity now holds for all local partner data. [Equivariant difference and generation from standard data](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l29-partner_mem_of_stdcoldatum) · [Lean source · Extend to partner data and undo the reversal](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=141#L120)

[Lean source](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=141#L97)

### L146 name_vacElem_of_isEmpty

In rank zero the finite matrix parameter can only be $0$, where the box indicator is $1$. Thus any $\Phi$ is $\Phi(0)$ times the box indicator. Apply the formula for box data on the vacuum and linearity to obtain $\operatorname{name}(\Phi)\operatorname{vac}=\Phi(0)\operatorname{vac}$. [Lean source · Reduce to the box indicator](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=149#L146)

### L160 exists_equalRankThetaRatio_value

Suppose $W$ has $q$ negative signs and rank $2k+2q$, and the weight at each infinite place is at least $k$. Take the standard positive-definite space $J$ of rank $2k$. By L24 choose a space $X$ of the same signature as $W$ such that $X$ splits in adapted fashion over $J$. Let $Y$ be $X$ plus one hyperbolic plane, so $Y$ also has an adapted splitting over $J$. Define

$$
R_Y(\nu,v)=\frac{|\theta_{\mathrm{large}}(Y,Y;\nu,v)(1)|^2}{\Pi(\operatorname{rk}Y/2)}
$$

This equal-rank normalized value uses the standard finite determinant datum. The product $\Pi$ is the integer-indexed product of Hecke $L$-values for the chosen tame character. [The product for integer indices](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l29-lvalueprodint) · [Definition of the equal-rank value](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l90-equalrankthetaratio) · [Lean source · Choose the positive-definite model and adapted splitting](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=170#L157)

**Obtain a nonzero value.** Suppose $R_Y$ is zero for all tame characters and rapid data. Since $\Pi$ is positive, the equal-rank integral vanishes at the identity. The even-rank constancy result makes it vanish everywhere. Factor the kernel for product data and insert the vanishing in the higher-rank period exchange, with zero as right-hand datum. Surjectivity on determinant vectors in L44 lets us choose a higher-rank datum descending to the vacuum vector on $J$. The descended identity would make the vacuum value for the rank-zero comparison vanish. Its unique parameter is zero and the standard datum has value $1$, so the direct calculation gives $1$. With any tame character this is a contradiction to simultaneous vanishing of all normalized values. If the family of characters is empty, the conclusion quantified over it is vacuous. [Equal-rank integrals are constant](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l75-thetalarge_eq_apply_one_of_even_rank) · [Lean source · Descend to the vacuum and prove nonvanishing](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=192#L169)

**Cancel the character-dependent product.** Fix a rapid datum $v_1$ giving a nonzero value at some character. Use this same $v_1$ as the equal-rank datum in the two directions of the exchange in L97 between $J$ and the rank-zero space. The squared moduli of the exchange factors contain $\Pi(k)R_Y(\nu,v_1)$ and $\Pi(-k)R_Y(\nu,v_1)$ respectively. Insert standard data and use the integral adjointness of lift and descent to identify the product of the factors with the value of a fixed rank-zero integrated vector. Since $\Pi(k)\Pi(-k)=1$, we get

$$
R_Y(\nu,v_1)^2=B C\,|\operatorname{ev}_0(x)|^2,
$$

The right side is independent of $\nu$. The ratio is nonnegative, so it is constant and its chosen nonzero value makes the constant nonzero. Replace $X$ by $W$ of the same signature. Transport of spaces multiplies by a unit-modulus factor, and the equal-rank integral is independent of its evaluation point. Hence the normalized value is unchanged. This gives the required datum and constant on $W$ with one hyperbolic plane added. [Integral adjointness of theta lift and descent](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l117-thetakernelintegral_lift_eq_integral_descent) · [Unit-modulus factor under transport of spaces](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l45-thetalarge_move) · [Lean source · Exchange twice, cancel the product and transport the model](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=209#L193)

[Lean source](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=209#L160)
