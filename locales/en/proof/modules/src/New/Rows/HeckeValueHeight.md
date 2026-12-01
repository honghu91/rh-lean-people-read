# Inverse Hecke value ratios and the cost of a direction

Fix admissible data $D$. Write $B_0=\mathcal B/(mk)$ and $F_\ell=D.\mathrm{forcedPart}(\ell)$. Let $\rho_p(\vartheta)$ denote the ratio for the character pair $p$ at twist $\vartheta$. The rank-one comparison bounds the height of the inverse ratio by an error term minus the cost $\mathscr U$ of one direction.

## Finding a term with large local absolute value

### L28 exists_twisted_classSum_ge

Let $G$ be the group of finite adelic points of a rank-one unitary group. Suppose $\Gamma$ contains the rational points and $K$ contains the principal congruence level at the chosen places $S$. Assume finite double coset space and trivial stabilizers. Since $G$ is commutative, the double coset space is the finite group quotient $Q=G/(\Gamma K)$. The class sum is the ordinary sum over class representatives, and the constant $1$ has class sum $|Q|$. Let $z$ be the inverse of the chosen representative of the identity class so that right multiplication by $z$ takes that representative to $1$.

Every complex character of the finite quotient is realized, through the determinant, by an allowable tame character. Take the Fourier coefficients

$$
a_\chi=\frac{1}{|Q|}\sum_{g\in Q}\chi(gz)s(gz),
$$

where $g$ runs through the chosen representatives. Character orthogonality gives $\sum_\chi a_\chi=s(1)$, since the character sum at each other class vanishes. In the specified $\ell$-adic embedding, the ultrametric triangle inequality gives $|\iota(s(1))|_\ell\le\max_\chi|\iota(a_\chi)|_\ell$. A character attaining the maximum gives the claim. [Lean source · Identifying the quotient, realizing its characters, and summing the Fourier coefficients](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=45#L24) · [Realizing characters of the quotient by tame characters](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l97-autcharexists_mem_tamechars)

### L52 Data.exists_factorisation_le

Suppose $V^{|G|}=\prod_{\chi\in G}a(\chi)b(\chi)$. Fix $\psi\in G$ and set $\phi=\psi\chi^{-1}$. This gives a permutation $\chi\mapsto\phi$ with $\phi\chi=\psi$. The product of the substituted factors $a(\psi\chi^{-1})b(\chi)$ over $\chi$ is still $V^{|G|}$. Map to the normed field and apply the absolute value. The maximum factor raised to the power $|G|$ is at least $|\iota(V)|^{|G|}$. The maximizing factor gives the desired decomposition. [Lean source · Permuting the factors and comparing with their maximum](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=56#L49)

## Constructing test forms using flat comparison lines

### L60 Data.Pair.xiSum

Write $\Xi_\vartheta$ for the normalized lift of the trivial rank-one input for a flat pair at twist $\vartheta$, and $\mathrm{den}$ for its common denominator bound. Take the finite class sum at the target level, multiplying $F(h)$ in each term by

$$
\frac{\mathrm{den}}{\mathrm{levelNorm}(\vartheta)^{m-1}}\,
\langle 1,\mathrm{den}\,\Xi_\vartheta(h)\rangle_{\mathrm{Gram}} .
$$

Here $m$ is the target rank of the flat lift. Multiply the class sum by $\mathrm{chosenGroupOrder}$. [Lean source · Definition of the weighted class sum](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=62#L58)

### L64 Data.Pair.xiSum_mem

`xiSum` weights the values $F(h)$ by values of the flat lift from rank one and takes their class sum. If every $F(h)$ belongs to a common submodule over the local valuation ring, it suffices to show integrality of the weights. The stabilizer order divides $\mathrm{chosenGroupOrder}$, so the prefactor clears the class denominators. The first weight factor is $\mathrm{denomBound}/\mathrm{levelNorm}(\vartheta)^{m-1}$ with integral numerator and denominator a unit at $\ell$. The second factor is $\langle 1,\mathrm{denomBound}\cdot u_\vartheta(h)\rangle$, where $u_\vartheta$ is the flat lift. Expand the lift into point kernels. Their Weyl gauge bound gives integrality in the second argument, while the vector $1$ in the flat weight is integral for the conjugate embedding. The integral pairing puts the inner product in the local valuation ring. Closure of the submodule under these scalars and under addition gives the result. [Lean source · The weights and denominator clearing](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=69#L58) · [Integrality of the point kernels](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l80-datapairweylgauge_pointkernel_le_one)

### L71 Data.Pair.smul_apply_xiSum

Suppose the conjugate-linear functional $L$ gives, on each $F(h)$, a corresponding rank-one kernel value times the common factor $BA$. Move $L$ inside `xiSum` and conjugate the weights, so $\langle1,u_\vartheta(h)\rangle$ becomes $\langle u_\vartheta(h),1\rangle$. By the hypothesis the inner sum is the pairing of the lift $u_\vartheta$ with the kernel. The central action translates the kernel and fixes $u_\vartheta$, so the pairing is independent of $g$. Take the class sum over $g$ and substitute the definitions of the normalized lift and its algebraic part. Write $N_\vartheta$ for the class sum of one at the source level and $\kappa_0$ for the vacuum scale. This gives $N_\vartheta\kappa_0^m L(\operatorname{xiSum}_\vartheta F)=B\,\mathrm{intAlgPart}(\vartheta)\,A$. [Adjointness of the central translation in the pairing](/proof/notes?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean#l20-lvaluedatainner_twistedcentralop) · [Central invariance of the normalized rank-one lift](/proof/notes?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean#l34-lvaluedatatwistedcentralop_triviallift) · [Lean source · Central action, class sums, and normalization](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=80#L71)

[Lean source](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=82#L71)

### L87 Data.exists_test_form_inner_kernelForm

Let $p$ be a rank-one pair at stage $j$, and put $z=p.z$. The flat pairs $q_2,q_3,q$ have target ranks $4,4,2z-20$, respectively. Use twist $\vartheta$ on $q_2$ and the trivial twist on the others. The remaining fourth block has rank $12$. Let $\alpha$ be a monomial whose total degree at each place equals the jet order there, and $x_0$ a residue matrix. Assume the character $b$ of the remaining block times the characters of the three flat blocks is the character of the full rank-one datum, and that the prime $\ell$ is coprime to the twist level norm. [Lean source · The rank, degree, and character conditions](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=95#L84)

**Construction.** Take an integral harmonic vector that reads the coefficient of the monomial. Form the block sum of $x_0$, the standard column embeddings for the two rank-four blocks, and the corresponding column embedding for the last block. Use it to define the point form $F(h_1,h_2,h_3)$, where the $h_i$ are the finite variables of the three flat blocks. Apply `xiSum` to the variables successively to obtain $\Xi$. Each point form is integral at every embedding because the harmonic vector has integer coordinates and the translations are in the appropriate local integral groups. Applying the integrality lemma three times gives integrality of $\Xi$ at every embedding. [Reading a monomial coefficient with an integral harmonic vector](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l80-exists_int_vector_harmonicpoly_eq) · [Lean source · Assembling the blocks, forming a point form, and proving integrality](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=111#L96)

**Pairing.** Fix $g$. The point-form pairing expresses $\langle F(h_1,h_2,h_3),K_g\rangle$ as the product of four block theta kernels. Reading the coefficient of the monomial gives $\prod_\tau J_\tau!/\prod_u\alpha_u!$, where $J_\tau$ is the jet order. The flat blocks have degree zero, and the indicator condition on the residue matrix factors place by place. Thus each of the three flat kernels satisfies the hypothesis of `smul_apply_xiSum`. Apply it to each block, replacing the kernels by the $\mathrm{intAlgPart}$ values for $q_2,q_3,q$. If $N$ is the class number of $U(1)$ at the chosen level and $\kappa_0$ is the vacuum scale, the formula is

$$
N^3\kappa_0^{\,2z-20+8}\langle\Xi,K_g\rangle
=\frac{\prod_\tau J_\tau!}{\prod_u\alpha_u!}\,
\mathrm{intAlgPart}_q(1)\,\mathrm{intAlgPart}_{q_3}(1)
\,\mathrm{intAlgPart}_{q_2}(\vartheta)\,k_{\alpha,x_0}(g),
$$

Here $k_{\alpha,x_0}$ is the rank-twelve monomial kernel. [Lean source · Factoring the block kernel and the residue condition](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=124#L112) · [Lean source · The three weighted class sums](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=108#L106)

**Testing condition.** For each admissible Hecke place, pair with a vector in the test space orthogonal to the lift. Expand the three class sums and apply the period-vanishing lemma to one rank-one class sum. The last set of rows of the block matrix gives the invariance of the residue datum required by that lemma. The action of each reflection sum on the prescribed label idempotent supplies the label compatibility. Nontriviality at the twisting places gives the required character condition. The rank-one period vanishes for each fixed choice of the other variables, so the entire pairing vanishes. Thus $\Xi$ also satisfies the orthogonality condition in `IsTestForm`. [Vanishing of the rank-one period](/proof/notes?file=src%2FNew%2FRows%2FMemberOrthogonality.lean#l62-stdclasssum_period_eq_zero) · [Lean source · Checking the vanishing conditions and the residue matrix](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=146#L125)

[Lean source](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=148#L87)

## Height of one inverse ratio

### L154 Data.heightLe_inv_ratio

**Claim.** For a fit twist family, a fixed lift step $j$, and a rank-one pair $p$ at this step, the family $\rho_p(\vartheta_\iota^j)^{-1}$ has height at most $6B_0-\mathscr U$.

**The common auxiliary factor and its conjugate bound.** For each tame character, choose flat pairs of ranks $2p.z-20$ and $4$. Also take a fixed ramified flat pair $q_2$ of rank four. Apply the depth lemma to the required jet degrees. It gives a nonzero normalization $t$ such that at every local embedding some normalized coefficient reaches the required lower bound. Let $G$ be the finite group of tame characters. Define $V$ by taking its $|G|$-th power to be the product over the characters. Each factor uses the two corresponding untwisted flat values times $t\,\mathrm{intAlgPart}_{q_2}(1)$. All factors are nonzero, so $V$ is nonzero. For any complex field automorphism, L52 bounds $|\sigma(V)|$ by the product of two suitable flat values times the common constant. Each flat value has conjugates of modulus at most $e^{x^{34}}$, and $|\sigma(t)|\le e^{fmb/k}$. The scale bounds give $|\sigma(V)|\le e^{B_0}$. Hence every conjugate of $V\bar V$ has modulus at most $e^{2B_0}$, and it serves as the common auxiliary factor. [Common jet normalization and the local lower bound](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l33-datadepth_indicator_jet) · [Conjugate bound for the normalized flat values](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l20-datapairnorm_conj_intalgpart_le) · [Lean source · Using depth and taking a root of the product](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=170#L156) · [Lean source · Conjugate bound for the auxiliary factor](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=174#L171)

**A lower bound on a test pairing at each local embedding.** Fix $\iota=(\ell,\jmath)$ and abbreviate $\vartheta=\vartheta_\iota^j$, $u_\vartheta=p.\mathrm{trivialLift}(\vartheta)$. The depth lemma gives a normalized monomial coefficient with local absolute value at least $\ell^{-F_\ell}$. The finite Fourier argument selects a translation and a tame character $\psi$ in the rank-one class sum while preserving the lower bound. Factor $\psi$ as the product of two flat-block characters such that the product of the associated flat values and the common constant has local absolute value at least $|\jmath(V)|_\ell$. Use the test-form lemma to replace the monomial kernel by a pairing with the rank-one lift, and use $\mathrm{intAlgPart}_{q_2}(\vartheta)/\mathrm{intAlgPart}_{q_2}(1)=\rho_{q_2}(\vartheta)$. Cancel the common vacuum scales, factorials, and class number factors. The resulting test form $\Xi$ satisfies

$$
|\jmath(V)|_\ell\,\ell^{-F_\ell}\le
\left|\jmath\!\left(N^2
\frac{\langle\Xi,u_\vartheta\rangle}{\rho_{q_2}(\vartheta)}
\right)\right|_\ell.
$$

[Lean source · Preserving the lower bound through depth, Fourier selection, factorization, and pairing](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=216#L197)

**Combining two embeddings using the rank-one denominator bound.** Keep the twist $\vartheta$ fixed. At $\jmath$ and $\jmath\circ\mathrm{conj}$ choose test forms $\Xi,\Xi'$ attaining the lower bounds. Multiply the inequalities. Conjugating the second pairing allows both pairings to be combined under $\jmath$. With $P_L$ the orthogonal projection onto $L=\mathbb C u_\vartheta$, we have $\langle\Xi,P_L\Xi'\rangle=\langle\Xi,u_\vartheta\rangle\langle u_\vartheta,\Xi'\rangle/\|u_\vartheta\|^2$. The denominator bound gives $N\langle\Xi,P_L\Xi'\rangle$ local absolute value at most $e^{\gamma_\ell}$. Since $\rho_{q_2}(\vartheta)$ is real, rearranging the product inequality gives

$$
\left|\jmath\!\left(
V\overline V\,\frac{\rho_{q_2}(\vartheta)^2}{N^3\|u_\vartheta\|^2}
\right)\right|_\ell\le e^{\gamma_\ell+2F_\ell\log\ell}.
$$

The fit twist budget gives $\sum_\ell\gamma_\ell\le B_0$ on every finite set of primes. The displayed inequality uses $V\bar V$ as the common auxiliary factor, with local logarithmic bounds $\gamma_\ell+2F_\ell\log\ell$ and conjugate logarithmic bound $2B_0$. It follows that $\rho_{q_2}(\vartheta)^2/(N^3\|u_\vartheta\|^2)$ has height at most $3B_0+2\sum_\ell F_\ell\log\ell$. The function $F_\ell$ has finite support. [Denominator bound for the rank-one projection](/proof/notes?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean#l43-denominatorlerank_one_bound) · [Height from a common auxiliary factor and local bounds](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l21-heightle) · [Lean source · Multiplying the two embedding estimates and using the local budget](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=191#L175)

**Recovering the target inverse ratio.** Multiply by the inverse squared ratio for $q_2$, whose height is at most $2x^{999}\le2B_0$. Multiply also by the squared norm of the untwisted lift, of height at most $B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau))$. Summing the prime sum formula over the infinite places gives $\sum_\tau D.\mathrm{primeSum}(w(\tau),\tau)=2\sum_\ell F_\ell\log\ell$, where $w$ is the nominal weight. The height of $\|u_1\|^2/(N^3\|u_\vartheta\|^2)$ is therefore at most the expression below. [Writing the prime sum in terms of the local divisibility requirements](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask) · [Definition of the cost of a direction](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l151-datadircost)

$$
6B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau))
+2\sum_\ell F_\ell\log\ell=6B_0-\mathscr U.
$$

The ratio formula for normalized algebraic values gives $\rho_p(\vartheta)^{-1}=\mathrm{levelNorm}(\vartheta)^{2p.z-1}\|u_1\|^2/\|u_\vartheta\|^2$. The level norm is a unit at the residue characteristic of the chosen embedding. Recovering the target ratio from the preceding family also multiplies by $N^3$, of absolute value at most $1$ at every finite embedding. By monotonicity of height, the same height bound holds for the target inverse ratio. [Height bound for the untwisted lift](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l83-dataheightle_norm_triviallift_sq) · [Ratio as the quotient of normalized algebraic parts](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l131-datapairratio_eq_intalgpart_div) · [Monotonicity of height under local absolute-value bounds](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l36-heightlemono) · [Lean source · Recovering the ratio and identifying the cost of a direction](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=196#L188)

[Lean source](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=216#L154)

## Combining the full product of Hecke values

### L223 Data.heightLe_inv_heckeValueProd_div

**Claim.** At each step $j$, write $\Gamma(\vartheta)$ for `heckeValueProd`. For a fit twist family the inverse ratio $\Gamma(1)/\Gamma(\vartheta_\iota^j)$ has height at most $10mx^{999}+k(6B_0-\mathscr U)$.

Apply the $L$-value product decomposition to the three pairs in `linePair`. The inverse ratio is the product of the squares of the lower-point inverse ratios, times the twist level norm raised to $-\sum_i z_i^2$, where $z_i$ are the evaluation points. By fit of the twists, this power is a unit at the specified finite embedding. In the unsigned pair, the higher interval has length $k/2$ and its lower-point pairs satisfy the rank-one conditions, so use the preceding height bound for each inverse ratio. The other three intervals have lengths $7m/2,m,m/2$, giving $5m$ ramified lower-point pairs in all. Each inverse ratio has height at most $x^{999}$ by fit of the twist. Add the heights over all inverse ratios and multiply by $2$ for the squares. This yields $k(6B_0-\mathscr U)+10mx^{999}$. [Decomposition of a Hecke value product into lower-point ratios](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l166-datapairlvalueprod_eq) · [Powers of the twist level norm preserve the height bound](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l151-dataisfitfamilyheightle_of_eq_zpow_mul) · [Lean source · Counting rank-one and ramified terms and taking their squares](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=237#L218)
