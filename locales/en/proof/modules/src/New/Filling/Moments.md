# How the Poincaré second moment gives a dimension bound after translation

Write $D_c$ for the column-space dimension, $\nu$ for the unipotent covolume, $\mathcal G$ for the finite reduction group, and $\bar{\mathcal S}$ for the reduction of the Bessel subgroup. For the amplitude sum $A_T(c,s,c')$ on a rational term set $T$, its energy sums $\|A_T(c,s,c')\|^2/\nu^2$ over the chosen residues $s$ and both column classes. Set $D=D_c^2/(\mathrm{Deg}\,\mathrm{mass})$ and $D_1=|\bar{\mathcal S}|D_c$. We bound the main contribution and two errors, then turn the energy into a dimension bound using Hilbert–Schmidt pairings. [Definition of energy](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l20-fillingenergy) · [Proof · Filling data and scales](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean)

Character agreement assigns the degenerate terms to levels in the second moment. Sublattice discriminants and sums of weights then bound pairs of distinct links. [Proof · Bound the degenerate terms and the cutoff error](/proof/notes?file=src%2FNew%2FFilling%2FCrudeEnergy.lean#l180-fillingenergy_le_of_linkenergy_le)

## The trace of a central projection on the Bessel subgroup

### L40 Filling.re_trace_besselS_le

Let $x$ be a central projection in the group algebra of the $i$th finite reduction factor with $(x(1))_{\Re}\le b^{-8}/2$. Let $T$ consist of all chosen places and their conjugates. Outside them $g^{-1}$ is integral, as the reduction criterion shows on the integral idempotent of the complement. Take the corresponding standard lattice level and put $C=K_T(g)$, with $K$ the integral unitary group. For each $s$ choose an integral global lift $k_s$ whose reduction is $s$ in factor $i$ and identity elsewhere. Equality of reductions is equality of local principal-level cosets, so the local cosets $(k_s)_T C$ are pairwise disjoint. Write

$$
I_s=\int_K \chi_g(y(k_s)_Ty^{-1})\,dM(y).
$$

Vary the outer variable from $(k_s)_T$ within its $C$-coset. Normality and right invariance of the phase preserve the inner integral. Thus $M(C)\sum_s|I_s|^2\le Q(K)$. Use the level-zero main-term phase bound with exponent zero, $M(K)\ge2^{-n}$, and the bound one for the volume of nonunits to obtain $\sum_s|I_s/M(K)|^2\le2$. [Proof · Main term of the initial phase integral](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l387-integralplaceisstdlevelfloorzeroform_le_main_term) · [Lean source · Bound the squared phases using disjoint principal-level cosets](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=61#L39)

To identify the amplitude trace, lift $y\in K$ to an integral global point $h$ and put $\ell=h k_s h^{-1}$. Centrality makes the coefficient unchanged under conjugation, so reindex the weighted residues by $\bar\ell$. When $\chi_g(\ell_T)\ne0$, a local unipotent $u_T$ satisfies $u_T^{-1}\ell_T\in C$. Extend it by the identity outside $T$ to an integral finite unipotent $u$ with the same reduction as $\ell$. The unipotent transformation law and the diagonal amplitude at identity reduction give

$$
\nu^{-1}\sum_c\operatorname{tr}A_{\mathcal S}(c,\bar\ell^{-1},c)
=D_c\,\chi_g(\ell_T).
$$

[Proof · Transformation of the unipotent phase](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l181-amplitudesum_besselu_mul) · [Proof · Diagonal amplitude at identity reduction](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l201-amplitudesum_bessels_one) · [Lean source · Reindex the residues and handle a nonzero phase](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=87#L75)

If the phase vanishes, suppose a Bessel term gives that residue. Take its middle unitary factor in the Bessel decomposition. Integrality of the relative position makes this factor integral. At every chosen place above the other auxiliary prime the relative position reduces to the identity. The middle factor's entries come from that position or the identity, so it also reduces to the identity. Freeness for the definite unitary group forces the middle rational element to be the identity. Then the relative position is unipotent, giving the decomposition required for $\chi_g(\ell_T)$ to be nonzero, a contradiction. Thus the amplitude trace is zero in this case. [Proof · Trivial rational stabilizers at a large-prime level](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l170-fillingeq_one_of_reduceat_eq_one) · [Lean source · A zero phase excludes a rational Bessel term](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=100#L88)

Integrate these identities over $K$ and divide by $M(K)$. The weighted trace is $D_c\sum_s x(s)I_s/M(K)$. Self-adjointness and idempotence of the central projection give $\sum_s|x(s)|^2=(x(1))_{\Re}$. Cauchy–Schwarz bounds the absolute value by $D_c\sqrt{2\,b^{-8}/2}=b^{-4}D_c$, which also bounds its real part. [Lean source · Cauchy–Schwarz using the projection identity and phase square sum](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=74#L62)

[Lean source](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=100#L40)

## Main energy with prescribed fixed vectors

### L105 Filling.energy_fixingSet_le

Let $S_g$ be the specified places above the first auxiliary prime and $m=|S_g|$. Put $Y=b^{-6km}$, $x=b^{-4}$, and $\tau=b^{kf/4}$. The specified nonzero fixed vectors for any residue $s$ in $\mathrm{fixingSet}(S_g,D_0)$ give norm product $X=q_0^m$. Retain all links if $S_g$ is proper and none if $S_g$ is the full set. In the latter case $\tau^{12}D/X^k\le b^{-7kf}D\le YD$. Also $\tau^{44}D_1\le D$ and $Y\ge b^{-6kf}=\tau^{-24}$ give $\tau^{20}D_1\le YD$. Thus the coarse energy bound accepts error budget $YD$, leaving the cut energy of the retained links to estimate. [Bound full energy by the retained cut-link energy](/proof/notes?file=src%2FNew%2FFilling%2FCrudeEnergy.lean#l180-fillingenergy_le_of_linkenergy_le) · [Lean source · Verify the fixed-vector norm and error budget](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=120#L105)

For a retained link, the residue condition gives a chosen place at which all leading minors are nonzero. They come from an integral relative position, so nonzero reduction implies the rational minors are nonzero. The big-cell decomposition expresses the link amplitude by Weyl parameters $p$, as the absolutely convergent limit of finite-place cut amplitudes. For any finite collection of $(c,s,c',\Lambda)$, first approximate each sum by a finite set of Weyl parameters. Then enlarge $T$ so each of these finite-place cut amplitudes tends to the original one. [Proof · Reindex by Weyl parameters and take the local limit](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean) · [Lean source · Obtain the big cell from the reduced minors and take both limits](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=142#L121)

Write $\ell_{v,a}$ for the squared frame scale, $P=\prod_{v,a}\ell_{v,a}^{k+2(o-a)}$, $I$ for the number of Bessel coordinates, and $c_G$ for the big-cell constant. The common scaling of the archimedean correlation tensors for all Weyl parameters is

$$
r_*=\frac{c_G^{f/2}}{I}\prod_{v,a}\ell_{v,a}^{k-1+2(o-a)}
=\frac{c_G^{f/2}P}{I\prod_{v,a}\ell_{v,a}} .
$$

At a fixed final pairing $t$, the top-level band form is the Gram matrix of normalized correlation tensors. The correlations of product vectors factor over the archimedean places. The normalized final pairing $\Phi_v(t)/N$ gives the common factor $\sqrt{G}=(\prod_v(|\Phi_v(t)|^2-N^2))^{(k-1)/2}$. The other Weyl parameters give absolute-value powers at infinity, and the finite head density gives their reciprocals by the product formula. Hence $\rho_p\kappa_o(p,1)=r_*\sqrt G$, and blocks at the same $t$ have a common Gram matrix. [Lean source · Factor the local correlations and cancel the head density](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=181#L165)

Group by $t$. For the finitely many blocks choose a common sufficiently small compact open additive subgroup $L$. Bound each group's squared sum by the finite top-level kernel, then use the adelic sieve to sum over all $t$ and Weyl parameters. Its measure factor is

$$
C_{\mathrm{pois}}=\operatorname{vol}(\widehat{\mathcal O})^n\big/\prod_{v,a}\ell_{v,a}^2,
\qquad
\frac{C_{\mathrm{pois}}}{r_*^2}
=\frac{\operatorname{vol}(\widehat{\mathcal O})^n}{c_G^f}\left(\frac{I}{P}\right)^2.
$$

Hence the finite squared sum divided by $\nu^2$ is at most

$$
\frac{(1+b^{-6})\,\mathrm{packetConst}\,C_{\mathrm{pois}}}{r_*^2\nu^2\,\mathrm{Deg}}
\left((1+b^{-6})Y(1+b^{-10})^f+b^{-6kf-10}\right).
$$

[Proof · The top kernel bounds amplitude blocks with a common final pairing](/proof/notes?file=src%2FNew%2FFilling%2FFiniteSystem.lean#l156-fillingisfillinglevelsum_blocks_le_topkernel) · [Proof · The adelic sieve measure and initial term](/proof/notes?file=src%2FNew%2FFilling%2FGlobalSieve.lean#l172-fillingsieve) · [Lean source · Choose a common local neighborhood and sum over final pairings](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=155#L142)

Admissibility gives $\mathrm{packetConst}\,C_{\mathrm{pois}}/(r_*^2\nu^2\mathrm{Deg})\le(1+b^{-9})D$. Since $f\le b/1000$, we have $(1+b^{-10})^f\le\exp(f b^{-10})\le1+b^{-9}$. Using $b^{-6kf}\le Y$, the preceding bound is at most $(1+b^{-4})YD$. This holds for every finite subsum and hence for the full retained link energy. With $w=(1+x)YD$ and error budget $YD$, the coarse energy bound gives $\big((1+x)^3+x^3\big)YD$. Since $b\ge1000$, this is at most $(1-x)(1+9x)YD$. [Lean source · Combine the packet constant, archimedean losses, and error](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=164#L156)

[Lean source](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=182#L105)

### L189 Filling.energy_compl_besselS_le

Take terms outside the Bessel subgroup and residues $s$ with the $i$th component in the image $\bar{\mathcal S}$. The Bessel subgroup fixes the first frame vector $e_0$. This holds at all $f$ chosen places above this auxiliary prime and at their conjugates, since conjugate matrices have the same flag shape. Thus the fixed-vector norm product can be $X=q_i^{2f}$. [Lean source · Both reduction directions fix the first frame vector](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=218#L192)

If a sample term has normal form $0$, its first common vector gives $\gamma e_0=\zeta e_0$ with $\zeta\bar\zeta=1$. Its relative finite position records $\zeta$, so it is integral and reduces to the identity at all chosen places above prime $i$. Freeness for the rank-one unitary group gives $\zeta=1$. Induct along the common-vector identities in frame order. Earlier frame vectors have image under $\gamma$ equal to themselves modulo the preceding frame space. The identity at index $a$ gives $\gamma f_a-f_a\in\langle f_b:b<a\rangle$. Thus $\gamma$ is in the Bessel subgroup, a contradiction. The complement therefore has no normal-form-zero contribution requiring error budget $\tau^{20}D_1$. [Lean source · Use rank-one freeness and flag induction to rule out normal form zero](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=215#L200)

Retain no link and use $w=0$ and error budget $D_1$. By admissibility $\tau^{18}(2\tau^2(b/g)^{kf})D\le D_1$. Since $q_i\ge b^{10}$, $g\le b^{23}$, and $\tau^4=b^{kf}$, we have

$$
\frac{\tau^{12}/q_i^{2kf}}{2\tau^{20}(b/g)^{kf}}
=\frac{b^{-2kf}(g/b)^{kf}}{2q_i^{2kf}}\le1 .
$$

This verifies the omitted-link condition of the coarse energy estimate, giving complement energy at most $b^{-12}D_1$. [Lean source · Use the two energy scales to absorb the omitted links](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=199#L189)

[Lean source](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=218#L189)

## Positive type and the error from the Bessel complement

### L226 Filling.sum_le_of_positive_type

Let $\Theta\ge0$ be a positive-type function on the finite reduction group with Gram representation $\Theta(a^{-1}b)=\langle u(a),u(b)\rangle$. Assume its mass on each subset is at most the corresponding amplitude energy and its support satisfies the fixed-vector conditions at places in $A$. Put $\theta=\sum_s\Theta(s)$ and $B_A=(1+9b^{-4})D b^{-6k|A|}$. Induct on $A$ in reverse inclusion. If $\theta>B_A$, the main energy bound gives mass at most $(1-b^{-4})B_A$ on $\mathrm{fixingSet}(A,D_0)$. It suffices to bound the complement mass by $b^{-4}\theta$, which gives a contradiction. For the full set $A$, the complement mass is zero. [Lean source · Induct by reverse inclusion and reduce to the complement mass](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=238#L226)

If a place $w\notin A$ remains, for each complement residue $s$ of positive weight some leading minor vanishes at $w$. Fix a size $l$. The condition is vanishing of the determinant of the cross-pairing of two collections of frame columns over the residue field. Impose fixation of any nonzero vector in the span of the first $l$ columns, in the original representation or the inverse-transpose representation. Restriction to a stabilizer preserves positive type: tensor $u(a)$ with the basis vectors of the permutation representation to obtain the stabilizer indicator times $\Theta$. In the inverse-transpose case use the Gram matrix to identify the frame in the conjugate direction. This adds a fixed-vector condition at $w$, so induction bounds the new stabilizer mass by $B_A b^{-6k}<\theta b^{-6k}$. [Proof · A finite-field determinant bound for positive-type functions](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l28-card_mul_sum_det_le) · [Lean source · Tensor the Gram representation and add a fixed place](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=251#L239)

If $q=q_0$ is the residue cardinality and $r=2o+k+1$ the full dimension, the determinant bound gives $2\theta+q^{l+r/2}\theta b^{-6k}$ as an upper bound for $q$ times the bad mass at size $l$. From $l\le n$, $q\le b^{11}$, and $k\ge1000(2o+2)$, we have $q^{l+r/2}\le b^{6k}$. Each bad mass is therefore at most $3\theta b^{-10}$. There are at most $n+1$ sizes, and $3(n+1)b^{-10}\le b^{-4}$. Thus $\theta\le(1-b^{-4})B_A+b^{-4}\theta$, contrary to the assumption. [Lean source · Bound the finite-field sizes and the complement mass](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=257#L252)

[Lean source](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=257#L226)

### L262 Filling.sum_norm_amplitudeSum_le

Write $B(s)$ for the amplitude matrix of the Bessel complement divided by $\nu$, and $\phi$ for the inclusion of factor $i$ into $\mathcal G$. For a central projection $x$ define

$$
Y(s)=\left\|\sum_t x(t) B(\phi(t)^{-1}s)\right\|_{\mathrm{HS}}^2 .
$$

For $s\in\bar{\mathcal S}$, choose a rational Bessel term of residue $s$ for each class. This permutes the right classes. Injectivity follows by comparing two terms and applying freeness, and finiteness gives bijectivity. The unipotent factor contributes only a unit-modulus character, and the middle factor acts unitarily on the Bessel coordinates. Amplitude transport then shows right multiplication by $s$ only permutes the right classes and applies unitary maps. Thus $Y(s)=Y(1)$. [Proof · Lift reduced Bessel elements to rational terms](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l158-fillingexists_bessels_mem_termsover) · [Lean source · Class permutations and unitary coordinate action preserve the norm](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=291#L274)

Let $\Omega$ be the set of residues $s$ whose other component is in the projection of $\bar{\mathcal S}$. This contains $\bar{\mathcal S}$ and is stable under left multiplication through $\phi$. Convolution by the projection is a contraction on $\ell^2$. Hence $\sum_{s\in\bar{\mathcal S}}Y(s)$ is at most the unconvolved matrix energy on $\Omega$, bounded by $b^{-12}|\bar{\mathcal S}|D_c$ from the complement estimate. Thus $Y(1)\le b^{-12}D_c$. Cauchy–Schwarz over the $D_c$ row norms bounds their sum by $\sqrt{D_cY(1)}\le b^{-6}D_c\le b^{-4}D_c$. [Convolution by a central projection contracts the squared norm](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean#l22-iscentralprojsum_norm_conv_le) · [Lean source · Energy after convolution and the sum of row norms](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=296#L266)

[Lean source](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=296#L262)

## Choose a translation from the second moment

### L301 Filling.Fits.exists_translate_finrank_comap_le

Let $Q$ be the column map, whose inner products under unitary translations equal the amplitude sum times a positive scalar $c$. Normalize by $P=Q/\sqrt{c\nu}$, so the matrix coefficients are the amplitudes divided by $\nu$. Let $R=\rho(\bigotimes_i g_i)$ project onto the good components, $F\subseteq\operatorname{im}R$, and $\varphi=\dim F/\operatorname{rank}R$. For each $s$ set $P_s=\rho(s)P$ and $U_s=(R\rho(s)Q)^{-1}(F)$. The normalizing scalar is nonzero, so $RP_s U_s\subseteq F$. When $\operatorname{rank}R=0$, one has $F=0$ and the dimension ratio is zero. The same inequality below includes this case. [Lean source · Normalize the coefficients and define the preimage spaces](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=316#L298)

Use the dimension estimate in terms of projection norms. The sum $\sum_y\|(P^*P-I)e_y\|$ is at most $b^{-4}D_c$: the Bessel term at identity reduction is exactly the identity matrix, and the complement bound controls the row norms. In each factor the trace loss of the bad projection $1-g_i$ is at most $b^{-4}D_c$ from each of the two parts. The bad projections on the two factors commute, and their sum bounds the total bad projection. This gives $\sum_y\|(1-R)P_s e_y\|^2\le4b^{-4}D_c$, and hence

$$
\dim U_s\le5b^{-4}D_c+\|p_F P_s\|_{\mathrm{HS}}^2 ,
$$

Here $p_F$ is the orthogonal projection onto $F$. [Proof · Two Hilbert–Schmidt norms bound the preimage dimension](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l67-finrank_sub_le_re_inner_dyadsum) · [Lean source · Near-orthogonality and loss from the two bad projections](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=345#L317)

Let $H_s$ be the sum of rank-one tensors from $P_s e_y$ and $H_F$ the analogous sum for an orthonormal basis of $F$. Then $\|p_F P_s\|_{\mathrm{HS}}^2=\langle H_s,H_F\rangle$ and $\|H_F\|^2=\dim F$. The inner product $\langle H_a,H_b\rangle$ is the amplitude energy at residue $a^{-1}b$, giving positive type. Use the positive-type bound for the empty set of fixed places and reindex by the group differences to obtain

$$
\left\|\sum_s H_s\right\|^2
\le|\mathcal G|(1+9b^{-4})D .
$$

Thus the average squared projection norm is at most $\sqrt{(1+9b^{-4})D\,\dim F/|\mathcal G|}$. The bound $\operatorname{rank}R\le|\mathcal G|\mathrm{Deg}\,\mathrm{mass}$ and the definition of $D$ give at most $D_c\sqrt{(1+9b^{-4})\varphi}$. The arithmetic–geometric mean inequality bounds this by $D_c(1+9b^{-4}+\varphi)/2$. [Proof · Reindex the inner-product sum by group differences](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l22-inner_sum_sum_eq_card_mul) · [Lean source · Average over translations and insert the rank bound](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=337#L328)

Add this average bound to the uniform error. At least one $s$ satisfies

$$
\dim U_s\le\tfrac12(1+\varphi+19b^{-4})D_c .
$$

This is the translated preimage dimension bound used in the filling theorem. [Lean source · Choose a translation from the average](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=324#L319)

[Lean source](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=345#L301)
