# Rallis doubling, coset integrals, and truncation at finite places

Let $S,T$ be Hermitian spaces over the CM field $E$, of ranks $n,m$ respectively. Write $G_S=U(S)(\mathbb A)$, $\Gamma_S=U(S)(E)$, and $[G_S]=\Gamma_S\backslash G_S$. Denote the Weil representation determined by the characters $a,b$ by $\omega_{a,b}$. The doubled space is $S\oplus S^{-}$, with the form of $S^{-}$ the negative of that of $S$. The doubled datum is the external product of $f$ with the conjugate of $f'$ in the negative space, scaled to normalize the conjugate theta functional. [The doubled datum and its normalization](#l56-doubledatum) · [The theta functional on the negative space](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l219-exists_theta_negsource)

The adelic kernel identity for reversing the dual pair by finite Fourier transform comes from interchanging the actions of the two unitary groups via the adjoint matrix. [Mathematical proof · The theta identity for the reversed dual pair](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l68-exists_pairtheta_flip)

## The Lagrangian terms in the doubling formula

### L47 vacuumCoeff

For a finite group element $g$, character $b$, and exponent $M$, define $\rho(g)=[b(\det g)\Delta_f(g)^M]^{-1}$, where $\Delta_f$ is the finite Weil multiplier. When $M=\operatorname{rank}T$, this is the finite vacuum matrix coefficient of the representation. [Lean source · The two factors of the vacuum coefficient](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=47#L45)

### L56 doubleDatum

For source data $f',f$, use the conjugate-linear negative-source map to send $f'$ to a datum on $S^{-}$, then scale it so that the negative-source theta functional matches the conjugated one. Take the external product with $f$ to obtain a datum on $(S\oplus S^{-})\to T$. This map is conjugate-linear in $f'$ and linear in $f$. [Proportionality of the negative-source theta functional](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l219-exists_theta_negsource) · [Lean source · Composition of normalization and the external product](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=58#L54)

### L77 weilMatrixCoeff

Use $1,b$ as the two characters of the dual pair. Act by $g$ in the first group on $f$ and take the data inner product against $f'$ to obtain $\langle f',\omega_{1,b}(g,1)f\rangle$. The default is $f'=f$. [Lean source · The Weil matrix coefficient](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=77#L75)

### L81 IsClean

A datum is clean if either of two conditions holds. The first is that the signs of the diagonal form of $S$ at infinity all agree, so $S$ is definite. The second is that a finite Schwartz–Bruhat function $\Psi$ on a set of places $A$ disjoint from its conjugate, together with a complementary datum, names the given datum. At a common finite place $w$, every matrix where $\Psi$ is nonzero has a left inverse. This means its columns are linearly independent at $w$. [Lean source · Definiteness or left inverses on the support](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=82#L79)

### L86 IsSharp

Let $F$ be finite with $\langle F,F\rangle\ne0$. Combining any archimedean vector with $F$ must give a clean datum that is vacuum outside $S_0$. For $g$ integral away from $S_0$, the matrix coefficient equals $\langle F,F\rangle$ on $J\cap K_f$ and vanishes elsewhere. Divide the self-inner product by the index of $J\cap K_f$ in the standard integral subgroup and require that the result be the specified constant $c$. [Lean source · Nonvanishing, vacuum conditions, matrix coefficient support, and mass](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=93#L84)

### L65 graphSplitting

Set $J=J_S$ and $J_D=\operatorname{diag}(J,-J)$, and use the column frames

$$
k=\binom{\delta}{-I},\qquad \ell=\binom{\delta}{I}\,\frac{J^{-1}}{2}.
$$

The identity $\delta^*J\delta=J$ gives $k^*J_Dk=\ell^*J_D\ell=0$ and $\ell^*J_Dk=\tfrac12 J^{-1}(J+J)=I$. Thus the two frames are dual and together give a full-rank complete splitting. The image of $k$ is $L_\delta=\{(\delta u,-u):u\in S\}$. [Lean source · Constructing the graph splitting and verifying the Gram identities](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=67#L63)

### L95 zeroTerm_graphSplitting

For $\delta\in U(S)(E)$ write $L_\delta=\{(\delta u,-u):u\in S\}$. Since $\delta$ preserves the Hermitian form, the self-pairings of the two coordinates cancel, and the subspace has half the dimension of the doubled space. It is therefore Lagrangian. The zero term along $L_\delta$ is the normalized quotient mean of the doubled datum along the graph. The inner product $\langle f',\omega_{1,b}(\delta^{-1},1)f\rangle$ is also a normalized quotient mean, of the product of the two evaluations. For the latter integral pull back the variable by $x_{\operatorname{Hom}(S,T)}^{-1}(J_T^{-1}\otimes J_S^{\mathsf t})$, where $x_{\operatorname{Hom}(S,T)}$ is the adelic frame of the Hom space. The change takes the diagonal rational lattice isomorphically onto the lattice for the inner product and preserves the normalized quotient means. [The complete splitting of the graph](#l65-graphsplitting) · [Lean source · Expressing the zero term and inner product as quotient means](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=103#L95)

For the zero term, the splitting of $\operatorname{Hom}$ uses the graph pairing matrix $k^*J_D=(\delta^*J_S,J_S)$. Since $\delta^*J_S=J_S\delta^{-1}$, the first block right-multiplies the common matrix variable by $\delta^{-1}$. The Weil action formula at rational points identifies this as the evaluation of $\omega_{1,b}(\delta^{-1},1)f$. On the second block, use the negative-space conjugation formula and the normalization in the external product to recover the evaluation of $\overline{f'}$. The unit used for the sign change has norm $-1$ on the finite part and cancels with its inverse. The integrand agrees with the one for the preceding quotient mean, so

$$
\operatorname{ev}_{L_\delta}(\operatorname{double}(f',f))
=\langle f',\omega_{1,b}(\delta^{-1},1)f\rangle.
$$

[Splittings of Hom spaces](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l210-spacesplittinghomsource) · [Lean source · External products, conjugation, and the rational-point action](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=109#L104)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=109#L95)

### L115 exists_graph_eq_of_zeroTerm_ne_zero

Let $f$ be clean. Thus $S$ is definite or $f$ is named by a finite Schwartz–Bruhat function $\Psi$ whose support matrices have a left inverse at one place $w$, with place set $A$ disjoint from its conjugate. Suppose $\operatorname{ev}_L(\operatorname{double}(f',\omega_{a,b}(g,1)f))\ne0$. Choose a complete splitting for $L$ and write its basis matrix as $\binom{K}{K'}$. Since $L$ is half-dimensional and totally isotropic, $K,K'$ are $n\times n$ matrices with $K^*J_SK=(K')^*J_SK'$. To prove invertibility of $K'$, take a column matrix $C$ satisfying $K'C=0$. [The clean condition and the two splitting blocks](#l81-isclean) · [Lean source · Reduction to injectivity of the second block](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=124#L113)

If $S$ is definite, $(KC)^*J_S(KC)=0$ forces each column of $KC$ to vanish. Otherwise suppose $KC\ne0$. Composing the Weil action, doubling, and the zero term gives a continuous linear functional of $f$ invariant under the Heisenberg translations from the columns of $(KC,0)$ in the Lagrangian direction. Covariance of the representation transports these translations to the input, where the source coordinate matrix is $g^{-1}x_S^{-1}KC$. Its value at $w$ is nonzero since $KC$ is rational and nonzero and both coordinate changes are invertible there. If $\Psi(y)\ne0$, left multiplication by $y$ preserves nonvanishing because $y$ has a left inverse there. With the invertible dual frame in the target, this verifies the nonvanishing condition of the lemma on translation-invariant functionals and the support of the test function. That lemma forces the zero term to vanish, a contradiction. Thus $KC=0$ in either case. Since $\binom{K}{K'}$ is a frame, this implies $C=0$. [Invariance of the zero term under isotropic translations](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l563-spacesplittingzeroterm_rho_kadelic) · [Vanishing from support and translation invariance](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l60-name_eq_zero_of_invariant) · [Lean source · The definite and the Schwartz–Bruhat cases](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=136#L121)

Set $B=(K')^{-1}$. The equality of the two Gram blocks gives $U_0^*J_SU_0=J_S$ for $U_0=-KB$, so this is a rational isometry. Writing $v=-K'u$ gives $(Ku,K'u)=(U_0v,-v)$. Hence $L=L_{U_0}$, and taking $\delta=U_0^{-1}$ gives the claimed graph indexed by the inverse isometry. [Lean source · Writing $L$ as a graph using the inverse of the second block](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=139#L137)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=139#L115)

### L141 graphSplitting_lagrangian_injective

If $L_{\delta^{-1}}=L_{\eta^{-1}}$, compare vectors with second coordinate $-u$. This coordinate determines $u$ uniquely, so their first coordinates give $\delta^{-1}u=\eta^{-1}u$. This holds for every $u$, hence $\delta=\eta$. [Lean source · Determining the graph parameter from the second coordinate](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=143#L141)

## Unfolding the Rallis inner product formula

### L150 inner_product_formula

Assume $m>2n$. Let the source automorphic functions $y,y'$ be rapidly decreasing and let $f$ be clean. Write

$$
C(h)=\langle f',\omega_{1,b}(h,1)f\rangle,\qquad
\Phi(x,h)=C(h)\overline{y'(x)}y(xh).
$$

We show absolute integrability of $\Phi$ on $[G_S]\times G_S$ and compute the Petersson inner product of the lifts as

$$
\langle\theta_{f'}y',\theta_fy\rangle_{\rm Pet}
=\operatorname{vol}[G_T]\int_{G_S} C(h)\langle y',R(h)y\rangle_{\rm Pet}\,dh .
$$

**Express the product of theta kernels by doubling.** For each $g\in G_S$ choose a rational translate $\eta(g)\in\Gamma_S$ for which the operator norm of $\omega_{1,b}(\eta(g)g,1)$ is bounded by a fixed power of the height. Set $u(g)=y(g)\omega_{1,b}(\eta(g)g,1)f$ and define $u'(x)$ similarly using $y',f'$. Take $D(x,g)=\operatorname{double}(u'(x),u(g))$. Apply the Weil action on external products and conjugation on the negative space. The doubled theta value at the target point $t$ is

$$
\theta\bigl(\omega_{\rm split}(1,t)D(x,g)\bigr)
=\overline{y'(x)\theta(\omega_{a,b}(x,t)f')}\,
  y(g)\theta(\omega_{a,b}(g,t)f).
$$

The rational translates disappear by theta invariance, and the splitting characters of the two summands combine to give the character of the doubled action. [The height bound after a rational translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height) · [Lean source · The doubled theta value as a product of kernels](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=165#L150)

**Identify the graph terms and unfold the source variable.** Apply the graph zero-term formula to $D(x,g)$. By invariance of the inner product under the Weil representation, transfer $\omega_{1,b}(\eta(x)x,1)$ from the first entry to the second by taking its inverse. This gives

$$
\operatorname{ev}_{L_{\delta^{-1}}}(D(x,g))
=\Phi\bigl(x,x^{-1}(\gamma g)\bigr),\qquad
\gamma=\eta(x)^{-1}\operatorname{ratEmbed}(\delta)\eta(g).
$$

Here we use $y(\gamma g)=y(g)$. For fixed $x,g$ the correspondence $\delta\mapsto\gamma$ is a bijection onto the rational subgroup. Cleanliness forces every nonzero Lagrangian term to occur among the graph terms, and graph injectivity counts each graph once. [Lean source · Graph terms, the inner product, and reindexing the rational subgroup](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=174#L168) · [Lean source · Vanishing of terms outside the graphs](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=195#L192)

**Prove absolute integrability.** Rapid decay offsets the operator height bound after rational translation, so $\|u(g)\|$ and $\|u'(x)\|$ are bounded pointwise by integrable functions on the respective quotients. The boundedness of the doubling map gives an integrable majorant for $\|D(x,g)\|$ by a constant times the product of those two bounds. The convergent-range Siegel–Weil formula gives $\sum_L\|\operatorname{ev}_L\|<\infty$. Consequently

$$
\sum_{\gamma\in\Gamma_S}\bigl|\Phi(x,x^{-1}\gamma g)\bigr|
\le \|D(x,g)\|\sum_L\|\operatorname{ev}_L\|.
$$

Unfold $\sum_\gamma$ together with the integral in $g$ on $[G_S]$ to obtain an integral over $G_S$, and then make the left Haar translation $h=x^{-1}\gamma g$. Applied to the absolute values, this gives absolute integrability of $\Phi$. The doubled target theta value is bounded by $N(t)\|D(x,g)\|$ with $N$ integrable on $[G_T]$, which justifies exchanging the target integral with both source integrals. [Unfolding the quotient integral](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [Summability of the Lagrangian zero-term norms](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean#l20-siegel_weil) · [An integrable bound for the target theta value](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l126-theta_normalisedtorus_le) · [Lean source · The bounds proving absolute integrability](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=191#L175)

**Exchange the integrals.** Expand the lifts and integrate the doubled theta value over the target quotient first. Siegel–Weil gives $\operatorname{vol}[G_T]$ times the sum of the Lagrangian zero terms. Use the graph terms and the same unfolding to rewrite the result as $\operatorname{vol}[G_T]\int_{G_S}\int_{[G_S]}\Phi(x,h)\,dx\,dh$. For fixed $h$ the inner integral is $C(h)\langle y',R(h)y\rangle_{\rm Pet}$. Fubini also gives integrability of this function on $G_S$. [Lean source · Exchanging the integrals and unfolding after Siegel–Weil](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=195#L187)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=195#L150)

## Coset integrals at finite places

### L51 cosetRep

Choose any representative of the coset modulo $K_A$. Keep its components on $A\cup\bar A$ and replace the others by the identity. The resulting element is supported on $A\cup\bar A$ and agrees with the original representative at $A$, so it represents the same coset. [Lean source · Restricting a coset representative to the selected places](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=52#L49)

### L72 cosetTerm

For the coset $\gamma$ take the finite representative $g$. In the automorphic form space pair the right translate $R(g)y$ against $y'$ and multiply by the vacuum coefficient $\rho(g)$. The term is $\rho(g)\langle y',R(g)y\rangle$. [Lean source · The matrix coefficient of right translation times the vacuum coefficient](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=73#L69)

### L198 isOpen_localLevel

For a set of finite places $A$, let $K_A$ be the subgroup with integral general linear components at $A$. $K_A$ contains the standard open subgroup that is integral everywhere. A subgroup containing an open subgroup is the union of its open cosets, so it is open. Its preimage under the continuous finite-part projection is open in $G_S$. [Lean source · An open subgroup and its continuous preimage](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=199#L197)

### L203 partialIntegral

For a function $\Phi$ on the group define $\int_{g_f\in K_A}\Phi(g)\,dg$. Only the finite part at $A$ is restricted by integrality, and the archimedean integral is over the full archimedean group. [Lean source · Restricting the finite part of the group integral](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=203#L201)

### L208 hasSum_partialIntegral_coset

Suppose $f$ is fixed by the vacuum projection $P_A$ at $A$. Set $C(g)=\langle f,\omega_{1,b}(g,1)f\rangle$, and assume the product $Cc$ with the test function is absolutely integrable. Choose coset representatives $t_\gamma$ supported on $A\cup\bar A$ with $t_\gamma\in K_B$. With $K_D=K_A\cap K_B$, every $g\in K_B$ is uniquely written as $t_\gamma u$ with $u\in K_A$. Since $g,t_\gamma\in K_B$, we also have $u\in K_B$ and hence $u\in K_D$. Thus $K_B$ is the disjoint union of the open cosets $t_\gamma K_D$, with the archimedean factor unchanged in each preimage. These are nonempty pairwise disjoint open sets in a second-countable space and hence at most countably many. Absolute integrability lets us sum their integrals. [Lean source · Decomposition into open cosets and integration over their union](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=218#L205) · [Lean source · Uniqueness and coverage of the cosets](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=223#L222)

Pull back the integral for $\gamma$ to $K_D$ by left Haar invariance. If the finite part of $u$ lies in $K_D$, the vector $\omega_{1,b}(u,1)f$ is fixed by $P_A$. In $C(t_\gamma u)$ transfer $P_A$ from the first entry of the inner product to the second. The Weil action supported on $A\cup\bar A$ followed by vacuum projection acts by a scalar on the vacuum subspace. For the representative $t_\gamma$ this scalar is $\rho(t_\gamma)=(b(\det t_\gamma)\Delta_f(t_\gamma)^m)^{-1}$, giving

$$
\int_{g_f\in K_B} C(g)c(g)\,dg
=\sum_\gamma \rho(t_\gamma)
 \int_{u_f\in K_D} C(u)c(t_\gamma u)\,du .
$$

[The finite scalar from vacuum projection](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l194-spaceprojon_%CF%89) · [Lean source · Left translation and the scalar in the Weil matrix coefficient](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=221#L217)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=223#L208)

### L229 tendsto_partialIntegral

For a finite set of places $R$, let $X_R$ be the set of points whose finite components are integral on $R\setminus B$. These sets are open and decrease as $R$ grows by inclusion. Their intersection $\bigcap_R X_R$ consists exactly of the points integral away from $B$, as can be checked place by place using singleton sets $R$. Integrability of $\Phi$ and convergence of integrals over decreasing measurable sets give $\int_{X_R}\Phi\longrightarrow\int_{\cap_R X_R}\Phi$, the asserted limit of partial integrals. [Lean source · Decreasing domains and tests at single places](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=232#L225)

### L236 exists_integral_isotropic_frame

If $2n\le m$, choose two disjoint sets of $n$ indices among the $m$ target rows. Choose an integral finite unit $\nu$ with $\bar\nu\nu=-1$. Form the $m\times n$ matrix $X$ by putting $I_n$ in the first set of rows, $\nu I_n$ in the second set, and zeros in the other rows. All its entries are integral and

$$
X^*X=I_n+(\bar\nu\nu)I_n=0.
$$

The first set of rows gives the required identity submatrix. [Lean source · An isotropic frame made from two identity blocks](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=240#L234)

### L245 exists_dual_datum

Assume $m>2n$, with $A$ finite and $P_Af=f$. Construct $f'$ so that $\langle f',\omega_{1,b}(g,1)f\rangle$ equals $\langle f,\omega_{1,b}(g,1)f\rangle$ for $g_f\in K_A$ and vanishes otherwise. Take the isotropic frame $X$ above and write $u(k)$ for the position of row $k$ of its identity submatrix. Write $\widetilde A=A\cup\bar A$.

**Construct the test datum.** Set $z=\mathbf1_{\widetilde A}\,j/N$ with $\bar j=-j$. Choose a positive integer $N$ so that $|z_w|_w>1$ for every $w\in\widetilde A$. Clearing the denominators of the finitely many place-supported adèles $j^{-1}\varpi_w^{-1}$ ensures these inequalities. Let $U=I_m+zXX^*$. Since $X^*X=0$ we have $(XX^*)^2=0$, and $\bar z=-z$ gives $U^*U=I_m$. Let $\kappa$ be the operator on $\operatorname{Hom}(S,T)$ induced by $U$ on the target side. Take $\xi=\mathbf1_{\widetilde A}\sum_k E_{u(k),k}$ and form $f'$ by applying $\omega(\kappa)$, then the Heisenberg translation $H_\xi$, with normalization factor $\Delta_f(\kappa_f^{-1})$. [Clearing denominators of finitely many adèles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean source · Choosing $z$, the unitary matrix, and the translation](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=256#L245)

**The coefficient at integral points.** If $g_f\in K_A$ then $\omega_{1,b}(g,1)f$ is fixed by $P_A$. Since $\xi$ is integral and supported on $\widetilde A$, its Heisenberg translation fixes this vector. Move $H_\xi$ off the first entry of the inner product using invariance, then move $P_A$ to the first entry. With the chosen normalization, $P_A\omega(\kappa)f$ is $f$. This gives the original matrix coefficient with the datum in both entries. [Lean source · Removing the translation and cancelling the vacuum scalar at integral points](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=260#L256)

**Vanishing at nonintegral points.** It suffices to work with the inverse of $g$, so suppose the test coefficient at $g^{-1}$ is nonzero. Fix $w\in\widetilde A$ and take an entry $g_{il,w}$ of largest absolute value in row $i$ of $g_f$. If its absolute value exceeds $1$, choose $\mu$ at that place with $|\mu|_w=\max(|z_w|_w,|g_{il,w}|_w)$, and let $\sigma$ be the finite adèle equal to $\mu^{-1}$ at $w$ and zero elsewhere. For any integral adèle $d$ set $B=E_{u(l),i}d\sigma$. Then $B$, $B g_f$, and $zB$ are integral, so $UB$ is integral. Let $p=U B g_f$. It is the image of the integral matrix $B g_f$ under the target action $U$ and also the image of $UB$ under the source action $Y\mapsto Yg_f$, with support on $\widetilde A$. By the vacuum property and Heisenberg covariance, $H_p$ fixes the first vector before $H_\xi$ is applied and fixes the second vector of the inner product. [Lean source · A maximal entry in a row and the two integrality checks](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=269#L261) · [Integral translations fix the projected vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l122-spacefinheisop_projon)

Apply $H_p$ to both entries of the inner product and commute it past $H_\xi$. The inner product is nonzero, so the commutator scalar is $1$. Since $X$ restricts to the identity on rows $u(k)$, the pairing $\bar\xi\cdot p$ is $(1+z)d\sigma g_{il}$. Its term without $z$ is integral and contributes a trivial additive character. Thus $\psi_0(d\sigma z g_{il})=1$ for every integral $d$, and self-duality gives $\sigma z g_{il}\in\widehat{\mathcal O}_E$. This contradicts

$$
|(\sigma z g_{il})_w|_w
=\frac{|z_w|_w\,|g_{il,w}|_w}{\max(|z_w|_w,|g_{il,w}|_w)}>1
$$

Therefore all entries of $g_f$ are integral on $\widetilde A$. Its inverse is the conjugate transpose, so the inverse is also integral on $A$. Hence $g_f^{-1}\in K_A$, as required for a nonzero test coefficient. [Heisenberg commutation](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l111-spacefinheisop_comm) · [Self-duality of the integral adèles](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi%E2%82%80_mul_eq_one_iff) · [Lean source · Integrality from nonvanishing of the coefficient](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=278#L270)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=278#L245)

## Reversal of the dual pair and finite Fourier transform

### L288 Modulus.flipScalar

Let $u$ be the product of $\alpha$ and the chosen idèle generating $\mathfrak m$. The scalar $\bar u/u$ has norm $1$, so its scalar matrix lies in the finite unitary group. This element translates the finite coordinate in the reversal formula. [Lean source · The ratio of the conjugate idèle to the original idèle](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=288#L286)

### L296 Modulus.exists_modKernel_flip

Set $R=\mathcal O_E/\mathfrak m$ and $Q=|R|$. Suppose $V$ has signs opposite to $T$, with frame obtained from the frame of $T$ by multiplication by $(1,c)$, where $c$ is a finite integral unit with $\bar c c=-1$. Let $\Theta^{V,S}_{a,b}(D,P)$ be the theta kernel defined by the finite function $D$ and archimedean polynomial $P$. Reversing the pair gives the finite function

$$
\widehat D(\rho)=\sum_v D(v)\psi_{\mathfrak m}
\bigl(-\bar c\,\operatorname{tr}(\rho v)\bigr),
$$

The archimedean polynomial becomes the signed transpose $P^{\mathrm{flip}}$, and one constant $C$ gives

$$
\Theta^{V,S}_{a,b}(D,P)(-g,h)
= C\,\Theta^{S,T}_{b^{-1}\upsilon^n,a^{-1}\upsilon^m}
   (\widehat D,P^{\mathrm{flip}})(h,g u_{\mathfrak m}),\qquad
|C|^2 Q^{mn}=1 .
$$

Here $-g$ is the image of $g$ in the space of opposite signs, and $\upsilon$ denotes the restriction of the splitting character to the one-dimensional unitary group. In the finite scalar unitary matrix $u_{\mathfrak m}$ the scalar is $\overline{\mathfrak m_f\alpha}/(\mathfrak m_f\alpha)$, where $\mathfrak m_f$ is the chosen generating idèle. The factor $-\bar c$ in the Fourier phase is formed by adelic conjugation before reduction to the residue ring. [Lean source · The scalar and the reversal formula](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=300#L286)

By $D=\sum_v D(v)\mathbf1_v$ it suffices to verify the identity for a singleton indicator. Lift $v$ to an integral finite matrix. A singleton modulo $\mathfrak m$ lifts to the indicator of the corresponding lattice coset, obtained by scaling the standard lattice indicator and applying a Heisenberg translation. The ratio from the ideal generator combines with $\bar\alpha/\alpha$ in the adelic theta reversal identity to give the right translate $u_{\mathfrak m}$. That adelic identity contributes a constant of modulus $1$ and gives the two new characters above. [Lifting a singleton indicator to a lattice coset](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l121-modulusliftfn_single) · [The adelic theta reversal identity](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l68-exists_pairtheta_flip) · [Lean source · The scalar right translate and reduction to singletons](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=315#L301)

Reversal carries the finite translation into the transposed dual translation. Read the resulting finite function via the additive-character formula for the vacuum projection. At $\rho$ the value is $\psi_{\mathfrak m}(-\bar c\sum_{ij}\rho_{ji}v_{ij})$, which is $\widehat{\mathbf1_v}(\rho)$. The Fock coordinate change also sends $P$ to $P^{\mathrm{flip}}$. To compute the modulus, compare the self-inner products at $v=0$. With normalized residue-class measure the zero-class indicator has squared norm $Q^{-mn}$, and its Fourier transform is the constant $1$ with squared norm $1$. The coordinate and representation operators preserve inner products, so the matching scalar has squared modulus $Q^{-mn}$. The scalar is shared by all singleton indicators, and linearity gives the result. [The additive character from a dual translation of the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l182-modulusname_char_eq_translate_projon) · [Signed transposition of the Fock polynomial](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l83-flippoly "Starts at the first subsection for these definitions or lemmas") · [Lean source · The Fourier phase and the norm of the zero-class indicator](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=324#L313)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=324#L296)

### L330 exists_conj_modKernel_eq_swap

First apply conjugation on the negative space. This expresses $\overline{\Theta^{S,T}_{a,b}}$ as the kernel for the opposite signs times a constant of modulus $1$, sending $P$ to $\bar P$ and $D(v)$ to $\overline{D(\eta^{-1}v)}$. Here $\eta$ is the image in $R$ of the finite integral unit of norm $-1$. Apply the preceding reversal identity to the new kernel. The two character changes cancel the corresponding powers of $\upsilon$, leaving $b,a$ after reversal. In the Fourier sum use $v=\eta v'$. If $\eta'$ is the image in $R$ of the conjugate of that unit, then $-\eta'\eta=1$, so the finite function becomes $\mathcal F_{\psi_{\mathfrak m}}(\bar D)$. The archimedean polynomial is the signed transpose of $\bar P$, and the product of constants still has squared modulus $Q^{-mn}$. [Conjugation of the theta kernel on the negative space](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l105-exists_modkernel_neg_left) · [Lean source · Composing the identities and changing the Fourier variable by a unit](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=337#L326)

### L342 exists_modKernel_flip_line

Apply the reversal formula to the definite line. For the sign $u=\pm1$ take the corresponding power of the finite unit of norm $-1$ to match the standard frames of the two signs $u$ and $-u$. The resulting finite Fourier transform uses one fixed character of the residue ring. The normalization has squared modulus $Q^{-n}$ because the other space has rank $n$. Replacing the first character of the reversed kernel by $a'$ introduces a factor, by the twist formula, depending only on the determinant of the fixed one-dimensional finite element $k$. Its modulus is $1$, so absorbing it into the nonzero constant keeps the same squared modulus. [Twisting the two characters of the theta kernel](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l62-modkernel_twist) · [Lean source · Reversal for the two possible signs of the line](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=350#L339)

## Lifts, descents, and archimedean convolution

### L357 kernelPair

Given the infinite-place parameters $l$ and the signs $s$, let $d\in\{\mathrm{false},\mathrm{true}\}$ choose the type kernel. Use $l$ for $d=\mathrm{false}$ and $-l$ for $d=\mathrm{true}$. [Lean source · The Boolean choice of the parameter or its negative](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=357#L355)

### L364 modLift

Take the paired theta kernel of $S,T$ with characters $a(n),a(n')$. The finite datum comes from the function $\Psi$ modulo $\mathfrak m$ and the archimedean datum from the polynomial $P$. The theta lift with this datum takes forms on $S$ of type $e$ to forms on $T$ of type $e'$. [Lean source · The kernel and datum defining the lift](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=365#L362)

### L369 modDescent

With the same kernel and datum, interchange the two group variables before taking the lift. It then takes forms on $T$ of type $e'$ to forms on $S$ of type $e$. [Lean source · Interchanging the group variables of the kernel](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=370#L367)

### L377 pairWeil_modDatum_single

For integral finite group elements $k,k'$, the representation pulls the function $\Psi(Y)$ modulo $\mathfrak m$ back to $\Psi(k'^{-1}Yk)$, times its determinant character factor. If $x=k'^{-1}yk$, invertibility of both matrices makes $k'^{-1}Yk=x$ equivalent to $Y=y$. Hence for $\Psi=\mathbf1_x$ the pulled-back indicator is $\mathbf1_y$, and the archimedean vector is unchanged. [Action of integral finite points on a datum modulo $\mathfrak m$](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l67-pairweil_moddatum_kf) · [Lean source · Invertibility of the two matrices determines the singleton](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=381#L375)

### L385 IsConjKernelPair

Both kernels in the pair $k(d)$ are cuspidal of order zero, and $k(\neg d)=\overline{k(d)}$ expresses pointwise conjugation under the opposite choice of parameter. [Lean source · Cuspidality and pointwise conjugation](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=385#L383)

### L389 IsEdgeFamily

Require the source and target kernels to be conjugate cuspidal pairs. The source characters have common infinite weight $\gamma$ and the target characters have common infinite weight $\gamma'$. For each member the two characters share the same tame part. The real Weil edge condition must hold for the given polynomial vector and the pair selected by $d$. [Lean source · Common weights, common tame parts, and the real edge condition](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=391#L387)

### L394 isConjKernelPair_kernelPair

If $(-1)^d l$ has the required gap at each infinite place, so does its negative. A type kernel is a product of local discrete-series kernels, and both parameter choices give cuspidal kernels of order $0$. Negating a local parameter conjugates the local kernel, so multiplying over the places conjugates the whole type kernel. [Negating the parameter of the discrete-series kernel](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l21-conj_dskernel_neg) · [Lean source · Cuspidality for the two signs](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=398#L393)

### L400 isEdgeFamily_of_paramsCorrespond

Correspondence of the parameters gives the required gap on the target. Interchanging the correspondence and negating the parameters gives the source gap. The preceding result supplies a conjugate cuspidal pair for each side. The weight hypotheses give the common source weight, the common target weight, and the common tame part within each pair of characters. The joint harmonic polynomial for the corresponding parameters satisfies the real Weil edge condition, giving all the fields of the family. [The joint harmonic polynomial for corresponding parameters](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l129-paramscorrespondisedge_jointharmonic) · [Lean source · Obtaining the gaps, weights, and harmonic polynomial from the correspondence](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=405#L400)

### L410 IsConjKernelPair.form_mem_rapidFunctions

For the choice $d$ the kernel is cuspidal of order $0$. The rapid-decay theorem for automorphic forms of cuspidal type therefore puts the given form in the space of rapidly decreasing functions. [Rapid decay of automorphic forms of cuspidal type](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l48-spaceisformmem_rapidfunctions) · [Lean source · Applying rapid decay to the chosen kernel](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=411#L409)

### L418 IsEdgeFamily.isArrow_modDatum

For family member $i$, lift the finite residue-ring function and combine it with the finite vacuum to obtain a finite datum. The two weights and the real Weil edge condition then allow the full datum with Fock vector $P$ to lift along the original kernel. The conjugate direction of the real edge exchanges the two groups, so the same finite datum gives the descent from the conjugate target type to the conjugate source type. [Combining a real edge with a finite datum](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l41-isedgeisarrow) · [Lean source · The global lift and descent for a datum modulo $\mathfrak m$](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=421#L415)

### L423 IsEdgeFamily.exists_lift_eq_realConv

Let $P$ be the base polynomial of the edge. For each polynomial vector $v_Q$, the real convolution property of the edge supplies a compactly supported continuous kernel $\alpha$. All family members have the same real Weil weights, and the formula is uniform in the finite datum. Thus the same $\alpha$ works for every member. The original lift with $Q$ is right convolution by $\alpha$ of the lift with $P$. The preceding result identifies the lift with $P$ with modLift of the prescribed target type. [The common real convolution in the edge property](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l29-ishalfedge) · [Lean source · Weil factorization and the real convolution for $Q$](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=428#L423)

### L433 IsEdgeFamily.petersson_descent_eq

Write $L_P$ for the lift with $P$ and $D_P$ for the descent of the conjugate types. The previous result gives $L_Q\bar y=R(\alpha)L_P\bar y$ and hence $\overline{L_Q\bar y}=R(\bar\alpha)\overline{L_P\bar y}$. Both $z$ and $\overline{L_P\bar y}$ have the same conjugate target type $e=k'(!d)$. The formula for archimedean right translation in a Petersson inner product gives

$$
\bigl\langle z,\overline{L_Q\bar y}\bigr\rangle_T
=\kappa\,\bigl\langle z,\overline{L_P\bar y}\bigr\rangle_T,\qquad
\kappa=\int\overline{\alpha(x)}\,\frac{\overline{e(x)}}{e(1)}\,dx .
$$

Compact support gives convergence of the integral, and its constant depends only on the archimedean data $\alpha,e$. For $P$, the lift and descent are transposes for the bilinear integral pairing. Conjugating $\int_{[G_T]}z\,L_P\bar y=\int_{[G_S]}\bar y\,D_Pz$ gives $\langle z,\overline{L_P\bar y}\rangle_T=\langle D_Pz,y\rangle_S$. Substitution proves the result. [Archimedean translation and convolution in the Petersson pairing](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l176-spaceisformpetersson_real_translate "Starts at the first subsection for these definitions or lemmas") · [Transposition of lift and descent](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l80-isarrowintegral_mul_formlift_swap "Starts at the first subsection for these definitions or lemmas") · [Lean source · Combining the formulas for the conjugate types](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=439#L430)

## Support of sharp data and the local rank-one series

### L451 isSharp_modDatum

Set $R=\mathcal O_E/\mathfrak m$, let $A$ be the places of the modulus, and put $S_0=A\cup\bar A$. Suppose either $S$ is definite or $A$ is nonempty. Let $F$ be a function on $m\times n$ matrices over the residue ring with $\sum_Y |F(Y)|^2\ne0$. Assume there is a fixed $L$ such that $F(Y)\ne0$ implies $LY=I_n$, and that the tame part of $b$ is trivial away from $A$. Write $f$ for the datum obtained by lifting $F$ and combining it with the finite vacuum, and $J$ for the principal congruence subgroup modulo $\mathfrak m$.

**The norm, mass, and clean condition.** The finite inner product gives mass $|R|^{-mn}$ to every residue class, so $\langle f,f\rangle=|R|^{-mn}\sum_Y|F(Y)|^2\ne0$. The datum $f$ is finite and is vacuum away from $S_0$. The index of $J$ in the standard integral subgroup is $|\mathrm{GL}_n(R)|$, hence the sharp mass is

$$
c=\frac{\sum_Y |F(Y)|^2}{|R|^{mn}|\mathrm{GL}_n(R)|}.
$$

If $S$ is definite then the clean condition holds. Otherwise take $w\in A$. On the support we have $LY=I_n$, so at $w$ the lifted matrix has a left inverse modulo the maximal ideal. It therefore has a left inverse over the local ring of integers, which establishes the clean condition at that place. [A local left inverse for matrices in the lifted support](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean#l39-isprimitivematrix_of_liftfn_ne_zero) · [Lean source · The finite norm, index, vacuum, and clean conditions](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=460#L448)

**Support of the finite Weil matrix coefficient.** For an integral finite element $g$, write $k$ for its matrix modulo $\mathfrak m$. If $k=I_n$ then $F$ is unchanged and the character of the determinant is $1$, so the coefficient is $\langle f,f\rangle$. If $k\ne I_n$ and both $F(Y)$ and $F(Yk)$ are nonzero, then $I_n=L(Yk)=(LY)k=k$, a contradiction. Thus every summand of the inner product is zero in this case. [Lean source · The integral matrix action and disjoint supports](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=464#L461)

Suppose $g$ is integral off $S_0$ and the two finite supports meet. At each $w\in A$ the local matrices $Y$ and $Yg_w$ are integral and have integral left inverses $B,C$, with $B Y=I$ and $C Y g_w=I$. Hence $g_w=B(Yg_w)$ and $g_w^{-1}=CY$ are both integral. The unitary relation transfers integrality to the conjugate places. Together with integrality off $S_0$ this gives integrality of $g$ everywhere. Thus when $g$ is nonintegral the supports are disjoint and the coefficient vanishes. Combining the cases yields $\mathbf1_{J\cap K_f}(g)\langle f,f\rangle$, the remaining sharp condition. [Matrix products and invertibility over the integers of the local field](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean#l47-isprimitivematrixmul_iff "Starts at the first subsection for these definitions or lemmas") · [Lean source · Overlapping supports force integrality at all places](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=470#L465)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=470#L451)

### L474 realZetaCoeff

Fix a well-order on the finite places. If $w$ strictly precedes $\bar w$ take $\varepsilon_w=-1$, and otherwise take $1$. A conjugation-fixed place thus has sign $1$, while the two places of a split pair have opposite signs. [Lean source · Assigning the sign by the well-order](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=474#L472)

### L477 realZetaCoeff_factor_mul

If $w\ne\bar w$, exactly one of the two precedes the other. Their $\varepsilon_u$ values are therefore $1$ and $-1$. It follows that $(1-\varepsilon_{\bar w}x)(1-\varepsilon_w x)=(1-x)(1+x)=1-x^2$. [Lean source · The two opposite signs in a split pair](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=479#L472)

### L485 exists_hasSum_vacuumCoeff_at_place

In rank one, let $k>1$ and assume the tame character of $\nu$ is trivial at both $w,\bar w$. Write $q=q_w$, $a_w=\nu^{\rm BC}(\varpi_w)$, and $b=\nu\upsilon_{U(1)}^k$, where $\nu^{\rm BC}(x)=\nu(x/\bar x)$. The series to evaluate sums $\rho(t_\gamma)=(b(t_\gamma)\Delta_f(t_\gamma)^{2k})^{-1}$ over representatives $t_\gamma$.

**Nonsplit case.** If $w=\bar w$, the rank-one unitary condition $g\bar g=1$ implies $\operatorname{ord}_w(g)=-\operatorname{ord}_w(g)$, so every element is integral at $w$. The identity represents the unique coset and has coefficient $1$. The ratio $\varpi_w/\bar\varpi_w$ is a local unit, so triviality of the tame character gives $a_w=1$. Also $\varepsilon_w=1$, which makes the single Euler factor $1$. [The base-change value at a nonsplit place](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l21-autcharhasweightexists_basechange_finpart_locidele) · [Lean source · The unique coset and its coefficient at a nonsplit place](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=494#L481)

**Split case.** If $w\ne\bar w$, a coset modulo $K_{\{w\}}$ is determined by its valuation at $w$. For $z\in\mathbb Z$ take the representative $t_z$ with component $\varpi_w^z$ at $w$, conjugate inverse at the conjugate place, and $1$ everywhere else. It is the idèle supported at $w$ divided by its conjugate. With $\upsilon_w=\upsilon(\varpi_w)$ we have

$$
b(t_z)=a_w^z\upsilon_w^{2kz}.
$$

This uses that the base change of $\upsilon_{U(1)}$ is $\upsilon^2$ and that the base change of $b$ is unramified there. [The unitary element supported on a split pair](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit "Starts at the first subsection for these definitions or lemmas") · [Base change of the restricted splitting character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l62-weildatabasechange_upsilonu1) · [Lean source · Choosing integer representatives and evaluating the character](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=505#L494)

The finite multiplier is multiplicative for components with disjoint support. For the one-dimensional matrix with $\varpi_w^z$ at $w$ as its sole nonidentity component, the least exponent clearing denominators is $\max(-z,0)$, so the multiplier is $(\upsilon_w\sqrt q)^{\max(-z,0)}$. The conjugate inverse component has multiplier $\overline{(\upsilon_w\sqrt q)^{\max(z,0)}}$. Multiply them and raise the result to the power $2k$. This cancels the power of $\upsilon_w$ in $b(t_z)$ and gives

$$
\rho(t_z)=a_w^{-z}q^{-k|z|}.
$$

The positive-index terms have ratio $A_w=a_w^{-1}q^{-k}$, and the negative-index terms have ratio $A_{\bar w}=a_{\bar w}^{-1}q^{-k}$, since $a_{\bar w}=a_w^{-1}$. Both ratios have absolute value $q^{-k}<1$. [Powers of the local Weil multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l146-glmultiplier_eq_pow_of_local) · [Reciprocal character values at conjugate places](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l78-autcharhasweightatunif_star) · [Lean source · Combining the local multipliers and computing the ratios](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=511#L496)

Each geometric series includes the term $z=0$. Subtract one copy of $1$ when adding them. The absolutely convergent sum is

$$
\frac1{1-A_w}+\frac1{1-A_{\bar w}}-1
=\frac{1-q^{-2k}}{(1-A_w)(1-A_{\bar w})}
=\prod_{u\in\{w,\bar w\}}
 \frac{1-\varepsilon_u q^{-k}}{1-\nu^{\rm BC}(\varpi_u)^{-1}q^{-k}} .
$$

The last equality uses the opposite signs on a split pair and $q_w=q_{\bar w}$. [Lean source · The two geometric series and their Euler factors](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=511#L500)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=511#L485)
