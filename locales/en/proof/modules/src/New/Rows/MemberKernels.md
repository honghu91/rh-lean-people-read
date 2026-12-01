# Denominators, conjugate bounds, and point forms for definite theta kernels

Arithmetic estimates for theta jets bound the values of the kernel. A point form reduces the class sum to a kernel evaluation on one double coset, so the estimates apply to comparison forms with prescribed residual matrices. [Fourier expansion of vacuum data](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l121-parameterssmul_vacuumdatum_mem_standarddata) · [Application to the algebraic period at the end of the argument](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l156-dataendperiod_le)

### L31 FitsRanks.sum_diagramWeight_eq_boxes

Let the source and target ranks be $n,n'$ and let $\kappa_\tau(h)$ count the columns of height $h$. Exchange the sums in $\sum_{i<n}\sum_{i<h<n'}\kappa_\tau(h)$. A column appears $\min(h,n)$ times. The rank condition gives $\kappa_\tau(h)=0$ for $n<h<n'$, so the multiplicity for each nonzero term is $h$. Sum over the places to get the box count $\sum_\tau\sum_{h<n'}h\kappa_\tau(h)$. [Lean source · Exchanging the sums and counting indices](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=35#L29)

### L37 Parameters.exists_algEquiv_norm_eq

The field $K=\mathbb Q(\sqrt{-d})$ has two embeddings in $\mathbb C$, the given one and its conjugate. If $\sigma$ restricts to the given one on $K$, take $\sigma'=\sigma$. In the other case take $\sigma'=\operatorname{conj}\circ\sigma$. Then it fixes $K$ and complex conjugation preserves absolute values. Thus the modulus after any automorphism of the complex field is also computed by an automorphism fixing $K$. [Lean source · The two restrictions to the quadratic field](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=40#L37)

### L47 Parameters.norm_jet_le_of_isAdmissibleComb

Take finite data that are a finite linear combination of translates of the normalized vacuum, with the sum of the coefficient moduli at most $B$ under each automorphism of the complex field. Apply the finite Weil action and let $F$ be the jet series with scale $c\,\mathrm{jetScale}$. Write $u=\log(|\sigma(c)|^2/\Omega)$, where $\Omega$ is the CM period quantity. For $c=0$ take $u=0$ according to Lean's real logarithm convention. The number of variables is $d=f nn'$. For the polynomial $Q$, take a nonnegative integer $L$ and $A\ge0$. Assume $|\sigma(Q(z))|\le A e^{w+LR}$ whenever $\sum_i|\sigma(z_i)|^2\le e^u(2L+2)R$. Then

$$
|\sigma(\operatorname{jet}(Q,F))|\le
AB\exp\!\left(C(N_1 nn'+1)^2+d\log(2L+2)+w\right),
$$

Here $C$ is the vacuum estimate constant in the parameters. [Lean source · The two bounds](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=59#L42)

**Polynomial jet.** Use L37 to compute absolute values with an automorphism fixing $K$, then apply the semilinear conjugation rule for jets. Treat each vacuum translate separately. The character factors of the finite Weil action have modulus one, and conjugate vacuum values are bounded by $\exp(C(N_1 nn'+1)^2)$. Express the jet by the Gaussian integral of a Fock polynomial against the vacuum. Conjugation permutes the archimedean places, and the squared modulus of the scale is bounded by $e^u$. Choose $R=\sum_i|y_i|^2/(2L+2)$ to apply the assumed ball estimate. The factor $e^{LR}$ times the Gaussian is bounded by an integrable Gaussian whose integral contributes $(2L+2)^d$. Multiply by the finite bound and sum the coefficient moduli to obtain the stated estimate. [Semilinear conjugation of jets](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l164-parametersexists_semilinear_isjetconjugate) · [Lean source · Semilinear conjugation and Gaussian integration](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=88#L68)

**Operator bound for the Schur jet.** Use the dual description of the Weyl Gram norm to test the Schur jet applied to $\xi$. The value of the corresponding coefficient polynomial at $z$ is the pairing of the test vector with $S_\kappa(\sigma z)\sigma(\xi)$. The Gram bound for Schur matrices gives nonnegative $\rho_{\tau i}$ with sum at most $\sum_i|\sigma z_i|^2$ and growth in the squared norm bounded by $\prod_{\tau,i}\rho_{\tau i}^{\lambda_{\tau i}}$. Here $\lambda_{\tau i}$ is the diagram weight. For each factor apply $x^\lambda\le\lambda!\exp(\lambda v+xe^{-v})$, using $v=u+1/L$. Since $(L+1)e^{-1/L}\le L$, taking the square root bounds the growth factor by $e^{LR}$, leaving the constant

$$
\exp\!\left(\tfrac12\sum_{\tau,i}
(\log(\lambda_{\tau i}!)+\lambda_{\tau i}(u+1/L))\right).
$$

For the Schur estimate take a positive integer $L$. Write $w_{\rm S}$ for the exponent above and $M(L,w)$ for the factor multiplying $A$ in the polynomial estimate. Apply that estimate to the coefficient polynomial with the constant just obtained, then take the supremum over all unit test vectors. This gives

$$
\sqrt{\operatorname{weylNormSq}(\sigma\circ(\operatorname{schurJet}(\kappa,F)\xi))}
\le M(L,w_{\rm S})\sqrt{\operatorname{weylNormSq}(\sigma\circ\xi)} .
$$

[The Gram bound for Schur matrices](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l46-weylnormsq_schur_le) · [Lean source · The dual test and the exponential estimate](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=67#L60)

[Lean source](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=88#L47)

### L92 boxes_le_of_isHCParam

Order the doubled parameters $\ell_i$ decreasingly at each archimedean place. Adjacent entries differ by at least two. Write $n$ for the rank and $\lambda_i$ for the diagram weights. Then $\ell_i=2(e+\lambda_i)+n-1-2i$ and $\lambda_{n-1}=0$, so $\lambda_0=(\ell_0-\ell_{n-1})/2-(n-1)\le\beta$. Every other $\lambda_i$ is at most $\lambda_0$. Summing by L31 in equal ranks bounds the number of boxes by $|\Phi|n\beta$. Also $e=(\ell_{n-1}+n-1)/2$. The gap $\ell_0-\ell_{n-1}\ge 2(n-1)$ and the bounds on the two extreme parameters give $|e|\le\beta$. [Lean source · The row weights and determinant exponent from ordered parameters](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=96#L90)

### L98 exists_isHCParam_of_le

At every place order the parameters by size. In the nonempty case write $\ell_0>\cdots>\ell_{n-1}$. For $1\le k<n$ use $(\ell_{k-1}-\ell_k)/2-1$ as the new column multiplicity. This is a nonnegative integer by the gap and common parity. The required determinant exponent is $e'=(\ell_{n-1}+n-1)/2$. The assumed bound $e\le \ell_i/2+\lfloor n/2\rfloor$ implies $e'\ge e$, so choose $e'-e$ columns of height $n$. Keep the prescribed columns of heights above $n$. Starting from the smallest entry and adding successive gaps recovers the Harish–Chandra parameters. The formal induction removes the smallest entry at each step. With an empty index set only the condition on the prescribed higher columns remains. [Lean source · Induction from the smallest parameter](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=107#L98)

### L111 exists_isHCParam_of_hasGap

At each archimedean place choose an integer lower bound for all $\ell_i/2+\lfloor n/2\rfloor$ and set the prescribed higher column counts to zero. Apply L98 to obtain the weight and the adjusted determinant exponent. [Lean source · Applying the weight construction](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=113#L109)

### L118 modKernel_embFin_mul

Left multiply the two finite arguments by rational matrices $\gamma,\gamma'$. Rational diagonal invariance of theta moves these translations into the archimedean Weil action. The finite datum $\Psi$ stays at its original point. The polynomial undergoes two-sided substitution by $(\Phi_\tau(\gamma'^{-1}),\Phi_\tau(\gamma))$. The determinant weights of the archimedean characters give the common factor

$$
\prod_\tau\Phi_\tau(\det\gamma')^{-e_\tau}\Phi_\tau(\det\gamma)^{e'_\tau}
$$

Multiplying the kernel with the substituted polynomial by this factor gives the original left-translated kernel value. [Lean source · Rational invariance and transformation of the polynomial](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=125#L115)

### L127 sum_mem_integralAbove

Suppose $\gamma g$ and $\gamma'g'$ belong to the corresponding integral general linear groups at all places above $p$. Block enlargement commutes with finite embedding, so the local product has diagonal blocks $\gamma g,\gamma'g'$. These blocks and their inverses are integral, giving integrality of the block product above $p$. [Lean source · The local block matrix and its inverse](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=130#L127)

### L143 exists_modKernel_integral_bound

Let $Q$ be homogeneous of degree $a$, let the finite datum $\Psi$ be integral away from $q$, and assume $qg_{\rm prod}^2$ belongs to the modulus ideal. By the standard-module bound for vacuum data, multiplication by an integer depending only on the fixed data yields standard data for $g_{\rm prod}^2$ at $p\nmid q$. For finite arguments integral above $p$, the Weil action preserves that module. Clear the jet-scale denominator in degree $a$ to obtain a nonzero constant independent of the kernel datum and test points. For each indicated $p$-adic embedding, the scaled kernel value has norm at most one whenever the coefficients of $Q$ lie in the corresponding valuation ring. [Norm bound for the integral jet](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l89-parametersnorm_jet_jetseries_le_one) · [Integrality of the standard data](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l121-parameterssmul_vacuumdatum_mem_standarddata) · [Lean source · Stability of the standard module and integrality of jets](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=154#L138)

When $q=1$, both ranks are at most $40k$, and $a\le g_{\rm prod}$, use the vacuum-combination bound. If the conjugates of $\Psi$ have modulus at most $M$, the sum of the coefficient moduli is at most $|\mathcal O_E/\mathfrak m|^{nn'}M$. Suppose the conjugate values of $Q$ are bounded by $B$ when the coordinate moduli are at most $g_{\rm prod}^4$. In the balls of L47, rescale by $e^{-R}$ to get into this region. Homogeneity restores a factor $e^{aR}$, so the jet estimate applies with $L=a,w=0$. Bounds on the modulus, degree, ranks, and data absorb the normalization and remaining exponential factors in $e^{x_1}$. The conjugates of the scaled kernel value are therefore at most $e^{x_1}MB$ in modulus. [Norm bound for a combination of vacuum data](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l133-parametersisadmissiblecomb_vacuumdatum) · [Lean source · Homogeneity on the ball and combination of constants](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=167#L155)

[Lean source](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=167#L143)

### L172 exists_reduceAt_mul_incl_eq

At each $M$-place complete the full-column-rank matrix $Y_i$ to an invertible matrix with the prescribed inclusion columns equal to $Y_i$. At each $Q$-place complete the standard inclusion columns to an invertible matrix and transpose as needed to give the prescribed rows. Surjectivity of reduction onto the finite level permits a simultaneous lift, with identity at places outside the specified finite set. [Lean source · Completing the columns and lifting simultaneously](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=179#L171)

### L183 pointForm

With the translation $k$ from L172 replace the representative $h$ by $hk$. Insert the Weyl vector $v$ into the delta form of that double coset to obtain the level form of the auxiliary pair. [Lean source · The point form](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=184#L181)

### L186 inner_pointForm

Write the inner product of level forms as a sum of Weyl Gram pairings over double cosets. When the first form is the point form, the only contributing class is that of $hk$. The pairing is independent of the representative because the Weyl Gram pairing is compatible with the rational action and the unit-modulus level character factors cancel. Hence the inner product equals $\operatorname{Gram}(v,\phi(hk))$. [Lean source · The delta class and the level character](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=191#L186)

### L194 theta_pointForm

Insert the point form into theta descent. The class-sum formula gives the conjugate kernel at $(g,hk)$ with polynomial $\mathrm{harmonicPoly}(\bar v)$. The finite right-translation formula moves $k$ into the datum by left multiplication by the residual matrix $\bar k^{-1}$. At $M$ the standard inclusion condition becomes the new column condition $Y_i$. At $Q$ the determinant character reads the rows indexed by $e$, since $\bar k^{\mathsf T}\mathrm{inc}(e)=\mathrm{inc}(O.\mathrm{incl})$. This gives the conjugate kernel at $(g,h)$ with finite datum supported on the specified columns at $M$ and with determinant weights on the specified blocks at $Q$. [Finite right translation of the kernel](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l78-modkernel_mul_kf_right) · [Lean source · Evaluating the delta form and changing the residual datum](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=203#L193)

### L207 kernelVector

Fix the finite datum and the two kernel points. For each Weyl basis index take the basis polynomial in the negative Fock variables and evaluate the conjugated theta kernel at the points. These values are the coordinates of the vector. [Lean source · Vector coordinates](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=208#L205)

### L212 rowFixingLevel

Reduce the finite maximal compact group modulo $M^2Q$. Require the columns outside the image of $e$ to remain the corresponding identity columns, and require $wA=w$ for the further reduction $A$ modulo $M^2$. The preimage of this subgroup is the level. [Lean source · The stabilizer level](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=214#L210)

### L218 cosetKernelSum

Sum over the standard double cosets of L212. At a representative $h$ use the column datum as finite data and take the positive Fock polynomial from the vector $y(h)$. Evaluate the theta kernel at $(g,h)$ and sum the resulting values. [Lean source · The class sum of kernels](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=221#L216)
