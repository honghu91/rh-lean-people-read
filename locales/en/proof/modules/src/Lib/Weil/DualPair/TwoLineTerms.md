# Theta kernels at a finite level and two isotropic lines

Write the level theta kernel as $\theta^{S,T}_{a,b}[\Psi,P](g,h)$. Here $\Psi$ is a function on matrices over the residue ring, and $P$ is a polynomial in the infinite-place Fock model. In the second part $A$ and $X$ are isotropic line splittings of the source and target. Compare the two ways of taking successive zero terms. [Definition · Finite-level data and the kernel](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l66-moddatum) · [Mathematical proof · Poisson summation for the two-line model](#l194-tsum_lineterm)

### L24 Modulus.reductionK₀

The finite integral unitary group $K_f$ has matrices and inverses over $\widehat{\mathcal O}_E$. Entrywise reduction modulo $\mathfrak m$ preserves multiplication and inverses, giving the reduction homomorphism with value $\bar k_{\mathfrak m}\in\operatorname{GL}_n(\mathcal O_E/\mathfrak m)$. [Lean source · Reduction of the integral unitary group to the residue ring](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=25#L22)

### L28 Modulus.factor_reductionK₀

For the quotient map $R_{\mathfrak n}\to R_{\mathfrak m}$, reduction of integral adèles modulo $\mathfrak n$ followed by the quotient equals reduction modulo $\mathfrak m$. Apply this to every matrix entry. [Lean source · Equality of the reduced matrices entrywise](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=29#L27)

### L40 modKernelI

Take the target to be the standard positive definite space $I_{n'}$ of rank $n'$ and the group variable there to be the identity at infinity with finite component $h$. The general level kernel then gives $\theta^{S,I_{n'}}_{a,b}[\Psi,P](g,(1,h))$. [Lean source · The positive definite target and its finite group parameter](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=40#L38)

### L44 vacuumDatum

Read $\Psi$ as a function on residue vectors, lift it to finite adèles over the support of the modulus, and attach it to the vacuum at these places. By the result that naming at finite places stays in the finite part, the resulting vector belongs to $\mathcal W_f$. This is the finite-level vacuum datum. [Lean source · Constructing the finite-level vacuum datum](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=45#L42)

### L49 renameRowsCols

For a row map $e$ and column map $f$ substitute $X_{i,e(r),f(c)}$ for $X_{i,r,c}$, leaving the infinite-place index $i$ unchanged. The polynomial universal property extends the substitution to a complex algebra homomorphism. [Lean source · Substitution of row and column variables](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=50#L47)

### L54 modKernelBilin

Fix $(g,h)$. Lifting $\Psi$, naming at the finite places, and sending $P$ to its Fock vector are linear in their respective inputs. The infinite-place integration is bilinear in the Fock vector and the finite datum. The final Weil action and theta functional are linear. Thus the kernel value is complex-bilinear in $(\Psi,P)$. [Lean source · Checking additivity and scalar multiplication in both arguments](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=55#L52)

### L57 modKernelBilin_apply

The underlying function of the bilinear map is the kernel at fixed $(g,h)$. Substituting $\Psi,P$ recovers its value. [Lean source · Evaluation of the bilinear map](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=58#L57)

### L62 modKernel_twist

Replacing the characters by $(a\mu,b\mu')$ keeps the Hom matrix action and data. The paired character acquires $\mu(\det h)/\mu'(\det g)$, which factors out by linearity of the theta functional. [Lean source · Factoring out the extra paired character](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=63#L60)

### L67 pairWeil_modDatum_Kf

Let $k,k'$ be integral finite unitary elements for the source and target. The finite action commutes with the infinite-place integration, so consider the finite function attached to the vacuum. It is pulled back to $X\mapsto \widetilde\Psi(k'^{-1}Xk)$. The underlying finite Weil action fixes the vacuum, and the paired action multiplies by $a(\det k')/b(\det k)$. As $k,k'^{-1}$ and their inverses are integral, $k'^{-1}Xk$ is integral at the support of the level exactly when $X$ is. On this locus reduction preserves multiplication and inverses, so the pulled-back lift comes from

$$
X\longmapsto \Psi(\bar k'_{\mathfrak m}{}^{-1}X\bar k_{\mathfrak m}).
$$

The integral uses the same infinite-place vector $v$, giving the full transformation rule for the level data. [Mathematical proof · Pulling back a function at integral finite places](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l101-pairweil_name_of_mem) · [Compatibility of matrix multiplication with the lifted function](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l176-liftintegralfn_mul) · [Lean source · Moving the finite action into the level data](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=72#L65)

### L74 modKernel_mul_Kf_left

Right multiplication of the source variable by $(1,k)$ first applies the paired action of $(k,1)$ to the data. Take $k'=1$ in the preceding formula to replace $\Psi$ by $\Psi(X\bar k_{\mathfrak m})/b(\det k)$. Linearity absorbs the character into the finite function. [Mathematical proof · Action of the finite integral group on level data](#l67-pairweil_moddatum_kf) · [Lean source · The kernel under source right translation](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=76#L74)

### L78 modKernel_mul_Kf_right

Right multiplication of the finite target component by $k$ first acts on the data by $(1,k)$, by the representation law. With source integral element $1$, the finite function becomes $a(\det k)\Psi(\bar k_{\mathfrak m}^{-1}X)$ and the other kernel parameters are unchanged. [Mathematical proof · Action of the finite integral group on level data](#l67-pairweil_moddatum_kf) · [Lean source · The kernel under target right translation](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=80#L78)

### L85 modKernel_sum_right

Let the target be $T\oplus V$ and the target element $h\oplus h'$. Split Hom by rows. The finite function is $\Psi(X_1)\Psi'(X_2)$, and the polynomial is the product of $P,P'$ after substituting the two row blocks. Finite naming, Fock polynomial vectors, and integration are compatible with the box product, giving the box product of the block data. On it the paired Weil action splits into the two actions for $(a,b)$ and $(a,b')$. The theta functional also factors, giving $\theta^{S,T}_{a,b}[\Psi,P](g,h)\,\theta^{S,V}_{a,b'}[\Psi',P'](g,h')$. [Mathematical proof · The theta functional for target blocks](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l226-theta_boxprod_target) · [Lean source · Splitting the kernel by the box product](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=89#L82)

### L94 modKernel_sum_left

Let the source be $S\oplus V$ and its element $g\oplus g'$. Hom splits by columns, and $\Psi,\Psi'$ and $P,P'$ multiply on the corresponding blocks. The datum is a box product. The paired Weil action splits the characters $(aa',b)$ into $(a,b)$ and $(a',b)$. The source theta box product gives $\theta^{S,T}_{a,b}[\Psi,P](g,h)\,\theta^{V,T}_{a',b}[\Psi',P'](g',h)$. [Mathematical proof · The theta functional for source blocks](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l232-theta_boxprod_source) · [Lean source · Splitting the kernel by its two column blocks](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=97#L91)

### L100 Modulus.normNegOne

Let $\eta$ be the chosen finite integral adelic unit of norm $-1$. Reduce along $\operatorname{red}_{\mathfrak m}$ to obtain a residue-ring unit $\bar\eta$, with inverse the reduction of $\eta^{-1}$. [Lean source · Reduction of the chosen finite unit](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=100#L99)

### L105 exists_modKernel_neg_left

Let $S^-$ have the negated source form. The conjugate-semilinear change sends the infinite-place polynomial to $\bar P$, by conjugating its coefficients, and the finite function to $X\mapsto\overline{\Psi(\bar\eta^{-1}X)}$. The finite unit $\eta^{-1}$ preserves the integral lattice, so this function's lift is the transformed finite datum. The semilinear change gives the Weil characters $a^{-1}\upsilon_{U(1)}^{\dim S}$ and $b^{-1}\upsilon_{U(1)}^{\dim T}$. Apply the theta identity for negation to obtain

$$
\overline{\theta^{S,T}_{a,b}[\Psi,P](g,h)}
=c\,\theta^{S^-,T}_{a^{-1}\upsilon_{U(1)}^{\dim S},\ b^{-1}\upsilon_{U(1)}^{\dim T}}
  [\overline{\Psi(\bar\eta^{-1}\,\cdot\,)},\bar P](g^-,h).
$$

Here $|c|=1$. The relation between the theta functionals of the two spaces determines the constant, which works for all characters, moduli, data, and group elements. [Mathematical proof · Negation and conjugation of the theta functional](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l219-exists_theta_negsource) · [Lean source · Transforming the finite function and the infinite-place polynomial](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=115#L102)

### L121 modDatum_factor

Suppose $\mathfrak m'\subseteq\mathfrak m$ and pull $\Psi$ back to level $\mathfrak m'$ along the residue quotient. At the original places, reduction modulo $\mathfrak m'$ followed by the quotient equals reduction modulo $\mathfrak m$. At the new places the pullback only tests integrality, giving the integral-lattice indicator. Separate the two disjoint sets for naming. At the new places the indicator acts by a vacuum-preserving projection. Thus the finite datum is unchanged, as is the infinite-place integration vector $v$. [Product data on disjoint sets of places](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l164-spacename_union) · [Lean source · Separating refinement into the quotient map and integral-lattice projection](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=127#L119)

### L131 modKernel_reindex

Let $e,e'$ be sign-compatible bijections of source columns and target rows. In the new coordinates pull the matrix back by $(e',e)$ for $\Psi$ and substitute the variables of $P$ by the same maps. The group matrices and frames are reindexed by these bijections, preserving determinant characters. Use the box product with a zero-dimensional factor along the coordinate bijection, and the Weil, integration, naming, and theta formulas for box products. The extra factor has polynomial and residue function $1$ and its vacuum theta value is the empty product $1$. Thus reindexing preserves the kernel. [Lean source · Sign-compatible reindexing by a zero-dimensional box factor](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=141#L129)

### L146 modKernelI_block

Let $\epsilon:n_1\sqcup n_2\simeq n$ divide the standard positive definite target's rows into two groups. The target element is finite block diagonal, with data $(\Psi,P)$ and $(\Psi',P')$ on the two row groups. The target frames are the respective standard frames, so the target box product formula applies. Substitute row variables along the two inclusions specified by $\epsilon$ and multiply. The full kernel equals the product of the kernels for the two positive definite targets. [Mathematical proof · The product formula for a direct sum of targets](#l85-modkernel_sum_right) · [Lean source · Reading the two standard positive definite row blocks](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=150#L143)

### L165 lineTerm

Let $A:W'\leadsto W$ and $X:V'\leadsto V$ be isotropic line splittings, with dual lines $k,l$ and residual embedding $\iota$. Write $Z_A,Z_X$ for the zero terms for the induced Hom splittings, with the particular Hom space determined by the order of operations. For $\xi\in\mathbb A_E$ use two ways of taking the coefficient.

- If $\beta=\mathrm{true}$, first take the mixed coefficient with parameter $\xi k_X$ for the source splitting, then take the target zero term. The source mixed coefficient first translates by the Heisenberg matrix $\xi k_X k_A^\flat$, where $k_A^\flat$ reads the source $k_A$-coordinate, and then takes the source zero term.
- If $\beta=\mathrm{false}$, translate first by the Heisenberg matrix $\xi l_X l_A^\flat$ and then take the target and source zero terms in succession. Here $l_A^\flat$ reads the source $l_A$-coordinate.

Both constructions send data on $\operatorname{Hom}(W',V')$ to data on $\operatorname{Hom}(W,V)$. [Definition · The source mixed coefficient](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l266-spacesplittingsourceterm) · [Lean source · The two translations and the order of the zero terms](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=167#L162)

### L174 lineTerm_pairWeil_levi

Set $m=\dim W$ and $r=\dim V$. The source Levi acts on $k_A$ by $u$ and the target Levi on $k_X$ by $c^{-1}$. Set $x=cu$ and $\chi_{a,j}(d)=a(d/\bar d)\upsilon(d)^{-j}$. For $\beta=\mathrm{true}$, move the Heisenberg translation to the right of the Weil action. The target inverse multiplies its matrix on the left and the source action on the right, giving parameter $\xi cu=\xi x$. For $\beta=\mathrm{false}$, the two dual lines give $\bar c^{-1}$ and $\bar u^{-1}$, so the parameter becomes $\xi\bar x^{-1}$.

Apply the source and target parabolic formulas to the two zero terms. Use $\delta=0$ for $\beta=\mathrm{true}$ and $\delta=2$ for $\beta=\mathrm{false}$. If the source zero term is taken first, the target rank is $r+2$, otherwise it is $r$. The target zero term likewise uses source rank $m$ or $m+2$ at that step. By $\chi_{a\upsilon_{U(1)},j+2}=\chi_{a,j}$ the product of the zero-term scalars is

$$
\frac{|u|_{\mathbb A}^{(r+2-\delta)/2}}
{\chi_{a,r}(u)\chi_{a,m}(c)|c|_{\mathbb A}^{(m+\delta)/2}}.
$$

If $u=1$ or $r=m$, replace $\chi_{a,r}(u)$ by $\chi_{a,m}(u)$ and combine the norm factors as

$$
\frac{|u|_{\mathbb A}^{r+1}}{\chi_{a,m}(x)|x|_{\mathbb A}^{(m+\delta)/2}} .
$$

This scalar multiplies the remaining datum after the action of $\omega_{a,a}(g,h)$ on the residual space, with the parameter changed as above. [Mathematical proof · The source zero term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l304-spacesplittinghomsource_zeroterm_pairweil) · [Mathematical proof · The target zero term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l314-spacesplittinghomtarget_zeroterm_pairweil) · [Lean source · Comparing Levi actions for the two orders of taking coefficients](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=184#L171)

### L194 tsum_lineTerm

Assume the adelic frames of $A$ and $X$ have orthonormal columns at infinity and are integral at finite places. Set $H'=\operatorname{Hom}(W',V')$ and $H=\operatorname{Hom}(W,V)$. For every $f$, we compare the sums of the theta values of the two $\operatorname{lineTerm}$ constructions over $\xi\in E$ and exhibit adapted frames for each.

**Taking the common zero term.** In rational coordinates write

$$
k=k_A^*J_{W'},\qquad l=l_A^*J_{W'},\qquad m=J_W^{-1}\iota_A^*J_{W'}.
$$

These select the $l_A,k_A,W$ components of the source. The Gram identities of $A$ and $X$ give a splitting $D$ of $H'$ into a hyperbolic plane and $H$. Its two isotropic blocks and residual embedding are

$$
\begin{aligned}
K_D &= \bigl[k_X\otimes [J_W m;k]^{\mathsf T},\ 
             (\iota_X J_V^{-1})\otimes k^{\mathsf T}\bigr],\\
L_D &= \bigl[l_X\otimes [m;l]^{\mathsf T},\ 
              \iota_X\otimes l^{\mathsf T}\bigr],\\
I_D &= \bigl[k_X\otimes l^{\mathsf T},\ 
              l_X\otimes k^{\mathsf T},\ 
              \iota_X\otimes m^{\mathsf T}\bigr].
\end{aligned}
$$

The notation $[B;C]$ is vertical stacking. The Kronecker product decomposes the Hom Gram pairing into the target pairing and the inverse source form. The identities $k_A^*J_{W'}k_A=l_A^*J_{W'}l_A=0$ and orthogonality of both blocks to $\iota_A$ give zero same-side and off-block pairings. The pairings $l_A^*J_{W'}k_A=1$ and $\iota_A^*J_{W'}\iota_A=J_W$ give the required identity blocks and residual form. The first two components of $I_D$ form a hyperbolic plane, and the last block has form $J_V\otimes(J_W^{-1})^{\mathsf T}$. [Lean source · Constructing the common splitting and its three rational blocks](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=208#L202)

**Changing polarization on the remaining hyperbolic plane.** Let $S$ be the standard splitting separating that plane from $H$. Take $T_\beta=S$ or the splitting exchanging the two lines of $S$. Move the parameter translation past $Z_D$ and use successive zero terms and the criterion for equality of zero terms when residual embeddings agree and isotropic frames are orthogonal. This gives

$$
\operatorname{lineTerm}_\beta(\xi)f
=\operatorname{mixedTerm}_{T_\beta}(\operatorname{vec}(\xi I_1))(Z_D f).
$$

Both $T_\beta$ satisfy the theta summation formula for mixed terms. Identifying indices by $E\simeq E^{\mathrm{Unit}\times\mathrm{Unit}}$, the sum of each family equals $\Theta(Z_D f)$ on the intermediate space. This gives equality of the two sums. [Mathematical proof · Theta summation for mixed terms](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm) · [Successive zero terms and equality for the frames](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean#l44-spacesplittingzeroterm_comp "Starts at the first subsection for these definitions or lemmas") · [Lean source · Recovering the same theta value from both polarizations](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=211#L207)

**Composing the adapted frames.** Take $D_\beta=D\circ T_\beta$. Changing the basis of its isotropic parameters uses the block diagonal change of basis

$$
u=\operatorname{diag}\!\left(
 I\otimes\operatorname{diag}(\bar x_W,1)^{\mathsf T},
 B_{\mathrm{Hom}},1
\right),\qquad B_{\mathrm{Hom}}=\overline{x_V^{-1}}\otimes I.
$$

It writes the parameter of the composite splitting as $u^{-*}(0\oplus\operatorname{vec}(\xi I_1))$. Substitute $u$ in the $\operatorname{frameAt}$ formula at $g=1$. The main blocks are Kronecker columns of the source and target adelic frames, with residual columns $\iota_X\otimes(\iota_A^\flat)^{\mathsf T}$. The final hyperbolic pair is exchanged when $\beta$ changes. The two columns come from $k_X\otimes(k_A^\flat)^{\mathsf T}$ and $l_X\otimes(l_A^\flat)^{\mathsf T}$, in the order given by the frame identity. The Kronecker product of the two adapted frames is adapted. Selecting columns by the indicated injection and multiplying by the standard signature matrix preserves orthonormality at infinity and integrality at finite places. [Change of basis in Hom](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l159-adaptedhombasis) · [Lean source · The complete composite frame formula](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=201#L194) · [Lean source · Adaptedness of the frame and the zero-term formulas](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=227#L212)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=227#L194)
