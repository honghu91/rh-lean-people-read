# Rational invariance and the mixed model for unitary dual pairs

Write $X_V$ for the adelic frame of a space $V$, $J_V$ for its rational Hermitian matrix, and $\varepsilon_V=X_V^*J_VX_V$ for the standard form. The vectorization of a matrix $Y$ is denoted by $\operatorname{vec}(Y)$. [The Gram matrix and frame of the Hom space](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l272-spacehom)

The mixed inner product determines the modulus of the zero-term factor for parabolic elements, and a vacuum matrix coefficient determines its phase. Integrating the zero term for the opposite splitting also uses the integrability of mixed coefficients. [Mathematical proof · Modulus and phase of the Levi zero term](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l70-spacesplittingzeroterm_omega_levi) · [Mathematical proof · Integrability of mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean#l20-spacesplittingintegrable_mixedterm)

The expansion of theta in rational mixed coefficients follows from Fourier inversion along the hyperbolic frame. [Mathematical proof · Identifying the mixed coefficients and applying Fourier inversion](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm)

The theta functional used in the expansion is constructed by summing over rational displacements and normalizing with the vacuum mean. On a standard space the phase can be chosen so that the theta value of the product vacuum is the product of the theta values of its line factors. [Mathematical proof · Constructing the normalized theta functional](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l253-spaceexists_isthetafunctional) · [Mathematical proof · Fixing the theta phase on the standard space](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l66-exists_isthetafunctional_signedspace)

### L34 Space.theta_omega_ratEmbed_of_mul_k

Let $V$ be split with dual totally isotropic frames $(l,k)$. Suppose a rational isometry $\gamma$ satisfies $\gamma k=ka$ with $a\in\operatorname{GL}_p(E)$. Expand the theta value of $\omega(\gamma)f$ in rational mixed coefficients for the transformed splitting $(\gamma l,\gamma k)$. Its zero-term subspace is the original column span of $k$, so the original zero-term operator applies to each coefficient. Heisenberg covariance rewrites $\rho(\gamma l x)\omega(\gamma)$ as $\omega(\gamma)\rho(lx)$.

For the zero term along $k$ after $\omega(\gamma)$, the parabolic formula leaves the scalar $\chi_{\mathbb A}(\det a)^{-1}$. Since $\det a$ is a nonzero field element embedded diagonally into the idèles, the splitting character on it and its adelic absolute value are both $1$. The coefficients therefore agree term by term with those of the original expansion of $f$, and the two sums coincide. [The parabolic zero-term formula](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l100-spacesplittingzeroterm_omega) · [The theta expansion in mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm) · [Lean source · Comparing the terms for the two splittings](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=42#L34)

### L46 Space.theta_omega_ratEmbed

Let $\gamma$ be a rational isometry of $V$. Use the doubled space $W=V\oplus V^-$ with form $\operatorname{diag}(J_V,-J_V)$, and write $\gamma_0=1,\gamma_1=\gamma$. Choose a rational norm-one scalar $z$ outside the finite spectra of $\gamma_i^*$, using the infinitude of the norm-one group. Set $M_i=(zI-\gamma_i^*)J_V$ and define two pairs of frames by

$$
l_i=\begin{pmatrix}\gamma_i\\I\end{pmatrix},
\qquad
k_i=-\begin{pmatrix}I\\zI\end{pmatrix}M_i^{-1}.
$$

Both frames in each pair are totally isotropic, and $l_i^*J_W k_i=(zI-\gamma_i^*)J_VM_i^{-1}=I$, so each pair gives a complete splitting. The two $k_i$ frames span the same subspace. Witt extension gives a rational isometry $u$ taking pair $1$ to pair $0$. Thus $u$ preserves the span of $k_1$, and $u(\gamma,1)$ preserves the span of $l_0$. Applying the preceding case to these two isometries gives invariance of $\theta_W$ under $\omega_W(\gamma,1)$. [Lean source · Two hyperbolic splittings and cancellation of the parabolic actions](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=62#L46)

Fix an arbitrary datum $y$ on $V^-$ and consider $f\mapsto\theta_W(f\boxtimes y)$. Compatibility of the data product with rational Heisenberg translations makes this a continuous rationally invariant functional. By uniqueness of theta it equals $c_y\theta_V$. The invariance on the doubled space gives $c_y\theta_V(\omega_V(\gamma)f)=c_y\theta_V(f)$. Some $c_y$ is nonzero. Indeed, if all were zero, take $y$ to be any Heisenberg translate of the negative-space vacuum and take the first factor to be any translate of its own vacuum. Compatibility of translations with the product would force every coordinate evaluation of the product vacuum to vanish. The evaluations separate data, and the product of the vacua is the nonzero doubled vacuum. Dividing by a choice of $c_y\ne0$ therefore yields $\theta_V(\omega_V(\gamma)f)=\theta_V(f)$. [Heisenberg translations and the data product](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean#l85-spacerho_boxprod "Starts at the first subsection for these definitions or lemmas") · [Lean source · Descending invariance from the doubled space by theta uniqueness](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=67#L58)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=67#L46)

### L69 Space.hom_point_inv_mul_kronecker

The inverse adelic frame for $\operatorname{Hom}(V',T)$ is $X_T^{-1}\otimes X_{V'}^{\mathsf T}$. Embed $A\otimes B^{\mathsf T}$ entrywise into the adèles and multiply using the Kronecker product rule to obtain $(X_T^{-1}A)\otimes(BX_{V'})^{\mathsf T}$. [Lean source · The inverse frame of the Hom space](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=71#L69)

### L73 Space.instInvertibleMatrixJ

Nondegeneracy of the space makes $J_V$ a unit in the matrix ring. Its inverse as a unit supplies the invertibility instance for $J_V$. [Lean source · Matrix invertibility from the unit structure](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L73)

### L75 vecToMat_matToVec

Vectorization places the $(i,j)$ entry of a matrix at coordinate pair $(i,j)$. Reading the entries back at the same coordinates recovers the original matrix. [Lean source · The two coordinate readings](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L75)

### L77 matToVec_vecToMat

Conversely, converting a vector to a matrix and vectorizing it reads the same original value at every coordinate pair, so the vector is recovered. [Lean source · The reverse composition is the identity](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L77)

### L79 matToVec_add

Matrix addition and vector addition are coordinatewise, so $\operatorname{vec}(A+B)=\operatorname{vec}(A)+\operatorname{vec}(B)$. [Lean source · Coordinatewise addition](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L79)

### L81 matToVec_zero

Each entry of the zero matrix is zero. Vectorization gives the zero vector. [Lean source · The coordinates of the zero matrix](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L81)

### L85 matToVec_smul

Scalar multiplication commutes with reindexing the coordinates, so $\operatorname{vec}(cA)=c\operatorname{vec}(A)$. [Lean source · Coordinatewise scalar multiplication](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=86#L85)

### L88 star_dot_matToVec

For $A,B$ the Hermitian dot product of the vectorizations is $\sum_{i,j}\overline{A_{ij}}B_{ij}$. The sum over the entries of each column gives $(A^*B)_{jj}$, and summing over columns gives $\operatorname{tr}(A^*B)$. [Lean source · Rewriting the sum over pairs of indices](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=89#L88)

### L91 kronecker_mulVec_eq_matToVec

If $x=\operatorname{vec}(Y)$, the $(i,j)$ coordinate of $(A\otimes B^{\mathsf T})x$ is $\sum_{k,\ell}A_{ik}Y_{k\ell}B_{\ell j}$, the corresponding entry of $AYB$. Thus the resulting vector is $\operatorname{vec}(AYB)$. [Lean source · The vectorized Kronecker multiplication rule](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=93#L91)

### L100 G.mat_onHom

For $(g,h)$ the matrix acting on the Hom space is $h\otimes(g^{-1})^{\mathsf T}$. [Lean source · The homomorphism into the Hom unitary group](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L100)

### L104 G.onHom_mulVec

Applying the vectorization identity to the preceding matrix gives the action on $Y$ as $Y\mapsto hYg^{-1}$. [Lean source · Left and right matrix multiplication](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=104#L102)

### L106 G.continuous_onHom

Inversion on the matrix group, transpose, and Kronecker product are continuous. Thus $(g,h)\mapsto h\otimes(g^{-1})^{\mathsf T}$ is continuous, also as a map into the Hom unitary group with its subspace topology. [Lean source · Continuity in matrix coordinates](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=107#L106)

### L109 G.onHom_eq

The adelic action on the Hom space is assembled place by place. The archimedean action uses the two local real group factors at each place. The finite part uses the Kronecker action of the two finite adelic unitary matrices. [Lean source · The archimedean and finite components](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=110#L109)

### L112 G.onHom_snd

On the finite component the matrix of the same action is $h_f\otimes(g_f^{-1})^{\mathsf T}$. [Lean source · The finite component of the Hom action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L112)

### L114 G.coe_det

The group determinant takes values in the norm-one idèles. Its underlying adelic value is the usual matrix determinant $\det(g)$. [Lean source · The underlying matrix determinant](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L114)

### L116 G.onHom_fin

If all infinite components of $g,h$ are the identity, their Hom action has identity matrices at every infinite place and acts only in the finite components. [Lean source · Identity matrices at the infinite places](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=117#L116)

### L119 G.det_snd

Projection to the finite adèles is a ring homomorphism, so it commutes with determinants. The finite component of the adelic determinant is the determinant of the finite matrix. [Lean source · Commutation of finite projection with the determinant](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L119)

### L121 G.continuous_det

The underlying matrix is continuous in the group element and its determinant is a polynomial in its entries. The values land in the norm-one subgroup, so the determinant is continuous for the subspace topology there. [Lean source · Continuity with values in the norm-one subgroup](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=122#L121)

### L124 G.det_onHom

Let $g$ have size $r$ and $h$ have size $s$. The determinant formula for Kronecker products gives

$$
\det(h\otimes(g^{-1})^{\mathsf T})=(\det h)^r(\det g)^{-s}.
$$

Transpose leaves the determinant unchanged and inversion takes its reciprocal. [Lean source · The determinant of a Kronecker product](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=125#L124)

### L127 det_fst

Evaluation at an infinite place commutes with the determinant. The archimedean component of the adelic determinant is therefore the family of local matrix determinants. [Lean source · Determinants under the infinite-place evaluations](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L127)

### L129 det_atPlace

Take the finite projection of the adelic determinant and evaluate at $w$. Both maps are ring homomorphisms, so the result is the determinant of $g_w$. [Lean source · Finite projection followed by evaluation at a place](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=130#L129)

### L146 Space.vecAtPoint_hom

Embed the entries of the rational matrix $Y$ into the adèles. The inverse frame of the Hom space acts by $(X_T^{-1}\otimes X_S^{\mathsf T})\operatorname{vec}(Y)$, which the Kronecker identity identifies with $\operatorname{vec}(X_T^{-1}YX_S)$. These are the coordinates of the rational map in the two adelic frames. [Lean source · Changing coordinates on the two factors via the Kronecker identity](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=147#L144)

### L149 G.onHom_mem_Gamma

Suppose $g,h$ are the adelic images of rational isometries $\gamma,\delta$. In rational coordinates, $Y\mapsto\delta Y\gamma^{-1}$ is a rational linear operator preserving the Hermitian form on the Hom space. In the adelic Hom frame it becomes $Y\mapsto hYg^{-1}$, so the resulting element belongs to the rational subgroup of the Hom unitary group. [Lean source · The paired action as the adelic image of a rational isometry](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=151#L149)

### L153 pairChar_apply

Evaluate $a$ at the determinant of $h$ and multiply it by the reciprocal of $b$ evaluated at the determinant of $g$. The product is $\operatorname{pairChar}_{a,b}(g,h)$. [Lean source · The product of the determinant characters](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L153)

### L155 AutChar.apply_det_ratEmbed

Under rational embedding the change of frame acts by conjugation and preserves the determinant. The determinant remains the diagonal image of a rational norm-one scalar. The automorphic character is trivial on this rational subgroup and takes value $1$. [Lean source · The rational determinant after adelic embedding](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=156#L155)

### L162 pairWeil_apply

The dual-pair Weil action is the Weil action on the Hom space multiplied by the determinant character. Explicitly it is $\omega_{a,b}(g,h)f=a(\det h)b(\det g)^{-1}\omega_{\operatorname{Hom}}(\operatorname{onHom}(g,h))f$. [Lean source · The dual-pair Weil action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=163#L162)

### L165 continuous_pairWeil

The map into the Hom unitary group, the determinant characters, and the Weil action are continuous. The product formula and continuity of scalar multiplication give joint continuity in the group element and the datum. [Lean source · Continuity of each factor in the action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=166#L165)

### L168 dataInner_pairWeil

The underlying Weil action preserves the data inner product. The pair character has modulus $1$, so multiplying both entries by it contributes a scalar times its conjugate, equal to $1$. Thus the inner product is preserved. [Lean source · Cancelling the character against its conjugate](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=169#L168)

### L173 pairWeil_of_mem_Gamma

Take rational $g,h$. The determinant characters have value $1$ on the rational determinants. Evaluate the datum at a coordinate by first translating it by the Heisenberg action and then applying theta. Moving that translation past the Weil action introduces the inverse Hom action, replacing $Y$ by $h^{-1}Yg$. The remaining Weil action is by a rational element and drops out by rational invariance of theta. [Mathematical proof · Rational invariance of theta](#l46-spacetheta_omega_ratembed) · [Lean source · Moving the coordinate translation across the rational action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=177#L171)

### L179 pairTheta_mul

The representation satisfies $\omega(pq)=\omega(p)\omega(q)$. Applying theta shows that the kernel for $f$ evaluated at $pq$ is the kernel for $\omega(q)f$ evaluated at $p$. [Lean source · Applying theta to the representation law](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=180#L179)

### L184 continuous_pairTheta

The Weil action is jointly continuous in the group element and the datum, and theta is continuous linear. Their composition gives joint continuity of the kernel. [Lean source · Composing the Weil action with theta](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=184#L182)

### L193 Space.dualFrame

For $T$ the dual frame is defined by $X_T^{-*}\varepsilon_T$. Since $\varepsilon_T^2=1$ its inverse is $\varepsilon_T X_T^*$, as direct multiplication in either order gives the identity. [Lean source · The dual frame and its inverse](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=194#L191)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=196#L193)

### L202 Space.varrho_pairWeil

Heisenberg covariance moves $\varrho(x)$ from the left of the Weil operator to its right, acting on the parameter by the inverse group element. For $(g,h)$ the inverse matrix action is $Y\mapsto h^{-1}Yg$. The determinant character is scalar and commutes with the Heisenberg operator, giving

$$
\varrho(\operatorname{vec}Y)\omega(g,h)
=\omega(g,h)\varrho(\operatorname{vec}(h^{-1}Yg)).
$$

[Lean source · The inverse Hom action on the Heisenberg parameter](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=204#L202)

### L210 Space.Splitting.homSource

Let the splitting of $V$ have frames $(k,l,\iota)$ and residual space $V_0$. On $\operatorname{Hom}(V,T)$ take the frames

$$
k_H=J_T^{-1}\otimes(k^*J_V)^{\mathsf T},\quad
l_H=1\otimes(l^*J_V)^{\mathsf T},\quad
\iota_H=1\otimes(J_{V_0}^{-1}\iota^*J_V)^{\mathsf T}.
$$

Here $k_H$ spans the subspace of maps vanishing on $k^\perp$. Compute their Gram blocks for $J_T\otimes J_V^{-\mathsf T}$. Kronecker multiplication factors each identity into two matrix identities. The original relations $k^*J_V k=l^*J_V l=0$ and $l^*J_Vk=1$, and orthogonality to the residual space, give the required blocks. Multiplying $\dim V=\dim V_0+2p$ by $\dim T$ gives the dimension condition. [Lean source · The three Kronecker frames induced by the source splitting](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=212#L208)

### L216 Space.Splitting.homTarget

On $\operatorname{Hom}(T,V)$ use $k_H=k\otimes J_T^{\mathsf T}$, $l_H=l\otimes1$, and $\iota_H=\iota\otimes1$. For the Gram matrix with respect to $J_V\otimes J_T^{-\mathsf T}$, the $V$ factor gives total isotropy and residual orthogonality. The factors $J_T^{\mathsf T}$ and $J_T^{-\mathsf T}$ cancel in the cross pairing and give the identity. The residual Gram matrix is $J_{V_0}\otimes J_T^{-\mathsf T}$, the form of $\operatorname{Hom}(T,V_0)$. [Lean source · The frames induced by the target splitting](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=217#L214)

### L221 Space.Splitting.symm_homSource_zeroTerm_eq_integral

Let $\widetilde D$ be the splitting induced by $D$ on the Hom space, with mixed coefficients $f[x]$. The zero term for the splitting induced by $D^{\rm symm}$ is the quotient mean along $l$ of $\widetilde D$, since the corresponding frames span the same direction and have the same residual embedding. Fix a residual coordinate $y$ and apply the theta expansion in mixed coefficients to $\varrho(\iota y+lx)f$. This yields

$$
f(\iota y+lx)=\sum_{\xi\in E^{p\dim T}} f[x+\xi](y).
$$

The left side is continuous and periodic along $l$. The right side converges pointwise and periodizes the integrable vector-valued mixed coefficient. The additive adelic quotient has volume $1$, so its quotient mean unfolds to the integral $\int f[x](y)\,dx$ over the whole adelic space. Coordinate evaluation commutes with the vector-valued integral. Thus the opposite zero-term operator gives $\int f[x]\,dx$. [Integrability of the mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean#l20-spacesplittingintegrable_mixedterm) · [Mathematical proof · Quotient mean of a periodized sum](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l111-quotmean_tsum_eq_integral) · [Lean source · Using the theta expansion to unfold the mean](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=226#L219)

### L233 Space.Splitting.zeroTerm_homSource_congr

If the $k$ frames of two source splittings are orthogonal and their residual embeddings agree, then the induced Hom frames satisfy the corresponding conditions. In the Hom Gram computation the cross block vanishes by the source identity $k'^*J_V k=0$, and both residual factors come from the same embedding. The zero-term comparison under a change of splitting gives equality of the operators. [Lean source · Changing the splitting for the Hom zero term](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=235#L233)

### L237 Space.Splitting.zeroTerm_homSource_comp

The zero-term direction of the composite source splitting is spanned by $k$ from the first splitting together with the residual image of $k'$ from the second. On the Hom space this is also the direction obtained by inducing each splitting and then composing, with the same residual embedding. Compare the two zero terms by change of splitting, then use composition of quotient means. This gives the first zero term followed by the second. [Lean source · Comparing the composite frames and composing the zero terms](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=239#L237)

### L245 Space.Splitting.homSource_kAdelic

Multiply $k_H$ by the inverse adelic frame of the Hom space. The $T$ factor is $X_T^{-1}J_T^{-1}=\varepsilon_T X_T^*$, the inverse dual frame. The source factor is $(k^*J_VX_V)^{\mathsf T}$, the transpose of the projection onto the $l$ coordinate. [Lean source · Changing to the standard frame and identifying the dual factor](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L245)

### L247 Space.Splitting.homSource_lAdelic

Apply the same inverse Hom frame to $l_H$. The $T$ factor is $X_T^{-1}$ and the source factor is $(l^*J_VX_V)^{\mathsf T}$, the transpose of the projection onto the $k$ coordinate. [Lean source · The adelic frame in the opposite direction](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L247)

### L249 Space.Splitting.homSource_iAdelic

For the residual embedding use the inverse frame of the Hom space and the frame of the residual Hom space. The $T$ frame factors cancel. The source factor is the transpose of the projection to residual coordinates, giving $1\otimes(i^{\flat})^{\mathsf T}$. [Lean source · Cancelling the two $T$ frames](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L249)

### L251 Space.Splitting.homTarget_kAdelic

In the target splitting of the Hom space, after multiplication by the inverse adelic frame, the first factor is $k$ in the adelic frame of $V$. The second is $(J_TX_T)^{\mathsf T}$, and $J_TX_T=X_T^{-*}\varepsilon_T$ identifies it as the transpose of the dual frame. [Lean source · The two factors of the induced target frame](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L251)

### L253 Space.Splitting.homTarget_iAdelic

The source factor $T$ cancels between the inverse Hom frame and the residual Hom frame. This leaves the embedding of $V_0$ in $V$ in standard coordinates, tensored with the identity. [Lean source · The Kronecker form of the induced residual embedding](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L253)

### L266 Space.Splitting.sourceTerm

In standard coordinates for the source splitting, the mixed coefficient at $x$ is obtained by the Heisenberg translation by $x k^\flat$ followed by the zero term along $k_H$. The projection $k^\flat$ extracts the $k$ component, so $x k^\flat$ sends the frame $k$ to $x$ and vanishes on $l$ and the residual space. Denote this composite continuous linear operator by $f\mapsto f[x]$. [Lean source · The map $xk^\flat$ defining the mixed coefficient](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=266#L264)

### L274 Space.Splitting.sourceTerm_eq_mixedTerm

The adelic frame $l_H$ of the Hom splitting is $X_T^{-1}\otimes (k^\flat)^{\mathsf T}$. Vectorize $x$ and act by this frame. The Kronecker formula gives $\operatorname{vec}(X_T^{-1}xk^\flat)$. Thus the mixed-model coefficient at $\operatorname{vec}(x)$ is the coefficient for the source splitting at $X_T^{-1}x$. [Lean source · Matching the parameters in the two descriptions](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=275#L271)

### L280 Space.Splitting.hasSum_theta_sourceTerm

The mixed-model theta expansion is indexed by rational vectors. The bijection with rational matrices replaces these indices by rational matrices $x$, and the preceding identity writes each term as $\theta(f[X_T^{-1}x])$. Reindexing preserves the sum, so this family sums to $\theta(f)$. [The theta expansion in mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm) · [Lean source · Reindexing the rational vectors as rational matrices](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=282#L277)

### L284 Space.Splitting.sourceTerm_varrho

Let $y$ be the matrix of the Heisenberg displacement. Its three components in the Hom mixed model are $yk$, $yl$, and $y\iota$, using standard adelic coordinates for the source frames. The mixed-model law adds $yk$ to the parameter, uses $y\iota$ for the residual translation, and pairs $yl$ with the mixed coordinate to obtain the character. Hence

$$
(\varrho(\operatorname{vec}y)f)[x]
=
\psi\!\left(\frac{j}{2}\operatorname{tr}\big((yl)^*\varepsilon_T(2x+yk)\big)\right)
\varrho(\operatorname{vec}(y\iota))\, f[x+yk].
$$

[The Heisenberg law in the mixed model](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l577-spacesplittingismixedlaw_mixedterm) · [Lean source · Substitution of the three source coordinates and the standard form](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=288#L284)

### L290 Space.Splitting.chiAdelic_unitary

A norm-one adelic unit $u$ satisfies $u\bar u=1$, so its idèle norm is $1$. The norm factor in $\chi_{\mathbb A}(u)=\upsilon(u)|u|_{\mathbb A}^{-1/2}$ is therefore trivial, leaving the restriction of $\upsilon$ to the unitary group, namely $\upsilon_{U(1)}(u)$. [Lean source · Cancellation of the norm factor](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=291#L290)

### L296 Space.Splitting.det_eq_divStar_mul

Suppose $gk=km$ and let $g_0$ be the residual coordinate block of $g$. Because $g$ preserves the form, it preserves $k^\perp$ and acts by $m^{-*}$ on the quotient dual to $k$. In coordinates adapted to the filtration $k\subset k^\perp\subset V$, the matrix of $g$ is block triangular with diagonal blocks $m,g_0,m^{-*}$. Multiplying their determinants gives

$$
\det g=\frac{\det m}{\overline{\det m}}\det g_0 .
$$

[Lean source · Computing the determinant in the splitting coordinates](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=299#L295)

### L304 Space.Splitting.homSource_zeroTerm_pairWeil

Suppose $gk=km$, with residual action $g_0$, and put $r=\dim T$. On $\operatorname{Hom}(V,T)$ the action of $(g,h)$ along $k_H$ is left multiplication by $h$ and right multiplication by $m^*$, using the frame identity $k^*J_Vg^{-1}=m^*k^*J_V$. Its determinant is $(\det h)^p\overline{\det m}^{\,r}$. The residual pair action is $(g_0,h)$, and the underlying Weil zero-term formula contributes the $\chi_{\mathbb A}^{-1}$ factor of that determinant. Define $\chi_T(t)=b(t/\bar t)\upsilon(t)^{-r}$. In the ratio of the pair characters for the original and residual spaces, $\upsilon(\det h)^p$ cancels the contribution from $h$, whose determinant has unit idèle norm. Using $\det g/\det g_0=\det m/\overline{\det m}$ and the fact that conjugation inverts the splitting character gives the remaining character $\chi_T(\det m)^{-1}$. Writing $Z$ for the zero term along $k_H$ gives

$$
Z\,\omega_{a\upsilon_{U(1)}^p,b}(g,h)f
=\chi_T(\det m)^{-1}|\det m|_{\mathbb A}^{r/2}
\omega_{a,b}(g_0,h)\,Zf.
$$

[The parabolic zero-term formula for the Weil action](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l100-spacesplittingzeroterm_omega) · [Lean source · Substituting the source determinant and simplifying the characters](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=310#L301)

### L314 Space.Splitting.homTarget_zeroTerm_pairWeil

On $\operatorname{Hom}(T,V)$ the action of $(h,g)$ on the induced frame $k_H$ is left multiplication by $m$ and right multiplication by $h^{-1}$ in dual-frame coordinates. The determinant is $(\det m)^r(\det h^{-1})^p$. The Weil zero-term formula supplies its $\chi_{\mathbb A}^{-1}$ factor, and the residual action is $(h,g_0)$. The ratio of the pair characters is $a(\det g/\det g_0)\upsilon(\det h)^{-p}$, again cancelling the contribution of $h$. With $\chi_T(t)=a(t/\bar t)\upsilon(t)^{-r}$ this gives

$$
Z\,\omega_{a,b\upsilon_{U(1)}^p}(h,g)f
=\chi_T(\det m)|\det m|_{\mathbb A}^{r/2}
\omega_{a,b}(h,g_0)\,Zf.
$$

[Lean source · The induced target determinant and the remaining character](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=319#L312)

### L325 Space.Splitting.sourceTerm_levi

Let $g$ be the Levi element associated with $(m,g_0)$. For the mixed coefficient, translate by $xk^\flat$ and then take the zero term. Move the translation to the right of the Weil action to change its parameter to $h^{-1}(xk^\flat)g$. The Levi element preserves each block, so this map acts only on $k$, where its value is $h^{-1}xm$. Apply the source parabolic formula for the zero term to obtain

$$
(\omega_{a\upsilon_{U(1)}^p,b}(g,h)f)[x]
=\chi_T(\det m)^{-1}|\det m|_{\mathbb A}^{r/2}\,
\omega_{a,b}(g_0,h) f[h^{-1}xm].
$$

[Mathematical proof · The source parabolic zero-term formula](#l304-spacesplittinghomsource_zeroterm_pairweil) · [Lean source · Substitution of the transformed mixed parameter](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=328#L323)

### L332 Space.Splitting.sourceTerm_radicalElt

Let $u=u(c,z)$ be the unipotent element. In the definition of $f[x]$ move the translation by $xk^\flat$ to the right of $\omega(u,1)$, which changes the parameter to $y=xk^\flat u$. The unipotent element acts as the identity on $k$ and on the residual block, so the source zero-term formula contributes no determinant factor. The unipotent coordinate identities give

$$
yk=x,\qquad y\iota=xc^*\varepsilon_{V_0},\qquad
yl=-x\left(j^{-1}\frac{z+z^*}{2}+\frac12 c^*\varepsilon_{V_0}c\right).
$$

Apply the mixed Heisenberg formula at parameter zero. The component $yk$ produces coefficient $f[x]$, and $y\iota$ supplies the residual translation. The trace of the product of two Hermitian matrices is fixed by conjugation, and $j$ is skew under conjugation. Thus $j\,\operatorname{tr}(c^*\varepsilon_{V_0}c\,x^*\varepsilon_Tx)$ is skew under conjugation and contributes character $1$ by the half-trace formula. The same formula allows us to replace $(z+z^*)/2$ by $z$, since the change in the trace is skew under conjugation. We obtain

$$
(\omega_{a,b}(u,1)f)[x]
=\psi\!\left(\tfrac12\operatorname{tr}(z x^*\varepsilon_Tx)\right)
\varrho\!\left(\operatorname{vec}(xc^*\varepsilon_{V_0})\right)f[x] .
$$

[Mathematical proof · Heisenberg action in mixed coordinates](#l284-spacesplittingsourceterm_varrho) · [Mathematical proof · The half-trace identity for the additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [Lean source · Removing the trace terms skew under conjugation](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=339#L330)
