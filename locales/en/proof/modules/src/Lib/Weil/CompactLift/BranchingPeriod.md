# Schur coefficients and branching periods for definite theta lifts

Schur polynomials record the archimedean weights of a definite dual pair. Taylor coefficients along these polynomials give a matrix kernel on algebraic automorphic forms. Averaging the matrix coefficients along a block inclusion over the compact archimedean group then gives the branching period as a class average on the finite-adelic side.

Haar translation invariance gives equivariance of the averaged matrix. The coefficient in the finite class average comes from the level index. [Intertwining averages on compact groups](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l63-exists_intertwining_mean) · [Quotient integration and level normalization](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l28-spaceintegral_eq_classintegral_of_islevel)

The determinant factor in the rectangular Schur substitution arises by extracting columns of full source height as a common factor. [Right multiplication formula for the rectangular Schur matrix](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l168-schur_mul_right)

When the ranks differ by one, two permutation kernels give an integral branching matrix that spans the space of unitary-equivariant branching maps. [The integral branching matrix and multiplicity one](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix)

## Weights, the finite Weil action, and the abstract kernel

### L20 IsLiftWeight

Let $n$ be the source rank and $m$ the target rank, with $n<m$. At each infinite place $\tau$ the diagram has no column with height strictly between $n$ and $m$. If $\kappa_\tau(h)$ counts the columns of height $h$, the source exponent must satisfy $e_\tau=e_{b,\tau}+\kappa_\tau(n)$. Its last summand is the determinant power from right multiplication of the rectangular Schur matrix. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=21#L18)

### L30 schurCoeffPoly

Let $Z_\tau$ be the matrix of indeterminates and $S_\kappa(Z)$ the rectangular Schur matrix. For a target coefficient row $A^{\mathsf T}$ and a source column $\xi$, define $P_{A,\xi}(Z)=A^{\mathsf T}S_\kappa(Z)\xi$. This is linear in each of $A$ and $\xi$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=30#L28)

### L34 Space.heisFinPart

The finite data space is stable under finite Heisenberg translations. Restriction to it gives a linear endomorphism. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=35#L32)

### L39 pairWeilFinite

Adjoin identity archimedean components to both finite-adelic group elements and apply the twisted dual-pair Weil operator. The resulting Hom-group element acts only at finite places, so it preserves the finite data space. The scalar twist also preserves it. Restriction preserves identity and composition, giving the finite representation. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=42#L37)

### L47 Kernel

An abstract kernel consists of a representation $\omega$ of the two finite-adelic groups on a data space $S$ and a linear matrix kernel $J:S\to\operatorname{Hom}(W_n,W_m)$. For rational points $\gamma,\delta$ in the two groups, require

$$
J(\omega(\gamma_f,\delta_f)\Phi)\,\rho_n(\gamma)\xi
=\rho_m(\delta)J(\Phi)\xi,
$$

where $\rho_n,\rho_m$ are the rational actions on the two weight spaces. Also require each data orbit function to have an open right stabilizer. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=52#L44)

### L57 Kernel.ω_ω

Since $\omega$ is a representation, applying $\omega(q)$ first and $\omega(p)$ second is the same as applying $\omega(pq)$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source#L57)

### L63 Kernel.integrand_mem_smoothInvariants

Fix $\Phi,\phi,h$ and consider $g\mapsto J(\omega(g,h)\Phi)\phi(g)$. Left multiplication by the source rational point $\gamma_f$ changes the value of the algebraic form to $\rho_n(\gamma)\phi(g)$. Apply the equivariance of L47 with target rational point the identity. The two changes cancel, giving rational left invariance.

For right translation, intersect the open subgroup fixing $\phi$ with the pullback of the open data stabilizer along $k\mapsto(k,1)$. The intersection is open and fixes the integrand, so the integrand has open right stabilizer. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=67#L60)

### L73 Kernel.lift

With source level $K$ normalized to have volume $1$, define

$$
\operatorname{Lift}(\Phi,\phi)(h)
=\int_{\Gamma_f\backslash G_f}J(\omega(g,h)\Phi)\phi(g)\,dg .
$$

Realize the integral by the finite double-coset class average. L63 gives the required smoothness and rational invariance. On the target side, the lift is invariant under an open right subgroup fixing $\Phi$. Upon left multiplication by a target rational point, kernel equivariance moves the target weight action outside the integral. This gives the transformation law of the target algebraic form. Linearity of integration in each variable gives a bilinear lift. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=79#L71) · [Definition of the double-coset class average](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l32-classintegral)

### L84 Kernel.lift_equivariant

Replace the datum by $\omega(a,b)\Phi$ and translate $\phi$ on the right by $a$. The source variable in both factors becomes $ga$ and the target variable becomes $hb$. Right invariance of the class average under $g\mapsto ga$ shows that the resulting target form is the right translate of the original lift by $b$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=85#L81)

## Realizing the matrix kernel using Schur coefficients

### L87 coe_map_conj_inv_eq_transpose

For a definite unitary matrix $u$, we have $u^{-1}=u^*=\overline{u}^{\mathsf T}$. Entrywise complex conjugation gives $\overline{u^{-1}}=u^{\mathsf T}$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=88#L87)

### L91 dotProduct_schurJet_mulVec

The $(i,j)$ entry of $J(F)$ is the jet of $F$ along $S_\kappa(Z)_{ij}$. To compute $A^{\mathsf T}J(F)\xi$, use linearity of the jet in the polynomial, first weighting the polynomials by $A_i\xi_j$ and summing. The sum is $P_{A,\xi}$, so the result is $\operatorname{jet}_{P_{A,\xi}}(F)$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=92#L90)

### L97 map_schurJet

A ring homomorphism $\varphi:R\to S$ commutes with taking a polynomial jet when it is applied to the coefficients of both the polynomial and the power series. The rank condition gives the base-change identity for the Schur matrix. Therefore applying $\varphi$ entrywise to $J(F)$ agrees with taking the Schur jet of the image of $F$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=99#L96)

### L102 eval_schurCoeffPoly

Evaluate the indeterminates in the symbolic matrices at the given family of matrices $Z$. Evaluation fixes the coefficients $A,\xi$ and sends the symbolic Schur matrix to $S_\kappa(Z)$ by base change. The result is $A^{\mathsf T}S_\kappa(Z)\xi$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=104#L101)

### L110 realPairWeil_schurCoeffPoly

For a definite dual pair, the real Weil operator replaces $Z_\tau$ by $y_\tau^{\mathsf T}Z_\tau(x_\tau^{-1})^{\mathsf T}$ and multiplies by $\prod_\tau\det(y_\tau)^{e_{a,\tau}}\det(x_\tau)^{-e_{b,\tau}}$. By L87, the left factor $y_\tau^{\mathsf T}$ is $\overline{y_\tau^{-1}}$ and the right factor $(x_\tau^{-1})^{\mathsf T}$ is $\bar x_\tau$. Extracting these square matrices from the Schur matrix gives

$$
S_\kappa(\bar y^{-1}Z\bar x)
=\left(\prod_\tau\det(\bar x_\tau)^{\kappa_\tau(n)}\right)
 S_\kappa(\bar y^{-1})S_\kappa(Z)S_\kappa(\bar x).
$$

Unitarity gives $\det(\bar x_\tau)=\det(x_\tau)^{-1}$. The additional determinant power on the right therefore combines with the source twist to give exponent $e_{b,\tau}+\kappa_\tau(n)=e_\tau$. The target twist combines with $S_\kappa(\bar y^{-1})$ to give the target conjugate Weyl action. Absorbing the left and right matrices into $A^{\mathsf T}$ and $\xi$ gives the new coefficients $A^{\mathsf T}\rho_m(y^{-1})$ and $\rho_n(x)\xi$, respectively. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=118#L107) · [Right multiplication formula for the rectangular Schur matrix](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l168-schur_mul_right)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=120#L110)

### L124 schurJet_jetSeries_eq_smul

The scaled Taylor series $T_c f$ multiplies coefficients of degree $r$ by $c^r$. Hence taking a jet along a polynomial amounts to using $T_1 f$ and multiplying the polynomial variables by $c$. The Schur scaling formula makes every entry acquire the common factor $c^L$, where $L=\sum_\tau\sum_{h<m}h\kappa_\tau(h)$. This gives $J(T_c f)=c^L J(T_1 f)$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=128#L120)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=130#L124)

### L133 thetaKernel

On the two standard definite spaces use the finite representation of L39 on the datum $\Phi$ and take the matrix kernel $J_c(\Phi)=J(T_c\Phi)$. Assume that the two automorphic characters have archimedean weights given by the corresponding target and source exponents. To verify rational equivariance as in L47, use L124 to reduce to the identity for $c=1$ and then multiply by the common factor $c^L$.

Take an arbitrary coefficient row $A^{\mathsf T}$ and source column $\xi$. By L91, $A^{\mathsf T}J_1(\Phi)\xi$ is the $\theta$ value of the combined archimedean polynomial vector $P_{A,\xi}$ and finite datum $\Phi$. Applying the Weil operators of two rational points leaves the combined $\theta$ value invariant. The finite part changes the datum to $\Phi'=\omega(\gamma_f,\delta_f)\Phi$. By L110 the archimedean part changes the coefficients to $A^{\mathsf T}\rho_m(\delta^{-1})$ and $\rho_n(\gamma)\xi$. Hence

$$
A^{\mathsf T}J_1(\Phi)\xi
=A^{\mathsf T}\rho_m(\delta^{-1})J_1(\Phi')\rho_n(\gamma)\xi.
$$

Since $A$ and $\xi$ are arbitrary, this gives the required matrix equivariance. There are open levels on the source and target sides whose product fixes the finite datum, so the datum has open right stabilizer. [Levels on both sides that fix a finite Weil datum](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FDatumLevel.lean#l12-exists_level_pairweil) · [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=141#L130)

## Compact averaging of the branching period

### L151 integral_algFormCoeff_blockEmb

Let $V$ be standard definite and let $j$ embed the smaller group and a one-dimensional unitary group block diagonally. Suppose $A$ spans the branching maps from the larger to the smaller weight space. Fix a smaller-rank vector $c$ and a larger-rank linear functional $t$. Write the factor to be integrated as $\Phi(x,h)=L_h(\rho_0(x)c)$, where $x$ is the smaller archimedean group element and $h$ is its finite component. Let $v_h$ be the value of the algebraic form $\psi$ at the finite block embedding $j((1,h),(1,u))_f$.

The larger matrix coefficient at that point has archimedean part $t(\rho(j(x,1)^{-1})v_h)$. Let $M$ be the matrix of rank at most one given by $v\mapsto t(v)c$. For fixed $h$, the product of the two coefficients equals

$$
L_h\bigl(\rho_0(x)\,M\,\rho(j(x,1))^{-1}v_h\bigr).
$$

Averaging over the compact archimedean group gives a matrix $B$ satisfying $B\rho(j(x,1))=\rho_0(x)B$. Entrywise conjugation is a bijection on the unitary group. It thus expresses the intertwining property for the conjugate Weyl actions as the branching property for the original Weyl actions. The spanning hypothesis on $A$ gives $B=C A$, where $C$ depends on the fixed coefficient data and the average. The archimedean average is therefore $C L_h(A v_h)$. [Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=163#L148) · [Compact averaging produces an intertwiner](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l63-exists_intertwining_mean)

To decompose the integral into archimedean and finite parts, first check automorphy of the whole integrand. The pullback of the larger matrix coefficient along $j$ is continuous. The rational block embedding preserves rational left invariance. The inverse image of the open finite right stabilizer under the finite block inclusion is open. Multiplication by the automorphic $\Phi$ preserves these properties. The standard integral level $K_f$ has volume $1$. When the finite class average is taken with $\operatorname{vol}(K)=1$, the coefficient becomes $[K_f:K]^{-1}$. Substituting the archimedean average gives the original period as

$$
\frac{C}{[K_f:K]}\,
\operatorname{classIntegral}_{\Gamma_f,K}\bigl(h\mapsto L_h(A v_h)\bigr).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=172#L164) · [Quotient integral and class average for a standard space](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l28-spaceintegral_eq_classintegral_of_islevel)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=172#L151)
