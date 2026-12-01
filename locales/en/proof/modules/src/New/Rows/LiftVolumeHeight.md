# Inverse volume ratios for a single theta lift

Fix a lift step $j$. Write $u$ for the lift and $g$ for the linear map producing the comparison forms. Put $L=\operatorname{im}u$, let $\pi_L$ be the orthogonal projection, and put $\kappa=\mathrm{smallHookNumber}(j)>0$. The compressed Gram operator is $T=\kappa\pi_L gg^*|_L$. [Normalization factor](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l17-smallhooknumber) · [Definition of the compressed Gram operator](#l26-datacompressedgramop)

## Adjoints and determinants

### L26 Data.compressedGramOp

For a subspace $L$ of the ambient space, send $z\in L$ to $g^*z$, then apply $g$ and project orthogonally onto $L$. Finally multiply by $\kappa$. This gives $T=\kappa\pi_L gg^*|_L$. [Lean source · Definition](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=27#L24)

### L31 Data.adjoint_comp_eq_conj_smul

Suppose $u^*g=\gamma A$. Taking adjoints reverses the order of composition and conjugates the scalar. Thus $g^*u=\bar\gamma A^*$. [Lean source · Take adjoints and conjugate the scalar](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=32#L29)

### L35 Data.det_compressedGramOp

Write $\lambda(u)=\det(u^*u)$ for the squared volume. In this identity $\kappa\in\mathbb C$ is arbitrary. Put $C=g^*|_L$. Then $C^*=\pi_L g$, so $T=\kappa C^*C$. If $u$ has a nonzero kernel, both $u$ and $g^*u$ have squared volume zero. If $u$ is injective, view it as an isomorphism $u_L$ onto $L$. We have

$$
(g^*u)^*(g^*u)=u_L^* C^*C u_L .
$$

Taking determinants and using $\det(u_L^*u_L)=\lambda(u)$ gives

$$
\lambda(u)\det T=\kappa^{\dim L}\lambda(g^*u).
$$

[Lean source · The adjoint formula for compression and multiplicativity of volume](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=37#L34)

## Bounds at finite and infinite places

### L47 Data.norm_det_compressedGramOp_padic_le

**Proposition.** Fix a $p$-adic embedding $\iota$. Assume $g^*|_L$ is injective and all vectors in $gg^*(L)$ satisfy the testing condition. For each embedding above $p$, assume that integrality of the conjugate of a table at the conjugate embedding implies integrality of the value of $g$ on the original table at that embedding. If $L$ also satisfies $\operatorname{DenominatorLe}(\beta)$, then $|\iota(\det T)|_p\le e^{\dim L\cdot r\beta}$, where $r$ is the rank parameter for the rows.

**Detect the table coordinates.** At each finite double coset representative choose the integral coordinate change $\delta$ at the finite places. Use columns of the integral Fock pairing matrix, $\delta^{-1}$, and complex conjugation to construct tables $f_a$. The identity for the product of the Weyl Gram matrix and the Fock pairing matrix gives $\langle f_a,\zeta\rangle$ as $\kappa$ times the conjugate of a coordinate of the conjugate table of $\zeta$ in the chosen local coordinates. These inner products therefore detect every coordinate. The corresponding conjugate tables of $f_a$ are integral at all embeddings above $p$. [Lean source · Choose local coordinates and compute the inner products](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=59#L51) · [Lean source · Integrality of the integral pairing matrix](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=69#L66)

**Use an Auerbach basis to control the coordinates and denominators.** For $z\in L$ put $\ell_a(z)=\langle f_a,g^*z\rangle$. These functionals have zero common kernel because they detect all coordinates and $g^*|_L$ is injective. The Auerbach lemma gives a basis $z_i$ of $L$ and indices $a_i$ such that the $\ell_{a_i}$ are its coordinate functionals and $|\iota(\ell_a(z_i))|_p\le1$ for every $a,i$. The coordinate formula then makes the conjugate table of $\kappa g^*z_i$ integral at the conjugate embedding. Consequently $g f_{a_i}$ is integral at every embedding above $p$, and $gg^*(\kappa z_i)$ is integral at $\iota$ and satisfies the testing condition. [Proof of the Auerbach basis lemma](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l19-exists_auerbach) · [Lean source · Separation, basis choice, and the testing condition](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=70#L60)

The entries of the matrix of $T$ in this basis are

$$
\ell_{a_i}(Tz_j)=\langle g f_{a_i},\pi_L gg^*(\kappa z_j)\rangle.
$$

Apply the denominator condition to the two families in the pairing. It gives the determinant bound $e^{\dim L\cdot r\beta}$ at $\iota$. [Definition of the denominator condition](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l50-denominatorle) · [Lean source · Apply the denominator condition to this matrix](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=70#L64)

[Lean source](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=70#L47)

### L76 Data.norm_det_compressedGramOp_arch_le

**Proposition.** Retain the injectivity and testing assumptions. Let $L$ be the image of the lift of good forms at this step. Assume that for every automorphism $\sigma$ of the complex field and every table $\zeta$, the comparison map satisfies

$$
\kappa\|g\zeta\|_\sigma^2\le e^\beta \sum_a\|\sigma\zeta_a\|_{\mathrm{Weyl}}^2 .
$$

Then $|\sigma(\det T)|\le e^{\dim L\cdot\beta}$.

For a nonzero eigenvector $z$ with $Tz=\alpha z$, put $\zeta=g^*z\ne0$. Write $J$ for complex conjugation, put $\sigma^\sharp=J\sigma J$, and set $\widetilde\zeta=J\sigma^{-1}J\sigma\zeta$. Then $\sigma^\sharp\widetilde\zeta=\sigma\zeta$. The Weyl Gram entries for the table space are rational. It follows that

$$
\sigma\langle \widetilde\zeta,\zeta\rangle
=A_\sigma:=\sum_a\|\sigma\zeta_a\|_{\mathrm{Weyl}}^2>0 .
$$

Pair the eigenvector equation with $g\widetilde\zeta$ to obtain

$$
|\sigma(\alpha)|A_\sigma=
\kappa\bigl|\sigma\langle g\widetilde\zeta,\pi_L g\zeta\rangle\bigr|
\le\kappa\|g\widetilde\zeta\|_{\sigma^\sharp}\|\pi_L g\zeta\|_\sigma .
$$

The last inequality is Cauchy–Schwarz for conjugate embeddings. Since $g\zeta$ satisfies the testing condition and $L$ is the image of the lift of good forms, choose a split place outside the specified level places and apply the projection estimate. It gives $\|\pi_L g\zeta\|_\sigma\le\|g\zeta\|_\sigma$. Use the assumed size bound on $g\widetilde\zeta$ and $g\zeta$, observing that the two conjugate table norms agree. The right-hand side is at most $e^\beta A_\sigma$. Cancel $A_\sigma$ to obtain $|\sigma(\alpha)|\le e^\beta$. Take the product over all eigenvalues with their algebraic multiplicities to bound the determinant. In dimension zero the product is empty. [Lean source · Eigenvalues, conjugate tables, and cancellation of the table norm](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=95#L73) · [Lemma · Inner product bound for conjugate embeddings](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l168-levelplaceslevelformnorm_map_inner_le) · [Lemma · Projection bound for tested forms](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l96-auxpairnormsqat_starprojection_le)

## Combining the bounds for the inverse volume ratio

### L103 Data.heightLe_liftVolume_ratio

Let the twist family satisfy `IsFitFamily` and fix a lift index in its stated range. Let $D_0$ be the row dimension, put $B_0=\mathcal B/(mk)$, and write $\mathscr U$ for the cost of one direction. The goal is to bound the height of the single-step inverse ratio $\lambda_j(1)/\lambda_j(\vartheta_\iota^j)$ by $D_0k(B_0\log b-\mathscr U)$.

There is a comparison map $g_\vartheta$ and a nonzero scalar $\gamma_\vartheta$ for each twist, together with a common surjection $A$, satisfying $u_\vartheta^*g_\vartheta=\gamma_\vartheta A$. Put $L_\vartheta=\operatorname{im}u_\vartheta$ and $d_\vartheta=\det(\kappa\pi_{L_\vartheta}g_\vartheta g_\vartheta^*|_{L_\vartheta})$. Since the lifts on good forms are injective, the image dimension is the row dimension. The adjoint and determinant identities give

$$
\lambda_j(\vartheta)d_\vartheta
=\kappa^{D_0}|\gamma_\vartheta|^{2D_0}\det(AA^*)\ne0 .
$$

All the good-form spaces have dimension $D_0$, and the determinant of the positive Gram operator of the surjection is nonzero. The compressed operator is therefore invertible. This gives injectivity of $g_\vartheta^*$ on the lift image, as required in the two determinant bounds. Divide the identity for the trivial twist by the one for the chosen twist to obtain

$$
\frac{\lambda_j(1)}{\lambda_j(\vartheta)}
=\frac{d_\vartheta}{d_1}
\left(\frac{|\gamma_\vartheta|^2}{|\gamma_1|^2}\right)^{-D_0}.
$$

[Lean source · Choose comparison forms, prove nondegeneracy, and form the ratio](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=125#L105) · [Lemma · Equality of the dimensions of the good-form spaces](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l116-datafinrank_rows_eq_finrank_goodforms)

Use the nonzero $d_1$ as the common auxiliary number. At the infinite places apply the trivial-twist bound with $\beta=2rB_0$, giving $2D_0rB_0$. At finite places the fit condition makes each twist level norm coprime to the prime associated to its embedding. Thus the comparison map satisfies the integrality condition. Use the denominator bound for a local contribution $D_0r\beta_p$. Every finite set of primes $S$ satisfies $\sum_{p\in S}\beta_p\le B_0$. This bounds the height of the determinant ratio by $3D_0rB_0$. The squared comparison-scalar ratio is the Hecke value ratio at this step. Its inverse has height at most $10m x^{999}+k(6B_0-\mathscr U)$. Adding the determinant contribution to the bound for the indicated power gives $D_0[3rB_0+10m x^{999}+k(6B_0-\mathscr U)]$. The data's scale bounds give $3rB_0+10m x^{999}+6kB_0\le kB_0\log b$, proving the claimed height bound. [Lean source · Combine the finite and infinite bounds, the Hecke ratio, and the bounds on the scales](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=127#L118) · [Lemma · Comparison scalars](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l200-exists_comparison_forms) · [Proof of the Hecke value ratio height bound](/proof/notes?file=src%2FNew%2FRows%2FHeckeValueHeight.lean#l223-dataheightle_inv_heckevalueprod_div)

[Lean source](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=127#L103)
