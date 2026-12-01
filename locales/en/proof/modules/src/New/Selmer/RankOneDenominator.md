# Denominator bound for a rank-one lift

Fix a rank-one lift datum $Y$. Put $u=Y.\mathrm{trivialLift}$ and let $K$ be the chosen principal level of $U(1)$. Write $T_z$ for central right translation scaled by the determinant character, and $K_g$ for the kernel form at the finite adelic point $g$. [Central action and character weight](#l13-lvaluedatacentralrep "Starts at the first subsection for these definitions or lemmas")

## Central translations

### L13 LValueData.centralRep

Use the determinant to identify the finite adelic group $U(1)(\mathbb A_f)$ with the one-dimensional unitary scalars, then embed these scalars into the center of the target group. The operator $\operatorname{centralRep}(z)$ is the right translation of target forms by the resulting central element. [Lean source · Composing the one-dimensional determinant with the central representation](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=14#L11)

### L18 LValueData.twistedCentralOp

Scale the central translation by the auxiliary character value to define $T_z=b(\det(1,z))\operatorname{centralRep}(z)$. This weight makes the action of the central operator on the theta kernel compatible with translation on the one-dimensional source. [Lean source · Weighted central operator](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=18#L16)

### L20 LValueData.inner_twistedCentralOp

Central right translation preserves the inner product on forms, and its adjoint is right translation by the inverse element. The character value lies on the unit circle, so its conjugate is the character value at the inverse element. Combining these gives $T_z^*=T_{z^{-1}}$ and hence $\langle x,T_z y\rangle=\langle T_{z^{-1}}x,y\rangle$. [Lean source · Conjugating the scalar and inverting the translation](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=24#L20)

### L28 LValueData.twistedCentralOp_kernelForm

Apply the Weil action formula for the same norm-one scalar on both sides of the kernel. This moves central translation on the target to the $U(1)$ variable of the kernel. The determinant character factor on the target is compensated by the weight in the definition of $T$. Thus $T_{z^{-1}}K_g=K_{gz}$. [Lean source · Finite Weil action of a scalar and kernel evaluation](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=32#L26)

### L34 LValueData.twistedCentralOp_trivialLift

The lift $u$ is the class sum of kernel forms. Move $T_z$ inside the sum and use $T_z K_g=K_{gz^{-1}}$ to get the class sum of the translated kernel. It still equals $u$, so $T_z u=u$. [Lean source · Moving the central action into the class sum](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=36#L34)

## Using the class sum to meet the test conditions

### L43 DenominatorLe.rank_one_bound

Let $\iota$ be an $\ell$-adic embedding. Suppose the line $L=\mathbb C u$ has denominator bound $\beta$ and the double-coset stabilizers for $K$ are trivial. Write $h_K$ for the number of classes of $U(1)$ at this level. For any two test forms $\Xi,\Xi'$, we prove

$$
|\iota(h_K\langle\Xi,\operatorname{pr}_L\Xi'\rangle)|_\ell\le e^\beta.
$$

If $u=0$, the projection is zero. Assume $u\ne0$, so $\dim L=1$. Choose class representatives $s_i$ integral at $\ell$ and put $v=\sum_i T_{s_i^{-1}}\Xi'$. Each translation preserves integrality at $\ell$ because the representatives belong to the local integral group, central translation preserves the test lattice, and the additional determinant character factor is a unit. By $T_z u=u$ and the adjoint identity, $\operatorname{pr}_L v=h_K\operatorname{pr}_L\Xi'$. [Choosing locally integral class representatives](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l95-exists_reps_integralabove) · [Local norm of the determinant character](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean#l34-autcharhasweightnorm_padic_det) · [Lean source · Integral representatives, the sum, and the projection](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=55#L48)

We verify that $v$ meets the denominator test on $L^\perp$. Fix an allowed Hecke place and take $y$ simultaneously in the label idempotent's image, the test Hecke operator's kernel, and $L^\perp$. In each term of $\langle v,y\rangle$ move the central action to the right to obtain $\langle \Xi',\sum_i T_{s_i}y\rangle$. Central translation commutes with the label projection and Hecke operator, so the sum is still in the first two subspaces. Pair it with any kernel form $K_g$. Moving the operator across the pairing gives a pairing with a full translated class sum of kernel forms. This sum equals a translate of $u$ and hence equals $u$ by invariance under the central action. The pairing is zero because $y\perp L$, so $\sum_i T_{s_i}y$ lies in the kernel of the theta map. The test condition for $\Xi'$ now gives $\langle v,y\rangle=0$. [Lean source · Commutation and testing the theta kernel with translated kernels](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=66#L56)

In the one-dimensional denominator condition take $\Xi$ on the left and $v$ on the right. The left input is integral at every embedding. The right input is integral at the designated embedding and satisfies the test condition just verified. The one-by-one determinant is $\langle\Xi,\operatorname{pr}_L v\rangle=h_K\langle\Xi,\operatorname{pr}_L\Xi'\rangle$. The source $U(1)$ has rank $1$, so the exponential bound is $e^\beta$, as required. [Definition of a test form](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l44-auxpairistestform) · [Lean source · Substituting in the one-dimensional denominator bound](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=66#L43)
