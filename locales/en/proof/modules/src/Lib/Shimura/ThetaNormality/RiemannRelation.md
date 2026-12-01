# Riemann's theta relation and reduction

### L32 ThetaTorus.Typeclass instance L32

Use the scalar action on the ambient torsion module. If $y$ belongs to $D.T$, it satisfies the annihilation condition mem_T for each $z$ in the kernel of the torsion class map. For $a\in\mathcal O_E$, move $a$ from $ay$ to the other input by conjugate adjointness. Since $\bar a z$ is again in the kernel of the quotient, $ay$ also satisfies the condition. Thus the subgroup inherits the module structure. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=34#L32)

### L38 ThetaTorus.IsRiemannTuple

Write $p_l=(a_l,b_l)$. The two conditions are $\sum_l\bar a_l a_l=D.r$ and $\sum_l\bar a_l b_l=0$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=39#L38)

### L43 ThetaTorus.doubledCoeffs

Define coefficient pairs on the disjoint union of two copies of the index set. Entry $l$ of the first copy is $(0,k_l.2)$ and entry $l$ of the second is $p_l$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source#L43)

### L47 ThetaTorus.thetaProduct

Write $p_k=(a_k,b_k)$. Using the integer-ring action on the cover of the torus, define $P_\mu(w,z)=\prod_k\theta_{\mu_k}(a_k z+b_k w)$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=48#L47)

### L58 ThetaTorus.thetaShift_thetaProduct

Write $p_k=(a_k,b_k)$ and let $r=D.r$. Evaluate each shift identity at $a_kz+b_kw$ and multiply. Moving $a_k$ through the form $B$ by adjointness, the sum of the exponents involving $z$ is $rB(u,z)$ and the sum involving $w$ vanishes, since $\sum\bar a_k a_k=r$ and $\sum\bar a_k b_k=0$. The quadratic terms similarly sum to $rB(u,u)/2$. Thus the left side is the shift of the full product for $rB$. The same norm sum and canonicalMultiplier give multiplier product $\chi(u)^r$.

Adjointness combines the phase exponents into the Riemann pairing of $y$ with $\sum_k\bar a_k\widetilde{\mu}_k$. This vector differs from $\widetilde t$ by a period because the two torsion classes agree. As $y$ lies in the dual of the period lattice, the pairings differ by an integer and give the same phase $\mathrm{phase}(y,\widetilde t)$. Multiplying by the theta factors with their new indices gives the identity. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=71#L58)

### L78 ThetaTorus.riemann_relation

Let $L_r$ and $L_T$ be the lattices above $D.rTorsion$ and $D.T$, respectively. The lattice $L_r$ is contained in the Lagrangian lattice and hence is discrete. We have $r\ne0$, and $l\in L_r$ means that $rl$ is a period. Thus the dual of $L_r$ for $rB$ is the dual of the period lattice for $B$, namely $L_T$. Both products are entire. Given $l\in L_r$, its coefficient multiples stay in the Lagrangian lattice, so the theta transformation law applies to every factor. By thetaShift_thetaProduct both products have multiplier $\chi^r\,\mathrm{phase}(-,\widetilde t)$ for $L_r$, the Appell–Humbert data for $rB$.

Use $\widetilde s$ for $s\in D.T$ as lifts in $L_T$. Any dual-lattice vector differs from the lift of its torsion class by a period, and every period belongs to $L_r$, so these lifts cover $L_T/L_r$. Apply Schur orthogonality for the theta group and replace the lattice index by the corresponding torsion-group index. The resulting sum uses the first product shifted by $-\widetilde s$ at $0$ and the second product shifted by $\widetilde s$ at $z$. [Schur orthogonality for the theta group](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l209-isappellhumbertsum_shift_mul_shift)

For each $s$, use thetaShift_thetaCoord and thetaShift_thetaProduct to replace the shifts by subtraction and addition of $a_k s$ on the respective indices. The two phases are inverse because both weighted index sums are $t$. The canonical multiplier takes equal values on opposite vectors. By riemannPhase_rescaledBeta_eq, $\chi(\widetilde s)^{2r}=1$, since the self-pairing phase on the right is $1$. The remaining multipliers cancel, giving the identity. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=102#L78)

### L106 ThetaTorus.exists_peak

Take the valuation $H$ of $\theta_o(0)$ to be the largest valuation of the constants, and choose $u$ maximizing
\[
 B_*=\min\{v(\theta_{s-u}(0)),v(\theta_{-u}(0))\}.
\]
All theta coordinates have the same positive norm $\rho$. Put $r=D.r$. By multiplicativity under good reduction, the normalized size function $P$ of the product $\theta_s\theta_{ro-s}\theta_0^{r-2}$ has supremum $\rho^r$. For $H\le B_*$, it suffices to show $H P(z)\le B_*\rho^r$ pointwise. Then take suprema and cancel the positive $\rho^r$.

In the Riemann relation take $(1,0)$ for both coefficient lists of length $r$. Take $ro-s,s,0,\ldots,0$ as the first indices and $o$ for all the second indices, so both sums are $ro$. Term $t$ on the right contains $\theta_{s-t}(0)$ and $\theta_{-t}(0)$. The product of their valuations is the smaller times the larger and is at most $B_*H$. Each of the other $r-2$ constant factors is at most $H$. The $r$ factors at $z$ have valuations at most $E_z\rho$ by the normalized supremum, where $E_z=v(\exp(B(z,z)/2))$. Multiplication by the integral coefficient and the finite sum preserve the bound. On the left, $v(|T|)=1$ makes the valuation $H^r E_z^rP(z)$. If $H=0$ the result is immediate. For $H>0$ cancel $H^{r-1}E_z^r>0$ to get the pointwise bound.

Thus the constants at $-u,s-u$ both attain the maximum. Sign symmetry for theta coordinates identifies negation of the indices at $0$ with a common scalar factor. The scalar is nonzero because the theta functions are nonzero. Use the symmetry for any $t$ and for $u$, cancelling the common positive valuation. Then $v(\theta_{-t}(0))\le v(\theta_{-u}(0))$ gives $v(\theta_t(0))\le v(\theta_u(0))$. All three constants therefore attain the maximum. [Sign symmetry of the theta coordinates](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean#l258-periodmapexists_thetacoord_sign_smul) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=126#L106)

### L131 ThetaTorus.isCutOutAt_reduction

Fix a chart for each $N_l$ and a coordinate $c$. Let $I$ be the intersection of the evaluation kernels of the normalized reduced vectors with nonzero coordinate $c$. Thus $X_c-1\in I$. Put $d=r^j$. The norm-ball formula identifies the image of degree-$d$ integral homogeneous forms in the theta coordinates with the ball of radius set by $\theta_c^d$. The coordinate criterion says the norm is strictly smaller than $\|\theta_c^d\|$ exactly when all corresponding evaluations on the integral coordinate vectors lie in the maximal ideal. To test only reduced vectors with nonzero coordinate $c$, first multiply by $\theta_c^{r^{j+1}-r^j}$ and use the criterion at degree $r^{j+1}$. Multiplicativity preserves the strict inequality, and the added positive power makes reductions at zero coordinate $c$ vanish automatically. By homogeneity normalization only changes a nonzero factor. Since the kernel of the surjection $\phi$ is the maximal ideal, the reduction of an integral homogeneous form is in $I$ exactly when its norm is strictly less than $\|\theta_c^d\|$. [Image of homogeneous forms as a norm ball](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean#l292-periodmapformspan_eq_normball) · [Testing the strict norm bound by coordinate evaluations](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l234-hasgoodreductionthetanorm_lt_iff_coords)

The surjection $\phi$ lifts coefficients of monomials of the same degree, so reduction of homogeneous forms is surjective. The reduction dimension formula identifies the dimension of the quotient image with that of the theta space of degree $r^j$. Its square is the index of the period lattice in its dual. By mem_dualLattice_nsmul this dual corresponds to torsion classes whose $r^j$-multiples lie in $D.T$. Use relIndex_latticeOver to compute the index and take its square root, giving thetaRanks. [Dimension after reduction](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l210-hasgoodreductionfinrank_reduction_eq) · [Square of the theta-space dimension as a lattice index](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l148-isappellhumbertfinrank_sq_eq_relindex)

If $j\le D.i$, D.degree_spec supplies level-torsion representatives of all the corresponding dual-lattice classes. Thus thetaNorm_lt_iff_coords can be tested on level points alone. The chart coordinates at $t$ are the reduced level vectors $p_l$ divided by the nonzero coordinate of each chosen chart. Homogeneity makes vanishing at the normalized vectors equivalent to vanishing at the original vectors. Lift any homogeneous form over $k$. The norm criterion above identifies membership in $I$ with vanishing at all these level points, which is the last IsCutOut condition. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=162#L131)

### L166 paddingTuple

Assign coefficient pairs on $\mathrm{Bool}\sqcup(\mathrm{Bool}\sqcup K)$. Both Boolean indices in the first copy give $(1,0)$. In the second copy, true and false give $(c,1)$ and $(1,-\bar c)$ respectively. Index $l$ in $K$ gives $(a_l,0)$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=167#L166)
