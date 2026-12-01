# Self-adjointness and convolution bounds for group algebra projections

### L14 IsCentralProj.self_adjoint

Put $\tau=\sigma^{-1}\circ\operatorname{conj}\circ\sigma$. Applying $\sigma$ to the coefficients of $e$ still gives a central idempotent, by `IsCentralProj.map`. By `IsCentralProj.isChar`, its coefficients times $|G|$ form a character, which takes at $g^{-1}$ the conjugate of its value at $g$. Cancel $|G|$ and apply $\sigma^{-1}$ to get $e(g^{-1})=\tau(e(g))$. For the invariant pairing that is semilinear in the first variable with respect to this automorphism and linear in the second, we obtain
$$
B(\rho(e)x,y)=\sum_g\tau(e(g))B(\rho(g)x,y)
 =\sum_g e(g^{-1})B(x,\rho(g^{-1})y)=B(x,\rho(e)y).
$$
The second equality uses $G$-invariance. The last changes variables by $g\mapsto g^{-1}$ and uses linearity in the second variable. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean&view=source&end=18#L14)

### L22 IsCentralProj.sum_norm_conv_le

On $\ell^2(H,V)$ put $L_t f(s)=f(\varphi(t)^{-1}s)$. Each $L_t$ permutes the finite set of coordinates and preserves the inner product, and $t\mapsto L_t$ is a representation. Idempotence of $e$ implies idempotence of the group algebra operator $P=\sum_t e(t)L_t$. The preceding self-adjointness result with $\sigma=\operatorname{id}$ and $B$ equal to the inner product gives self-adjointness of $P$. By `LinearMap.isSymmetricProjection_iff_eq_coe_starProjection`, it is the orthogonal projection onto its image, so $\lVert Pf\rVert_2\le\lVert f\rVert_2$. Squaring and expanding the two $\ell^2$ norms gives the convolution sum bound. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean&view=source&end=28#L22)
