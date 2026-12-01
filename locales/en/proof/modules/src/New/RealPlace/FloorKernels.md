# Recursion, support, and square integrals for the floor kernels

Write $H_l,Q_l$ for the two subgroups at level $l$, $\theta_l$ for the level measure, and $k_l$ for the kernel averaged over level $l$ and above. Fix a position $x$, and abbreviate $\mathcal P_l(g)=\mathcal P_l(g,gx)$ and $A_l(g)=\mathcal P_l(g)|k_{l+1}(g,gx)|^2$. The weighted square sum $B_l$ adds $A_l$ and $B_{l+1}$ and then averages over level $l$. [Definitions of the upper average, weighted square sum, and self-norm](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l243-levelupperpairing)

## Convolution and transformations of the kernel

### L18 Level.exists_ne_zero_of_pivotModulus

Suppose $\int |k_{l+1}(\sigma g,\sigma y)|\,d\theta_l(\sigma)\ne0$. Since $\theta_l$ is carried by $H_l$, choose $\sigma\in H_l$ with $k_{l+1}(\sigma g,\sigma y)\ne0$. This kernel is an integral against the convolution of the higher-level measures, whose subgroups all lie in $H_{l+1}$. The modulus of that integral is at most the integral of the modulus, so some $\tau$ in $H_{l+1}$ satisfies $k(\tau\sigma g,\tau\sigma y)\ne0$. Since $H_{l+1}\subseteq H_l$, the product $\tau\sigma$ is the required witness. [Lean source · Obtaining witnesses from two nonzero integrals](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=21#L18)

### L23 Level.lintegral_upperPairing_sq_le

When $l\le\varrho$, the integral defining $B_l(g)$ includes $A_l(\sigma g)$ and the nonnegative term $B_{l+1}(\sigma g)$. Drop the latter term. Since $\sigma\in H_l\subseteq Q_l$ almost everywhere, left invariance allows the weight $\mathcal P_l(\sigma g)=\mathcal P_l(g)$ to come outside the integral. Divide by this positive finite weight to obtain

$$
\int |k_{l+1}(\sigma g,\sigma gx)|^2\,d\theta_l(\sigma)
\le \frac{B_l(g)}{\mathcal P_l(g)}.
$$

[The weight is positive and finite](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l72-levelfloorweight_ne_zero_and_ne_top) · [Left invariance of the weight](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l76-levelfloorweight_mul_left) · [Lean source · Dropping the nonnegative term from later levels](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=26#L23)

### L32 Level.IsPairingKernel.stronglyMeasurable_upperPairing

The kernel hypothesis gives joint measurability of $k$, and group multiplication is measurable. Thus $(g,y,\sigma)\mapsto k(\sigma g,\sigma y)$ is jointly strongly measurable as a complex-valued function. Integrating the parameter $\sigma$ against the fixed upper measure shows that $(g,y)\mapsto k_l(g,y)$ is strongly measurable. [Lean source · Parameter integration of a strongly measurable function](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=33#L30)

### L35 Level.IsPairingKernel.mono

To pass from the kernel condition at level $j$ to level $l\ge j$, the condition that changes is commutation of the twisting element with $H_l$. Since $H_l\subseteq H_j$, the original commutation relation restricts to $H_l$. [Lean source · Restricting the commutation relation to the higher-level subgroup](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=36#L35)

### L38 Level.IsPairingKernel.integrable_upperMeasure

For fixed $l,g,y$, the integrand $\sigma\mapsto k(\sigma g,\sigma y)$ is strongly measurable. The kernel hypothesis also bounds the nonnegative integral of its absolute value uniformly by a finite $c_l$. It is therefore integrable for the upper measure at level $l$. [Lean source · Applying the uniform integral bound to fixed parameters](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=40#L38)

### L42 Level.IsPairingKernel.upperPairing_eq_integral_succ

Factor the upper measure as $\theta_{[l+1,\varrho+1]}*\theta_l$. The preceding lemma gives integrability on the convolution and hence on pulling back by group multiplication. Apply Fubini. In the product integral, first integrate $\tau$ against $\theta_{[l+1,\varrho+1]}$ and then $\sigma$ against $\theta_l$. The inner action is $(\tau\sigma)g=\tau(\sigma g)$, so

$$
k_l(g,y)=\int k_{l+1}(\sigma g,\sigma y)\,d\theta_l(\sigma),
$$

The complex-valued integrand on the right is integrable. [Convolution factorization of the upper measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l133-leveluppermeasure_eq_succ_mconv) · [Lean source · Passing to product measure and changing the order of integration](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=48#L42)

### L50 Level.IsPairingKernel.enorm_upperPairing_le

Apply the triangle inequality to the complex integral. Then $|k_l(g,y)|$ is at most the integral of the modulus of the next-level kernel, which is $\operatorname{pivotModulus}$ at level $l$. [Lean source · Bounding the modulus of an integral by the integral of the modulus](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=51#L50)

### L53 Level.IsPairingKernel.upperPairing_invariant

We show that $k_l(sg,sy)=k_l(g,y)$ for $j\le l$ and $s\in Q_l\cap H_j$. Induct downwards from levels where the upper convolution is empty. At these levels the averaged kernel equals $k$ and $s$ belongs to the full Bessel unipotent group. The twisting element commutes with $s$, so the two simple-root sums cancel in the kernel's transformation law, leaving $\psi(0)=1$. [Lean source · Cancellation of the phase at the top level](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=57#L53)

For the induction step expand $k_l$. By induction, the integrand $f(\sigma)=k_{l+1}(\sigma g,\sigma y)$ is left invariant under $Q_{l+1}\cap H_j$. Also $H_l\subseteq H_j$. Applying the right-translation lemma for the level measure to compositions with nonnegative measurable test functions shows that $f(\sigma s)$ and $f(\sigma)$ have the same pushforward measure. Their complex integrals are therefore equal. [Right-translation lemma for the level measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l159-levellintegral_floormeasure_mul_right) · [Lean source · Comparing the pushed-forward measures after right translation](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=61#L58)

[Lean source](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=61#L53)

## Weighted square sums

### L63 Level.IsPairingKernel.measurable_weightedSquareSum

Use descending recursion on the square sum $B_l$. At the top it is the zero function. The recursion uses the measurable weight, the squared modulus of the averaged kernel, and the already measurable $B_{l+1}$. Composition with group multiplication and parameter integration of the resulting nonnegative function preserve measurability. [Lean source · Expanding the recurrence and composing measurable functions](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=64#L63)

### L66 Level.IsPairingKernel.weightedSquare_invariant_support

For $s\in Q_{j+1}\subseteq Q_j$, write $s=t\nu$ with $t\in H_j$ and $\nu\in\mathcal N_{<j}$. Since $\nu$ also belongs to $Q_{j+1}$, we have $t\in Q_{j+1}\cap H_j$. Invariance of the averaged kernel first removes $t$. The transformation law removes $\nu$ at the cost of a character factor of absolute value $1$. The weight is unchanged by this left translation, so $A_j(sg)=A_j(g)$. If $g$ fails the nearness condition at level $j+1$, the support condition gives $k_{j+1}(g,gx)=0$, hence $A_j(g)=0$. [Lean source · Factoring the left translation and using the support of the kernel](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=71#L66)

### L73 Level.IsPairingKernel.weightedSquareSum_invariant_support

Induct downwards from the levels with $B_l=0$. The sum $A_l+B_{l+1}$ is left invariant under $Q_{l+1}$ by the preceding lemma and the induction hypothesis. The right-translation lemma for the measure at level $l$ then makes $B_l$ left invariant under $Q_l$. If $B_l(g)\ne0$, choose $\sigma\in H_l$ for which either $A_l(\sigma g)$ or $B_{l+1}(\sigma g)$ is nonzero. In both cases $\sigma g$ is near at level $l+1$, which implies that $g$ is near at level $l$. [Nearness descends to the lower level](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l31-levelisnearof_floorgroup_mul) · [Lean source · Descending induction for left invariance and support](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=79#L73)

### L84 Level.IsPairingKernel.pivotModulus_sq_le

Let $u,v$ be measurable and nonnegative. Assume $|k_{l+1}(\sigma g,\sigma y)|^2\le u(\sigma g)v(\sigma)$ on $H_l$. The modulus can be nonzero only if $\sigma g$ is near at level $l+1$. Restrict $\theta_l$ to this set, denoting the restriction by $\theta_l'$, without changing the integral. Use the square root of the pointwise bound on the full-measure set in $H_l$ and apply Cauchy–Schwarz for nonnegative integrals to get

$$
\left(\int |k_{l+1}(\sigma g,\sigma y)|\,d\theta_l'(\sigma)\right)^2
\le \left(\int u(\sigma g)\,d\theta_l'(\sigma)\right)
    \left(\int v(\sigma)\,d\theta_l'(\sigma)\right).
$$

The first factor is bounded by the floor mass bound $K$. Enlarge the restricted measure in the second factor to the original level measure, giving $\operatorname{pivotModulus}^2\le K\int v\,d\theta_l$. [Floor mass bound on near points](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l238-levelfloormassle) · [Lean source · Restricting the domain and applying Cauchy–Schwarz](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=91#L81)

### L93 Level.IsPairingKernel.selfNorm_eq_add_succ

For $l\le\varrho$, write $Z_l=\int B_l\,d(\theta_{l-1}*\cdots*\theta_0)$. Expand $B_l$ and incorporate averaging against $\theta_l$ into the convolution to get $Z_l=\int (A_l+B_{l+1})\,d(\theta_l*\cdots*\theta_0)$. Additivity of the nonnegative integral makes the right side the integral of the weighted square at level $l$ against the new convolution plus $Z_{l+1}$. [Lean source · Incorporating the average into the convolution and splitting the two terms](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=95#L93)

### L97 Level.IsPairingKernel.selfNorm_le_selfNorm_zero

Induct on $l\le n$. For $l=0$ there is equality. If $l+1\le n$, the nonnegative term in the preceding equality gives $Z_{l+1}\le Z_l$. Induction gives $Z_{l+1}\le Z_0$. [Lean source · Iterating the inequality between consecutive levels](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=98#L97)
