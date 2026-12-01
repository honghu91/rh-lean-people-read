# Measures, weights, and kernel pairings on the levels of the unitary group

Let $\varrho$ be the number of hyperbolic planes and write $n=\varrho+1$. Denote by $H_l$ the level subgroup that fixes the earlier basis directions, by $Q_l$ the corresponding triangular subgroup, and by $\mathcal N_{<l}$ the earlier unipotent subgroup. Let $\eta_l$ be the Heisenberg measure at level $l$.

## Level data and measures

### L25 Level

A level specifies a basis at the final hyperbolic level and two measures $\theta,\mu_H$, each a countable sum of finite measures. The measure $\theta$ is carried by $H_\varrho$ and its orbit-point pushforward is the top quadric measure. The measure $\mu_H$ is nonzero, is carried by the compact factor of the Bessel subgroup, and is right invariant under that factor. For each right translate $x$, the set of $h$ for which some left unipotent translation takes $hx$ into the specified box has $\mu_H$-mass at most $1$. Also specify a self-conjugate unit $g$, an open ball containing $0$ with compact closure, a compact box, and a measurable set of positions. [Lean source · Measure, modulus, and support conditions for the level data](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=35#L23)

### L46 Level.floorMeasure

For $l<\varrho$, the level measure $\theta_l$ is the convolution of the one-level Weyl distribution and $\eta_l$, putting $w_l(t)^{-1}$ to the left of the unipotent element of that level. Use $\theta$ at $l=\varrho$ and $\mu_H$ at $l=\varrho+1$. At higher levels use the point mass at the identity. [Lean source · The four cases defining the level measure](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=47#L44)

### L49 Each level measure is a countable sum of finite measures

Use the defining cases of the level measure. The Weyl and Heisenberg measures are countable sums of finite measures and convolution preserves this property. The level data provide the property for $\theta,\mu_H$, and the point mass is finite. [Lean source · Verifying the measure property in each branch](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source#L49)

### L53 Level.stackMeasure

For each level combine the two factors into $\eta_a*\theta_a$ and convolve in descending order from $a=l+i-1$ down to $a=l$. This is the stack measure for $i$ levels beginning at $l$. The empty convolution is the point mass at the identity. [Lean source · Descending convolution including the Heisenberg factors](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=53#L51)

### L57 Level.groupMeasure

Take the full stack of levels from $0$ through $\varrho+1$ as the group measure $\mathcal M$. [Lean source · Defining the group measure by the full convolution](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=57#L55)

### L61 Level.upperMeasure

Convolve from the top level down to level $l$, using only the level measures $\theta_a$. This gives $\theta_{[\;l,\varrho+1\;]}=\theta_{\varrho+1}*\cdots *\theta_l$. When $l$ is above the top level this is the empty convolution. [Lean source · Upper convolution containing only the level measures](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=61#L59)

### L64 Level.IsNear

The point $x$ is near at level $j$ if some $\xi\in Q_j$ takes $\xi x$ into the specified box. Equivalently the left orbit $Q_j x$ meets the box. [Lean source · Definition of the near-point condition](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=64#L63)

### L68 Level.orthonormalPart

Take the columns of the orthonormal part of the given basis at the final hyperbolic level. Pad them with zeros to view them as vectors of the full space. The column matrix embeds the orthonormal coordinates in the full space. [Lean source · Extracting the orthonormal part of the basis](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=69#L66)

### L72 Level.closePairs

A pair of vectors $(u,u')$ is close if $u$ lies in the open ball $\mathcal B$ and the scaled difference $g^{-1}(u-u')$ also lies in $\mathcal B$. [Lean source · Closeness condition for a pair of vectors](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=72#L71)

### L76 Level.floorValues

For level $a$, require $w$ to be orthogonal to all $e_b$ with $b<a$. Also require the two local coordinate vectors $x^{-1}w,(xy)^{-1}w$ to form a close pair. Collect the coordinates of such $w$ on $e_a^*$, equivalently its pairings with $e_a$, to form the set of possible values at level $a$. [Lean source · Set of possible values at level $a$](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=77#L74)

### L81 Level.volumeExponent

The volume exponent is $s=\max(0,|\iota|-(3n+1+m))$, where $\iota$ indexes the orthonormal part of the level basis. [Lean source · The natural number exponent for volume](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=81#L79)

### L85 Level.floorWeight

For each of the first $j$ hyperbolic planes, take the volume of the value set at level $a$ raised to the power $s$. The product is the weight $\mathcal P_j(x,xy)$ used in kernel pairings. [Lean source · Product of the volumes of the level value sets](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=85#L83)

### L89 Level.floorModulus

At level $l$ put $d=k+1+2\max(0,\varrho-l-1)$ and use the factor $\mathrm{md}(g)^{d+1/2}$. The integer exponent comes from the dimension of the remaining block, and the half-power from the skew coordinate. [Lean source · Integer and half-integer modulus factors](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=89#L87)

## Orbit measures and change of variables in the convolutions

### L95 Level.measurePreserving_orbitPoint

At the top level $b=\varrho$, the pushforward by $x\mapsto x^{-1}f_{b+1}$ is part of the hypothesis on $\theta$. For $b=a<\varrho$, split the level into a hyperbolic pair and its orthogonal complement. The quadric measures in the flat coordinates and in the level basis both disintegrate the volume along the same Hermitian form. Uniqueness of this disintegration identifies the two measures. [Lean source · Comparing two quadric disintegrations](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=101#L93) · [Volume disintegration in flat coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l210-placeisdisintegration_quadricmeasure)

Write $\theta_a$ as a product integral in the Weyl parameter $t$ and the Heisenberg coordinates. Almost everywhere $t$ is a unit. For $x=w_a(t)^{-1}\nu$, the orbit point is $\nu^{-1}$ applied to $te_a^*$. Use the inverse Heisenberg coordinates and multiply the vector variable of the complement by $t$. The change-of-variables factor cancels the power of $\mathrm{md}(t)$ in the Weyl distribution. Translate the skew coordinate by a quantity depending on the vector variable, which preserves its measure. Substituting the unipotent action gives the quadric's flat coordinates for the orbit point, so the two integrals agree for every nonnegative measurable test function. [Coordinates of the inverse Heisenberg element](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l211-heisenbergelem_inv) · [Lean source · Changing variables in the Weyl and Heisenberg coordinates](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=112#L102)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=112#L95)

### L116 Level.measurePreserving_mulVec_orbitPoint

If $s\in H_b$, its linear action on level $b$ preserves the Hermitian form and the volume. Pushing forward the disintegration along the form by $s$ therefore yields the same disintegration of volume. By uniqueness the quadric measure is preserved. Compose this action with the orbit map to obtain the claimed measure-preserving map. [Lean source · Passing the linear action from level volume to quadric measure](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=120#L114)

### L122 Level.ae_floorMeasure_mem

At lower levels the Weyl and Heisenberg factors belong to $H_l$ almost everywhere, so the product does as well. At the final two nontrivial levels use the support conditions in the level data. Above them the measure is the point mass at the identity. [Lean source · Checking the almost-everywhere support of each level](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=125#L122)

### L127 Level.lintegral_floorMeasure_congr

If two integrands agree on $H_l$, the support property makes them agree almost everywhere for $\theta_l$. Their nonnegative integrals are equal. The measure may also be replaced by another measure equal to it. [Lean source · Equality of integrals from almost-everywhere equality](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=129#L127)

### L131 Level.floorMeasure_top

Substituting $l=\varrho+1=n$ in the defining cases gives $\theta_n=\mu_H$. [Lean source · Substituting the top level](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source#L131)

### L133 Level.upperMeasure_eq_succ_mconv

Split the descending convolution at its last factor, level $l$, to get $\theta_{[l,\varrho+1]}=\theta_{[l+1,\varrho+1]}*\theta_l$. Above the top level the factors are point masses at the identity, so the formula still holds. [Lean source · Splitting off the last factor of the descending convolution](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=134#L133)

### L136 Level.descConv_floorMeasure_succ

For $l<\varrho$, the lowest level is $\operatorname{weylLaw}_l*\eta_l$. The convolution of the higher levels is carried by $H_{l+1}$, whose elements commute with the Weyl element at level $l$. Move this Weyl distribution to the left of the higher convolution and leave $\eta_l$ as the rightmost factor. [Lean source · The Weyl element commutes with almost every point of the higher convolution](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=140#L136)

### L144 Level.lintegral_weylRatio_mul

Let $j\le\varrho$ and let the integrand $\Phi\ge0$ be measurable. Induct on the length $j$ of the Weyl ratio, with the identity at length zero. When adjoining the hyperbolic pair at $a=j$, separate its Weyl distribution from the rest of the convolution. Put $\lambda=p_a/q_a$. The new factor has matrix $\operatorname{diag}(\lambda,\bar\lambda^{-1})$ on this pair. Multiplication on the left of $w_a(t)^{-1}$ replaces the parameter $t$ of that inverse Weyl element by $t/\lambda$. [Lean source · Splitting off the last pair and computing the action of the ratio](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=155#L142) · [Diagonal form of the Weyl ratio](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l31-coe_weylratio)

Change variables by $t=\lambda t'$. The density of the Weyl distribution contributes $\mathrm{md}(\lambda)^{k+1+2(\varrho-a-1)}$, and the parameter measure contributes $\mathrm{md}(\lambda)$. Thus each pair gives a factor $\mathrm{md}(\lambda)^{k+2(\varrho-a)}$. Induction multiplies these factors over the pairs. [Lean source · Changing Weyl parameters and multiplying the modulus factors](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=155#L149)

### L159 Level.lintegral_floorMeasure_mul_right

Let $S$ contain $H_l$ and let $f$ be left invariant under $Q_{l+1}\cap S$. For $s\in Q_l\cap S$, factor it as $\gamma u$ with $\gamma\in H_l$ and $u\in\mathcal N_{<l}$. For $x\in H_l$, move $u$ to the left of $x\gamma$ by conjugation. The conjugate still belongs to $Q_{l+1}\cap S$, so $f(xs)=f(x\gamma)$. [Lean source · Moving the unipotent factor of the triangular element to the left](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=165#L157)

For $l<\varrho+1$, on $H_l$ the function factors measurably through the orbit point. Right multiplication by $\gamma$ acts on the orbit point by left multiplication by $\gamma^{-1}$. By invariance of the quadric measure under $\gamma^{-1}$, both orbit-point maps push forward to the same measure, proving invariance of the integral. For $l=\varrho+1$, use right invariance of $\mu_H$. For higher levels $H_l$ is trivial. [Lean source · Orbit factorization and the cases at and above the top level](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=171#L166) · [Factoring functions through the orbit point](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l434-exists_factor_orbitpoint)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=171#L159)

### L173 Level.ae_stackMeasure_mem

Each factor of the stack consists of a level's Heisenberg measure and its level measure. Both are carried by that level subgroup. For $a\ge l$ we have $H_a\subseteq H_l$, so the product of the factors is in $H_l$ almost everywhere. [Lean source · Passing the support of the factors to the convolution](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=174#L173)

### L178 Level.stackMeasure_mconv_dirac

Induct on the stack length $i$ with $l+i=\varrho+2$. For $i=0$, the subgroup $H_l$ is trivial. In the induction step write $\mathcal M_l=\mathcal M_{l+1}*\eta_l*\theta_l$. For a fixed nonnegative test function, integrate against the first two factors to obtain a function for integration against $\theta_l$. The level right-translation lemma applies once this function is left invariant under $Q_{l+1}\cap H_l$. [Lean source · Splitting off the bottom level and reducing to its translation lemma](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=183#L176)

An element of $Q_{l+1}\cap H_l$ can be written $h u$ with $h\in H_{l+1}$ and $u$ in the unipotent group at level $l$. The point mass at $h$ commutes with $\eta_l$ and is absorbed by the inductive right invariance of the higher stack. The point mass at $u$ is absorbed by right invariance of $\eta_l$. Thus the test function has the required left invariance. The right-translation lemma now yields $\mathcal M_l*\delta_s=\mathcal M_l$ for every $s\in H_l$. [Lean source · Decomposing the triangular element and applying both invariances](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=186#L184) · [Factorization of a triangular element](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l169-exists_floorgroup_mul_floorunipotent)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=186#L178)

### L188 Level.isMulRightInvariant_groupMeasure

Use $l=0$ for the full stack. Since $H_0$ is the full group, convolution on the right by the point mass at any group element preserves the measure. This is right invariance. [Lean source · Right invariance of the full stack measure](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=189#L188)

### L193 Level.stackMeasure_zero_eq

Induct from the point mass at the identity for $j=0$. When adjoining level $j$, commute $\theta_j$ past the earlier Heisenberg factors. This is possible because $\theta_j$ is carried by $H_j$, whose point masses commute with the convolution of those earlier factors. Combine the new Heisenberg factor with them by the consecutive convolution formula. This gives $\mathcal M_j=\eta_{<j}*(\theta_{j-1}*\cdots*\theta_0)$. [Lean source · Commuting factors using their supports](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=196#L191)

### L200 Level.stackMeasure_ne_zero

Every Heisenberg measure is a nonzero Haar pushforward or a point mass. The level measures are nonzero as well. For the upper hyperbolic level this follows for $\theta$ from its nonzero quadric pushforward, and the last nontrivial level uses $\mu_H\ne0$. The total mass of the convolution is the product of the positive total masses. Induction on the length proves that every stack measure is nonzero. [Lean source · Positivity of the total mass](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=204#L198)

### L211 Level.lintegral_mul_left_eq_of_factor

Suppose Haar measure factors as $\mathcal M=\rho*\nu$, both factors are countable sums of finite measures, and $\rho$ is carried by $S$ and right $S$-invariant. Take a measurable function $f$ positive at every point and of finite integral against $\mathcal M$, and set $F_f(x)=\int f(yx)\,d\rho(y)$. Right $S$-invariance makes $F_f$ left $S$-invariant. The convolution formula makes $F_f$ finite almost everywhere for $\nu$. Since Haar measure is nonzero, $\rho$ is nonzero and $F_f$ is positive everywhere. For measurable left $S$-invariant $\Phi\ge0$, expand the integral, pull out $\Phi$ and $F_f$, and cancel the latter to obtain

$$
\int \Phi\,d\nu=\int\frac{\Phi(x)f(x)}{F_f(x)}\,d\mathcal M(x).
$$

[Lean source · Recovering integrals against the right factor using a positive normalizing integral](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=222#L208)

If $\rho$ commutes with $\delta_s$, put $\nu'=\delta_s*\nu$. Then $\rho*\nu'=\delta_s*\mathcal M=\mathcal M$ by left Haar invariance. Apply the same formula with the same $f$ to $\nu'$. The two integrals of $\Phi$ are equal, giving the result for left translation by $s$ under $\nu$. [Lean source · Left Haar invariance and commutation of the convolution factors](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=224#L223)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=224#L211)

### L228 Level.lintegral_stackMeasure_mul_left

Factor the full stack as the stack from $j$ to the top convolved with the lower stack $\mathcal M_j$. The upper factor is carried by $H_j$ and right invariant under $H_j$. The Weyl element of length $j$ fixes the remaining level block and commutes with $H_j$, so the point mass at its inverse commutes with the upper factor. Apply the preceding Haar factorization result to a measurable left $H_j$-invariant function to remove the left Weyl translation from its integral against $\mathcal M_j$. [Lean source · Factoring the full measure and using commutation with the Weyl element](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=232#L226)

## Kernel pairings and volume control

### L238 Level.FloorMassLe

For each base point $g$, integrate against $\theta_j$ only over $\sigma$ for which $\sigma g$ is near at level $j+1$. The floor mass bound $K$ requires this integral $\int c(\sigma g)\,d\theta_j(\sigma)$ to be at most $K$ uniformly. [Lean source · Mass bound restricted to the near set](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=239#L236)

### L243 Level.upperPairing

For a kernel $k$, translate both variables on the left and integrate against the convolution of level $j$ and above. Write $k_j(g,y)=\int k(\sigma g,\sigma y)\,d\theta_{[j,\varrho+1]}(\sigma)$. [Lean source · Kernel average against the upper measure](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=243#L241)

### L248 Level.IsPairingKernel

Require the kernel to be jointly measurable. At each level $l$, require a finite bound, uniform over both inputs, for the integral of the absolute value of the original kernel against the upper measure. The twisting element $w$ commutes with $H_j$. For $n,n'\in\mathcal N_{<l}$, translating the two inputs on the left multiplies the level-$l+1$ average by the phase

$$
\psi\left(g_{\rm lev}^{-1}
\bigl(\operatorname{simpleRootSum}(wn'w^{-1})
-\operatorname{simpleRootSum}(n)\bigr)\right),
$$

where $g_{\rm lev}$ is the unit of the level. Finally require $g$ to be near at level $l$ whenever $k_l(g,y)\ne0$. [Lean source · Measurability, the unipotent phase, absolute-integral bounds, and support](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=255#L245)

### L259 Level.invWeight

Fix a position $x$. At points $z$ near at level $j$, take the reciprocal of the pair weight $\mathcal P_j(z,zx)$. Use zero outside the near set. [Lean source · The inverse weight on near points](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=259#L257)

### L263 Level.pivotModulus

Take the modulus of the averaged kernel at level $j+1$, translating both variables on the left and integrating against $\theta_j$. This gives $\int |k_{j+1}(\sigma g,\sigma y)|\,d\theta_j(\sigma)$. [Lean source · Integral of the modulus of the next-level kernel](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=263#L261)

### L267 Level.weightedSquare

At $g$ and fixed relative position $x$, define $\mathcal A_j(g)=\mathcal P_j(g,gx)|k_{j+1}(g,gx)|^2$. [Lean source · The weight times the squared kernel modulus](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=267#L265)

### L271 Level.weightedSquareSum

Start with zero above the last hyperbolic level and recur downward. At level $j$, add the current square $\mathcal A_j$ and the later sum $\mathcal B_{j+1}$. Then average their sum over the common left translation against $\theta_j$ to obtain $\mathcal B_j(g)$. [Lean source · Accumulating the weighted squares down the levels](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=272#L269)

### L276 Level.selfNorm

For fixed relative position $x$, take the nonnegative integral of $\mathcal B_j$ against the descending convolution from level $0$ to $j-1$. The resulting scalar is the self-pairing norm $\mathcal Z_j(x)$. [Lean source · Integrating the accumulated squares against the lower convolution](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=276#L274)

### L283 Gauge

The gauge has compact size sets $B_j$. Choose a finite $\Lambda\ge2$. Require the level basis parameter $m\le9n$ and the Plancherel constant to be at least $1$. The level unit, basis matrix, scalar normalizing the skew coordinate, elements in the box, and vectors in the ball must all have size $1$ in their respective spaces. For units of size $j$ the modulus must be at most $\Lambda^j$, and $B_j$ must have volume at most $\Lambda^{j+1}$. For a pure hyperbolic space whose number of hyperbolic planes lies in $[m,m+\varrho]$, the mass of the null quadric restricted to size $j$ is at most $\Lambda^{99n(j+1)}$. [Lean source · Compactness, modulus, volume, and quadric mass requirements](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=295#L280)

Fix $x$ in the box, a position $y$, and a constraint matrix $v$ with $\varrho$ rows. Let $W$ consist of vectors satisfying $vw=0$ whose images under the orthonormal embedding give a close pair in the local coordinates of $x,xy$. Require a measurable nonnegative function $\phi(u)$ that bounds two quantities. The first is the reciprocal of the volume of $\{\langle u,w\rangle:w\in W\}$. The second is the volume of the set of scalars $c$ satisfying the following condition. For each $w\in W$, there exist two close pairs $z,z'$ such that

$$
\langle cu,w\rangle
=g_{\rm lev}^{-1}\bigl(\langle z_1,z'_1\rangle_J-\langle z_2,z'_2\rangle_J\bigr).
$$

Finally, over vectors $u$ of size $j$, require $\int\phi(u)^s\,du\le\Lambda^{99n(j+1)}$ with $s$ the volume exponent. This gives one integral bound that applies to both volume estimates. [Lean source · A common bound for both volumes and the integral of its power](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=301#L296)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=301#L283)

### L303 Gauge.one_le_Lambda

By definition $\Lambda\ge2$, and $2\ge1$ gives $\Lambda\ge1$. [Lean source · Weakening the lower bound for the gauge constant](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=304#L303)

### L307 Gauge.positionsOfSize

Restrict the given measurable position set to those positions whose matrix $(x-I)/g_{\rm lev}$ has every entry of size at most $1$. This is the position set used by the gauge estimates. [Lean source · Entrywise size condition for the position matrix](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=308#L306)
