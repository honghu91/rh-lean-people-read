# Norm balls, decay integrals, and the right regular representation on a unitary group

Let $J$ be a Hermitian involution of order $N$, and denote its unitary group by $U(J)$. Use the Euclidean operator norm. Since $g^{-1}=Jg^*J$, we have $\|g^{-1}\|=\|g\|$ and, in positive dimension, $\|g\|\ge1$. Cover a norm ball by finitely many small neighborhoods, then integrate over layers determined by the norm sublevel sets. [Norm of a unitary matrix inverse](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l46-unorm_inv) · [Volume bound for separated points and the layer integral formula](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l97-integral_rpow_neg_le_of_layers)

### L19 IsProperMap.monoidHom_id

The preimage of a compact set under the identity homomorphism is the same compact set, so the map is proper. [Lean source · Preimages of compact sets under the identity homomorphism](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source#L19)

### L21 The unitary group inherits the matrix metric

The inclusion of $U(J)$ into the space of all matrices is a closed embedding. Pull back the matrix metric to get $d(g,h)=\|g-h\|$. Its induced topology is the topology of the unitary group. [Closed embedding into the matrix space](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean#l22-isclosedembedding_u) · [Lean source · Pulling back the ambient metric](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source#L21)

### L23 Closed balls in the unitary group are compact

Closed balls in the finite-dimensional matrix space are compact. Since $U(J)$ is a closed subspace, its closed balls are closed subsets of ambient closed balls and are compact. This makes the inherited metric proper. [Lean source · Taking compact preimages of ambient closed balls under the closed embedding](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=24#L23)

### L26 isCompact_U_norm_le

The condition $\|g\|\le T$ says that the matrix lies in the closed ball about the zero matrix. Its intersection with the closed image of the unitary group is compact. [Lean source · Using the closed matrix ball about zero](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=27#L26)

### L31 measure_sublevel_ne_zero

If the continuous function $a$ satisfies $a(1)<R$, the set $\{s:a(s)<R\}$ is open and contains the identity. Positivity of the measure on nonempty open sets gives this set positive measure, hence also the containing set $\{s:a(s)\le R\}$. [Lean source · The strict sublevel set is a neighborhood of positive measure](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=33#L29)

### L39 measure_ball_le_covering

Let $j:S\to U(J)$ be a group homomorphism with $\nu$ right invariant on $S$, and fix $y\in U(J)$. For $D,R\ge1$ write $E_R=\{s:\|j(s)y\|\le R\}$ and $B_D=\{s:\|j(s)-I\|\le D^{-1}\}$. Choose a maximal set of centers in $E_R$ whose images under $j(s)y$ have pairwise distances at least $\delta=(DR)^{-1}$. By the packing bound in real dimension $2N^2$, the number of centers is at most

$$
(1+2R/\delta)^{2N^2}\le(3DR^2)^{2N^2}.
$$

Maximality ensures that each $s\in E_R$ has a center $t$ with $\|j(s)y-j(t)y\|\le\delta$. Since $\|(j(t)y)^{-1}\|=\|j(t)y\|\le R$,

$$
\|j(st^{-1})-I\|
\le\|j(s)y-j(t)y\|\,\|(j(t)y)^{-1}\|
\le D^{-1}.
$$

Thus $s\in B_Dt$. Right invariance gives each translate measure $\nu(B_D)$. Summing over the cover gives $\nu(E_R)\le K^{2N^2}\nu(B_D)$ for $K\ge3DR^2$. [Packing bound for the number of separated centers](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l118-encard_le_of_separated) · [Lean source · Covering by right translates using a maximal separated set](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=51#L37)

### L57 measure_ball_ne_top_of_isProperMap

If $j$ is proper, the set $\{s:\|j(s)-I\|\le R\}$ is the compact preimage of a compact closed ball in the unitary group. A measure finite on compact sets assigns it finite mass. [Lean source · Compact preimage of the identity-centered closed ball](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=59#L56)

### L66 integral_decay_le

Let $N\ge1$ and $j$ be proper, and let $\nu$ be right invariant and finite on compact sets. Put $u(s)=\|j(s)y\|\ge1$ and $V=\nu(B_1)<\infty$. Taking $D=1$ in the covering bound gives $\nu\{u\le R\}\le (3R^2)^{2N^2}V$. For an integer $c>8N^2$, the growth exponent $4N^2$ is less than $c$ and $c/(c-4N^2)\le3$. Layer integration now gives [Right-translate covering bound for norm balls](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering)

$$
\int_S \left(\frac{2}{u(s)}\right)^c d\nu(s)
\le 2^c\cdot 3^{2N^2}\cdot 3 V
\le16^cV .
$$

For the final step, $2N^2+1\le c$ gives $2^c3^{2N^2+1}\le6^c\le16^c$. The finite bound for the integral of the nonnegative measurable function also gives integrability. [How layer integration uses the volume growth exponent](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l97-integral_rpow_neg_le_of_layers) · [Lean source · Setting the growth exponent and bounding the constants](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=72#L63)

### L74 lintegral_decay_le

The preceding integrand is nonnegative and integrable, so viewing its ordinary integral as an extended nonnegative real number gives its nonnegative integral. Since $V$ is finite, convert the right side to the same number system to obtain $\int^-(2/u)^c\le16^cV$. [Lean source · Passing from the real integral bound to an extended nonnegative integral bound](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=77#L74)

### L83 rightRegularL2

On the unitary group $G$ of a diagonal form, define $(R_g f)(x)=f(xg)$. Right invariance of Haar measure makes this depend only on the $L^2$ equivalence class of $f$ and preserves the $L^2$ norm. Since $R_gR_h=R_{gh}$ and $R_1=1$, this is a representation by bounded linear operators. [Lean source · Right translation on $L^2$ and multiplicativity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=87#L81)

### L89 isUnitaryRep_rightRegularL2

Right translation preserves Haar measure and hence the $L^2$ inner product. This inner product is conjugate symmetric and gives positive squared norms for nonzero vectors. The operator norms of the translations are at most one, so the growth exponent can be zero. For strong continuity start with continuous, compactly supported $f$. When $g$ varies in a compact neighborhood $K$ and $\operatorname{supp}f\subseteq C$ for compact $C$, the supports of the translates lie in the compact set $CK^{-1}$. The translates are uniformly bounded, so pointwise continuity and dominated convergence give $L^2$ continuity. Continuous compactly supported functions are dense in $L^2$ and every right translation is an isometry, which extends continuity to every $L^2$ vector. [Lean source · Strong continuity, preservation of the inner product, and growth exponent zero](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=92#L89)
