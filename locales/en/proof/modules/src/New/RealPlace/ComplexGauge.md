# Haar normalization and sizes at a complex place

Write $k=|\kappa|$ and $n=\varrho+1$, and let $r$ be the rank of the full space. Let $G_1$ be the unitary group at the complex place, preserving the Hermitian matrix $J_1$.

### L18 RealPlaceSizes

The parameters satisfy $\rho=b^{6n+2}\ge8r$, $b\ge2$, $k=s+3n+2\ge n^7$, $s>10^9n^3$, and $\varrho\ge10^8$. These conditions bound the cutoff box and the powers in the later shell estimates. [Lean source · Numerical hypotheses](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=25#L15)

### L32 RealPlaceSizes.complexLevel

On the space remaining at the last level, take hyperbolic vectors $(1+\mathrm i)(x_{k_0}\pm z)/2$ and use the remaining $x_i$ for the orthonormal part. The compact measure $\mu_H$ is the pushforward of Haar probability measure under the embedding of the compact unitary group. It is right invariant under the embedded subgroup and has mass at most $1$ on any set. The final hyperbolic level measure $\theta_\varrho$ is the convolution of the cell coordinate distribution with $\mu_H$. Its orbit-point pushforward is the required quadric measure. [Complex hyperbolic basis](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l46-complexbasis) · [Measure at the top orbit point](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l131-map_orbitpoint_celllaw_top) · [Lean source · Measure data for the level at the complex place](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=41#L32)

Use $1$ as the scale unit, the open Euclidean ball of radius $1/4$ as the vector ball, and the unitary matrices of operator norm at most $\rho$ as the matrix box. Allow all group positions. The closure of the vector ball is compact, as is the matrix box inside the unitary group. These choices satisfy the topological and measurability conditions for a level. [Lean source · The ball, box, positions, and their properties](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=39#L33)

### L45 RealPlaceSizes.haarRatio

The level construction yields a right-invariant measure $\mathbb M$. The proportionality theorem for right-invariant measures gives $\lambda$ with $\mathbb M=\lambda\,dy$, where $dy$ is the chosen group Haar measure. The constant $\lambda$ takes values in the extended nonnegative reals, with its bounds proved below. [Right invariance of the group measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l188-levelismulrightinvariant_groupmeasure) · [Proportionality of right-invariant measures to Haar measure](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l205-exists_eq_smul_haar) · [Lean source · Choosing the proportionality constant](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=46#L43)

### L50 RealPlaceSizes.haarRatio_spec

Expand $\theta_\varrho*\cdots*\theta_0$ one level at a time. After removing the first $l$ hyperbolic levels, the Weyl distributions already extracted are on the left in increasing level order, the Heisenberg measures on the right, and the remaining levels between them. The induction uses commutation of higher-level subgroups with the earlier Weyl elements and the relation of the complex-place modulus $\operatorname{md}(c)=|c|^2$ to the cell densities. At $l=\varrho$ the Heisenberg convolution on the right is Haar measure on the Bessel unipotent group $\mathcal U$. In the full measure $\mathbb M$, this unipotent Haar measure is the left convolution factor and $\theta_{\rm all}=\theta_{\varrho+1}*\cdots*\theta_0$ is the right factor. Orbit unfolding and $\mathbb M=\lambda\,dy$ therefore give, for measurable left $\mathcal U$-invariant $f\ge0$, [Separating the Heisenberg measure from the stack](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l193-levelstackmeasure_zero_eq) · [Identifying orbit integrals from an unfolding formula](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l21-identdistrib_orbitmeasure_of_unfold)

$$
\int f\,d\theta_{\rm all}=\lambda\int_{\mathcal U\backslash G_1} f .
$$

[The Heisenberg convolution is unipotent Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean#l39-ascconv_heisenbergmeasure_eq_besselhaar) · [Lean source · Factoring the level measures and identifying the quotient measure](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=68#L54)

To bound $\lambda$, take $f$ to be the indicator of the group box of operator norm at most $2$. Its Haar integral is positive and finite, and the function is invariant under left and right translation by the compact unitary factors and under inversion. For the open-cell sectional integral use Bruhat coordinates

$$
Z=X^*\operatorname{diag}(c_0,\ldots,c_\varrho)Y,
$$

Here $X,Y$ are upper unitriangular. The Bruhat Jacobian is $\prod_{a<\varrho}|c_a|^{4(\varrho-a)}$. Computing the determinant and the leading principal minor of order $\varrho$ gives

$$
\mathfrak g(Z)=
\prod_{a<\varrho}|c_a|^2\,(|c_\varrho|^2-1).
$$

On the full-measure set where all $c_a$ are nonzero, the open-cell condition is exactly $|c_\varrho|>1$. Multiplying $c_G\mathfrak g(Z)^{k-1}$ by the Jacobian gives the product of the cell densities times $V_k/V_r$, where $V_j=\operatorname{vol}U(j)$. At an earlier level the exponent is $2(k-1)+4(\varrho-a)$. At the final level the density comes from the sphere area factor in $c_G$. It vanishes for $|c_\varrho|\le1$ since $k>1$. [Cell density at each level](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l90-celldensity) · [Jacobian in Bruhat coordinates](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l116-lintegral_bruhat_coords) · [Integral lower bound from the open cell](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l19-le_lintegral_of_gramsection) · [Lean source · Comparing the two densities in coordinates](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=102#L69)

The preceding factorization writes $\mathbb M$ as the cell distribution convolved with compact unitary measure and unipotent Haar measure on each side. Split the two unipotent measures into frame-fixing coordinates and upper triangular frame coordinates. Using inversion and conjugation, the latter give the Bruhat parameters $X,Y$. The remaining cell representative and $\gamma_Z$ have the same $Z$, so they differ by a frame stabilizer on each side. For fixed $X,Y$, Haar-preserving conjugation, translation, and inversion absorb the unipotent parts of the stabilizers into the two frame-fixing unipotent variables. Move the compact factors to the outside of the argument and absorb them by invariance of $f$. Thus for every left compact unitary element, the open-cell chart integral is at least $(V_k/V_r)\int f\,d\mathbb M$. The open-cell integral lower bound puts this quantity below $\int f\,dy$. Substitute $\mathbb M=\lambda\,dy$ and divide by the positive finite integral of the test function to obtain $\lambda V_k/V_r\le1$. The volume constants are positive, so $\lambda$ is finite. The full stack has $\mathbb M\ne0$, hence $\lambda>0$. [Coordinate decomposition of the unipotent Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l239-shapebesselhaar) · [Bessel subgroup conjugation preserves the Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l54-measurepreserving_conj_bessel) · [The convolution of the level measures is nonzero](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l200-levelstackmeasure_ne_zero) · [Left and right stabilizers for a common Gram matrix](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean#l66-exists_eq_mul_gramsection_mul) · [Lean source · Absorbing the stabilizers by a change of variables](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=111#L103)

[Lean source](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=111#L50)

### L113 The full level measure at a complex place is Haar

The preceding formula gives $\mathbb M=\lambda\,dy$ and $0<\lambda<\infty$. Multiplication by a positive finite constant preserves the Haar property, so $\mathbb M$ can be used for changes of positions that require Haar measure. [Lean source · Rescaling Haar measure by a positive finite constant](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=114#L113)

### L126 exists_orthonormal_ker_lintegral_le

Suppose $C$ has $D=s+1+3n$ columns and rank at most $3n$, with $4\le L$ and $D\le L$. Choose a unitary eigenbasis $Q$ for $C^*C$. Since $\ker(C^*C)=\ker C$, choose $s+1$ orthonormal columns from the zero eigenspace to form $O$. Then $CO=0$ and $O^*O=I$. [Lean source · Choosing the required columns in the zero eigenspace](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=135#L123)

If each coordinate of $u$ satisfies $|u_i|\le L^j$, then each coordinate of $Q^*u$ has absolute value at most $D L^j\le R=L^{j+1}$ since the entries of a unitary matrix have absolute value at most one. This change preserves Lebesgue measure. Separate the $s+1$ coordinates belonging to $O$ from the other $3n$ coordinates. Put $t=\|O^*u\|^2$. The radial measure on the selected part is $\pi^{s+1}t^s\,dt/s!$ and $t\le LR^2$. Outside the null set $t=0$, the integrand $(36/t)^s$ cancels the $t^s$ in the radial density, leaving $\pi(36\pi)^s/s!\le4\exp(144)<4\cdot3^{144}$. The integration interval has length at most $LR^2$ and the remaining coordinates have volume at most $(\pi R^2)^{3n}$. Using $L\ge4$, the product is at most $L^{145+(3n+1)(2j+3)}\le L^{198n(j+1)}=(L^2)^{99n(j+1)}$. [Measure formula for the squared radius](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l53-measurepreserving_normsq_spheredensity) · [Lean source · Unitary change of variables and radial integration](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=152#L135)

[Lean source](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=152#L126)

### L154 RealPlaceSizes.ten_le

The rank $r$ of the full space is at least $1$. Thus $\rho\ge8r$ gives $\rho\ge4$. [Lean source · The rank lower bound implies the scale lower bound](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=155#L154)

### L158 RealPlaceSizes.gauge

Given $L\ge\rho$, take $B_j=\{z\in\mathbb C:|z|\le L^j\}$ and $\Lambda=L^2$. The bounds for scalar products, negation, conjugation, and finite coordinate sums follow from the modulus and triangle inequality. The coefficients of $J_1$ and the complex hyperbolic basis have size $1$. Entries in the matrix box have modulus at most its operator norm bound $\rho$, and coordinates in the vector ball have modulus at most $1/4$. Also $\operatorname{md}(z)=|z|^2$ and $\operatorname{vol}(B_j)=\pi L^{2j}\le\Lambda^{j+1}$. These verify the compactness, modulus, and box conditions of the gauge. [Lean source · Using the complex modulus for size and volume bounds](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=172#L157)

To bound the mass of the pure hyperbolic null quadric, take flat coordinates $(t,w,\mathrm i a)$ where $t$ is the second coordinate of a hyperbolic pair, $w$ contains the other coordinates, and $a$ is real. After division of the first coordinate by $t$, its imaginary part is $a$, since the other term is a real Hermitian quadratic value divided by $2|t|^2$. If the absolute values of the output coordinates are at most $R=L^j$, then $|t|\le R$ and $|a t|\le R$, so $|t|\le 2R/\sqrt{1+a^2}$. For fixed $a$ the mass in the $t$ variable is at most $4\pi R^2/(1+a^2)$. Integrate in the real variable $a$, using that the Cauchy density integrates to $1$, to obtain $4\pi^2R^2$. The vector $w$ has at most $2\varrho$ complex coordinates, each in a disk of radius $R$. Multiplying the volumes and using $L\ge4$ gives total mass at most $\Lambda^{99n(j+1)}$. [Formula for the flat coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l118-placeflatchart) · [Lean source · From the bound on the imaginary part to a Cauchy integral](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=184#L173)

Construct a common bound for the two volume conditions. Given $x$ in the box, a position $y$, and an additional linear constraint $v$, let $e$ be the matrix of the orthonormal part. Stack $v$, $Nx^{-1}e$, and $N(xy)^{-1}e$ into $C$, where $\ker N$ is the positive-one eigenspace of $J_1$. Each of the last two constraints has at most $n$ rows, and $v$ has $\varrho$ rows, giving rank at most $3n$ for $C$. Take $O$ from the previous bound and put $r_u=\|O^*u\|^2$ and $\phi(u)=36/r_u$. For $r_u=0$, set $\phi(u)=+\infty$, so both upper bounds on volumes hold automatically. The preceding estimate bounds the integral of $\phi^s$. [Orthonormal kernel columns and their radial integral bound](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l126-exists_orthonormal_ker_lintegral_le) · [Lean source · Constructing a subspace satisfying three linear constraints](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=193#L185)

Suppose $r_u>0$. Given $|t|\le\sqrt{r_u}/9$, take $w=O(t O^*u/r_u)$. Then $\bar u\cdot w=t$ and $\|w\|\le1/9$. The vectors $x^{-1}ew,(xy)^{-1}ew$ have zero component in the negative eigenspace. Since the group elements preserve the Hermitian form, both Euclidean norms are at most $1/9$. Their difference has norm at most $2/9<1/4$, so $w$ satisfies the admissibility conditions for the gauge. The image under the inner product contains the disk of radius $\sqrt{r_u}/9$, so its reciprocal volume is at most $81/(\pi r_u)\le36/r_u$. [Lean source · Constructing an admissible vector with the prescribed inner product](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=205#L194)

For the second volume condition use an admissible $w$ attaining $\bar u\cdot w=\sqrt{r_u}/9$. For any qualifying $c$, the quantity $|\bar c\,\bar u\cdot w|$ is bounded by the difference of two Hermitian pairings of nearby vectors. Expand the difference as two pairings. The first vectors and the differences between the two pairs have norms below $1/4$, while the remaining second vector has norm below $1/2$. The pairing bound for $J_1$ gives at most $1/16+1/8$ for the absolute difference, so $|c|\le3/\sqrt{r_u}$. The area of this disk is at most $36/r_u$, giving the same bound $\phi$ as for the first condition. [Norm bound for the Hermitian pairing](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l77-norm_inner_j%E2%82%81_le) · [Lean source · A single inner product value bounds every $c$](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=214#L206)

[Lean source](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=214#L158)
