# Finite-place Bessel vectors, phase integrals, and the top-level kernel

Let $C=K(g)$ be the principal congruence subgroup, $K$ the integral unitary group, and $C\le Z\le K$. Write $M$ for Haar measure at the standard level, $\theta$ for the convolution of the upper-level measures, and $\eta$ for the unipotent convolution measure. The decomposition is $M=\eta*\theta$, and $v=\eta(C)$ is the product of the moduli of the unipotent levels. [Volumes by level and Haar measure](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean) · [Convolution decomposition of the group measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l193-levelstackmeasure_zero_eq)

The local forms combine into the finite-place sieve system. The top-level kernel also bounds blocks of rational amplitudes via the one-sided Siegel formula. [Construction of the finite-place sieve system](/proof/notes?file=src%2FNew%2FFilling%2FFiniteSystem.lean#l235-fillingisfillinglevelexists_finite_sievesystem)

## The phase function and the intermediate level

### L23 IntegralPlace.phase

Define $\chi_g(y)$ to be $\psi(\sigma(u)/g)$ if $y=uc$ with $u\in\mathcal U$ and $c\in C$, where $\sigma$ is the simple-root sum of the frame. If there is no such decomposition the value is zero. The phase identity below proves independence of the decomposition. [Lean source · Support and character value of the phase](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=24#L21)

### L30 IntegralPlace.exists_besselU_of_phase_ne_zero

If $\chi_g(y)\ne0$, the zero branch of the definition is excluded, so there is a $u\in\mathcal U$ with $u^{-1}y\in C$. [Lean source · Obtain the unipotent decomposition from a nonzero phase](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=31#L30)

### L33 IntegralPlace.norm_phase_le_one

On its support the phase is the value of a unit-circle-valued additive character. Elsewhere it is zero. Thus $|\chi_g(y)|\le1$. [Lean source · Absolute value bound for the phase](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=33#L33)

### L35 IntegralPlace.phase_eq

If $y=uc=u'c'$, then $u^{-1}u'=cc'^{-1}\in C$. Its simple-root sum is divisible by $g$, so $(\sigma(u')-\sigma(u))/g$ is integral. The self-dual additive character is trivial on the integral ring, hence the two decompositions give the same $\chi_g(y)$. [Lean source · The congruence and self-duality make the phase independent of the choice](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=39#L35)

### L41 IntegralPlace.phase_besselS_mul

Suppose $s\in\mathcal S$ and $s=uc$ with $u\in\mathcal U$ and $c\in C$. For $y=u'c'$ we have $sy=(su's^{-1})u\,cc'$. The group $\mathcal S$ normalizes $\mathcal U$ and this conjugation preserves the simple-root sum. Additivity of that sum gives $\chi_g(sy)=\psi(\sigma(u)/g)\chi_g(y)$. Conversely, a decomposition of $sy$ gives one for $y\in\mathcal U C$ by multiplying by $s^{-1}$ and using the same normalization. Thus the identity also holds off the support. [Lean source · Verify the Bessel transformation on and off the support](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=50#L41)

### L52 IntegralPlace.phase_mul_of_mem_unitaryLevel

If $c\in C$, then for every $u\in\mathcal U$ the condition $u^{-1}y\in C$ is equivalent to $u^{-1}yc\in C$. Hence $\chi_g(yc)=\chi_g(y)$. [Lean source · Right invariance under the principal subgroup](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=53#L52)

### L55 IntegralPlace.phase_besselU_mul

For $u\in\mathcal U$ apply the formula for $\mathcal S$ with $s=u$ and principal congruence factor one. It gives $\chi_g(uy)=\psi(\sigma(u)/g)\chi_g(y)$. [Lean source · Restrict the transformation law to the unipotent group](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=56#L55)

### L58 IntegralPlace.continuous_phase

The group $C$ is open, and the phase is constant on each translate $yC$. Thus it is locally constant and continuous. [Lean source · Right invariance implies local constancy](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=60#L58)

### L62 IntegralPlace.unitaryLevel_le_unitaryLevel_one

The principal level requires the matrix and its inverse to be integral. Hence $K(g)\subseteq K(1)=K$. [Lean source · The principal-level condition implies integrality](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=63#L62)

### L69 Level.IntermediateGroup

The intermediate subgroup $Z$ lies in the interval $C\le Z\le K$. [Lean source · The type of intermediate subgroups](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=69#L67)

### L73 Level.unipotentMass

Define $v$ as the product of the unipotent moduli from level $0$ through level $o-1$. Integration by levels identifies this product with $\eta(C)$. [Proof · Principal-level mass of the unipotent convolution](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l218-integralplaceisstdlevelascconv_unitarylevel) · [Lean source · Definition of the unipotent mass](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=73#L71)

### L78 Level.floorZeroForm

Define the bottom-level phase integral by

$$
Q(Z)=\int \left|\int_Z\chi_g(yxy^{-1})\,dM(y)\right|^2dM(x).
$$

This is an extended nonnegative real. [Lean source · Inner complex integral and outer nonnegative integral](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=79#L75)

### L82 Level.IntermediateGroup.Cosets

Write $C a$ for a right coset of $C$ in $Z$. The set of these cosets indexes the Bessel vector coordinates. [Lean source · Quotient by right cosets](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=83#L81)

### L85 The coset coordinate set is finite

The group $K$ is compact and $C$ is open, so the image of $K$ in the $C$-coset space is compact and discrete, hence finite. The group $Z$ lies between $C$ and $K$, and its coset coordinates form a subset of that finite set. [Lean source · Compactness and openness give finite relative index](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=87#L85)

### L91 Level.IntermediateGroup.massRatio

Define the mass ratio $\rho(Z)=M(Z)M(C)/v^2$. [Lean source · The two group volumes divided by the squared unipotent mass](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=92#L89)

### L96 Level.IntermediateGroup.besselVector

Choose a representative $a$ of $C a$ and define $W_{Ca}(y)=\chi_g(ya^{-1})$. Changing the representative right multiplies $ya^{-1}$ by an element of $C$, so the coordinate is independent of the choice. All coordinates together give the finite-dimensional Euclidean vector $W_Z(y)$. [Lean source · The finite Bessel vector indexed by cosets](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=97#L94)

### L99 Level.unipotentMass_ne_zero_and_ne_top

The mass at each level is a real power of the modulus of a unit and is strictly positive and finite. So is their finite product $v$. [Lean source · Each factor is nonzero and finite](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=100#L99)

### L102 Level.exists_of_inner_besselVector_ne_zero

If $\langle W_Z(x),W_Z(y)\rangle\ne0$, both entries in some common coordinate $Ca$ are nonzero. Choose $u,u'\in\mathcal U$ with $uxa^{-1},u'ya^{-1}\in C$. Then $ux\in Ca\subset K$, and $(ux)^{-1}(u'y)$ belongs to $a^{-1}Ca=C$ since $C$ is normal in $K$. [Lean source · A nonzero coordinate gives two unipotent moves and a principal congruence](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=109#L102)

### L111 Level.IntermediateGroup.isOpen

The subgroup $Z$ contains the open subgroup $C$, so $Z$ is a union of open cosets and is open. [Lean source · Containment of an open subgroup](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=112#L111)

### L117 Level.IntermediateGroup.exists_coset

If $y\in Z$, take the unique coset $d=Cy$. For any coordinate $Ca$, the condition $ya^{-1}\in C$ is equivalent to $Ca=Cy$, so this coordinate is $d$. [Lean source · Criterion for equality of right cosets](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=119#L117)

### L121 IntegralPlace.inv_md_eq_sqrt_genIndex_sq

For an idèle $u$, the reciprocal modulus is the generalized index $[u]$. Since $[u]\ge0$, it also equals $(\sqrt{[u]})^2$. [Lean source · Rewrite the reciprocal modulus in the extended nonnegative reals](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=122#L121)

## Pairing integrals and norms

### L126 IntegralPlace.IsStdLevel.groupMeasure_ne_top

The integral group $K$ is compact, and Haar measure is finite on compact sets. Thus every subgroup of it has measure at most $M(K)<\infty$. [Lean source · Bound by the measure of the compact integral unitary group](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=127#L126)

### L129 IntegralPlace.IsStdLevel.massRatio_ne_zero_and_ne_top

Both $C$ and $Z$ are open subgroups contained in $K$, so both have strictly positive finite Haar measure. The denominator $v^2$ is also positive and finite, giving $0<\rho(Z)<\infty$. [Lean source · Check the numerator and denominator of the mass ratio](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=131#L129)

### L133 IntegralPlace.IsStdLevel.floorZeroForm_on_congGroup

If $x\in C$ and $y\in Z\subset K$, normality gives $yxy^{-1}\in C$, so the phase equals one. The inner integral is $M(Z)$. Integrating its squared absolute value over $x\in C$ gives $M(Z)^2M(C)$. [Lean source · The phase is one on the principal subgroup](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=138#L133)

### L140 IntegralPlace.IsStdLevel.isCut_besselVector

Every coordinate of $W_Z$ is continuous with absolute value at most one, so the finite-dimensional vector function is measurable and bounded. The unipotent transformation law of the phase makes $W_Z$ transform coordinatewise with frequency $1/g$. If $W_Z(x)\ne0$, its self-inner product is nonzero. The decomposition from a nonzero pairing moves $x$ into $K$ by a left unipotent translation. This is the required cutoff support. [Lean source · Verify boundedness, the transformation law, and cutoff support](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=144#L140)

### L148 IntegralPlace.IsStdLevel.unipotentMass_mul_inner_besselVector

For $u\in\mathcal U$, if $uy\in Z$, take the unique coset $Ca$ with $uy=ca$. Then $W_{Ca}(y)=\psi(-\sigma(u)/g)$, and $yx a^{-1}=u^{-1}((uy)x(uy)^{-1})c$. The transformation law and cancellation of the character with its conjugate give

$$
W_{Ca}(yx)\overline{W_{Ca}(y)}=\chi_g((uy)x(uy)^{-1}).
$$

The coset indicators are zero at all other coordinates. If $uy\notin Z$, all of them vanish. Thus the integrand is the finite sum over $Ca$ with indicator condition $uy a^{-1}\in C$. [Lean source · The unique coset and cancellation of the two characters](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=170#L162)

For each $Ca$, the unipotents satisfying the indicator condition, if any, form one right coset of $\mathcal U\cap C$ of measure $v$. For $W_{Ca}(y)\ne0$ this coset exists. For $W_{Ca}(y)=0$ the coordinate product vanishes. Integrate term by term to get

$$
v\langle W_Z(y),W_Z(yx)\rangle
=\int_{\mathcal U}\mathbf1_Z(uy)\chi_g((uy)x(uy)^{-1})\,d\eta(u).
$$

[Lean source · Integrate over the finitely many cosets using the unipotent mass](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=161#L148)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=170#L148)

### L175 IntegralPlace.IsStdLevel.pairingNorm_mul_le_massRatio

Put $A(x)=\eta\{u:ux\in Z\}$. The preceding integral and $|\chi_g|\le1$ give $v|\langle W_Z(x),W_Z(y)\rangle|\le A(x)$. Since $Z\subset K$, any unipotents moving $x$ into the former lie in a single right coset of $\mathcal U\cap K$. If there are none their measure is zero. The unipotent mass at unit level is one, so $A(x)\le1$. Squaring gives $v^2|\langle W_Z(x),W_Z(y)\rangle|^2\le A(x)$. [Lean source · Bound the squared pairing by the phase bound and the unit-level mass](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=194#L175)

If $W_Z(x)\ne0$, choose $u_0\in\mathcal U$ with $k_x=u_0x\in K$. Any nonzero pairing with $x$ yields $ux\in K$ and $u'y=ux c$ with $c\in C$. Then $(u_0u^{-1}u')y k_x^{-1}=k_x c k_x^{-1}\in C$, so $y$ belongs to the set given by $y k_x^{-1}\in\mathcal U C$. Unipotent unfolding and right invariance of $M$ give this set $\theta$-measure $M(C)/v$. [Lean source · A principal-level position set bounds the support in the second variable](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=197#L186)

Integrate in $y$ over this support and then in $x$. The convolution $M=\eta*\theta$ gives $\int A(x)d\theta(x)=M(Z)$. The double integral of the squared pairing is at most $M(Z)M(C)/v^3$. Multiplying by $v$ gives $\rho(Z)$. [Lean source · The remaining integral is the convolution mass](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=185#L181)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=197#L175)

### L199 IntegralPlace.IsStdLevel.enorm_integral_phase_eq_upperPairing

The integrand is bounded on $Z$, and $M(Z)<\infty$, so it is integrable. Expand $M$ as $\eta*\theta$ and integrate first in the unipotent variable. The pairing formula gives $v\langle W_Z(y),W_Z(yx)\rangle$ for that integral. Integration against the upper measure $\theta$ gives the upper pairing at level zero. Taking absolute values gives the claimed factor $v$ between the two absolute values. [Lean source · Exchange integrals and substitute the unipotent pairing identity](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=205#L199)

### L210 IntegralPlace.IsStdLevel.inv_two_pow_le_groupMeasure

If the nonunit volume is at most $B^{-1}$ and $B\ge2$, the unit volume is at least $1-B^{-1}\ge1/2$. The lower bound from the layered convolution gives $M(K)\ge\operatorname{vol}(R^\times)^n\ge2^{-n}$. [Proof · Lower bound for integral group volume from the layered convolution](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l240-integralplaceisstdlevelle_stackmeasure_boxset) · [Lean source · Convert the nonunit upper bound to an integral group lower bound](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=213#L207)

### L218 IntegralPlace.IsStdLevel.exists_unit_mem_floorValues

Suppose a pairing $\langle W_Z(x),W_Z(z)\rangle$ is nonzero. For a given $y$, let $X$ be the matrix stacking $x^{-1}$ and $g^{-1}(x^{-1}-(xy)^{-1})$. The admissible vectors $w$ satisfy integrality of $Xw$ and have zero earlier dual coordinates $e_c^*$ for $c<a$. The set $\mathrm{floorValues}$ records their $i=e_a^*$ coordinate. Since $X$ has a left inverse from the first block, choose an invertible flag block triangular matrix $B$ with $XB$ primitive integral. [Lemma · Choose a flag-compatible basis making the columns primitive](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean source · Express the integrality of the near pair by a stacked matrix](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=223#L218)

Triangularity makes column $i$ of $B$ zero in the earlier dual coordinates. For any $w$ with the same zeros, the only contributing entry in row $i$ of $B^{-1}$ is the diagonal entry of row $i$, so $(B^{-1}w)_i=(B^{-1})_{ii}w_i$. With $w=Be_i$ this implies that $c=B_{ii}$ is a unit of $A$, with inverse the indicated inverse-matrix entry. The chosen column is admissible, so $c$ belongs to the coordinate set. If $Xw$ is integral, primitivity makes $B^{-1}w$ integral, hence $w_i\in cR$. The coordinate set has volume at most $\mathrm{md}(c)$. [Lean source · Use the flag conditions to read integrality in one coordinate](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=234#L223)

It remains to check $c\in R$. The nonzero pairing gives $u\in\mathcal U$ with $ux\in K$. Since $x^{-1}Be_i$ is integral, $u Be_i=(ux)x^{-1}Be_i$ is integral. The unipotent matrix preserves coordinate $i$ on vectors whose earlier dual coordinates vanish, by flag triangularity. Hence $c=(u Be_i)_i\in R$. [Lean source · Use the paired integral frame to show that the selected unit is integral](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=231#L229)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=234#L218)

### L238 IntegralPlace.IsStdLevel.exists_close_of_inner_ne_zero

The nonzero pairing gives $ux\in K$ and $vy=ux c$ with $u,v\in\mathcal U$ and $c\in C$. Both points lie in the box, and $g^{-1}(vy-ux)=ux\cdot g^{-1}(c-I)$ is integral. Integral vectors have size at most one in the gauge, so monotonicity also gives the required size two for the entries of the normalized difference. [Lean source · Express the normalized difference as an integral matrix times a principal-level difference](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=243#L236)

### L248 IntegralPlace.IsStdLevel.exists_gauge_depth_of_ne_zero

If the $\mathrm{formMajorant}$ is nonzero somewhere, each of the two pivot integrals has a nonzero term. The cutoff support and the upper-level translations give near pairs for the points before and after the Weyl moves. The leading-product integrality lemma therefore gives

$$
P_l=\prod_{i<l}p_i\in R,\qquad Q_l=\prod_{i<l}q_i\in R\qquad(0\le l\le j).
$$

Here the size-one set for the gauge of depth $\alpha=1$ is $R$. [Lemma · A nonzero pivot gives a pair of nonzero values on one row](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l18-levelexists_ne_zero_of_pivotmodulus) · [Lemma · The integral box forces integral leading products](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l150-sizeminors_mem_ofsize) · [Lean source · Take leading products for the two Weyl parameters](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=262#L248)

Set $\beta=\prod_{l=0}^j P_l$ and $\gamma=\prod_{l=0}^j Q_l$. Then $\beta/P_l,\gamma/Q_l$ are integral, and $\beta/p_i=(\beta/P_{i+1})P_i$ is integral, as is $\gamma/q_i$. Take $\alpha=g\overline{\beta\gamma}\,\beta\gamma$, which is integral and self-adjoint. After multiplication by $\alpha$, each of $P_l^{-1},Q_l^{-1},g^{-1},p_i^{-1}-q_i^{-1}$ is integral. These are the required size-one conditions for this gauge. [Lean source · Choose a self-adjoint depth clearing the two sets of denominators](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=269#L263)

All leading products are integral, so the two head weights equal $[\beta]^{K/2}$ and $[\gamma]^{K/2}$. The depth constant is $\Lambda=(2/\mathrm{md}(g))[\beta]^2[\gamma]^2$. Each base is at least one, and $4E\le K$ gives $2E\le K/2$. Consequently $\Lambda^E\le(2/\mathrm{md}(g))^K[\beta]^{K/2}[\gamma]^{K/2}$. [Definition of the head weight](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l145-finheadweight) · [Lean source · Compare powers of the depth and head weights](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=269#L255)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=269#L248)

## Integral denominator shells and frequency bounds

### L275 IntegralPlace.IsStdLevel.lintegral_shells_le

Let $s$ be the level volume exponent, $n=o+1$, and $\Gamma$ the gauge of integral self-adjoint depth $\alpha$, with $\Lambda=2/\mathrm{md}(\alpha)$. Suppose $j\le o$, both $p,q$ are heads of length $j$ for this gauge, and $g^{-1}$ has size one when $j\ne0$. Let the nonnegative function $f$ be bounded by the absolute majorant $\mathrm{formMajorant}$ of the layered integrals. Given $e$, assume that if $e<1$, then $f^2\le e^{2s}\mathcal D_j$ on the set of positions, where $\mathcal D_j$ is the weighted product of the two pairing-kernel self norms. The bound is

$$
\kappa_j(p,q)\int f\,dM
\le \min(1,e)^t\,\rho(Z)\,\Lambda^{10^9 n^4},
\qquad t+10^8n^4\le k .
$$

[Lean source · The two majorants and the target exponent](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=280#L271) · [Definition of the self-norm product](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l80-gaugeselfnormproduct)

If $f(x)\ne0$, the corresponding pivot integral is nonzero and some $y$ has $\langle W_Z(y),W_Z(yx)\rangle\ne0$. The nonzero pairing yields $u,v\in\mathcal U$ with $(uy)^{-1}(vyx)\in C$. Solving for the argument shows that $x$ is a conjugate of an element of $\mathcal U$ followed by an element of $C$, which is the position condition at a standard level. For such $x$, let $D(x)$ have first entry one and remaining entries those of $g^{-1}(x-I)$. The scalars making $aD(x)$ integral form a finite-index ideal $I=cR$, with $c\in R\cap A^\times$. Sort the positions into shells by this ideal. [Lean source · Nonzero pairings force the position condition](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=332#L329) · [Lean source · Define the shells by content ideals of the matrix entries](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=295#L281)

On the shell $cR$, put $D_0=(10n+1)99n$ and take $\sigma>0$ with $\sigma^{400n^2}=\mathrm{md}(c)\Lambda^{D_0}$. Suppose $\sigma<1$. Consider a nonzero pairing in the layered majorant, with the two required near pairs after the Weyl moves. If every remaining level has coordinate-value volume greater than $\sigma^2$, the value-set lemma gives a unit $d_a$ of $A$ in the integral ring at each such level with modulus above $\sigma^2$. Put $C_*=\prod_{a\ge j}d_a$ and take new depth $\alpha^{10n+1}\overline{C_*}C_*$. At that depth each $d_a^{-1}$ has size one because $C_*/d_a$ is integral. The head conditions and the near-pair conditions from the nonzero pairing supply the other hypotheses of the reconstruction lemma. It gives size $99n$ for $g^{-1}(x-I)$ in the new depth. The defining denominator condition on the shell then yields

$$
c^{-1}(\overline{C_*}C_*)^{99n}
\in B_{D_0}(\Gamma).
$$

Apply the modulus bound for the original depth to obtain $\mathrm{md}(C_*)^{198n}\le\mathrm{md}(c)\Lambda^{D_0}=\sigma^{400n^2}$. This contradicts $\mathrm{md}(d_a)>\sigma^2$ for all factors, since there are at most $n$ of them. If there are no remaining levels then $C_*=1$, also contradicting $\sigma<1$. Hence some level has coordinate-value volume at most $\sigma^2$. [Lemma · Reconstruct the integral depth of a matrix from the level value sets](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l215-gaugehasmatsize_sub_one_of_floorvalues) · [Lean source · The modulus product forces a level with small volume](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=328#L307)

Apply the layered majorant inequality with the small-volume conclusion when the shell parameter is less than one. At larger values the unrestricted mass estimate suffices. Combine the result with the given bound in terms of $e$. With $\delta=\min(1,\sigma,e)$ this gives $f^2\le\delta^{2s}\Lambda^{19998n}\mathcal D_j$. The factor $\Lambda^{19998n}$ absorbs the square of the bound on the single-level mass. Since $cD(x)$ is integral, the normalized matrix difference on this shell has size one at depth $\bar c c$. Apply the position integral estimate with depth constant $\Lambda'=2/\mathrm{md}(c)^2$. Using $v\,\mathrm{pairingNorm}(W_Z,W_Z)\le\rho(Z)$ bounds the weighted shell integral by the product of $\delta^s$, $\rho(Z)$, $\Lambda^{1500000n^3+9999n+1}$, and $(\Lambda')^{50000n^2}$. [Lemma · Bound the layered majorant using a level of small volume](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l368-gaugeformmajorant_sq_le) · [Lemma · Bound the position integral at a given depth](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l326-gaugelintegral_positions_le) · [Lean source · Substitute the depth and the pairing norm](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=310#L295)

Sum the shells with the ideal zeta bound. Multiplication by the shell weight $[R:I]^m$ contributes $\mathrm{md}(c)^{-m}$. Together with the power of $\Lambda'$ these factors are bounded by $2^{100000n^2}\mathrm{md}(c)^{-200000n^2}$, since $m\le50000n^2$ and the modulus of an integral element is at most one. The rank relation and $t+10^8 n^4\le k$ give $s\ge t+400n^2\cdot200000n^2$. Thus

$$
\delta^s
\le\min(1,e)^t\,\sigma^{400n^2\cdot200000n^2}
=\min(1,e)^t\,\mathrm{md}(c)^{200000n^2}\Lambda^{D_0\cdot200000n^2}.
$$

This cancels the negative modulus power in the shell weight. Divide again by the shell weights and sum, using $\zeta_R(m)\le2$. Since $\Lambda\ge2$, the remaining powers of two can be absorbed in powers of $\Lambda$. Its total exponent is at most $10^9 n^4$, giving the bound. [Proof · Sum the shells by the ideal zeta estimate](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l55-lintegral_le_idealzeta_mul) · [Lean source · Numerical exponents and cancellation of the modulus](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=333#L285)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=333#L275)

### L336 IntegralPlace.IsStdLevel.lintegral_formMajorant_ne_top

If the layered majorant vanishes identically, its integral is zero. Otherwise choose a depth valid for both $p,q$, take $\min(1,e)=1$ in the shell estimate, and let $f$ be the majorant itself. The right side is finite. On the left the head density $\kappa_j(p,q)$ is a finite product of powers of positive finite moduli. Dividing by it proves finiteness of the integral. [Lean source · Apply the shell estimate without extra decay](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=340#L336)

### L349 IntegralPlace.IsStdLevel.enorm_floorForm_le

Take $f=\mathrm{formModulus}$. The integral triangle inequality bounds the absolute value of the form by $\kappa_j\int f$, with $f\le\mathrm{formMajorant}$. A zero majorant gives the claim at once. Otherwise choose a depth $\alpha$ valid for both head parameters and put $\beta=\alpha^{200n^2}$. To use the shell estimate for frequency $\xi$, control both the local frequency and its denominator. [Lemma · The absolute value of the form is bounded by the modulus integral](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l178-levelenorm_floorform_le) · [Lean source · Choose a common depth for the head parameters](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=359#L349)

Assume the frequency $\xi\in A^\times$. For the constant weight one with $j=i+1$, the final head parameters supply the frequency $\xi=g^{-1}(p_i^{-1}-q_i^{-1})$. Take $\eta=\xi$ and $w=\beta$. The depth conditions give $\xi w\in R$, and the local bound for unequal head parameters gives $f^2\le[\eta]^{|\iota|}\mathcal D_j$. For a character weight the valuation-pair lemma gives $x,e_0\in R$ such that $\eta=\xi+(1-x)e_0\beta$ and $\xi^{-1}x$ are inverses, with $w=\xi^{-1}x\beta\in R$. Then $\eta-\xi\in\beta R$, $\xi/\eta=x\in R$, and $\xi w\in R$. On an argument of size $200n^2$, multiplication by $\eta-\xi$ gives an integral element, so the two frequencies give the same additive character there. Apply the local character estimate to get $f^2\le[\eta]^{|\iota|}\mathcal D_j$ in this case as well. Both choices satisfy

$$
\bigl(\min(1,\sqrt{[\eta]})\bigr)^2
\le\mathrm{md}(w)\mathrm{md}(\beta^{-1}).
$$

The right side equals $[\eta]$ in the character case and one in the unequal-head case. [Lemma · Local character estimate](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l389-gaugeformmodulus_sq_le_of_char) · [Lemma · Local estimate for unequal head parameters](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l421-gaugeformmodulus_sq_le_of_heads) · [Lean source · Choose frequency and denominator witnesses for the two weights](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=373#L360)

Put $a=\min(1,\sqrt{[\eta]})$. When $a<1$, the bound $s\le|\iota|$ gives $f^2\le a^{2s}\mathcal D_j$. Use the shell estimate with exponent $t+12$. Integrality of $\xi/\eta$ gives $[\xi]\ge[\eta]$. Also $wR\subseteq R\cap \xi^{-1}R$, hence

$$
a^{t+12}
\le [\xi]^{t/2}\bigl(\mathrm{md}(w)\mathrm{md}(\beta^{-1})\bigr)^6
\le [\xi]^{t/2}\operatorname{denomIndex}(\xi)^{-6}\Lambda^{1200n^2}.
$$

The shell factor $\Lambda^{10^9n^4}$ times this depth factor is at most $\Lambda^{2\cdot10^9n^4}$. Since $K\ge10^{10}n^4$, the head weight bound controls that power. Combining it with $\rho(Z)$ and the frequency and denominator factors gives the asserted upper bound. [Definition of the denominator index](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l94-denomindex) · [Lean source · Retain six powers of the denominator factor in the shell estimate](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=382#L374)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=382#L349)

### L387 IntegralPlace.IsStdLevel.floorZeroForm_le_main_term

Split the integral $Q(Z)$ into $x\in C$ and $x\notin C$. The first contribution is $M(Z)^2M(C)$. On the complement the integrand is the squared absolute value of the upper pairing at level zero, multiplied by $v^2$. Let $f$ be this squared absolute value restricted to the complement of $C$, and choose $j=0$, $p=q=1$, and $\alpha=1$. Then $\kappa_0=1$, $\Lambda=2$, and $f\le\mathrm{formMajorant}$. [Lean source · The exact principal-level contribution and the pairing on its complement](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=395#L389)

Put $e=\min(\operatorname{vol}(R\setminus R^\times),1/2)$. For a nonzero pairing with $x\notin C$, suppose every level value set has volume greater than $e$. Choose at each level a unit $d_a$ of $A$ lying in the integral ring with modulus at least the corresponding volume. If $d_a$ has no inverse in the integral ring, $d_aR$ lies in the nonunits and has additive index at least two. Thus $\mathrm{md}(d_a)\le e$, a contradiction. Every $d_a^{-1}$ is therefore integral. The reconstruction lemma with these units and the near pairs from the pairing gives integrality of $g^{-1}(x-I)$ in the depth-one gauge. Unimodularity of the Gram matrix then puts $x$ in $C$, again a contradiction. Thus outside $C$ some level has value-set volume at most $e$. [Lean source · The nonunit volume and index give the same bound](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=413#L403)

Use the pivot squared bound for a level of small volume, square again, and take the level-zero self norms to obtain $f^2\le e^{2s}\mathcal D_0$. Apply the shell estimate with exponent $t+1+n+10^9n^4$. The rank condition follows from $t+10^{10}n^4\le k$. Since $e\le1/2$, the extra decay absorbs $2^{10^9n^4}$. The complement contributes at most $v^2\rho(Z)\,e^{t+1}2^{-n}=M(Z)M(C)e^{t+1}2^{-n}$. Bound $e$ by the nonunit volume and add the principal-level contribution to get

$$
Q(Z)\le M(Z)M(C)\left(M(Z)+\operatorname{vol}(R\setminus R^\times)^{t+1}2^{-n}\right).
$$

[Lean source · Apply the shell bound on the complement and add the main term](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=415#L396)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=415#L387)

## Top-level correlations, energy, and positivity

### L425 Level.correlation

For Weyl parameters $p$ and a top-level element $\ell$, set

$$
\mathcal J(p,\ell)=\kappa_o(p,1)
\int W_Z(y)\otimes W_Z(\ell w_p^{-1}y)^*\,dM(y).
$$

Here $w_p$ is the Weyl element of length $o$, and $\kappa_o$ is the head density. [Lean source · The top-level correlation tensor](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=426#L423)

### L430 Level.topKernel

For a set $L\subset A$, the top kernel integrates $\langle\mathcal J(p,\ell),\mathcal J(q,\ell)\rangle$ over the top-level elements with $h(z,\ell^{-1}z)-p_o\in L$. The measure is the top-level stacked measure $M_{\mathrm{top}}$. [Lean source · Integrate in the specified range of the last pairing](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=431#L428)

### L436 Level.energy

Given a vector $e$, for each top-level element $\ell$ with $\ell^{-1}z=e$ integrate

$$
\int_{\mathcal H}\sum_a\bigl(\Re(v_a(h)^*R\,v_a(h))\bigr)^+\,d\mu_{\mathcal H}(h),
\qquad v_a(h)_p=\mathcal J(\omega_p,h\ell)_a .
$$

The energy is the infimum of these integrals, with value infinity if no such $\ell$ exists. [Lean source · Infimum over representatives of the orbit point](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=437#L433)

### L447 IntegralPlace.IsStdLevel.exists_gauge_isHead

For $r$ near $p$ or $q$ and $l\le o$, consider the continuous function $(a,r)\mapsto\bar a a(\prod_{i<l}r_i)^{-1}$. At $a=0$ it is zero and belongs to the open integral ring. Choose a common neighborhood for the finitely many $l$ and both parameter sequences. By density of the units choose one unit $a$ of $A$ in the resulting neighborhood of zero. Taking $l=0$ shows that $\alpha=\bar a a$ is integral, and it is self-adjoint. For the depth-$\alpha$ gauge the inverse leading products of every nearby $r$ have size one. [Lean source · Choose a unit in the common neighborhood of zero](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=451#L445)

### L455 IntegralPlace.IsStdLevel.eventually_correlation_eq

Use the preceding gauge, so $p'$ near $p$ satisfies the head condition. Shrink the neighborhood until every $p_i^{-1}p_i'$ is an integral unit, preserving the head density. Let $\ell'\in G_o$ approach the identity. Compare the integrands of $\mathcal J(p',\ell\ell')$ and $\mathcal J(p,\ell)$. If $W_Z(y)=0$, both vanish. If the first factor and either translated second factor are nonzero, the head condition and cutoff support put $y$ in the same compact set of matrices of bounded gauge size. This compact set is independent of $\ell$. [Lemma · Two nonzero cutoff vectors force a compact size bound](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l209-gaugehasmatsize_of_ne_zero) · [Lean source · Choose a common head neighborhood and keep the moduli fixed](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=464#L453)

On this compact set, openness of $C$ and continuity give a single neighborhood of $(p,1)$ in which every $(p',\ell')$ satisfies

$$
y^{-1}w_p\ell'w_{p'}^{-1}y\in C .
$$

Hence $\ell\ell'w_{p'}^{-1}y$ differs from $\ell w_p^{-1}y$ by right multiplication by an element of $C$. In a coordinate with representative $a^{-1}$ the difference is conjugated by $a\in Z\subseteq K$, so it remains in $C$. Right invariance makes every phase coordinate equal. Integrating gives $\mathcal J(p',\ell\ell')=\mathcal J(p,\ell)$ uniformly for all $\ell\in G_o$. [Lean source · Use openness uniformly on the compact set to identify the phase coordinates](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=469#L456)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=469#L455)

### L474 IntegralPlace.IsStdLevel.eventually_sum_packets_le_energy

Assume the units of $A$ are open and inversion is continuous at the identity. Let a finite nonempty family of elements $\ell_\theta$ send $e$ to $z$, and suppose $\ell_\theta\ell_{\theta'}^{-1}\in C$ and $n_\theta=n_{\theta'}$ together imply $\theta=\theta'$. Set $v_\theta(p)=\mathcal J(\omega_p,\ell_\theta)_{n_\theta}$. For orbit points $x=k y$ near $e$ with $k\in\mathcal H\cap C$, choose one reference $\ell_0$. Since $\ell_0 x$ is close to $z$, its $z$ coordinate is a unit of $A$. The Eichler orbit formula gives a transformation $a$ near the identity carrying $\ell_0 x$ to $z$. Put $r=\ell_0^{-1}a\ell_0$. Then $r x=e$, and $r$ belongs to the top-level group and tends to one. Take the neighborhood small enough for the preceding local constancy result to apply to the correlations for every one of the finitely many $\omega_p$. [Lemma · The Eichler orbit formula](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l263-integralplaceexists_eichler_orbitpoint_eq) · [Lean source · Construct a common orbit move near the identity](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=499#L483)

For any representative $\ell$ with $\ell y=z$, put $m_\theta=\ell_\theta r k$. It also sends $y$ to $z$, so $h_\theta=m_\theta\ell^{-1}\in\mathcal H$. For $h\in(\mathcal H\cap C)h_\theta$, write $h\ell=c\ell_\theta r k$ with $c\in\mathcal H\cap C$. Left multiplication by $\mathcal H\cap C$ preserves $W_Z$. This, commutation of $k$ with the Weyl elements, and left invariance of the Haar integral remove $c,k$ from the correlation. Local constancy then removes $r$. The energy coordinate $n_\theta$ is the value given by $v_\theta$. [Lean source · The correlation is constant on these integral cosets](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=508#L500)

Each coset has $\mu_{\mathcal H}$-measure $\mu_{\mathcal H}(C)$. If the same $h$ lies in two cosets with the same selected coordinate, then $\ell_\theta\ell_{\theta'}^{-1}=m_\theta m_{\theta'}^{-1}\in C$ and the assumption makes their indices equal. At each $h$ the selected contributions therefore come from distinct coordinates. Their integrals give the common lower bound $\mu_{\mathcal H}(C)\sum_\theta(\Re(v_\theta^*Rv_\theta))^+$ for every representative $\ell$. Take the infimum to get the energy bound. If no representative exists the energy is infinite and the bound holds. [Lean source · Sum using injectivity of the coset and coordinate pair](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=505#L500)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=508#L474)

### L513 IntegralPlace.IsStdLevel.floorForm_top_eq_integral

Set $\phi(a)=\psi(\xi h(z,az))$. Expand $\langle\mathcal J(p,\ell),\mathcal J(q,\ell)\rangle$ as a double integral in $x,y$ of the inner product of the two tensors. Apart from the head densities the integrand is

$$
\langle W_Z(x),W_Z(y)\rangle
\langle W_Z(\ell w_q^{-1}y),W_Z(\ell w_p^{-1}x)\rangle .
$$

Multiplicativity of the modulus makes the product of head densities $\kappa_o(p,q)$. Choose one gauge making $p,q$ heads. If the integrand is nonzero, both $x,y$ lie in the same compact set of matrices of bounded size. For fixed $x,y$, the upper-pairing integrability lemma bounds the absolute integral of the second pairing in $\ell$ uniformly. The first pairing is bounded on the compact set and $\phi$ has absolute value one. Thus the triple integral is absolutely integrable. [Lemma · Expand the tensor pairing as a double integral](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l218-gaugeinner_besselcorrelation) · [Lean source · Common compact support and integrability of the upper pairing](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=548#L516)

Write $M_{\mathrm{top}}=\mu_{\mathcal H}*\theta_o$ and decompose the group measure $M$ as the convolution of $M_{\mathrm{top}}$ with the lower $o$ levels. First substitute $y=x a$ using invariance of Haar measure. Then write $x=h\sigma b$, with $h,\sigma,b$ integrated against $\mu_{\mathcal H},\theta_o$ and the lower-level measure, respectively. For fixed $h,\sigma$, use right invariance of top-level Haar measure to write $\ell=k\tau(h\sigma)^{-1}$, with $k,\tau$ integrated against $\mu_{\mathcal H},\theta_o$. The top-level elements commute with $w_p,w_q$. Putting $z_0=k\tau w_p^{-1}b$ makes the second pairing $\langle W_Z(w_q^{-1}w_p z_0 a),W_Z(z_0)\rangle$. Since $h,k$ fix $z$, the weight becomes $\phi(\ell^{-1})=\phi(\sigma\tau^{-1})$. [Lean source · Decompose the measures and change variables](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=540#L522)

Absolute integrability permits the exchanges. First integrate in $h,k$ to identify the two upper pairings, then integrate in $\sigma,\tau$ to obtain the weighted top-level integrand. Finally integrate in $a,b$ and multiply by the head density. This is $\mathrm{floorForm}(o,p,q;\phi)$, so the weighted inner product of the top-level correlation tensors is integrable and has integral equal to that form. [Lean source · Reorder the absolutely convergent integrals and identify the form](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=556#L549)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=556#L513)

### L561 IntegralPlace.IsStdLevel.lintegral_energy_le_topKernel

Let $L$ be open, let $R$ be positive semidefinite, and let all $\omega_p$ have the same last parameter $t$. Then all matrix entries of the top kernel integrate over the same set. For each $\ell$ move the finite sum into the integral. With $v_a(p)=\mathcal J(\omega_p,\ell)_a$ the integrand is

$$
\sum_{p,q} R_{pq}\langle\mathcal J(\omega_p,\ell),\mathcal J(\omega_q,\ell)\rangle
=\sum_a v_a^*R\,v_a\ge0 .
$$

The previous lemma at zero frequency gives integrability of the unweighted inner products. Restricting to the common open integration set preserves integrability. Thus this linear combination of the top kernel entries is a nonnegative real. [Lean source · Expand in coordinates and apply positive semidefiniteness](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=574#L558)

Expand $M_{\mathrm{top}}=\mu_{\mathcal H}*\theta_o$. For a point $\sigma$ of $\theta_o$, put $e=\sigma^{-1}z$. Left multiplication by $h\in\mathcal H$ preserves $e$, so the integration condition depends only on $h(z,e)-t\in L$. The energy is the infimum over all representatives of $e$ and is at most the inner $\mu_{\mathcal H}$ integral for representative $\sigma$. Integrate against $\theta_o$ and push forward by the orbit point to the quadric measure. This bounds the energy integral by the real part of the nonnegative kernel combination. [Lean source · Bound the infimum by one representative and push the measure to the quadric](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=582#L573)

[Lean source](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=582#L561)

### L586 IntegralPlace.IsStdLevel.continuous_topKernel

Suppose $L$ is an open additive subgroup. For $p'$ near $p$, the difference $p_o'-p_o\in L$ keeps the integration set fixed. The two correlation tensors are locally constant in the parameters uniformly over the top-level element $\ell$. The kernel is therefore constant in a neighborhood of $(p,q)$, proving joint continuity. [Lean source · Keep the integration region fixed and use uniform local constancy](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=592#L584)
