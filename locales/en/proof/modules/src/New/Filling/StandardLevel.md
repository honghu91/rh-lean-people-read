# Standard finite-place lattice levels and their successive measures

Let $A$ be the semilocal algebra of the finite places and $R$ its integral ring. Normalize additive Haar measure by $\operatorname{vol}(R)=1$. Write $\mathrm{md}(a)$ for the volume multiplier of an invertible $a\in A^\times$, $\nu$ for Haar measure on the skew-adjoint part, and $\delta$ for a fixed invertible skew-adjoint element identifying the self-adjoint and skew-adjoint parts by multiplication. Write $J_{\mathrm{lat}}$ for the lattice Gram matrix. Put $o=\varrho$ for the number of hyperbolic pairs and $n=o+1$.

## Tail vectors and quadric measures

### L21 tailVector

Let $\pi\in A^\times$ and $N=\pi\bar\pi$. Given middle positive-definite coordinate $x$ and parameter $t$, form $x-(t/N)z$ in standard coordinates and multiply by the inverse of the finite lattice basis matrix to get the tail vector. [Lean source · Lattice coordinates of the tail vector](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=22#L20)

### L28 form_tailVector

Changing basis preserves the pairings. Since $x$ is orthogonal to $z$ and $h(z,z)=-N$, the tail vector has self-pairing $x^*x-t\bar t/N$. Pairing it with $z$ in the first argument gives $(-N)(-t/N)=t$. The lattice basis retains the same $z$, so this is the $z$ coordinate of the product by $J_{\mathrm{lat}}$. [Lean source · Recover the two pairings from the lattice Gram identity](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=32#L27)

### L34 continuous_tailVector

The tail vector is obtained from $(t,x)$ by a fixed matrix. Continuity of addition and multiplication gives continuity of the map. [Lean source · The tail vector is a continuous linear expression](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=35#L34)

### L40 HyperbolicBasis.eventually_mass_near_quadric_le

Let $\Phi$ be continuous, nonnegative, and compactly supported, and let $\mu_\lambda$ be the quadric measure at self-pairing $\lambda$. If $c>\int\Phi\,d\mu_{-N}$, weak continuity gives a neighborhood of $-N$ on which $\int\Phi\,d\mu_\lambda\le c$. Thus when the measurable set $S$ lies in a sufficiently small neighborhood of zero, this bound holds at each quadric with $\lambda+N\in S$. [Lean source · Uniform bound by continuity of the quadric disintegration](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=48#L37)

Change from $(x,t)$ to tail coordinates. The inverse lattice basis on the middle block has determinant $\bar\pi$, and $t\mapsto-t/N$ has determinant $-1/N$. The resulting modulus is $\mathrm{md}(\pi)^{-1}$. Thus the integral in the old coordinates equals the integral in the new coordinates times $\mathrm{md}(\pi)$. By the tail pairing identity, $x^*x-t\bar t/N+N\in S$ becomes $h(e,e)+N\in S$. [Lean source · Change-of-variables determinant and the original indicator](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=61#L49)

Disintegrate by self-pairing. With $\Gamma=\delta\lambda$, the allowed skew-adjoint parameters form $\delta(-N)+\{\Gamma':\delta^{-1}\Gamma'\in S\}$. Translation preserves $\nu$ and each quadric integral of $\Phi$ is at most $c$. Including the coordinate factor gives $\mathrm{md}(\pi)\,\nu\{\Gamma':\delta^{-1}\Gamma'\in S\}\,c$. [Lean source · Integrate the quadrics and translate the skew-adjoint parameter](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=56#L49)

[Lean source](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=61#L40)

## Integral lattice levels and their existence

### L70 Level.congGroup

The principal level $K(g)$ consists of integral unitary matrices for which $g^{-1}(u-I)$ is integral entrywise, where $g\in A^\times$ is the modulus. [Lean source · Definition of the principal congruence subgroup](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=70#L68)

### L75 IntegralPlace.IsLatticeLevel

The lattice level requires a unimodular $J$ and integral basis and self-adjoint modulus $g$. The box is the integral unitary group $K$, the vector ball is $R^r$, and the position set consists of conjugates of unipotents right-multiplied by $K(g)$. Of the two top-level measures, the middle unitary group measure gives $K$ mass one and the quadric measure gives $K$ mass at least $\operatorname{vol}(R^\times)$. There must also be an isotropic vector $u$ such that $h(u,\cdot)$ extracts the $z$ coordinate. [Lean source · Integrality, positions, and measures of a lattice level](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=82#L72)

### L86 IntegralPlace.IsStdLevel

A standard lattice level also requires $m+1$ hyperbolic pairs in the middle part, $\zeta_R(m)^n\le1+2^{-n}$, $m<9n$, and $|\iota|\ge13n$. The unitary group must have bi-invariant Haar measure. [Lean source · Additional conditions on a standard level](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=88#L84)

### L95 IntegralPlace.exists_isLatticeLevel

Assume $N$ and $g$ are integral and self-adjoint, with $k=|\iota|+2m+1$. In the middle lattice the special column $x_{k_0}/\bar\pi+z/N$ and $z$ give the Gram block

$$
\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}.
$$

Choose integral trace-one element $\tau$. The column change $\begin{pmatrix}-1&-N\tau\\0&1\end{pmatrix}$ turns the block into a standard hyperbolic plane. Of the remaining $k-1$ unit coordinates, keep $|\iota|$ orthogonal columns and pair the others. For each pair take $(e_i+c e_j,\ \tau e_i-\bar\tau c e_j)$ with $c\in R^\times$ and $c\bar c=-1$. Both columns are isotropic, their cross-pairing is $\tau+\bar\tau=1$, and their change of basis has unit determinant $-c$. This gives $m+1$ extra hyperbolic pairs in an integral basis. [Lean source · Construct the integral basis changes and verify each Gram block](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=107#L95)

The negative $x$ of the special lattice basis vector is isotropic, and $h(x,\cdot)$ gives the $z$ coordinate. Use the above hyperbolic coordinates to parametrize $h(e,e)=h(z,z)$ by $(t,w,a)$ with $t$ the $z$ coordinate and $a$ skew-adjoint. For almost every parameter $t$ is invertible in $A$. The Eichler orbit formula gives a measurable unitary $u_e$ with $u_e e=z$ fixing earlier levels. Push the parameter measure forward by $u_e$ to $\theta$. The map $u_e\mapsto u_e^{-1}z$ then pushes it to the quadric measure. [Realize the specified orbit point by the Eichler formula](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l263-integralplaceexists_eichler_orbitpoint_eq) · [Lean source · A measurable section of the quadric and its pushforward](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=126#L108)

When $t\in R^\times$ and the other parameters are integral, the vector in flat coordinates is integral and the divisor $t$ in the Eichler formula is a unit. Thus the constructed $u_e$ is integral. Its inverse is integral by the unimodular Gram formula with $u_e^*$. These parameters all map to $K$, giving $\theta(K)\ge\operatorname{vol}(R^\times)$. [Lean source · The integral parameters map into the integral unitary group](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=142#L134)

Take right Haar measure on the middle unitary group $\mathcal H$, normalizing $K\cap\mathcal H$ to have mass one, and push it to the full group. If $h,h_0\in\mathcal H$ both admit unipotents with $u h y$ and $u_0 h_0 y$ in $K$, take the quotient of the two products and separate the unipotent and $\mathcal H$ factors. This gives $h_0h^{-1}\in K\cap\mathcal H$. All such $h$ therefore belong to one right coset and have total mass at most one. This, the integral ball, compact integral unitary group, principal-level positions, and preceding isotropic vector give the required lattice level. [Lean source · Normalize the middle unitary measure and bound the coset](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=136#L115)

[Lean source](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=142#L95)

## Size layers and bounds for pairing values

### L148 IntegralPlace.IsStdLevel.gauge

Let $\alpha$ be an integral self-adjoint unit of $A$. Put $B_j=\{x:\alpha^j x\in R\}$ and $\Lambda=2/\mathrm{md}(\alpha)$. These are compact, satisfy $B_jB_l\subseteq B_{j+l}$, and are conjugation stable. The integral level data satisfy the size-one condition. As the integral ring has volume one, $\operatorname{vol}(B_j)=\mathrm{md}(\alpha)^{-j}$. For $u\in A^\times\cap B_j$, integrality of $\alpha^ju$ gives $\mathrm{md}(u)\le\mathrm{md}(\alpha)^{-j}\le\Lambda^j$. The quadric cone estimate at scale $\alpha^j$ gives $\zeta_R(m)$ times the corresponding modulus powers. Since $\zeta_R(m)\le2$, the hyperbolic dimension bound controls these powers by $\Lambda^{99n(j+1)}$. [Lean source · Define the size sets and check their volumes and cone measures](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=196#L148)

To bound a family of pairing values by one integrable function, take $x\in K$ and position $p=y^{-1}uy\,a$ with $u\in\mathcal U$ and $a\in K(g)$. Let $P_0$ be the middle orthogonal basis columns and $N_0=y x^{-1}P_0$. Given matrix $V_0$ of the extra $o$ equations, let $W$ consist of $w$ with $V_0w=0$ for which $x^{-1}P_0 w,\,(xp)^{-1}P_0w$ form a near pair. The first vector of a near pair is integral and the difference divided by $g$ is integral. Stack $V_0$, the dual hyperbolic rows of $N_0$, and the upper hyperbolic rows of $(u^{-1}-I)N_0$. An integral invertible column change makes these rows zero in its tail columns. Call the matrix of those columns $Y$. For integral $t$, we have $V_0Yt=0$. The shape of the remaining unipotent rows gives $(u^{-1}-I)N_0Yt=0$. Thus $(xp)^{-1}P_0Yt=a^{-1}x^{-1}P_0Yt$, and the principal level makes the two vectors a near pair. Hence $Y R^{\dim t}\subseteq W$. [Eliminate the specified columns by an integral change of basis](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l85-isvaluationpairexists_mul_clear_cols) · [Lean source · Construct free integral columns in $W$](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=176#L157)

For a vector $v$, put $p_v=Y^*v$ and let $\phi(v)$ be the volume of scalars $c$ for which $c p_v$ is integral, taking infinity if the designated coordinate is a nonunit as prescribed in Lean. If the coordinate is a unit, the content lemma gives a scalar $d$ with the integrality condition $c\in d^{-1}R$ and with $d$ an integral combination of the entries of $p_v$. Since $W$ contains $Y R^{\dim t}$, the pairing image $v^*W$ contains $\bar d R$. Thus its inverse volume is at most $\mathrm{md}(d)^{-1}=\phi(v)$. [Choose the vector content as an integral linear combination](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l195-integralplaceexists_content "Starts at the first subsection for these definitions or lemmas") · [Lean source · Bound the inverse volume of the pairing image](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=180#L177)

The difference of the pairings of two near pairs is integral after division by $g$. Indeed write $z_2=z_1-gb$ and $z_2'=z_1'-gb'$ to get

$$
g^{-1}\bigl(h(z_1,z_1')-h(z_2,z_2')\bigr)
=h(z_1,b')+h(b,z_1')-g h(b,b')\in R.
$$

Suppose multiplication by $c$ makes the pairing for every $w\in W$ such a difference. Taking $w$ among the columns of $Y$ shows that $c p_v$ must be integral. Thus these scalars also have volume at most $\phi(v)$. Integrate $\phi(v)^s$ over the region with $\alpha^j v$ integral, where $s=\mathrm{volumeExponent}$. There are $s+m+5$ free tail columns. The content integral is bounded by $\zeta_R(m)\mathrm{md}(\alpha)^{-j(|\iota|-s)}$. Since $|\iota|-s=3o+m+5$ and $m<9n$, this is at most $\Lambda^{99n(j+1)}$. [Lean source · Integral differences of near pairings and a common majorant](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=188#L180) · [Integral of a power of the content function over the lattice](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l216-integralplacelintegral_contentindex_pow_le)

## Mass of the principal subgroup in the successive convolutions

### L200 IntegralPlace.IsStdLevel.heisenbergMeasure_eq_floorModulus

At level $a<o$, use Heisenberg parameters a free vector $v$ and a skew-adjoint scalar $s$. Allow a left multiplication by some lower-level $u$. If the resulting matrix lies in $K(g)$, its $e_a^*$ column and the parameter formula give integrality of $v/g$ and $(s-\tau h(v,v))/g$. Integrality of $v/g$, $J$, $\tau$, and $g$ gives integrality of $\tau h(v,v)/g$, and then of $s/g$. Conversely, when both parameters are in the lattice times $g$, the explicit Heisenberg matrix is the identity modulo $g$ and the lower-level adjustment can be the identity. [Recover the Heisenberg parameters from the chosen column](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l21-sizemem_vecsofsize_of_heisenbergelem) · [Lean source · Divisibility by $g$ of both parameters characterizes the congruence](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=216#L200)

The free vector has $k+1+2(o-a-1)$ coordinates in $A$. Scaling each integral coordinate by $g$ contributes $\mathrm{md}(g)$ to its volume. The skew-adjoint coordinate contributes $\mathrm{md}(g)^{1/2}$ since $g$ is self-adjoint. Product measure gives the mass of the level as

$$
\mathrm{md}(g)^{\,k+1+2(o-a-1)+1/2}.
$$

[Lean source · Multiply the masses of the free and skew-adjoint coordinates](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=207#L203)

### L218 IntegralPlace.IsStdLevel.ascConv_unitaryLevel

Induct on $j$ for the increasing convolution of the first $j$ levels. The empty convolution has mass one at the identity. When adding level $j$, membership in the principal level requires existence of a lower unipotent adjustment and restrictions on the current parameters. Unfolding gives the existing principal-level mass for the former, and the preceding result gives the level $j$ modulus factor for the latter. This gives the product of the first $j$ factors. [Lean source · Unfold convolution and multiply the level factors](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=221#L218)

### L223 IntegralPlace.IsStdLevel.unfold_besselU

For a point $y$ measured by $\theta$, consider the unipotents $u$ satisfying $uyc\in K(g)$. If there is a solution, the solution set is one right coset of $\mathcal U\cap K(g)$, hence has its unipotent mass. Otherwise the inner mass is zero. Unfold convolution to multiply this mass by the $\theta$-measure of the corresponding positions, then insert the mass formula for the first $o$ levels. [Lean source · Split the unipotent convolution into principal mass and reachable positions](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=226#L223)

### L230 IntegralPlace.IsStdLevel.groupMeasure_boxSet_le

The group measure convolves the unipotent measure with the upper-level measures. For modulus $g=1$, the preceding result gives unipotent principal-level mass one. Thus $M(K)$ is the upper-level measure of positions movable into $K$ by unipotents. Take $\alpha=1$, so all size sets are $R$. The quadric cone bound and normalized integral volume give mass at most $\zeta_R(m)$ per level. The product estimate over $n$ levels gives $M(K)\le\zeta_R(m)^n\le1+2^{-n}$. [Per-level mass bounds give a product bound on the stacked measure](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l41-leveluppermeasure_isnear_le) · [Lean source · Take unit level and use the ideal zeta bound](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=235#L228)

### L240 IntegralPlace.IsStdLevel.le_stackMeasure_boxSet

For convolution factors $\sigma,\eta$, the subgroup property of $K$ gives $\sigma(K)\eta(K)\le(\sigma*\eta)(K)$. At the top the $\mathcal H$ measure is normalized to one, and the quadric factor gives at least $\operatorname{vol}(R^\times)$. This starts the induction at $l=o,i=0$. [Lean source · Bound the convolution from below on the integral subgroup](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=245#L240)

When descending one level at unit modulus, each additional Heisenberg factor has mass one on $K$. For Weyl measure, restricting its parameter to $R^\times$ makes the Weyl matrix and inverse integral and its density at least one. This factor contributes at least $\operatorname{vol}(R^\times)$ on $K$. Induction with the convolution bound gives $M_{l,i+2}(K)\ge\operatorname{vol}(R^\times)^{i+1}$ for $l+i=o$. [Lean source · Descend and add an integral-unit volume factor at each step](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=253#L246)

[Lean source](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=253#L240)

### L255 The level convolution is Haar measure

The full convolution measure is right invariant and thus a nonnegative extended-real multiple of the specified bi-invariant Haar measure. It is nonzero, so its factor is nonzero. The compact open integral group $K$ has strictly positive finite Haar mass. The upper bound on its convolution mass makes the factor finite. Hence the factor is positive and finite, so the convolution is itself a Haar measure. [The convolution is nonzero and right invariant](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l178-levelstackmeasure_mconv_dirac "Starts at the first subsection for these definitions or lemmas") · [Lean source · Determine the factor from the finite mass of $K$](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=258#L255)
