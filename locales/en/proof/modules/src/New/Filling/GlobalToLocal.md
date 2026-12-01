# Localization at level zero and the reduction of the Bessel subgroup

Let $T$ be a finite conjugation-stable set of places, $E_T=\prod_{w\in T}E_w$, and let $\operatorname{ev}_T$ take the components of a finite adele at $T$. Matrix integrality requires integral entries of both the matrix and its inverse. We express the global level as local conditions, then compute the reduction image of the Bessel subgroup using local unipotent measure. [Component extraction and integrality away from selected places](#l28-fillingisintegraloff "Starts at the first subsection for these definitions or lemmas")

The global principal level is the reduction kernel at the chosen places. The link of a term on the big cell determines its middle block. [Proof · Describe the principal congruence level by reduction](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l154-principallevel_eq_unitarylevel) · [Proof · A big-cell link determines the middle block](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l96-fillinglink_big_cell_eq_iff)

## Integrality away from selected places and congruence

### L28 Filling.IsIntegralOff

A matrix $x$ is integral outside $T$ if all entries of it and its inverse lie in the local integer ring at every place outside $T$. This makes $x$ a lattice automorphism at every place outside $T$. [Lean source · Definition of integrality away from the chosen places](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=28#L26)

### L32 Filling.cosetAmplitude

Fix classes $c,c'$, residue parameter $s$, and rational term $\gamma$. For each pair $(u,u')$ in the rational Bessel unipotent group, include the amplitude if $h_c^{-1}uh_c$ is integral outside $T$ and $u\gamma(u')^{-1}$ remains a term of $(c,s,c')$. The other contributions are zero. The sum over the ordered pairs gives the amplitude of the double coset. [Lean source · Two indicator conditions in the amplitude sum](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=34#L30)

### L41 Filling.toPlaces

Extract the local components at $T$ entrywise from a finite adelic unitary matrix. Conjugation stability of $T$ makes this commute with conjugate transpose. The lattice Gram matrix goes to the local lattice Gram matrix. The unitary identity is preserved, giving a group homomorphism to the unitary group over $E_T$. [Lean source · Unitary homomorphism from local component extraction](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=42#L39)

### L46 Filling.IsFillingLevel

A local lattice level $F$ has the decompositions and Haar normalizations of a standard level. Its additive character is the global character restricted to $T$, and its modulus is the image of the finite adelic modulus $g$ in $E_T$. These conditions match the local phases and reductions to the same global terms. [Lean source · Character and modulus of a standard filling level](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=49#L44)

### L52 eventually_mem_integralOff

A finite adele $a$ has only finitely many nonintegral components. Let $T_a$ be their set. For every finite $T$ containing $T_a$, the element $a$ is integral outside $T$. [Lean source · Finite set of nonintegral components](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=53#L51)

### L57 eventually_isIntegralOff

The matrices $x$ and $x^{-1}$ have finitely many entries. Take the union of the nonintegral places of every entry. For any $T$ containing it both matrices are integral outside $T$. [Lean source · A common finite set for the entries of both matrices](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=58#L55)

### L63 exists_places_integralOff

For a finite set $T_0\subset E^\times$, take a common set of the nonintegral places of all $t,t^{-1}$, of $g^{-1},N^{-1}$, and of the two lattice basis-change matrices. Adjoin the places prescribed in advance and their conjugates. The resulting $T$ is conjugation stable, contains the prescribed places, and makes all those quantities integral outside $T$. This gives arbitrarily large eligible sets $T$. [Lean source · Take the conjugation closure for all eventual integrality conditions](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=67#L60)

### L71 ratToInf_weylElem_mul

Fix an archimedean place $v$. The frame scales for hyperbolic pair $a$ are $s_a=\kappa_v^{o-a}/\sqrt N$ and $s_a^{-1}$. Express $w_p:e_a\mapsto p_a e_a^*,\ e_a^*\mapsto\bar p_a^{-1}e_a$ in this frame to get

$$
e_a\longmapsto s_a^2\Phi_v(p_a)e_a^*,\qquad
e_a^*\longmapsto (s_a^2\overline{\Phi_v(p_a)})^{-1}e_a .
$$

The remaining basis vectors stay fixed. This is the Weyl element for parameter $s_a^2\Phi_v(p_a)$. Since $\mathrm{ratToInf}$ is a group homomorphism, the image of $w_p\sigma$ is this Weyl element times the image of $\sigma$. [Definition of the two columns of a Weyl element](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l45-weylon "Starts at the first subsection for these definitions or lemmas") · [Lean source · Change the Weyl matrix to archimedean coordinates](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=74#L71)

### L78 exists_toPlaces_eq

For a local unitary matrix $y$, take the finite matrix $x$ agreeing with $y$ at $T$ and equal to the identity outside $T$. It is $I+\operatorname{ext}_T(y-I)$, where $\operatorname{ext}_T$ extends the difference by zero. Extend $y^{-1}$ in the same way for the inverse. Conjugation stability makes the extension commute with conjugate transpose, so the unitary identity holds at $T$ and elsewhere. The matrix $x$ is integral outside $T$. If $y$ belongs to the unipotent part $\mathcal U$ or the degree-zero part $\mathcal H$, the identity satisfies the required block conditions at the remaining places, so $x$ belongs to the respective global subgroup. [Lean source · Extend by the identity at all other places](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=89#L76)

### L91 mem_unitaryLevel_iff

The unitary level modulo $u$ requires integral $x,x^{-1}$ and integral entries of $u^{-1}(x-I)$. The global condition gives the local level modulo $u_T$ at $T$ and integrality outside $T$. Conversely, with $x,x^{-1}$ integral outside $T$ and $u^{-1}$ integral there, so is $u^{-1}(x-I)$. Together with the conditions outside $T$, the local conditions at $T$ give precisely the global level. [Lean source · Split matrix integrality by place](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=94#L91)

### L96 mem_latStabilizer_iff

Take $u=1$. Globally and locally the unitary level of modulus $1$ is the lattice stabilizer, since integrality of $x$ implies integrality of $x-I$. Thus global stabilization is equivalent to integrality outside $T$ and membership in the local lattice stabilizer at $T$. [Lean source · The level of modulus one is the lattice stabilizer](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=97#L96)

### L102 exists_isFillingLevel

Let $T$ be conjugation stable. Put $A=E_T$, write $\mathcal O_T$ for its integral ring, and set $\psi_T=\mathrm{charOnPlaces}(T)$. Choose an integral skew-adjoint unit $i$ and integral trace-one element $\tau$ with $i^2=-1$, $\bar i=-i$, and $\tau+\bar\tau=1$. Normalize Haar measure $\nu$ on the skew-adjoint part so the integral set has measure $1$. The map

$$
(a,b)\longmapsto \tau i a+b
$$

has inverse $z\mapsto(-i(z+\bar z),\,\bar\tau z-\tau\bar z)$. Both directions preserve integrality, identifying the product of the two integral skew-adjoint sets with $\mathcal O_T$. Haar normalization makes it send $\nu\otimes\nu$ to additive Haar measure on $A$. [The skew-adjoint unit and trace-one element](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l86-isadelic) · [Lean source · The decomposition and compatible Haar normalizations](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=116#L105)

The ring $\mathcal O_T$ is self-dual for $\psi_T$. Each integral tuple at $T$ is the restriction of a global integral adele. Thus pairing $a\in A$ to $1$ with every element of $\mathcal O_T$ is equivalent to its zero extension pairing to $1$ with every global integral adele. Global self-duality then gives $a\in\mathcal O_T$. Define the modulus as the inverse generalized index. For units it is the product of local absolute values, so the determinant gives the Haar multiplier of a matrix change of variables. Almost every tuple has all local components nonzero. The product of the factors $1+\sqrt{|x_w|^{-1}-1}$ gives a locally integrable majorant for the inverse square root of the modulus. Finally the indicator of $\mathcal O_T$ is continuous and integrable, and self-duality identifies its Fourier transform with itself. Thus the Plancherel constant can be $1$, giving the required local structure. [Global self-duality](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l142-forall_selfdualchar_mul_eq_one_iff) · [Integrable local square-root bound](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l76-locallyintegrable_sqrt_inv_norm) · [Lean source · Verify the finite-place structure](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=143#L117)

Apply the local lattice level existence result. The parameters $N,g$ are rational integers and $k=(k-6o-13)+2(3o+6)+1$, so we can take $3o+6$ extra hyperbolic pairs and an orthogonal part of dimension $k-6o-13$. A standard level also needs ideal zeta and rank bounds. The local zeta sum is bounded by the global integral-adele zeta sum. From $(o+1)[E:\mathbb Q]\le2^{2o}$, its $(o+1)$st power at exponent $3o+5$ is at most $1+2^{-(o+1)}$. The bound $k\ge1000(2o+2)$ suffices for $3o+5<9(o+1)$ and $k-6o-13\ge13(o+1)$. [Lattice level at the specified modulus](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l95-integralplaceexists_islatticelevel) · [Local ideal zeta is bounded by global ideal zeta](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l57-idealzeta_locprod_le) · [Bound a power of the ideal zeta sum](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l111-idealzeta_intadeles_pow_le)

The local unitary group also needs bi-invariant Haar measure. Globally take an integral orthogonal basis for the unimodular Hermitian lattice, then project the part integral outside $T$ to $T$. Every local matrix lifts by the identity outside $T$, and this lift preserves that integrality region by both left and right multiplication. The lattice stabilizer criterion identifies the inverse image of the local integral level there with the global integral level. Restriction and pushforward of Haar measure then show that the inverse of the local left Haar measure is also left invariant, giving right invariance as well. This gives a standard filling level of modulus $g_T$ and additive character $\psi_T$. [Integral orthogonal basis for a unimodular lattice](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l83-exists_orthonormal_%C3%B4) · [Restriction and pushforward of Haar measure](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l27-map_restrict_haar_eq) · [Lean source · Construct the level and invariant measures](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=155#L144)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=155#L102)

## Block decomposition on the Bruhat big cell

### L159 termPosition_floorGroup_spec

Suppose $\sigma$ fixes all $e_a,e_a^*$ in the hyperbolic pairs, and set $L=\mathrm{termPosition}(c,c',\sigma)$. In rational coordinates $L$ is obtained from $\sigma$ by multiplying on the left by the inverse class basis of $c$ and on the right by the class basis of $c'$. Both bases fix the hyperbolic pairs and $z$, so $L$ fixes the pairs, and the right basis leaves $z$ unchanged in the computation of $Lz$. Write $\sigma z=\omega+az$ with $\omega\in X_0$. Then $t=\langle z,\sigma z\rangle=-Na$. The inverse left class representative sends $\omega$ to $c^{-1}\omega$ and fixes $z$. The remaining inverse lattice basis writes $c^{-1}\omega-tz/N$ in lattice coordinates, namely $\mathrm{tailVector}(\bar\pi,t,c^{-1}\omega)$. This is $\mathrm{orbitPoint}(\mathrm{top},L^{-1})=Lz$. [Class bases and relative position](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l57-classbasis "Starts at the first subsection for these definitions or lemmas") · [Lean source · Compute the tail coordinates](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=169#L159)

Preservation of the Hermitian norm gives $\bar\omega\cdot\omega-N|a|^2=-N$. Multiplying by $N$ and substituting $a=-t/N$ gives $N\bar\omega\cdot\omega=t\bar t-N^2$. The class basis fixes the hyperbolic pairs and the Weyl element $w_p$ fixes the remaining block. Their actions therefore commute, giving $\mathrm{termPosition}(c,c',w_p\sigma)=w_{p_f}L$ where $p_f$ is the finite adelic image of $p$. [Lean source · Take the norm of the $z$ column and commute the Weyl element with the basis](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=173#L170)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=173#L159)

### L178 exists_hasSum_cosetAmplitude

Suppose the amplitude sum of link $\Lambda$ is nonzero and all leading minors of terms of $(c,s,c')$ are nonzero. A nonzero sum gives a term $\gamma_0$, whose position matrix represents residue $s$ in the lattice stabilizer. The Bruhat decomposition writes $\gamma_0=u_0 w_{p_0}\sigma u_0'^{-1}$ with $u_0,u'_0\in\mathcal U$ and $\sigma$ fixing the hyperbolic pairs. The two unipotent actions preserve links, and the link of $w_p\sigma$ depends only on $\sigma$. Thus $\Lambda=\mathrm{link}(w_p\sigma)$ for every $p$. [Bruhat big-cell decomposition](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l517-fillingexists_big_cell_decomp) · [The middle block determines the link](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l96-fillinglink_big_cell_eq_iff) · [Lean source · Choose a term and a middle block](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=190#L184)

Write $t=\langle z,\sigma z\rangle$. The full frame determinant of $w_{p_0}\sigma$ is $t\prod_a(p_0)_a$. The nonzero leading minor therefore gives $t\ne0$. The frame discriminant is $(\prod_a(p_0)_a\overline{(p_0)_a})(t\bar t-N^2)$ and is invariant under both unipotent actions. As the chosen term belongs to $\mathrm{termsOfLink}(\Lambda)$, the discriminant is nonzero, so $t\bar t-N^2\ne0$. The preceding norm identity shows $|\Phi_v(t)|^2-N^2\ge0$. A field embedding preserves nonzero elements, so this is strictly positive at each place. [Frame matrix and discriminant in the big cell](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l87-fillingframedisc_weylelem_mul) · [Lean source · Obtain the strict inequality from the nonzero discriminant](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=205#L189)

Parameterize the link block by $(p,u,u')\mapsto u w_p\sigma u'^{-1}$, retaining only terms in $(c,s,c')$. Every such term has a Bruhat decomposition, and the common link forces its middle block to be $\sigma$, giving surjectivity. Big-cell uniqueness for fixed $\sigma$ gives injectivity. Pull back the amplitudes, using zero on inadmissible parameters. Absolute summability of the original amplitudes gives absolute summability of the pullback. Grouping by $p$ gives $L_p$ with $\sum_p L_p=A_\Lambda(c,s,c')$. [Uniqueness of the big-cell parameters](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l545-fillingbig_cell_unique) · [Absolute summability of the amplitudes](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l110-summable_amplitude) · [Lean source · Reindex and group by Weyl parameter](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=212#L192)

For a fixed $p$, the cut sum $\mathrm{cosetAmplitude}_T(w_p\sigma)$ further requires $\mathrm{termPosition}(c,c,u)$ integral outside $T$. Every fixed $u$ eventually satisfies this condition. The cut terms therefore converge to their uncut values, with an absolutely summable majorant given by those uncut terms. Dominated convergence gives $\lim_T\mathrm{cosetAmplitude}_T(w_p\sigma)=L_p$. [Lean source · Dominated convergence for each $p$ as $T$ increases](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=208#L205)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=212#L178)

## The local modulus and the orders of reduction images

### L214 tailVector_evalPlaces

The tail vector is the inverse lattice basis applied to $x-tz/(\pi\bar\pi)$ in standard coordinates. Conjugation stability of $T$ makes $\operatorname{ev}_T$ preserve addition, multiplication, and conjugation. It maps the invertible basis and its inverse to the local basis and its inverse. Entrywise component extraction thus gives the tail vector for $\pi_T,t_T,x_T$. [Definition of the tail vector](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l21-tailvector) · [Lean source · Extract components through the matrix operations](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=217#L214)

### L222 IntegralPlace.md_evalPlaces_rpow_half

Let $x\in E^\times$ with $x$ and $x^{-1}$ integral outside $T$. Let $I_T(x)$ be the generalized index for the integral ring at $T$ scaled by $x$. The product formula inequality gives $\sqrt{I_T(x)}\le\prod_v|\Phi_v(x)|$. Applying it to $x^{-1}$ and using $I_T(x^{-1})=I_T(x)^{-1}$ and $\Phi_v(x^{-1})=\Phi_v(x)^{-1}$ gives the reverse inequality. The modulus at the finite places is the inverse generalized index, so

$$
\mathrm{md}(\operatorname{ev}_T x)^{1/2}
=I_T(x)^{-1/2}
=\left(\prod_v|\Phi_v(x)|\right)^{-1}.
$$

[Product formula bound for the generalized index](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l134-sqrt_genindex_le_prod_norm) · [Lean source · Bound the element and its inverse](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=229#L222)

### L231 IsFillingLevel.mem_principalLevel_iff

The global principal level is the unitary level of modulus $g$. The local standard level uses modulus $g_T$. Apply the decomposition for modulus $u$ with $u=g$, using integrality of $g^{-1}$ outside $T$. Thus $x$ is in the global principal level exactly when $x$ is integral outside $T$ and $x_T\in K_T(g)$. [Lean source · Local characterization of the global congruence condition](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=233#L231)

### L235 IsFillingLevel.reduction_eq_iff

Suppose $k,l$ are in the global lattice stabilizer. Their reductions coincide exactly when $k^{-1}l$ is in the reduction kernel, the global principal level. The quotient is integral outside $T$, so the preceding result makes this equivalent to $k_T^{-1}l_T\in K_T(g)$. [Lean source · Equality of reductions is a kernel condition](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=238#L235)

### L240 IsFillingLevel.psi_simpleRootSum_eq_unipotentChar

The simple-root sum is a sum of matrix entries and commutes with component extraction. If $x$ is integral outside $T$, those entries are integral outside $T$ and remain so after multiplication by $g^{-1}$. The zero extension of $g_T^{-1}\mathrm{simpleRootSum}(x_T)$ differs from $g^{-1}\mathrm{simpleRootSum}(x)$ by an integral finite adele. The self-dual character takes value $1$ on the difference, so the local character equals the global unipotent character. [Compatibility of local and global characters](/proof/notes?file=src%2FNew%2FFilling%2FGlobalSieve.lean#l26-fillingcharonplaces "Starts at the first subsection for these definitions or lemmas") · [Lean source · Compute the phase on the simple-root coordinates](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=243#L240)

### L245 IsFillingLevel.md_g

The positive rational integer $g$ has absolute value $g$ at each archimedean place. Since $g$ and $g^{-1}$ are integral outside $T$, the local modulus identity at $g$ gives $\mathrm{md}(g_T)^{1/2}=g^{-f}$. Squaring gives $\mathrm{md}(g_T)=g^{-2f}$. [Lean source · Apply the modulus identity to $g$](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=247#L245)

### L249 IsFillingLevel.g_pow_mul_unipotentMass

At level $l$ the local unipotent factor is $\mathrm{md}(g_T)^{k+1+2(o-l-1)+1/2}$ for $0\le l<o$. The unipotent mass is therefore

$$
\prod_{l=0}^{o-1}\mathrm{md}(g_T)^{k+1+2(o-l-1)+1/2}
=g^{-2f o(k+o+1/2)}
=\mathrm{unipOrder}^{-1}.
$$

Each factor is positive and finite, and multiplication by $\mathrm{unipOrder}$ gives $1$. [Single-level modulus](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l89-levelfloormodulus) · [Lean source · Sum the exponents over the levels](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=253#L249)

### L258 IsFillingLevel.card_reducedImage_mul

Suppose measure $\mu$ is carried up to a null set by the $T$-components of points of $B$ integral outside $T$, and is invariant under right translation by those components. For each $s$ in the reduction image $\overline B$, take a representative $k_s\in B$ in the global lattice stabilizer. The local cosets $K_T(g)k_{s,T}^{-1}$ are disjoint. An intersection would give $k_{s,T}^{-1}k_{t,T}$ in $K_T(g)$, hence $s=t$ by the reduction criterion. The $\mu$-measure of each coset is $\mu(K_T(g))$. [Lean source · Choose reduction representatives and check disjointness](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=264#L255)

For almost every $z=x_T$ under $\mu$, the point $x\in B$ is integral outside $T$. If $z$ lies in $K_T$, then $x$ is in the global lattice stabilizer. Choose $s$ as the reduction of $x^{-1}$, giving $z k_{s,T}\in K_T(g)$ and placing $z$ in that coset. The cosets are all contained in $K_T$, so they partition $K_T$ up to a null set for $\mu$. Additivity gives

$$
\mu(K_T)=|\overline B|\,\mu(K_T(g)).
$$

[Lean source · Cover the local group and multiply the common measure by the count](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=269#L265)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=269#L258)

### L275 card_reducedImage_besselS

Choose $T$ large enough to construct the local standard level. Let $\mu_{\mathcal U}$ be the convolution of the Heisenberg measures of all hyperbolic levels. It is carried by the local $\mathcal U$ and right invariant under $\mathcal U_T$. Each local $\mathcal U$ point lifts to a global $\mathcal U$ point integral outside $T$. Apply the coset formula to $B=\mathcal U$. The standard-level convolution formulas give $\mu_{\mathcal U}(K_T)=1$ and $\mu_{\mathcal U}(K_T(g))=\mathrm{unipOrder}^{-1}$. Therefore $|\overline{\mathcal U}|=\mathrm{unipOrder}$. [The successive convolution masses of the unitary levels](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l218-integralplaceisstdlevelascconv_unitarylevel) · [Lean source · Apply the coset formula to the unipotent subgroup](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=290#L275)

Every element of the Bessel subgroup factors as $u h$ with $u\in\mathcal U,h\in\mathcal H$. If $u h$ lies in the lattice stabilizer, block integrality puts $h$ there, and then so is $u=(u h)h^{-1}$. Thus multiplication $\overline{\mathcal U}\times\overline{\mathcal H}\to\overline{\mathcal S}$ is surjective. If $\bar u=\bar h$, then $u^{-1}h$ belongs to the principal level. Block congruence puts $h$ at the principal level too, so both reductions are the identity. Trivial intersection of the images gives injectivity of multiplication. Thus

$$
|\overline{\mathcal S}|=|\overline{\mathcal H}|\,|\overline{\mathcal U}|
=|\overline{\mathcal H}|\,\mathrm{unipOrder}.
$$

[The block congruence descends to the degree-zero factor](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l65-besselh_apply_eq_or "Starts at the first subsection for these definitions or lemmas") · [Lean source · Multiplication bijects the two images with the full image](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=296#L285)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=296#L275)

## Unfold local correlation integrals into amplitude sums

### L302 IsFillingLevel.correlation_smul_eq_cosetAmplitude

Set $\gamma=w_p\sigma$, $L=\mathrm{termPosition}(c,c',\gamma)$, and $L_c(u)=\mathrm{termPosition}(c,c,u)$. Suppose $L$ is integral outside $T$ and the two local coset representatives satisfy $k_T^{-1}ab^{-1}\in K_T(g)$. Right-translate the finite integral variable by $a$. Haar invariance gives local phases $\phi(x_T)$ and $\phi(\xi_T)$, with local Bessel phase $\phi$, a lift $x$ integral outside $T$, and $\xi=L^{-1}x k$. The second phase uses right $K_T(g)$ invariance of $\phi$. The point $\xi$ is also integral outside $T$. The tensor integrand for the finite and archimedean integrals, apart from the fixed head factor, is $\phi(x_T)\overline{\phi(\xi_T)}\,K_\gamma(y)$. [Coordinates of the finite Bessel vector](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l96-levelintermediategroupbesselvector) · [Right principal-level invariance of the phase](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l52-integralplacephase_mul_of_mem_unitarylevel) · [Lean source · Identify the finite Weyl element and change the integration variable](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=351#L338)

Let $\beta_c$ denote the class cutoff and set

$$
B_c(x,u;y)=1_{L_c(u)x\in K(g)}\,\beta_c(u_\infty y)
\qquad (u\in\mathcal U(E)).
$$

If $\phi(x_T)\ne0$, then $x_T$ lies in some $u_TK_T(g)$. Lift $u_T$ to a unipotent point integral outside $T$, then approximate by rational unipotents to obtain $v\in\mathcal U(E)$ with $L_c(v)^{-1}x\in K(g)$. Thus $L_c(u)x\in K(g)$ exactly when $uv\in\mathcal U_c(g)$. Reindex by $u=w v^{-1}$ and use the class cutoff partition to get $\sum_u B_c(x,u;y)=1$. Whenever the congruence condition holds, $\phi(x_T)=\chi_{\mathcal U}(u_f)^{-1}$. Indeed $\phi(L_c(u)_T x_T)=1$, and left multiplication by a unipotent contributes its simple-root character. The degree-zero class representative leaves that sum unchanged. [Rational approximation in the unipotent group](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l152-fillingexists_rat_approx_unipotentchar_eq) · [Class cutoff partition identity](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l507-fillingtsum_classcutoff_eq_one) · [Lean source · Compute the phase and show the cutoff sums to one](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=332#L310)

For $u,u'\in\mathcal U(E)$ put $\gamma'=u\gamma u'^{-1}$. The two conditions $L_c(u)x\in K(g)$ and $L_{c'}(u')\xi\in K(g)$ hold precisely when $L_c(u)$ is integral outside $T$, $L_c(u)_T x_T\in K_T(g)$, and $\gamma'$ is a term of $(c,\bar k,c')$. Set $A=L_c(u)x$ and $D=L_{c'}(u')\xi$. Then $\mathrm{termPosition}(c,c',\gamma')=A k D^{-1}$. When $A\in K(g)$, normality of $K(g)$ in the lattice stabilizer makes reduction of $\gamma'$ equal to $\bar k$ exactly when $D\in K(g)$. The first two conditions express $A\in K(g)$ outside $T$ and inside $T$, respectively. [Lean source · Equivalence of the two descriptions of the cutoff conditions](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=360#L349)

The archimedean Bessel kernel then satisfies

$$
K_{\gamma'}(u_\infty y)
=\chi_{\mathcal U}(u_f)^{-1}\chi_{\mathcal U}(u_f')\,K_{\gamma}(y)
=\phi(x_T)\overline{\phi(\xi_T)}\,K_{\gamma}(y).
$$

The cutoff of the second class is evaluated at $u'_\infty\gamma_\infty^{-1}y$. Hence the local tensor integrand expands pointwise into a sum over $u,u'$ with the two factors $B_c(x,u;y)$ and $B_{c'}(\xi,u';\gamma_\infty^{-1}y)$. For a nonzero integrand both families sum to $1$. If the integrand vanishes, every summand also vanishes. [The Bessel kernel under unipotent translation](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l46-besselkernel_besselu_mul) · [Lean source · Expand pointwise as a product of two cutoff sums](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=369#L361)

Each term's finite integral is the measure of $K_T(g)$. Changing the archimedean variable by $y\mapsto u_\infty y$ gives the amplitude of $\gamma'$. Big-cell uniqueness makes $u,u'\mapsto\gamma'$ injective, so the absolute sum is bounded by the original absolutely summable amplitudes times the finite measure of $K_T(g)$. This justifies interchanging summation and integration. The resulting sum is $M(K_T(g))\,\mathrm{cosetAmplitude}_T(\gamma)$, times the fixed head density restored at the end. [Lean source · Extract the level volume and check absolute integrability](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=376#L370) · [Lean source · Integrate each summand](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=345#L333)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=376#L302)
