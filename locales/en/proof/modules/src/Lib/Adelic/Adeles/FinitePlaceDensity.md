# Projection to finite places, vector content, and quadric density

For a finite set of places $S$, put $E_S=\prod_{w\in S}E_w$ and $\mathcal O_S=\prod_{w\in S}\mathcal O_w$. The projection $\operatorname{ev}_S$ and the extension-by-zero map $j_S$ split the finite adeles into parts inside $S$ and outside $S$. We compute the Haar factor for projection and then use lattice indices and Fourier orthogonality to handle local and global quadratic conditions. [Mathematical explanation · The extension-by-zero section of projection](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean)

Fourier orthogonality below uses the finite character adjusted by the different. [Mathematical proof · Self-duality of the integral finite adeles under the adjusted character](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [Mathematical explanation · The ring of integers in a product of local completions](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean)

To bound the volume of the zero quadric, disintegrate the ambient Haar integral along the level sets of the form. [Mathematical proof · Disintegration of measure in flat coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l210-placeisdisintegration_quadricmeasure)

## Projection, integrality, and the product formula

### L24 integralOff

Define $B_S=\{x\in\mathbb A_{E,f}:\forall w\notin S,\ x_w\in\mathcal O_w\}$. This subring is the intersection of the inverse images of the local rings of integers at all the places outside the set. [Lean source · Defining integrality outside the set by coordinate preimages](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=24#L23)

### L27 ratToPlaces

Embed $a\in E$ diagonally in the finite adeles and then take the coordinates in $S$. The resulting ring map is the product of the completion embeddings of $E$ into the $E_w$. [Lean source · Composing the diagonal map with projection to the finite places](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=27#L26)

### L30 Filling.ratIntegralOff

The preimage of $B_S$ in the number field is the ring of $S$-integers. Thus $a\in E$ belongs to that ring exactly when it is integral at every finite place outside $S$. [Lean source · Pulling integrality outside the set back to the number field](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=30#L29)

### L32 mem_integralOff

Expand the intersection in L24 coordinatewise. Membership of $x_w$ in the local ring of integers is equivalent to $v_w(x_w)\le1$, so these inequalities need only be checked for $w\notin S$. [Lean source · Expanding the local integrality condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source#L32)

### L34 isOpen_integralOff

The additive group of $B_S$ contains the compact open subgroup $\widehat{\mathcal O}_E$. It is a union of cosets of $\widehat{\mathcal O}_E$, so it is open. [Lean source · An additive subgroup containing an open subgroup is open](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=35#L34)

### L37 evalAt_adeleOfLocal_of_notMem

For $w\notin S$, extension by zero gives $(j_S(x))_w=0$. [Lean source · Evaluating a coordinate outside the specified set](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=38#L37)

### L40 adeleOfLocal_mem_integralOff

The extension-by-zero map has every outside coordinate equal to zero, and zero belongs to each $\mathcal O_w$. Hence its image lies in $B_S$. [Lean source · Checking integrality using the zero coordinates outside the set](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=41#L40)

### L43 adeleOfLocal_evalPlaces_mul

Inside $S$, both $j_S(\operatorname{ev}_S(b)a)$ and $b\,j_S(a)$ have component $b_w a_w$. Outside $S$, both are zero. Thus the adeles are equal. [Lean source · Computing multiplication and extension by zero coordinatewise](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=44#L43)

### L46 mem_Ô_iff

Integrality everywhere amounts to two conditions. At the places in $S$ it says $\operatorname{ev}_S(x)\in\mathcal O_S$, and at the remaining places it says $x\in B_S$. [Lean source · Splitting the integrality conditions into the two sets of places](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=47#L46)

### L49 locProd_O_eq_map_evalPlaces

Projecting an integral finite adele gives an element of $\mathcal O_S$. Conversely, extend any $a\in\mathcal O_S$ by zero. The result is everywhere integral and projects to $a$. Thus the image of the integral adeles is exactly $\mathcal O_S$. [Lean source · Lifting an integral tuple by extension by zero](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=50#L49)

### L52 sub_adeleOfLocal_mem_iff

The adele $x-j_S(\operatorname{ev}_S x)$ is zero at the places in $S$ and retains the original components $x_w$ elsewhere. Thus it is everywhere integral exactly when $x$ is integral outside $S$. [Lean source · Evaluating the difference in the two sets of coordinates](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=53#L52)

### L55 Openness of the units in the finite local product

In a finite product of local fields an element is invertible exactly when each coordinate is nonzero. Each coordinate's nonzero locus is open, so the unit locus is open. Inversion is continuous there coordinatewise, so the underlying-element map is an open embedding. [Lean source · The open embedding of the units in the finite local product](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source#L55)

### L57 idealZeta_locProd_le

Projection gives a surjection $f:\widehat{\mathcal O}_E\to\mathcal O_S$. For each finite-index ideal $I\subset\mathcal O_S$, the inverse image $f^{-1}I$ has the same index by the isomorphism of quotient rings. Distinct ideals $I$ have distinct inverse images. This embeds the nonnegative summands of $\zeta_{\mathcal O_S}(\mu)$ among those of $\zeta_{\widehat{\mathcal O}_E}(\mu)$, giving the inequality. [Lean source · Pulling back ideals along the surjection while preserving their indices](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=63#L57)

### L67 map_evalPlaces_restrict_volume

Restrict finite-adele Haar measure to the open subgroup $B_S$. Projection surjects onto $E_S$ and its kernel is the compact product of the local rings of integers outside $S$. The pushforward is a positive multiple of Haar measure on the local product. The preimage of $\mathcal O_S$ in $B_S$ is $\widehat{\mathcal O}_E$. Since $\operatorname{vol}_{E_S}(\mathcal O_S)=1$, the factor is $\operatorname{vol}(\widehat{\mathcal O}_E)$. [Lean source · Using the section for surjectivity and evaluating the Haar factor on the integral part](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=71#L65)

### L73 denomIndex_ne_zero

The denominator index is $[\mathcal O_S:\mathcal O_S\cap a^{-1}\mathcal O_S]$. Here $a^{-1}\mathcal O_S$ denotes the inverse image under multiplication by $a$, for any $a$. Multiplication is continuous, so the intersection is an open subgroup of the compact group $\mathcal O_S$. An open subgroup of a compact group has finite positive index, giving the claim. [Lean source · An open subgroup in a compact group has finite positive index](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=74#L73)

### L76 locallyIntegrable_sqrt_inv_norm

Choose a local uniformizer $\pi$ and put $\lambda=\|\pi\|\in(0,1)$. The real square-root term is zero when $\|x\|\ge1$. On the shell $\{x:\|x\|=\lambda^j\}$ it is at most $\lambda^{-j/2}$, and the measure of that shell is at most $\operatorname{vol}(\pi^j\mathcal O_w)=\lambda^j$. Thus the sum of shell integrals is at most $\sum_{j\ge0}\lambda^{j/2}<\infty$. The singleton at zero is Haar-null. The constant one is integrable on compact sets, so $1+\sqrt{\|x\|^{-1}-1}$ is locally integrable. [Lean source · Bounding the square-root term by local Haar scaling](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=89#L76)

### L92 Finset.StarStable

For a CM field $E$, require that $w\in S$ implies that the conjugate place $\bar w\in S$. Since conjugation is an involution, it permutes $S$. [Lean source · Defining stability of a finite set of places under conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=92#L91)

### L101 CM conjugation on the local product

When $S$ is stable under conjugation, the output at $w$ is the result of applying the local conjugation isomorphism to $x_{\bar w}$. The local maps preserve the ring operations. Applying the operation twice returns both the original place and the original element, giving a ring involution. [Lean source · Restricting componentwise conjugation to a stable set of coordinates](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=103#L99)

### L105 star_evalPlaces

Projecting to $S$ and then conjugating has the same coordinate formula as conjugating on all finite places and then projecting to $S$. [Lean source · Compatibility of the local projection with conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source#L105)

### L107 adeleOfLocal_star

Conjugation permutes the coordinates inside and outside $S$ separately. In the inside coordinates both maps apply local conjugation, and in the outside coordinates both give zero. Thus extension by zero commutes with conjugation. [Lean source · Comparing both orders using stability under conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=110#L107)

### L114 Continuity of conjugation on the local product

Each output component is a projection followed by a continuous local conjugation isomorphism. Thus conjugation on the finite product is continuous. [Lean source · Composing a continuous isomorphism and a projection at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=115#L112)

### L118 Adelic structure of the product of local integer rings

The ring $\mathcal O_S$ is a finite product of compact open local rings of integers and is invariant under local conjugation. Their product forms a valuation pair. By surjective projection, the skew unit, trace-one element, and element of relative norm minus one in the global integral ring give elements of $\mathcal O_S$ satisfying the same equations. This gives the required adelic ring structure. [The conditions on an integral adelic ring](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l86-isadelic) · [Lean source · Restricting the Weil data and valuation pair to the finite product](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=120#L117)

### L123 genIndex_eq_inv_prod_norm

If $x$ is a unit, multiplication by $x$ scales Haar measure componentwise in $E_S$ by total factor $\prod_{w\in S}\|x_w\|$. The generalized index is the reciprocal of this factor, giving

$$
\operatorname{genIndex}(x)=\left(\prod_{w\in S}\|x_w\|\right)^{-1}.
$$

If any coordinate vanishes, $x$ is a nonunit. In Lean both the generalized index and the inverse of the zero product are zero in this case. [Lean source · Using product Haar scaling for units and checking the zero values for nonunits](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=128#L122)

### L134 sqrt_genIndex_le_prod_norm

Let $0\ne y\in E$ be integral outside $S$. The outside absolute values are at most one, so incorporating them into the product over $S$ can only decrease it. Taking reciprocals and using the product formula at finite places gives

$$
\operatorname{genIndex}(\operatorname{ev}_S y)
\le\prod_{w\ \mathrm{finite}}\|y_w\|^{-1}
=|N_{E/\mathbb Q}y|.
$$

At the infinite places of a CM field there is one representative of each complex conjugate pair. Thus $|N_{E/\mathbb Q}y|=\prod_{v\mid\infty}|\Phi_v(y)|^2$. Taking square roots gives the result. [Lean source · Using integrality outside the set and the global norm formula](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=141#L130)

## Modulus and vector content

### L145 IntegralPlace

The data for a finite place include a semilocal ring $A$, a compact open ring of integers $R$, and normalized volume. The ring $R$ is self-dual for the additive character $\psi$, which means $\psi(ra)=1$ for every $r\in R$ exactly when $a\in R$. The trace-one element $\tau$, the skew unit $\delta$, and its inverse lie in $R$. The set of integral skew elements has volume one, the Plancherel constant $c$ is one, and the modulus $\operatorname{md}$ is the reciprocal of the generalized index. [Lean source · The conditions of integrality, self-duality, and modulus normalization](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=149#L143)

### L154 IntegralPlace.R

Write $R$ for the compact open ring of integers in the finite-place data. [Lean source · Denoting the specified ring of integers by $R$](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=154#L153)

### L160 IntegralPlace.volume_setOf_mul_mem

The set $\{x:ux\in R\}$ is the preimage of $R$ under multiplication by $u$. The Haar pushforward factor for multiplying by $u$ is $\operatorname{md}(u)^{-1}$. As $\operatorname{vol}(R)=1$, the measure of the preimage is $\operatorname{md}(u)^{-1}$. [Lean source · Applying the multiplication pushforward to the integral ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=162#L160)

### L164 IntegralPlace.exists_ideal_cardQuot_eq

If $u$ is invertible and $u\in R$, take the principal ideal $I=uR\subseteq R$. Its image in $A$ is $\{x:u^{-1}x\in R\}$. This ideal is open, so it has finite positive index in the compact ring $R$. Its index is $\operatorname{genIndex}(u)=\operatorname{md}(u)^{-1}$. [Lean source · Choosing the principal ideal and computing its quotient cardinality](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=168#L164)

### L170 IntegralPlace.skewMeasure_setOf_mul_mem

When $u=\bar u$, multiplication by $u$ preserves the skew subspace. On that subspace the Haar pushforward factor for multiplying by $u$ is $\operatorname{md}(u)^{-1/2}$. Evaluate on the normalized set of integral skew elements to obtain $\nu_{\rm skew}\{b:ub\in R\}=\operatorname{md}(u)^{-1/2}$. [Haar scaling under multiplication on the skew subspace](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l153-placemap_skewmeasure_mul_unit) · [Lean source · Evaluating the measure of the integral skew elements](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=172#L170)

### L174 IntegralPlace.intVectors_open_compact_vol

The set $R^\iota$ is a finite product of compact open sets, hence compact and open. Its product Haar volume is $\prod_{i\in\iota}\operatorname{vol}(R)=1$. [Lean source · Finite product topology and measure for integral vectors](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=176#L174)

### L178 IntegralPlace.md_le_volume

Apply L160 to $u^{-1}$ to get that $uR$ has volume $\operatorname{md}(u)$. If $uR$ lies in the prescribed set, monotonicity gives the lower bound. [Lean source · Applying the volume formula to the inverse unit and using inclusion](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=179#L178)

### L181 IntegralPlace.md_le_one

The condition $u\in R$ gives $uR\subseteq R$. Thus $\operatorname{md}(u)=\operatorname{vol}(uR)\le\operatorname{vol}(R)=1$. [Lean source · The generalized index of an integral unit of the ambient ring is at least one](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=182#L181)

### L184 IntegralPlace.unitaryLevel_open_compact

The congruence subgroup requires the matrix and its inverse to be integral, and each entry of the difference from the identity to lie in a specified unit multiple of $R$. The latter is an open condition, and the integral invertible group is open as well. Therefore the subgroup is open at every level. At level one the subgroup is the intersection of the unitary group with the integral invertible group. The matrix and inverse are in two compact spaces of integral matrices, and the inverse equations are closed conditions in their product. The form-preserving equation is also closed, giving a compact level-one subgroup. [Lean source · Using openness and compactness of integral invertible matrices and closedness of the form equation](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=187#L184)

### L190 IntegralPlace.md_det_eq_one

If $V\in\operatorname{GL}_{\iota}(R)$, its determinant and the inverse determinant both lie in $R$. Hence $\det(V)R=R$. The generalized index and the modulus are both one. [Lean source · Computing the generalized index of the determinant of an integral invertible matrix](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=191#L189)

### L195 IntegralPlace.exists_content

Suppose the $i$th coordinate of the vector $p$ is a unit. Hermite reduction for a valuation pair gives $p=V e_i t$ with $V$ and its inverse integral and $t$ a unit. Let $r$ be row $i$ of $V^{-1}$. Then $r$ is integral and $r\cdot p=t$. If $cp$ is integral, multiplying by $V^{-1}$ shows that $ct$ is integral. Conversely, if $ct$ is integral, multiplying by $V$ gives integrality of $cp$. Thus the condition is equivalent to $tc\in R$. [Lean source · Extracting a content unit by an integral Hermite change of basis](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=201#L193)

### L205 IntegralPlace.contentIndex

If the selected coordinate $p_i$ is a unit, the content index of the vector is the volume of $\{c:cp\in R^\iota\}$. If that coordinate is a nonunit, the definition uses the extended value $\infty$. [Lean source · Defining the content volume when the chosen coordinate is invertible](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=206#L203)

### L208 IntegralPlace.measurable_contentIndex

The condition $cp\in R^\iota$ is jointly measurable in $(p,c)$. Taking the measure of the section in $c$ gives a measurable function of $p$. The condition $p_i\in A^\times$ is measurable, so selecting the section measure there and the constant $\infty$ elsewhere gives a measurable content index. [Lean source · Taking measurable section volumes and splitting on the unit condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=211#L208)

### L216 IntegralPlace.lintegral_contentIndex_pow_le

Assume $\zeta_R(\mu)\le2$. Select $s+k$ of the $N$ coordinates, with $k\ge\mu$. Let $\beta$ be a unit. In the region where $\beta w$ is integral, first substitute $V^*w$ with $V\in\operatorname{GL}_N(R)$. This substitution preserves the integral-vector condition and, by $\operatorname{md}(\det V)=1$, it preserves measure. Let $p$ be the selected block of $V^*w$ and put $\delta_0=\operatorname{md}(\beta)$. [Lean source · Specifying the region, the coordinates, and the measure-preserving integral change of basis](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=220#L213)

For almost every $w$, the specified $p_i$ is a unit. Use L195 to get the content unit $t$ and write $\gamma=\operatorname{md}(t)$. The content index equals $\gamma^{-1}$. The integrality condition gives $t\beta\in R$ and the Hermite form gives that $t^{-1}p$ is integral. Let $I=(t\beta)R$ have index $m=[R:I]=(\gamma\delta_0)^{-1}$. This $w$ belongs to a set $S_I$ defined by requiring that the unselected coordinates multiplied by $\beta$ lie in $R$ and that the selected coordinates multiplied by $\beta$ lie in $I$. Multiplying the individual coordinate volumes gives

$$
\operatorname{vol}(S_I)=\delta_0^{-N}m^{-(s+k)}.
$$

It follows that

$$
m^\mu(\gamma^{-1})^s\operatorname{vol}(S_I)
=\delta_0^{-N}\gamma^{-s}m^{\mu-s-k}
\le\delta_0^{-N}\gamma^{-s}m^{-s}
=\delta_0^{-(N-s)} .
$$

The final identity uses $m=(\gamma\delta_0)^{-1}$. The inequality uses $m\ge1$ and $k\ge\mu$. Apply the ideal-zeta summation bound to the covering by these ideals. It yields the bound $\zeta_R(\mu)\operatorname{md}(\beta)^{-(N-s)}$ for the integral. [Mathematical proof · Bounding integrals by the zeta sum over finite-index ideals](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l55-lintegral_le_idealzeta_mul) · [Lean source · Choosing a principal ideal and multiplying the coordinate volumes](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=230#L221)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=230#L216)

## The zero quadric and local orbits

### L234 IntegralPlace.quadricMeasure_cone_le

Let $\ell=|\iota|\ge\mu+1$. The ambient form is the orthogonal sum of one hyperbolic plane and $\ell$ further hyperbolic planes. On the latter write the coordinates as $(x,y)$, with form value $h_0(x,y)=\bar y\cdot x+\bar x\cdot y$. Use flat coordinates in the extra plane. At level $\Gamma=\delta^{-1}b$ for a skew element $b$, the formula for the first coordinate depends on $\Gamma-h_0(x,y)$. The quadric measure is the natural product measure on the free coordinates of this parametrization. [Flat coordinates for the quadric and the disintegration formula](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l118-placeflatchart "Starts at the first subsection for these definitions or lemmas") · [Lean source · The zero level and the volume bound for the integral region](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=241#L232)

**Translating between levels.** The chosen coordinate of $y$ is a unit almost everywhere, since the nonunit locus in the local product is a finite union of Haar-null coordinate hyperplanes. Choose a content unit $t=r\cdot y$ with integral row $r$, and put $C(y)=\operatorname{md}(t)^{-1}$. Let $Q_y$ be the set of skew elements $b$ with $(t\bar t)^{-1}b\in R$. By L170, $\nu_{\rm skew}(Q_y)=\operatorname{md}(t)$, so $C(y)\nu_{\rm skew}(Q_y)=1$.

For $b\in Q_y$, translate $x$ by

$$
\tau\,\delta^{-1}b\,\bar t^{-1}\bar r .
$$

The identities $\bar r\cdot\bar y=\bar t$ and $\tau+\bar\tau=1$ show that the translation increases $h_0$ by $\delta^{-1}b$. Moving the target level from zero to $\delta^{-1}b$ leaves the difference $\Gamma-h_0$ in the extra-plane coordinate formula unchanged. For fixed $y,b$, this translates the free coordinates and preserves their measure. If the original vector becomes integral after multiplication by $\beta$, then $\beta t\in R$. Thus $\beta\bar t^{-1}b=(\beta t)(t\bar t)^{-1}b\in R$. Since $\tau,\delta^{-1},\bar r$ are integral, the translated vector still becomes integral after multiplication by $\beta$. [Lean source · Using the normalized skew volume and translating the fiber while preserving the integrality condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=256#L242)

**Bounding by the ambient content moment.** Insert $C(y)\nu_{\rm skew}(Q_y)=1$ into the integral over the zero level. Use the translation for each $b$ to bound it by the integral of $C(y)$ over the integral region on the other levels. Enlarge the range of skew parameters and apply disintegration to obtain the ambient bound $\int_{\beta v\in R^{2\ell+2}} C(y)\,dv$. There are $2\ell+2$ coordinates in all and the selected block $y$ has $\ell$ coordinates. Apply L216 with $s=1$ and $k=\ell-1\ge\mu$, giving

$$
\operatorname{vol}_{\rm quadric,0}\{\beta v\in R^{2\ell+2}\}
\le \zeta_R(\mu)\operatorname{md}(\beta)^{-(2\ell+1)} .
$$

[Lean source · Recombining the level integrals and applying the first content-moment bound](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=258#L237)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=258#L234)

### L263 IntegralPlace.exists_eichler_orbitPoint_eq

Let $l$ be the coordinate of the standard final column $z$, with $h(u,x)=x_l$ and $u_l=0$. Put $v=e-z$, $\beta=e_l$, $\Gamma=h(e,e)-h(z,z)$, and $\varsigma=h(v,e)-\tau\Gamma$. For invertible $\beta$ the transformation is

$$
g x=x+u\bigl(h(v,x)-\varsigma\beta^{-1}h(u,x)\bigr)
-v\beta^{-1}h(u,x).
$$

Since $h(u,u)=0$ and $h(u,v)=\beta-1$, expand $h(gx,gy)-h(x,y)$. The terms involving the pairing with the difference vector cancel after collecting the linear and mixed terms, leaving

$$
\frac{\overline{h(u,x)}h(u,y)}{\bar\beta\beta}
\bigl(h(v,v)-\varsigma-\bar\varsigma\bigr).
$$

Using $e=z+v$ and $\tau+\bar\tau=1$ gives $\varsigma+\bar\varsigma=h(v,e)+h(e,v)-\Gamma=h(v,v)$. The remaining term therefore vanishes. If $\beta$ is a nonunit, the totalized inverse in Lean is zero and the original formula is the identity. In both cases the matrix preserves the form. Since the Gram matrix is invertible, preservation gives a left inverse, and a square matrix over the commutative coefficient ring with a left inverse is invertible. [Lean source · Expanding the rank-two transformation and checking that it preserves the form](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=276#L260)

If $e$ lies in the final-layer space $V_o$, then $v=e-z$ is orthogonal to the standard columns before that layer, and $h(u,\cdot)$ vanishes on them. Thus the transformation fixes those columns and belongs to $U(V_o)$. If also $\Gamma=0$ and $\beta$ is a unit, substitution of $x=e$ makes the coefficient in parentheses zero and gives $\beta^{-1}h(u,e)=1$. Thus $ge=e-v=z$, so $g^{-1}z=e$ is the required orbit-point identity. [Lean source · Reading the result from the fixed earlier columns and the image of the final column](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=277#L269)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=277#L263)

### L280 IntegralPlace.intUnits

An element of $R^\times$ lies in $R$ and has an inverse in $R$ when viewed as a unit of $A$. This defines the subset of $A$ by the two integrality conditions. [Lean source · Defining the units of the integer ring inside the ambient ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=280#L279)

### L282 IntegralPlace.measurableSet_unitaryLevel

The principal congruence subgroup is open by L184, so it is measurable in the Borel structure. [Lean source · Measurability of open sets](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=283#L282)

### L285 IntegralPlace.measurableSet_exists_mul_mem_level

For fixed $u,c$, the condition that $u y c$ belong to the congruence subgroup is a continuous preimage of an open set. The union over $u$ in the given subgroup is open and hence measurable. [Lean source · Expanding the existence condition as a union of open sets](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=287#L285)

### L292 IntegralPlace.ascConv_mconv_unfolding

Write $\eta$ for the convolution of the Heisenberg measures in the first $j$ layers, $\mathcal N$ for the corresponding unipotent group, and $K$ for the principal congruence subgroup of level $g$. The measure $\eta$ is concentrated on $\mathcal N$ and invariant under right translation by elements of $\mathcal N$. For fixed $y$, if there is $u\in\mathcal N$ with $uyc\in K$, then

$$
\{v:vyc\in K\}=Ku.
$$

This set has $\eta$-measure $\eta(K)$. If there is no such $u$, the set is disjoint from $\mathcal N$ and its $\eta$-measure is zero. Integrate this pointwise formula in $y$ against $\theta$. The convolution measure of $Kc^{-1}$ is $\eta(K)\,\theta\{y:\exists u\in\mathcal N,\ uyc\in K\}$. [Lean source · Expanding the convolution and computing the inner measure from the existence of a translate into the subgroup](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=301#L289)

## Fourier orthogonality and mass away from the selected places

### L309 enorm_integral_codifferent

Assume $M m=1$ and $\beta=\bar\beta$. The element $m$ is fixed by conjugation, since it is the inverse of the rational integer $M$. Let $C_M$ be the additive group of self-adjoint adeles with $\psi_f(M z r)=1$ for all integral $r$, and suppose it has finite volume. Fix the self-adjoint element $y=x^*x-\beta$. We first show that $\psi_f(zy/2)$ is identically one on $C_M$ exactly when $my\in\widehat{\mathcal O}_E$. [Mathematical explanation · Definition of $C_M$](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l19-codifferent) · [Lean source · The hypotheses of finite measure and self-adjointness](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=313#L307)

Take $\lambda=\jmath\alpha\bar\alpha$ from the Weil data. Then $\bar\lambda=-\lambda$, and the character $\psi_0(a)=\psi_f(\lambda a)$ makes the integral finite adeles self-dual. If $my$ is integral, take an integral trace-one element $\tau$. Since $\tau+\bar\tau=1$ and $zy$ is self-adjoint, trace averaging gives $\psi_f(zy/2)=\psi_f(\tau zy)=\psi_f(Mz\,\tau my)=1$. Conversely, suppose the character is identically one on $C_M$. For integral $r$, put $z=m\lambda(r-\bar r)$. This is self-adjoint because both of the last two factors are skew. It lies in $C_M$ because testing the defining character against an integral element is testing $\psi_0$ on a product of integral elements. Trace averaging again gives

$$
\psi_0(myr)=\psi_f\!\left(\tfrac12m\lambda(r-\bar r)y\right)=1 .
$$

This holds for every integral $r$, so $my$ is integral by self-duality. [Self-duality of the integral finite adeles for the adjusted character](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l39-psi%E2%82%80_star "Starts at the first subsection for these definitions or lemmas") · [Lean source · Using trace averaging and the trace-one element to identify the annihilator](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=323#L318)

Both measures are finite and the integrand has modulus one, so Fubini applies. For fixed $x$, if the character is trivial on $C_M$, its integral is $\operatorname{vol}(C_M)$. Otherwise translate by an element where the character value differs from one. The integral is unchanged by translation and is multiplied by that character value, so it is zero. Thus integration in $z$ gives $\operatorname{vol}(C_M)$ times the indicator that $m(x^*x-\beta)$ is integral. Integrating over $x$ and taking the norm gives $\operatorname{vol}(C_M)\mu\{x:m(x^*x-\beta)\in\widehat{\mathcal O}_E\}$. [Lean source · Interchanging the integrals and using character orthogonality](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=325#L314)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=325#L309)

### L330 IntegralPlace.mass_near_quadric_off_places_le

Assume $sm=1$, that $\beta$ is self-adjoint, and that $T$ is a conjugation-stable finite set with finite-place data on $A_T$ and ring of integers $R$. Write $q(x)=x^*x$. Assume $\zeta_{\widehat{\mathcal O}_E}(\mu)\le2$ and $|\kappa|\ge2(\mu+1)$. We factor the integral subject to integrality outside $T$ and the global quadratic congruence into its local integral on $T$ times a finite constant $v$, and bound that constant. [Lean source · The integral factorization and the mass bound](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=337#L327)

**Separating the coordinates inside and outside the set.** Let $G$ be the set of $x$ integral outside $T$ for which $m(q(x)-\beta)$ is integral outside $T$. Translation by the image of the extension-by-zero section affects only coordinates in $T$, so it preserves $G$. Hence the projection of Haar measure restricted to $G$ is translation-invariant on the local product at $T$. The preimage of a compact set under this restricted projection has finite measure, since outside the selected places the vector lies in the compact integral product. The pushforward is therefore a constant multiple of local Haar measure. Since $R^\kappa$ has local volume one, the constant is

$$
v=\operatorname{vol}\bigl(G\cap\{x:x_T\in R^\kappa\}\bigr).
$$

Write $H$ for the set inside the volume. Since $H\subseteq L=\widehat{\mathcal O}_E^\kappa$, the constant $v$ is finite. Changing $\beta$ at the places in $T$ affects only the local congruence after projection and preserves $G$. For each measurable nonnegative weight $f(x_T)$ the pushforward formula gives the asserted factorization. [Lean source · Computing the pushforward factor using the section and the integral local box](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=354#L338)

**Expressing the mass outside the set as a Fourier integral.** For a local skew element $b$, put

$$
\alpha(b)=\beta-j_T\bigl(\delta^{-1}b+\beta_T\bigr),\qquad
Q=\{b:m_T\delta^{-1}b\in R\}.
$$

The element $\alpha(b)$ is self-adjoint, with $T$-component $-\delta^{-1}b$. For fixed $x\in H$, the outside part of the congruence holds by definition. The local condition on $b$ giving integrality of $m(q(x)-\alpha(b))$ is a translate of $Q$ by the negative of the skew element $\delta q(x_T)$, so it has the same skew Haar measure. Integrate this identity and enlarge the $x$ region from $H$ to $L$ to obtain

$$
\operatorname{vol}(C_s)\nu_{\rm skew}(Q)v
\le
\int_{b\in R\cap{\rm Skew}}
\operatorname{vol}(C_s)\,
\operatorname{vol}\{x\in L:m(q(x)-\alpha(b))\in\widehat{\mathcal O}_E\}
\,d\nu_{\rm skew}(b).
$$

The right-hand side may be restricted to integral skew parameters. Multiplying the local congruence by the integral scalar $s$ gives $q(x_T)+\delta^{-1}b\in R$. Since $x_T$ and $\delta$ are integral, this implies $b\in R$. [Lean source · Translating the local skew parameter and enlarging the region to the integral adele lattice](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=365#L355)

Fix an integral skew element $b$. By L309 the integrand on the right is the norm of an integral over $z\in C_s$ of Gauss sums. Use the integral triangle inequality and enlarge the domain to all self-adjoint $z$. The ideal-zeta bound for Gauss sums gives $\zeta_{\widehat{\mathcal O}_E}(\mu)\operatorname{vol}(\widehat{\mathcal O}_E)^{|\kappa|}$. The integral skew elements have volume one, so the same bound applies to the entire integral on the right. [Mathematical proof · Using ideal zeta to bound Gauss sums over the integral lattice](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l73-lintegral_gauss_sum_le_idealzeta) · [Lean source · Applying Fourier orthogonality and the global Gauss-sum estimate](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=365#L359)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=365#L330)
