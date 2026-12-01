# Finite Weil multipliers, lattice-intersection volumes, and indices

Put $\Lambda=\widehat{\mathcal O}_E^{\,n}$. For a finite-adelic matrix $g$, construct an invertible matrix $u$ generating $\Lambda\cap g^{-1}\Lambda$. The finite Weil multiplier is defined using $\det u$. The determinant controls the Haar volume of the lattice intersection, and the splitting character supplies the phase. [Definitions of a saturating matrix and the finite multiplier](#l83-glmultiplier)

## Saturating matrices

### L20 Sat

Let $S$ be a subring of $B$, and let $g,u\in B^\times$. The condition $\operatorname{Sat}(S,g,u)$ requires $u,gu\in S$ and a pair $l,m\in S$ with $u^{-1}=l+mg$. For a matrix ring the first two conditions give $u\Lambda\subseteq\Lambda\cap g^{-1}\Lambda$. If $x,gx\in\Lambda$, the last identity yields $u^{-1}x=lx+m(gx)\in\Lambda$, giving the reverse inclusion. Hence $u\Lambda=\Lambda\cap g^{-1}\Lambda$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=25#L18)

### L25 Sat.inv_mul_mem

If $x,gx\in S$, the saturation identity gives $u^{-1}x=lx+m(gx)$. Since $l,m\in S$ and $S$ is closed under addition and multiplication, $u^{-1}x\in S$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L25)

### L27 Sat.map_of_le_comap

If a ring homomorphism $F:B\to B'$ sends $S$ into $S'$, then $F(u),F(gu)$ belong to $S'$ and $F(u)^{-1}=F(l)+F(m)F(g)$ with $F(l),F(m)\in S'$. Thus the saturation condition is preserved by the map. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=28#L27)

### L30 Sat.of_mem

If $g\in S$, take $u=1$, $l=1$, and $m=0$. Then $u,gu\in S$ and $u^{-1}=1=l+mg$, so the identity is a saturating matrix. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L30)

### L37 mem_subring_matrix_iff

The matrix subring of $S$ consists of the matrices with each entry in $S$. Thus membership means $x_{ij}\in S$ for all $i,j$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L37)

### L39 ideleAbs_locFullIdele

Form the full idèle taking value $x$ at the finite place $w$ and $1$ at all other places, including the infinite places. The adelic absolute value is the product of the local absolute values. Only the factor at $w$ contributes, so the value is $|x|_w$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L39)

### L45 Sat.exists_saturating

The block column $X=\binom{1}{g}$ has left inverse $(1,0)$. Apply the integral primitive-matrix lemma to the valuation-pair property of the finite adeles. It gives an invertible $u$ with $Xu=\binom{u}{gu}$ integral and with an integral left inverse $(l,m)$. The identity is $lu+mgu=1$. Multiplying on the right by $u^{-1}$ gives $u^{-1}=l+mg$, so $u$ satisfies saturation. [An invertible change makes a left-invertible block column integral and primitive](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=48#L43)

### L52 saturatingElem

For each invertible matrix $g$, choose such a $u$ together with its saturation property. The local determinant comparison below shows that the resulting multiplier is independent of this choice. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=52#L50)

### L54 Sat.map_evalAt

Taking the component at a finite place $w$ is a ring homomorphism sending $\widehat{\mathcal O}_E$ into $\mathcal O_w$. Saturation passes through the homomorphism, giving the local relation for $b_w,u_w$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=55#L54)

## The normalized finite character

### L71 chiAdelic

For a full idèle $x$ set $\chi(x)=\upsilon(x)/\sqrt{|x|_{\mathbb A}}$. The absolute value $|x|_{\mathbb A}$ is positive and multiplicative, and taking its positive square root and reciprocal preserves multiplicativity. Multiplication by the splitting character $\upsilon$ then gives a homomorphism to the multiplicative monoid of complex numbers. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=72#L69)

### L76 chiFin

Extend a finite idèle $x$ by $1$ at all infinite places and apply $\chi$. This defines the finite version $\chi_f$. Both operations are multiplicative. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=76#L74)

### L78 chiFin_congr

For the finite idèle $x$, let $\tilde x$ be the full idèle obtained by adjoining $1$ at infinity. The definition is

$$
\chi_f(x)=\upsilon(\tilde x)|\tilde x|_{\mathbb A}^{-1/2}.
$$

If $x,y$ have the same valuation at every finite place, then $x/y$ is a unit at every finite place. The infinite components of $\tilde x/\tilde y$ are $1$. The phase decomposition of the splitting character gives $\upsilon(\tilde x/\tilde y)=1$. The local absolute values of $x/y$ are also $1$, so its adelic absolute value is $1$. By multiplicativity $\chi_f(x)/\chi_f(y)=1$, hence $\chi_f(x)=\chi_f(y)$. [Phase decomposition of the splitting character](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=79#L69)

### L83 glMultiplier

For an invertible finite-adelic matrix $g$, use the chosen saturating matrix $u$, with $u\Lambda=\Lambda\cap g^{-1}\Lambda$. Define $\Delta_f(g)=\chi_f(\det u)$. The local determinant comparison below shows that the intersection lattice determines this number. [Construction of a saturating matrix](#l45-satexists_saturating) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=83#L81)

## Operations on matrix multipliers

### L89 Sat.v_det_saturatingElem

Let $u$ be the globally chosen saturating matrix and let $y$ be any locally saturating matrix for $b_w$. Then $u_w$ and $y$ take $\mathcal O_w^n$ to the same intersection lattice. Thus $u_w^{-1}y$ and its inverse $y^{-1}u_w$ are integral, so $u_w^{-1}y\in\mathrm{GL}_n(\mathcal O_w)$. Its determinant is a local unit. The determinants $\det u_w$ and $\det y$ therefore have the same valuation. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=92#L86)

### L96 Sat.glMultiplier_eq

The definition is $\Delta_f(b)=\chi_f(\det u)$ for the chosen saturating matrix $u$. For any other saturating matrix $y$, local comparison gives the same valuation for $\det y$ and $\det u$ at every place. Since $\chi_f$ depends only on these valuations, $\Delta_f(b)=\chi_f(\det y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=97#L94)

### L100 glMultiplier_inv

If $u$ saturates $g$, then $gu$ saturates $g^{-1}$. Its two integrality conditions follow from integrality of $gu$ and $u$. For the inverse condition,

$$
(gu)^{-1}=u^{-1}g^{-1}=(l+mg)g^{-1}=m+l g^{-1}.
$$

Consequently $\Delta_f(g^{-1})=\chi_f(\det(gu))=\chi_f(\det g)\Delta_f(g)$. [Lean source · Saturating the inverse matrix by $gu$ and taking determinants](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=102#L99)

### L104 glMultiplier_mul_of_mem

Suppose $k,k'$ are invertible over the integral ring. If $u$ saturates $g$, take $u'=k'^{-1}u$. Then $u'$ is integral and $(kgk')u'=kgu$ is integral. The inverse formula is

$$
(u')^{-1}=u^{-1}k'=lk'+(mk^{-1})(kgk')
$$

Thus $u'$ saturates $kgk'$. The determinant $\det k'^{-1}$ is a unit at each place, so $\chi_f(\det k'^{-1})=1$. Hence $\Delta_f(kgk')=\chi_f(\det u')=\Delta_f(g)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=108#L104)

### L110 Sat.glMultiplier_transpose

The transpose lemma from Smith normal form gives an invertible integral $k$ with $b^{\mathsf T}=(k^{\mathsf T})^{-1}bk$. Integral changes on the left and right preserve the multiplier. Hence $\Delta_f(b^{\mathsf T})=\Delta_f(b)=\chi_f(\det u)$ for any saturating matrix $u$ of $b$. [A matrix and its transpose lie in the same integral double coset](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l117-exists_invtransposegl_inv_eq) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=112#L110)

### L116 glMultiplier_star

Complex conjugation of the CM field preserves the integral finite adeles. Thus if $u$ saturates $b$, then $\bar u$ saturates $\bar b$. Transposition leaves the multiplier unchanged, so $\Delta_f(b^*)=\chi_f(\overline{\det u})$ with $b^*=\bar b^{\mathsf T}$. The adelic absolute value is invariant under conjugation, and $\upsilon(\bar x)=\upsilon(x)^{-1}=\overline{\upsilon(x)}$. Thus $\chi_f(\bar x)=\overline{\chi_f(x)}$, giving $\Delta_f(b^*)=\overline{\Delta_f(b)}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=119#L114)

### L123 glMultiplier_mul

Suppose that at every finite place $w$ at least one of $b_w$ and $b'_w$ is the identity. At that place the component of $bb'$ is the other matrix, and the identity saturates itself. Local determinant comparison shows that the order of the saturating determinant of $(bb')$ is the sum of the orders for $b,b'$. The valuation dependence and multiplicativity of $\chi_f$ give $\Delta_f(bb')=\Delta_f(b)\Delta_f(b')$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=126#L121)

### L131 glMultiplier_fromBlocks

For a block diagonal matrix $g\oplus g'$, take saturating matrices $u,u'$ on the two blocks and use $u\oplus u'$. Integrality and the inverse decompositions on the blocks give saturation of the block sum. When a bijection reindexes both rows and columns, reindex the witnesses in the same way. The determinant is unchanged. Thus

$$
\Delta_f(g\oplus g')=\chi_f(\det u\det u')=\Delta_f(g)\Delta_f(g').
$$

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=136#L128)

### L140 glMultiplier_star_inv_mul

Apply the conjugate-transpose formula to the inverse formula, giving $\Delta_f((b^{-1})^*)=\overline{\chi_f(\det b)}\,\overline{\Delta_f(b)}$. Multiply by $\Delta_f(b)$ to obtain

$$
\Delta_f((b^{-1})^*)\Delta_f(b)=|\Delta_f(b)|^2\,\overline{\chi_f(\det b)} .
$$

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=141#L138)

### L146 glMultiplier_eq_pow_of_local

Suppose $b$ equals the identity away from $w$ and $y$ saturates $b_w$ locally. The entries of $y$ are integral, and $y$ is invertible over $E_w$, so $e=\operatorname{ord}_w(\det y)$ is a nonnegative integer. Local comparison gives order $e$ at $w$ for the global saturating determinant and order zero elsewhere. Thus for the character we may replace it by the idèle with value $\varpi_w^e$ at $w$ and identity elsewhere. Since $|\varpi_w|_w=q_w^{-1}$,

$$
\Delta_f(b)=\bigl(\upsilon_w(\varpi_w)\sqrt{q_w}\bigr)^e .
$$

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=152#L143)

## Lattice-intersection volume and the unitary multiplier

### L156 latticeMeasure_inter_eq_glMultiplier

Let $\mu$ be additive Haar measure with $\mu(\Lambda)=1$. Take $u$ saturating $g$, so $\Lambda\cap g^{-1}\Lambda=u\Lambda$. The linear map $u$ scales set volumes by the finite-adelic absolute value $|\det u|_f$. Since $\upsilon$ takes values on the unit circle, $\Delta_f(g)=\chi_f(\det u)$ satisfies $|\Delta_f(g)|^2=|\det u|_f^{-1}$. Therefore

$$
\mu(\Lambda\cap g^{-1}\Lambda)=\mu(u\Lambda)=|\det u|_f=|\Delta_f(g)|^{-2}.
$$

[Determinant scaling of additive Haar measure](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l66-map_mulvec_haar_finadele) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=163#L154)

### L169 finMultiplier

For a finite-adelic unitary element $g$, apply $\Delta_f$ to its underlying invertible matrix. This gives the finite Weil multiplier on the unitary group. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=169#L167)

### L172 finMultiplier_inv

The multiplier on the finite-adelic unitary group is $\Delta_f$ of the underlying matrix. Unitarity gives $g^{-1}=g^*$. The formula for conjugate transpose therefore gives $\Delta_f(g^{-1})=\overline{\Delta_f(g)}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=173#L167)

### L175 finMultiplier_eq_one_of_mem

If $k$ is in the integral level subgroup, it preserves the standard lattice and its matrix is integral. Take the saturating matrix $1$, which gives $\Delta_f(k)=\chi_f(1)=1$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=176#L175)

### L178 finMultiplier_ne_zero

The chosen saturating matrix is invertible, so its determinant is a finite idèle. Multiplicativity of $\chi_f$ gives $\chi_f(\det u)\chi_f((\det u)^{-1})=1$. Therefore $\Delta_f(g)=\chi_f(\det u)\ne0$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L178)

### L181 norm_finMultiplier_sq

The intersection $\Lambda\cap g^{-1}\Lambda$ is an open subgroup of the compact lattice $\Lambda$, so it has finite index. The lattice $\Lambda$ is the disjoint union of its finitely many cosets, whose volumes agree by translation invariance. Since $\mu(\Lambda)=1$,

$$
\mu(\Lambda\cap g^{-1}\Lambda)=[\Lambda:\Lambda\cap g^{-1}\Lambda]^{-1}.
$$

Compare with the determinant formula for the volume and take reciprocals to obtain $|\Delta_f(g)|^2=[\Lambda:\Lambda\cap g^{-1}\Lambda]$. [Lattice-intersection volume and relative index for normalized Haar measure](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l167-measure_inter_eq_inv_relindex) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=185#L180)

### L189 upsilon_mul_finMultiplier

For a unitary matrix $g$, the two inverse formulas give $\chi_f(\det g)\Delta_f(g)=\overline{\Delta_f(g)}$. Taking absolute values and using $\Delta_f(g)\ne0$ gives $|\chi_f(\det g)|=1$. In $\chi_f$ the factor $\upsilon$ has modulus $1$, so the remaining positive factor $|\det g|_f^{-1/2}$ is $1$. Substitution gives $\upsilon(\det g)\Delta_f(g)=\overline{\Delta_f(g)}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=191#L187)

### L195 finMultiplier_eq_of_supportedOn

Suppose $S\cap\bar S=\varnothing$ and $g$ is the identity outside $S\cup\bar S$. Let $a$ have the components of $g$ on $S$ and the identity elsewhere. Unitarity makes the components on $\bar S$ the inverse conjugate transposes of those on $S$. Hence $g=a(a^{-1})^*$ by comparing components. These two factors have disjoint supports. Use the product formula for disjoint places and then the inverse conjugate-transpose formula to get

$$
\Delta_f(g)=|\Delta_f(a)|^2\,\overline{\chi_f(\det a)} .
$$

[Lean source · Factoring the matrix on $S$, $\bar S$, and their complement](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=200#L193)
