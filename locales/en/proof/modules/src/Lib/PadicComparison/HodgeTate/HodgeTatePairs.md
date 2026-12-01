# Hodge–Tate pairs, square-zero thickenings, and contraction classes

### L17 Additivity of the coefficient functor

The functor moduleCoeff composes the given additive functor with passage to the underlying additive group. Both preserve addition of morphisms, so the composite is additive. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=18#L17)

### L22 PadicTest.nearZeros

A witness for $y$ is an element $a\in I$ such that $y$ lies in the submodule assigned by $\kappa$ to every test morphism under which $1-a$ becomes a unit. For zero take $a=0$. If $y,z$ have witnesses $a,b$, the element $1-(1-a)(1-b)=a+b-ab$ belongs to $I$ and serves for their sum. Whenever the image of the product is a unit, the images of both factors are units, so both terms and their sum lie in the designated submodule. The original witness works for a scalar multiple because every $\kappa$ is a submodule. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=24#L22)

### L30 genericTestOver

Take the generic fibre $S[1/p]$ of the test and restrict scalars along $\Omega\to\mathbb C_p$. The test-ring property is preserved by localization, so the generic fibre is an object of TestOver $\Omega$. The maps and functor laws are those of the generic-fibre functor. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=31#L30)

### L41 HodgeTatePair

A Hodge–Tate pair consists of a $p$-adic test $S$ and a natural-number rank $n$. Its module is $T^n$, where $T=S[1/p]$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=43#L41)

### L48 HodgeTatePair.GenericRing

Forget the rank and use genericOver to take the generic-fibre $k$-algebra of the underlying test. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L48)

### L50 HodgeTatePair.instCategory

A morphism of pairs consists of a test morphism $f:S\to S'$ and a map $\phi=(\phi_0,\phi_1):M\to T'\times M'$ semilinear along the generic-fibre map. The identity has semilinear part $(0,\mathrm{id})$. For a second morphism $(g,\psi)$ the composite sends $m\mapsto(g_T(\phi_0(m)),0)+\psi(\phi_1(m))$. This formula is additive and semilinear over $g_Tf_T$. Substituting the zero and identity components gives the identity laws. Comparing the two orders of composing three arrows uses functoriality of the scalar maps and associativity of addition. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=56#L50)

### L59 HodgeTatePair.toTest

Keep the test on objects and the underlying test morphism on arrows. The first component of an identity or composite is the corresponding identity or composite of tests, so this defines a functor. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L59)

### L63 HodgeTatePair.toHodgeTest

Send $(S,M)$ to $(T,M)$. On morphisms use the generic-fibre ring map and the second component of the semilinear map. The second component of the composite of pairs is the composite of these semilinear maps, and the second component of the identity acts identically. Equality of the components gives the functor laws. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=64#L63)

### L68 HodgeTatePair.PairRing

Take the ring pullback of the projection from the thickening $B_S$ to $T$ and the projection from the trivial square-zero extension $T\oplus M\to T$. Its elements have the form $(b,(t,m))$, where $b$ projects to $t$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=69#L68)

### L73 HodgeTatePair.pairAlg

A morphism $(f,\phi_0,\phi_1)$ sends $(b,(t,m))$ to $(f_B(b)+\mathrm{mulMu}(\phi_0(m)),(f_T(t),\phi_1(m)))$. The added term projects to zero, so naturality of the projection puts the image in the pullback. The formula preserves addition, $1$, and the image of $k$. For multiplication, the product of two added terms is zero because they belong to the square-zero kernel. Multiplying an added term by a thickening element only uses that element's projection. By semilinearity of $\phi$, the two cross terms are then exactly the terms from the module component of multiplication in the square-zero extension. The identity adds zero. For a composite, naturality of the multiplication-by-$\mu$ map carries the first added term along the second arrow, and the sum is exactly the term from the scalar component of the composite of pairs. [Projection kills the multiplication-by-μ term](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l178-thickeningoverproj_mulmu) · [The action on the square-zero kernel factors through the projection](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l181-thickeningovermulmu_proj_mul) · [Naturality of the multiplication-by-μ map](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l185-thickeningovermap_mulmu) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=82#L73)

### L85 HodgeTatePair.toSqZero

Take the second projection of the ring pullback. The second component of pairAlg on arrows is exactly the arrow of the square-zero-extension functor, so the projection is natural. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=86#L85)

### L89 HodgeTatePair.toGeneric

Take the projection to the square-zero extension given by toSqZero, followed by the projection $T\oplus M\to T$ to its base algebra. Both projections are natural. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L89)

### L93 HodgeTatePair.formCoeff

Pass to $(T,M)$ by toHodgeTest and apply the Hodge coefficient functor. The result is the underlying abelian group of $\bigwedge_T M$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L93)

### L97 HodgeTatePair.scalarCoeff

Restrict genericCoeff along the functor that forgets the module. The value at a pair is the additive group of its generic fibre $T$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L97)

### L99 HodgeTatePair.instActF

The action of $k$ on genericCoeff is a ring homomorphism to the ring of natural endomorphisms. Restricting natural endomorphisms along the forgetful functor preserves addition, composition, and identity, which induces the coefficient action on scalarCoeff. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=100#L99)

### L106 HodgeTatePair.contractionCocycle

For a morphism $f$, write $A_f$ for the exterior algebra map induced by the module component and $D_f$ for contraction by the scalar component. For a degree-one generator $v$, we have $A_f(vx)=\phi_1(v)A_f(x)$ and $D_f(vx)=\phi_0(v)A_f(x)-\phi_1(v)D_f(x)$. For composable $f,g$, prove $A_{gf}=A_gA_f$ and $D_{gf}=A_gD_f+D_gA_f$. On scalars the exterior algebra maps compose as the base-ring maps and contraction is zero. Addition uses additivity. For $vx$, substitute the two formulas and combine the scalar and module components using the composition formula for morphisms of pairs. Induction by left multiplication gives both identities, the second being the cocycle law for contraction. [Composition formula for morphisms of pairs](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l50-hodgetatepairinstcategory) · [Contraction formula for left multiplication by a generator](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l521-contraction_iota_mul) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=111#L106)

### L115 HodgeTatePair.contractionPow

In degree zero use the morphism class of the projection from the exterior algebra onto its scalar part. The projection is natural because module maps preserve exterior degree. The power $h+1$ is the Yoneda composite of the class of the contraction cocycle and the power $h$, applying one contraction before the existing class. [The scalar projection commutes with exterior algebra maps](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l507-algebramapinv_exteriormap) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=118#L115)

### L121 HodgeTatePair.wedgePairing

Use the bilinear pairing induced by exterior multiplication at each pair. This is the restriction of exteriorAlg.mulPairing along toHodgeTest and is therefore natural. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=122#L121)

### L124 HodgeTatePair.act_comp_contractionPow

Induct on $h$. In degree zero the projection to the scalar part is $k$-linear, so the scalar action passes to the output. In the induction step the scalar map underlying semilinearity fixes the image of $k$. Thus one contraction commutes with multiplication by $t$. Naturality of the cocycle class passes the commuting square to cohomology classes. Move the scalar action past the first contraction and use the induction hypothesis and linearity of composition to get $t$ times the entire composite. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=131#L124)

### L133 HodgeTatePair.scaleModule_comp_contractionPow

Induct on $h$. The zeroth projection selects the scalar part of the exterior algebra, which is fixed by scaling the module. Write $s_t$ for the map on each exterior algebra induced by multiplying its module by $t$. It multiplies a homogeneous element of degree $r$ by $t^r$. The exterior algebra map $A_f$ preserves degree and is semilinear over a ring map fixing $t$, so $A_fs_t=s_tA_f$. Contraction $D_f$ lowers positive degree by one and kills scalars. Thus $D_fs_t=t\,s_tD_f$ in positive degree, while both sides vanish in degree zero. Naturality of the cocycle class lifts these identities to the classes. Expand the power $h+1$ and move scaling past the first contraction. The scalar-action lemma extracts one $t$, and the induction hypothesis gives $t^h$ for the remaining scaling. The total factor is $t^{h+1}$. [Definition of contraction](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l512-contraction) · [Scalar action on powers of contraction](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l124-hodgetatepairact_comp_contractionpow) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=145#L133)
