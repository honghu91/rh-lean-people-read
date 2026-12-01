# Hodge test categories, exterior algebra coefficients, and connecting classes

### L22 TotalH.extClass_sign_comm

Induct on the Ext degree. A degree-zero class comes from a morphism $f$. Naturality of the three terms gives a morphism of short exact sequences, so naturality of extension classes gives the claimed identity. A class of successor degree is a class of degree $a$ followed by the extension class of a short exact sequence $T=(T_1\to T_2\to T_3)$. Associativity of composition reduces the step to obtaining a minus sign when commuting this degree-one class, in addition to the sign $(-1)^a$ already obtained.

For anticommutation in degree one, let $\alpha:\Psi T_1\to\Xi T_2$ be the diagonal monomorphism. Put $Q=\operatorname{coker}\alpha$ and let $\pi_\alpha:\Xi T_2\to Q$ be the quotient map. Postcomposing $\Xi(T_1\to T_2)$ and $i_{T_2}$ with $\pi_\alpha$ induces $u:\Phi T_1\to Q$ and $v:\Psi T_3\to Q$ on the respective quotients. By naturality of extension classes, the row at $T_1$ and the column $\Psi T$ are pullbacks along $u,v$ of the same extension with first arrow $\alpha$. Push out the row at $T_3$ along $v$, with pushout $P$ and maps $j_Q,j_\Xi$. Write $c:\Phi T_3\to\operatorname{coker}(j_Q)$ for the induced map on the third terms.

The pushout relation makes $j_Q\pi_\alpha-j_\Xi\Xi(T_2\to T_3)$ vanish on $\Psi T_2$. Hence it descends along the epimorphism $p_{T_2}$ to $b:\Phi T_2\to P$. Naturality and zero composition of adjacent arrows of $T$ give the left commutative square for $b$ and $u$. On the quotient the first term of the difference vanishes, so the right square commutes with $-c$. Both squares can be checked after precomposing with the relevant epimorphisms. Thus $(u,b,-c)$ is a morphism from $\Phi T$ to the pushout sequence. By naturality of extension classes and associativity of Yoneda products, the two degree-two composites from $\Phi T_3$ to $\Psi T_1$ differ only by $c$ versus $-c$. This gives $(-1)^{a+1}$ in the induction step. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=41#L22)

### L45 abTensor_shortExact

Evaluating the sequence at $c$ gives a short exact sequence. Tensor product preserves exactness at the middle and surjectivity by lTensor_exact and lTensor_surjective. The quotient $G(c)$ is flat, so lTensor_injective_of_exact_of_flat gives injectivity of the first arrow. Use shortExact_of_app to obtain the short exact sequence of functors. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=51#L45)

### L55 Gm

For a commutative ring take the units of its multiplicative monoid, write the group law additively, and lift to the required universe. Ring maps induce maps on the unit groups. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=56#L55)

### L58 Gm.ext

Use ULift.ext_iff to remove the universe lift and Units.ext_iff to reduce equality of units to equality of their underlying ring elements. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L58)

### L62 Cocycle

Associate to each $f:c\to d$ a group homomorphism $D(f):F(c)\to G(d)$. For $g:d\to e$ require $D(gf)=G(g)D(f)+D(g)F(f)$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=65#L62)

### L69 Cocycle.extension

The middle functor takes $G(c)\times F(c)$ at $c$ and sends $(y,x)\mapsto (G(f)y+D(f)x,F(f)x)$ on $f$. Applying the cocycle identity to two identity arrows gives $D(1)=0$. Applying it to arbitrary composition gives the composition law. The first-coordinate inclusion and second-coordinate projection are natural and have zero composite, as is seen pointwise. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=72#L69)

### L74 Cocycle.shortExact_extension

At each object the sequence is $G(c)\hookrightarrow G(c)\times F(c)\twoheadrightarrow F(c)$. The inclusion is injective and the projection surjective, with kernel equal to the image of the inclusion. Apply shortExact_of_app. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=75#L74)

### L79 Cocycle.cohomClass

Take the degree-one Yoneda extension class of Cocycle.shortExact_extension and include it into the degree-one component of total Ext. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=80#L79)

### L82 Cocycle.cohomClass_comp_eq_extClass

On the middle functor use $(y,x)\mapsto S.f_c(\beta_c y)+\sigma_c x$. The difference condition on $\sigma$ is its naturality equation. The left square follows from the inclusion. The right square uses $S.g_c\sigma_c=\alpha_c$ and $S.g_c S.f_c=0$. This gives a morphism of short exact sequences. By extClass_naturality, pushforward along $\beta$ agrees with pullback along $\alpha$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=87#L82)

### L91 Cocycle.cohomClass_naturality

In Cocycle.cohomClass_comp_eq_extClass take $\sigma_c(x)=(0,\alpha_c x)$ and use the short exact sequence of $D'$. The lifting square follows by projection, and the naturality difference equation is the hypothesis that $\alpha,\beta$ intertwine the two cocycles. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=94#L91)

### L96 Cocycle.map_cohomClass_restrict

After restriction, the middle term is still a pointwise product. The cocycle at $f$ becomes $D(\phi(f))$, with the same inclusions and projections at each restricted object. Apply map_extClass to transport the extension class. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=97#L96)

### L101 exteriorMap

Restrict scalars on the target exterior algebra along $a:T\to T'$. Sending $x$ to $\iota(m(x))$ is then $T$-linear, and its image squares to zero. ExteriorAlgebra.lift extends this assignment to a ring map. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=102#L101)

### L104 exteriorMap_iota

The exterior algebra formula lift_ι_apply on generators sends $\iota(x)$ to $\iota(m(x))$ directly. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L104)

### L106 exteriorMap_smul

Write $r\cdot x$ as multiplication of $x$ by the scalar image. As an algebra map to the target with scalars restricted along $a$, exteriorMap sends the scalar image to that of $a(r)$. Apply multiplicativity. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=107#L106)

### L112 exteriorMap_iotaMulti

Write the ordered wedge as a product of generators. Apply exteriorMap_iota to the individual generators and use multiplicativity. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=113#L112)

### L115 Type class instance

A morphism consists of an algebra map $a$ and a semilinear map along $a$. Identity uses the two identity maps and composition uses the two composites. Applying the scalar rule twice verifies semilinearity. The two components give associativity and the identity laws. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=119#L115)

### L125 HodgeTest.withIndex

Give $A$ the standard coordinate module $A^\iota$. An algebra map $f$ acts on vectors by applying $f$ to each coordinate. Semilinearity and the identity and composition laws hold coordinatewise. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=126#L125)

### L132 semilinearOfBasis

Send the $i$th coordinate into $T'$ by $a$, multiply it by $v_i$, and sum over the finite index set. Each summand is semilinear along $a$, hence so is the sum. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=133#L132)

### L135 semilinearOfBasis_single

Evaluating at the $i$th standard basis vector makes all other summands zero. The $i$th term is $a(1)v_i=v_i$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=136#L135)

### L139 HodgeTest.sqZeroExt

Send $(A,M)$ to the square-zero algebra $A\oplus M$ and use $(a,m)\mapsto(f(a),u(m))$ for the components of $(f,u)$. The map preserves addition and the unit. Multiplicativity follows from semilinearity of $u$ along $f$ and $M^2=0$. Identity and composition hold componentwise. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=141#L139)

### L144 exteriorAlg

For $(A,M)$ take $\bigwedge_A M$ and use exteriorMap on morphisms. The scalar formula exteriorMap_smul applied to $1$ shows compatibility with the structure scalars, so each map is a $k$-algebra map. Check identity and composition on the unit, scalars, and generators, which generate the exterior algebra. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=147#L144)

### L151 hodgeCoeff

Regard exteriorAlg as taking values in $k$-modules, then use the underlying abelian groups and the required universe lift to obtain the Hodge coefficient functor. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L151)

### L155 CategoryTheory.Functor.mulPairing

At each object the algebra multiplication is $\mathbf Z$-bilinear and therefore induces a map from the tensor product. The lemma addCommGrp_tensor_hom_ext reduces naturality to pure tensors, where it is the multiplicativity of the algebra maps. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=157#L155)

### L161 HodgeTest.formBasis

Take wedges of the standard basis of $A^\iota$ for all ordered subsets of its indices. The ExteriorAlgebra construction applied to basisFun gives a basis of the full exterior algebra. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=162#L161)

### L167 exteriorMap_formBasis

Write the basis element as the wedge in increasing order of its subset. By exteriorMap_iotaMulti each basis vector goes to the one given by $j$. Since $j$ preserves order, the resulting sequence enumerates $s.map(j)$ in increasing order and gives no extra sign. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=169#L167)

### L171 HodgeTest.repr_withIndex_map

Expand $x$ in formBasis. A withIndex morphism applies $f$ to each coordinate, so its standard basis indices stay fixed. By exteriorMap_formBasis and semilinearity, each expansion coefficient is transformed by $f$. Read the $s$th coefficient. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=173#L171)

### L177 HodgeTest.baseProj

Project the square-zero extension to the first coordinate. The first coordinate of its product is the product in the original ring, so this is a $k$-algebra morphism. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=178#L177)

### L180 HodgeTest.hom_ext

First use equality on the base rings to identify the ring maps used in the semilinear parts. The remaining maps agree on the standard basis. By basisFun.ext they are equal everywhere, giving equality of both components. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=181#L180)

### L185 HodgeH

The source functor is $(A,M)\mapsto N(A\oplus M)$ and the target is hodgeCoeff. Take the $q$th Ext group between them in the functor category on Hodge tests. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L185)

### L188 HodgeH.map

Precompose $\alpha:N'\to N$ with the square-zero extension functor. Contravariance of Ext in its first variable, via H.mapₗ, induces the $k$-linear map $H^q(N)\to H^q(N')$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=189#L188)

### L193 HodgeTest.scaleModule

On each test use the identity on its base ring and multiplication by $t$ on its module. Naturality follows from hom_ext by checking the base ring and the standard basis, using compatibility of semilinear maps with scalars from $k$. Applying $F$ gives a natural endomorphism of that functor. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=195#L193)

### L199 HodgeH.scale

Apply scaleModule to the square-zero extension functor followed by $N$. Take the additive endomorphism it induces in the first Ext variable. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=200#L199)

### L202 HodgeTest.existsUnique_lift_away

View $A\to B$ as localization at $g$. Since $\phi(g)$ is invertible, Away.liftAlgHom uniquely extends the map of base rings. Send the $i$th basis vector to its image under the module component of $\phi$, and extend semilinearly by semilinearOfBasis. The withIndex morphism preserves the standard basis, so precomposition recovers $\phi$. For any other lift, uniqueness for localization gives the same base map, and both lifts agree on the standard basis. Apply hom_ext. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=209#L202)

### L213 HodgeTest.baseComparison

Restrict the tests and their morphisms from $k$ to $E$, keeping the underlying algebras, indices, and semilinear maps. Since the exterior algebra is still over the same base algebra $A$, the coefficient comparison is the identity at each test. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=214#L213)

### L218 HodgeH.baseChange

Take the cohomology pullback for baseComparison. Restriction of scalars preserves the underlying square-zero extension algebra, so the source comparison is the identity natural transformation after applying $N$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=220#L218)

### L222 HodgeH.baseChange_map

Apply Comparison.map_pull_eq_pull_map. The coefficient comparison square commutes because restriction of scalars identifies the square-zero extensions by the identity, and the remaining arrows are given pointwise by $\alpha$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=224#L222)

### L229 EtaleChart.exists_univPoint

Let $R$ be the chart ring with coordinates $x_i$. The projection $R\oplus R^q\to R$ is surjective with square-zero kernel. Apply etale_polyEval_iff to the identity base map and the specified coordinate lifts $(x_i,e_i)$ to obtain a section $u$. For a test $(A,M)$, a morphism $(f,v)$ postcomposes $u$ with the induced morphism of square-zero extensions. Conversely, from $s:R\to A\oplus M$ extract the base map $f=\operatorname{pr}_A s$ and prescribe $v(e_i)$ to be the second coordinate of $s(x_i)$. Extend to $v$ by semilinearOfBasis. The round trip on test morphisms recovers the base map and each basis vector by the section and coordinate formulas, so use hom_ext. On $s$, both maps lift the same base map and agree on every chosen coordinate, so the uniqueness of the étale lift proves equality. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=237#L229)

### L239 Type class instance

Each value, including after the universe lift, is a vector space over $E$, hence flat over $E$. The characteristic-zero field $E$ is flat over $\mathbf Z$. Transitivity of flatness by Module.Flat.trans gives flatness of every value over $\mathbf Z$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=240#L239)
