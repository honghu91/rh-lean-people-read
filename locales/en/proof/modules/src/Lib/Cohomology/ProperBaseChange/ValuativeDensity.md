# Valuative places, the shift exact sequence, tilting, and cohomological density

### L42 IsProperOver

Given $s\colon Z\to h_D$, require that each pair of points in $Z(C)$ have a coincidence ideal in $C$. Their images along $f\colon C\to C'$ agree exactly when $f$ kills that ideal. Also require a common source ring $T$ with point $a\in Z(T)$. Each point $z$ over an algebraically closed field $K$ whose $D$-structure map lands in a valuation subring $O$ must be obtained by mapping $a$ along some $T\to O\hookrightarrow K$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=45#L42)

### L47 IsProperOver.ext_of_jointly_injective

Take the ideal $I$ cutting out coincidence of $x,y$. They agree under each $\pi_j$, so for any $t\in I$ every $\pi_j(t)$ vanishes. Joint injectivity gives $t=0$ and hence $I=0$. Apply the same criterion to the identity to obtain $x=y$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=49#L47)

### L51 IsProperOver.injective_map_valuationSubring

The inclusion $U\hookrightarrow F$ is injective and can be regarded as a constant jointly injective family. Then L47 gives injectivity on points. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=53#L51)

### L57 ResiduePlace

A residual valuation place consists of a prime ideal $q$ of $P$, a valuation subring $O$ of $\kappa(q)$, and a proof that the images of all elements of $D$ in $\kappa(q)$ belong to $O$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=60#L57)

### L66 ResiduePlace.prodValRing

Take the product of the corresponding valuation subrings over all residual valuation places, with coordinatewise ring operations. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L66)

### L72 ResiduePlace.projRing

Take the evaluation homomorphism of the product at the place $j$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L72)

### L75 ResiduePlace.PlaceField

Take the residue field $\kappa(q)$ of the prime ideal at the place. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L75)

### L78 ResiduePlace.toFieldProd

Assemble the inclusions $O_j\hookrightarrow\kappa(q_j)$ into a product homomorphism. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L78)

### L82 ResiduePlace.denominator

Write $\bar t$ for the image of $t$ in the residue field. If $\bar t\in O_j$, use denominator $b_j(t)=1$. Otherwise valuation totality gives $\bar t^{-1}\in O_j$, which is the chosen denominator. In that case $\bar t$ is nonzero since zero belongs to $O_j$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=83#L82)

### L87 ResiduePlace.numerator

Set $a_j(t)=\bar t\,b_j(t)$. It is $\bar t$ when $\bar t\in O_j$ and $1$ otherwise. Both values are in $O_j$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=88#L87)

### L90 ResiduePlace.isCoprime_denominator_numerator

In each coordinate $(1-a_j)b_j+a_j=1$ because at least one of $a_j,b_j$ is $1$. These are a Bézout identity in the product ring, and applying $f$ preserves it. Thus their images generate the unit ideal. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=91#L90)

### L95 ResiduePlace.fractionGraph

In $\prod_j\kappa(q_j)\times C$ take the image of the base algebra under $r\mapsto(r,f(r))$. Saturate it using denominators from the base ring that clear the first coordinate and are units in coordinate $C$. The resulting subring consists of $(v,c)$ admitting $a,b\in\prod_j O_j$ with $f(b)$ a unit, $a=bv$, and $f(a)=f(b)c$. Pull back along $(t,c)\mapsto((\bar t_j)_j,c)$ to obtain a subring of $P\times C$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=98#L95)

### L103 ResiduePlace.ValuativeLift

The data specify a point over the product of valuation rings whose image over the residue field product agrees with that of $\xi$, and a proof of IsProperOver for $s$. They also require that for each $a\in P$ there be $y$ with $ya^2=a$, and that every prime residue field be algebraically closed. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=108#L103)

### L112 ResiduePlace.mem_fractionGraph

Suppose a graph value has witnesses $a,b$ satisfying $a=\bar t b$ and $f(a)=f(b)c$ with $f(b)$ invertible. By $a_t=\bar t b_t$ we have $a b_t=b a_t$. Apply $f$ and cancel $f(b)$ to obtain $f(a_t)=f(b_t)c$. Conversely, that identity makes $f(b_t)$ divide $f(a_t)$, with which it generates the unit ideal. Hence the denominator is a unit. Take $a_t,b_t$ as the witnesses, giving all saturation conditions. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=116#L112)

### L120 ResiduePlace.placeSpace

At $C$ take maps from the valuation-ring product to $C$, identifying those with the same point in $Z(C)$ and equal cross products for every $t$. For fixed $t$ the images of the numerator and denominator under each map generate the unit ideal. Given equal cross products, the Bézout identity for one pair writes the other pair as a common multiple of it. The other Bézout identity makes the multiplier a unit. This gives reflexivity, symmetry, and transitivity. Postcomposition preserves the $Z$-image and the cross-product equalities, giving the quotient functor with laws inherited from representatives. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=123#L120)

### L127 ResiduePlace.placeSpaceMap

Send the class of $f$ to $Z(f)(z)$. The first clause of equivalence makes this independent of the representative. Naturality under postcomposition is functoriality of $Z$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=128#L127)

### L132 ResiduePlace.exists_factor_residueField

Take the prime ideal $q=\ker g$. Descend $g$ to $P/q$. Every nonzero element of this domain maps to a nonzero element of the field $F$, hence to a unit. The localization universal property of the residue field gives $\kappa(q)\to F$ and the desired factorization. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=134#L132)

### L138 ResiduePlace.placeGraph

Choose a representative $f$ and its fractionGraph. Equivalent representatives give numerator and denominator pairs that differ by a common unit by L120. Therefore the identity in L112 is equivalent for either pair, and the subring is independent of the representative. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=139#L138)

### L141 ResiduePlace.placeGraph_map

Apply L112 to the representative $f$. The ring map $k$ sends $f(a_t)=f(b_t)c$ to $(kf)(a_t)=(kf)(b_t)k(c)$, exactly the graph condition after postcomposition. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=142#L141)

### L148 ResiduePlace.killingPlaces

Keep places at which every $t\in I$ has graph value $0$. Ring maps preserve zero and L141 preserves the graph condition under postcomposition, giving a subfunctor. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=149#L148)

### L153 ResiduePlace.finiteSubring

Project placeGraph to $P$ and take its image in $\kappa(q)$. The elements are the residue classes of elements of $P$ having finite value at $y$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=154#L153)

### L158 ResiduePlace.placesFiniteOn

Among places killing $q$ require the structure map to kill $J$ and the finite-value subring to contain $B$. The second condition is preserved along arrows by L141, which maps the witness value of the same $t$ into the target graph. The first is preserved because maps preserve zero. Intersect the two subfunctors. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=159#L158)

### L163 ResiduePlace.placeGraph_unique

Take a representative $f$. If $c,d$ are both graph values, L112 gives $f(b_t)(c-d)=0$. The presence of a graph value makes $f(b_t)$ a unit by L90 and $f(a_t)=f(b_t)c$, so $c=d$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=165#L163)

### L167 ResiduePlace.isRelAffine_killingPlaces

Fix a place represented by $f$. After any further ring map, having graph value zero for $t$ is equivalent by L112 to the image of $f(a_t)$ being zero. Killing $I$ is therefore the zero locus of these elements for every $t\in I$, with no unit equations needed. Apply isRelAffine_of_zero_unit_locus. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=169#L167)

### L171 ResiduePlace.mem_finiteSubring_iff

If $\bar t$ comes from $u\in P$ with graph value $c$, then $t-u\in q$. The place kills $q$, so $(t-u,0)$ belongs to the graph. Add it to $(u,c)$ to get $(t,c)$. By L112 and L90, $f(b_t)$ is a unit. Conversely, for an invertible denominator take $c=f(b_t)^{-1}f(a_t)$. Then $(t,c)$ is in the graph and $\bar t$ belongs to the finite-value subring. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=174#L171)

### L176 ResiduePlace.mem_fractionGraph_projRing

At coordinate $j$, if $\bar t\in O_j$, the denominator is $1$ and the numerator $\bar t$. Map along $\phi$ and apply L112 for the graph value. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=177#L176)

### L179 ResiduePlace.projRing_mem_killingPlaces

If $t$ is in the prime ideal of the place, its residue at that coordinate is zero, so the numerator is zero. Apply L112 after the projection and $\phi$ to obtain graph value zero. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=181#L179)

### L183 ResiduePlace.isRelAffine_placesFiniteOn

At a point killing $q$ choose representative $f$. After further ring maps, killing $J$ is expressed by vanishing of the structure images of the elements of $J$. Since $q$ is maximal, $P\to\kappa(q)$ is surjective. Thus test finite value for each $t$ of $P$ with residue in $B$. By L171 this means that the image of the corresponding $f(b_t)$ is a unit. The two conditions are zero and unit conditions, to which isRelAffine_of_zero_unit_locus applies. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=187#L183)

### L189 ResiduePlace.baseRingMap_mem_placeGraph

For representative $f$ take denominator $1$ in the saturation, with numerator the image of $d$ under the structure map of $z$. By z.map_point_eq its image in each $\kappa(q_j)$ is the residue image of $d$ under the structure map of $\xi$. Its image under $f$ is by naturality the structure value at $x$, producing the required graph pair. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=191#L189)

### L196 ResiduePlace.exists_place_of_isLocalRing

Represent $x$ by $f\colon\prod_j O_j\to R$ and take the inverse image $\mathfrak p$ of the maximal ideal of $R$. The product is a test ring, so IsTest.exists_valuationSubring_atPrime realizes its localization at $\mathfrak p$ as a valuation subring $U$ of an algebraically closed field $K$. The map $f$ factors through $U$ as $\psi\colon U\to R$. The extension of $\mathfrak p$ to $U$ is maximal and maps into the maximal ideal of $R$. Thus $\psi$ is local.
 
The coordinatewise nonzero elements of the product map after localization to units in $K$. Thus $\prod_j O_j\to U\hookrightarrow K$ extends to $G\colon\prod_j\kappa(q_j)\to K$ by localization. Factor $P\to\prod_j\kappa(q_j)\to K$ as $P\to\kappa(q)\xrightarrow{\lambda}K$ using L132. Then $V=\lambda^{-1}(U)$ is a valuation subring of $\kappa(q)$. The points $z$ and $\xi$ agree over the product of residue fields, so the image of $D$ lies in $V$. Restrict $\lambda$ to $V$ and compose with $\psi$ to get $\phi\colon V\to R$. It is local because if $\lambda(v)$ is a unit in $U$, its inverse comes from $V$, and $\psi$ reflects units.
 
For any $O\subseteq V$ at the same prime containing the base image, compare the original product map to $U$ with projection to $(q,O)$ followed by $\lambda$ into $U$. By z.map_point_eq and the common $P\to K$, their $Z$-points agree in $K$ and hence in $U$ by L51. For every $t$, both numerators in $K$ are the corresponding denominators times $\lambda(\bar t)$. The cross products agree and the equality descends to $U$. Thus they define the same place. Postcompose with $\psi$ to get the required representation over $R$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=217#L196)

### L219 ResiduePlace.isProperOver_placeSpace

Represent the two places by $f,g$. Add the coincidence ideal of $Z(f)(z),Z(g)(z)$ to the ideal generated by the cross-product differences for all $t$. Under any further ring map, killing this sum is equivalent to equality of the two sets of place data, giving the closed diagonal.
 
For the common source point take the class of the identity of the valuation-ring product. Let $x$ be a place over an algebraically closed field $K$ with base image in a valuation subring $O$ of $K$. By L196 represent it by a residual valuation subring $V$ and local map $\phi\colon V\to K$. Set $V'=\phi^{-1}(O)\subseteq V$, a valuation subring of the same field. Indeed, for $t\in V$ with $\phi(t)\notin O$, we have $\phi(t)\ne0$. The local map reflects units, so $t$ is invertible in $V$ and $\phi(t^{-1})\in O$ by valuation totality in the target. If $t\notin V$, then $t^{-1}\in V$ is a nonunit in the original subring, so its image under the local map is zero and belongs to the target valuation subring. By L189, L176, and uniqueness of graph values, the image of $D$ in $V$ maps to the structure values of $x$, hence lies in $V'$. Project the product to $V'$, map along $\phi$ into $O$, and include into $K$. By L196 this recovers $x$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=229#L219)

### L231 ResiduePlace.finiteSubring_total_and_exists_place

Use L196 for a local representation $(p,V,\phi)$ of $x$. It kills $p$ by L179 and $q$ by hypothesis. If $t\in q$, take $y$ with $yt^2=t$, giving $(1-yt)t=0$. Suppose $t\notin p$. Then $1-yt\in p$, and $yt\in q$. Adding their zero graph values makes the graph value of $1$ zero, contradicting $(1,1)$ in the graph and uniqueness in L163. Therefore $q\subseteq p$, and maximality of $q$ gives $q=p$.
 
By L171, $\bar t$ has finite value exactly when its denominator becomes a unit along $\phi$. If $\bar t\in V$ the denominator is $1$. If $\bar t\notin V$ the denominator $\bar t^{-1}$ is a nonunit of $V$ and remains a nonunit of $R$ by locality. By surjectivity of $P\to\kappa(q)$ the finite-value subring is exactly $V$. Valuation totality gives the first assertion, and L196 gives the projection factorization for any contained valuation subring $O$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=240#L231)

### L253 TimesBNat

Take the product of $C$ with the one-object category $B\mathbb N$, whose arrows are natural numbers with composition by addition. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L253)

### L256 TimesBNat.fst

Project objects and arrows to the first coordinate of the product. Composition is coordinatewise, so this is a functor. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L256)

### L259 TimesBNat.incl

Send $A$ to $(A,*)$ and $f$ to $(f,\mathrm{id}_*)$. The product category laws give preservation of identity and composition. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L259)

### L267 TimesBNat.natWithShift

Project to $B\mathbb N$, take the covariant Yoneda functor of its unique object, and lift the universe. Its set of values is the natural numbers, with a second-coordinate arrow $k$ acting by addition of $k$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L267)

### L271 TimesBNat.shiftEnd

Let $k$ act by $Y(\mathrm{id}_A,k)$. It commutes with every arrow from $C$ since the two coordinates commute in the product category. Zero acts by the identity, and the action of $k+l$ is the composite of the two actions, giving an additive map to natural endomorphisms. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=272#L271)

### L276 IsLine

Define IsLine by bijectivity in every Ext degree of pullback along the free abelianization of the comparison $a$, with coefficients restricted along the first projection. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L276)

### L281 TimesBNat.isBijective_induced

Use HasUnivPoints.isBijective. For $x\in X(A)$ at $A$ take $(x,0)$ at $(A,*)$ with identity underlying arrow. For a compatible target $(X(f)x,k)$, the unique lifted arrow is $(f,k)$, since it translates zero to $k$. The underlying coefficient map is the identity, giving the universal point's bijection. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=283#L281)

### L286 TimesBNat.shortExact_induced

At $A$ let $\gamma=Y(\mathrm{id},1)$. The first arrow is $d[x,k]=[\gamma x,k]-[x,k+1]$ on generators and the second $e[x,k]=[\gamma^k x]$. Thus $ed=0$. The second arrow is natural because the second coordinate of any arrow shifts both the index and the corresponding action on $Y$, while the first coordinate commutes with those actions.
 
Objectwise take the section $s[x]=[x,0]$ of $e$. Define the left inverse $r$ of $d$ by $r[x,0]=0$ and the recursion $r[x,k+1]=r[\gamma x,k]-[x,k]$ on generators, and extend linearly. The recursion gives $rd=\mathrm{id}$, and $es=\mathrm{id}$ is immediate. Inducting on $k$ gives $dr[x,k]=[x,k]-[\gamma^k x,0]$ and hence $dr+se=\mathrm{id}$. The sequence is split exact objectwise, hence short exact as a functor sequence. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=299#L286)

### L302 KoszulExact

Require $i$ to be injective, every fixed point of $g$ to be in the image of $i$, and the difference map $z\mapsto g(z)-z$ to be surjective. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=303#L302)

### L308 IsLine.of_acyclic

Write $L$ for the term in L286 induced by $Y$ restricted to $C$ and the natural-number shift. By $e$, acyclic comparison $a$, and L281, degree-zero cohomology of $L$ is parametrized bijectively by $F'(E)$ and positive degrees vanish. Denote the degree-zero identification by $r$. On generators, precomposition with the difference arrow in L286 is $r(z)\mapsto r(F'(g)z-z)$ by the commuting identity $hg$. Precomposition with the augmentation sends the class given by $y\in F'(\psi A)$ through $q$ to $r(F'(i)y)$ by $hi$ and naturality of $q$.
 
If two choices of $y$ give the same degree-zero class, the augmentation formula and injectivity of $r$ and $F'(i)$ identify them. A degree-zero class on $Y$ pulls back along the augmentation to $r(z)$ and then to zero along the difference, so $F'(g)z=z$. KoszulExact gives $z=F'(i)y$. Since the augmentation is onto, this $y$ gives the original class. In positive degrees the contravariant long exact sequence injects the classes on $Y$ into those on $L$. The preceding difference is surjective, in degree zero by surjectivity of $F'(g)-1$ in KoszulExact and in positive degrees because both groups are zero. Hence positive degrees for $Y$ vanish, and isBijective_reprBy_iff applies. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=327#L308)

### L338 homTiltIso

The forward map applies Witt vectors to $b\to S^\flat$, changes base along $A_{\inf}\to O_C$, and uses thetaIso to identify the target with $S$. To prove objectwise bijectivity, use the base-change adjunction to express a target arrow as a compatible $g\colon W(b)\to S$. Write $[x]$ for the Teichmüller lift. Reducing $g$ modulo $p$ factors through the surjective zeroth coordinate $W(b)\to b$, whose kernel is $(p)$ by witt_reduction_spec. This gives $\varphi\colon b\to S/p$ taking $x$ to $g([x])\bmod p$.
 
Since $b$ is perfect, Perfection.lift uniquely lifts $\varphi$ to $\psi\colon b\to S^\flat$, with coordinate $n$ given by $\varphi(x^{p^{-n}})$. Compatibility of $g$ with the $A_{\inf}$-structure gives the same zeroth coordinate on Teichmüller lifts of $O^\flat$ after reduction modulo $p$. Coordinatewise equality in the perfection gives compatibility of $\psi$ with the $O^\flat$-algebra structure. For each $x$ the sequence $g([x^{p^{-n}}])$ is compatible under $p$-th powers, and reducing modulo $p$ gives the coordinates of $\psi(x)$. By teichmuller_spec, $\psi(x)^\sharp=g([x])$. The pure-tensor formula for thetaIso and witt_hom_ext identify the two Witt-vector maps to $S$, so $\psi$ is a preimage. Any other lift with the same $g$ has zeroth coordinate $\varphi$ by the same formula modulo $p$, and the perfection universal property identifies it with $\psi$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=354#L338)

### L357 Typeclass instance L357

Given an algebra homomorphism between the tilts of two tests, use Witt vectors, base change, and the components of thetaIso to obtain a test arrow. Naturality of thetaIso gives the same image for its tilt and the prescribed map under the equivalence in L338. Injectivity there identifies the two maps, proving fullness. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=358#L357)

### L360 Typeclass instance L360

Test morphisms are determined by their underlying algebra homomorphisms. Equality of those homomorphisms gives equality of morphisms, so the forgetful functor to algebras is faithful. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L360)

### L362 Typeclass instance L362

The natural isomorphism thetaIso identifies tilting followed by Witt vectors and base change with the faithful functor in L360. Equal tilts of two arrows give equal images under the composite, so the original arrows are equal. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L362)

### L376 PerfectAlg

Take the full subcategory of commutative $S$-algebras on which the $p$-th power map is bijective. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L376)

### L380 Typeclass instance L380

The second component of $b$ is a proof that the underlying ring satisfies PerfectRing. Use it as the instance. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L380)

### L383 MaxIdealFlat

Take the type of elements of the maximal ideal of $O^\flat$, with the $O^\flat$-action from its submodule structure. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L383)

### L386 PadicTest.perfectTilt

Use the usual tilt of each test. The first part of isPerfectTorsionFree_tilt gives perfectness, so the functor lands in the full subcategory of L376. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=387#L386)

### L389 p_eq_zero_of_algebra_oFlat

Map $p=0$ in $O^\flat$ along the structure map to $S$. Ring homomorphisms preserve natural-number scalars, so $p$ vanishes in $S$ as well. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=390#L389)

### L394 perfectRing_monoidAlgebra

On monomials Frobenius takes the $p$-th power of the coefficient and multiplies the index by $p$. This extends to the monoid algebra because Frobenius is a homomorphism in characteristic $p$ and monomials generate. The coefficient map is the Frobenius automorphism of $O^\flat$. Index multiplication by $p$ is an additive equivalence on nonnegative rationals with inverse multiplication by $1/p$. Composition of the induced ring equivalences is Frobenius, proving bijectivity. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=397#L394)

### L399 isReduced_of_perfectRing

By $p>1$, isReduced_iff_pow_one_lt reduces reducedness to $x^p=0$ implying $x=0$. Injectivity of Frobenius in the perfect ring cancels $x^p=0^p$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=400#L399)

### L404 laurent_split

Separate Laurent monomials by exponent. Nonnegative exponents give $P(T)$ and those of the form $-(n+1)$ give $T^{-1}Q(T^{-1})$. Add the finite sums to obtain the decomposition of every Laurent polynomial. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=406#L404)

### L411 natCast_eq_zero_of_algebra

The map $S\to B$ preserves natural-number scalars, so it carries the relation $(p:S)=0$ to the target. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L411)

### L413 PerfectAlg.closed_under_widePushoutShape

View $S$-algebras as commutative rings under $S$. The forgetful functor preserves the wide pushout. Indeed a cocone of rings receives its $S$-map through the common source, and its commuting arrows make all legs $S$-algebra maps, so the universal property holds in $S$-algebras. By L411 the rings in the diagram satisfy $p=0$. Taking $p$-th powers is a natural transformation on the underlying rings, an isomorphism on every perfect object. By isIso_app_coconePt_of_preservesColimit it is an isomorphism on the pushout ring too, making the pushout algebra perfect. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=419#L413)

### L424 exists_perfection_quotient

Set $Q=B/(t)$. If $Q$ is trivial, use $Q$ and the quotient map. The quotient universal property applies, $t$ divides every difference, and every target element is already in the image. If $Q$ is nontrivial, it has characteristic $p$ by L411. Take PerfectClosure of $Q$ and let $e$ be the quotient map followed by the canonical map to the perfect closure, with structure map given by this composite. An algebra map killing $t$ factors through $Q$ and then extends to its perfect closure by PerfectClosure.lift. Two original elements coincide in the perfect closure exactly when their iterated Frobenius images agree in $Q$ for some iterate. This gives $t\mid r^{p^n}-s^{p^n}$ in $B$. Every perfect-closure element has some iterated $p$-th power in the image of $Q$, and the quotient map gives a representative. The quotient map itself kills $t$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=437#L424)

### L441 perfectRing_of_pow_surjective

By $p=0$, taking $p$-th powers is a ring homomorphism. Its kernel is zero in a reduced ring because $x^p=0$ makes $x$ nilpotent. Thus it is injective, and surjectivity is assumed. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=442#L441)

### L444 perfectRing_tensor

The tensor product is the pushout of $B,D$ over $S$ in commutative $S$-algebras. Both objects are perfect and the initial $S$-algebra is perfect by assumption. L413 gives perfectness of the pushout. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=446#L444)

### L451 exists_perfect_blowup_charts

By L424 perfect $B[X]/(f-gX)$, $B[X]/(g-fX)$, and $B[T,T^{-1}]/(f-gT)$ to get $B_1,B_2,B_0$. The two maps to the overlap take $X=T,T^{-1}$, valid by $f=gT$. The constant maps $i_1,i_2$ from $B$ satisfy the respective divisibilities. Let $j(y,z)=j_1(y)-j_2(z)$.
 
For an element of $B_0$, L424 gives a $p^n$-th power coming from a Laurent polynomial. By L404 split it into polynomial contributions from the two charts. In the perfect rings $B_1,B_2$ take the corresponding Frobenius roots, with a negative sign on one side. Frobenius commutes with the maps and is additive and injective in $B_0$, so $j$ sends the resulting pair to the original element.
 
Suppose $j(y,z)=0$. Take a common Frobenius iterate so the powers of $y,z$ are represented by the two chart polynomials $P,Q$. By the kernel criterion L424, a further Frobenius iterate makes $P(T)-Q(T^{-1})$ a Laurent multiple of $(f-gT)$, where $P,Q$ now denote the raised polynomials. Write the multiplier as $U(T)+T^{-1}V(T^{-1})$. Subtract $(f-gT)U(T)$ from the first chart and $(g-fT^{-1})V(T^{-1})$ from the second. The remainders agree in the Laurent ring. The left has only nonnegative degrees and the right only nonpositive degrees, so eq_C_of_toLaurent_eq gives a common constant. Perfectness of $B$ gives its required Frobenius root, and injectivity in the two charts shows that $(y,z)$ comes from $B$. Both images of an element of $B$ agree on the overlap, completing exactness.
 
Take any perfect $S$-algebra $D$. By L444 and L399, $B\otimes_S D$ is reduced. If $x$ vanishes in both tensored charts, examine the image of $x$ in each prime residue field. In that field one image of $f,g$ divides the other. Choose the value of $X$ satisfying the corresponding chart equation. Use the perfect closure of the residue field as target. The field embeds into it by the zero-ideal case of L424 and reducedness. The chart universal property factors the evaluation through the appropriate chart. Together with the map from $D$ this gives a map from the tensor product. On pure tensors this sends $x$ to the image of its original residue in the perfect closure. The image vanishes by hypothesis, so the residue vanishes. This holds at every prime and reducedness gives $x=0$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=479#L451)

### L486 Typeclass instance L486

Compose the zeroth-coordinate homomorphism $A_{\inf}=W(O^\flat)\to O^\flat$ with $O^\flat\to b$ to give $b$ its $A_{\inf}$-algebra structure. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L486)

### L488 Typeclass instance L488

The scalar action of L486 is the $O^\flat$-action through the zeroth-coordinate map, so the composite algebra structure gives the scalar tower. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L488)

### L492 wittConstCoeff

The zeroth Witt coordinate preserves the ring operations and respects the structure map of $A_{\inf}$. Regard it first as an $A_{\inf}$-algebra homomorphism and then as its underlying linear map. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L492)

### L494 isSMulRegular_tensor_witt

Since $p^\flat$ is a nonunit in $O^\flat$, OFlat.exists_dvd_pow makes each nonzero element divide some $(p^\flat)^n$. By isTorsionFree_of_dvd_pow injectivity of multiplication by $p^\flat$ on $b$ gives torsion-freeness of $b$ over $O^\flat$, hence flatness over this valuation ring. The lemma witt_reduction_spec for $A_{\inf}$ and $W(b)$ gives both reductions modulo $p$ and injectivity of multiplication by $p$ on $W(b)$. Combine these with injectivity of $p$ on $\mathcal A$ in isSMulRegular_tensor_of_flat_mod. It gives injectivity of multiplication by $p$ on the tensor product. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=498#L494)

### L504 tensorCoeff

View each $O^\flat$-algebra as a module and tensor on the right with the fixed module $M$. A morphism is tensored on the first factor. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L504)

### L508 almostCoeff

In L504 take the fixed module $N\otimes_{O^\flat}\mathfrak m$, where $\mathfrak m$ is the maximal ideal of $O^\flat$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=509#L508)

### L513 MaxIdealFlat.exists_smul_eq

If $m=0$ take $s=t,k=0$ and $n=1$. If $m\ne0$, absolute integral closedness of $O^\flat$ gives $s$ with $s^2=m$. Since the maximal ideal is prime, $s$ belongs to it, so take $k=s$. As $s$ is a nonunit and $t\ne0$, OFlat.exists_dvd_pow gives $t\mid s^n$ for some $n$. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=515#L513)

### L522 IsRelAffine.hasCohomDenseImage_of_lifts

Fix $y\in Y(A)$ over a test ring $A$. Let $U\subset h_A$ be the inverse image of the image subfunctor along $y$. We need a cohomology equivalence for the inclusion of $U$. Full faithfulness of testIncl makes the representable comparison at the identity point and its restriction to the subfunctor objectwise bijective, so it suffices to prove it for $U\to h_A$ on rings.
 
Relative affineness makes the fiber of $X$ over $y$ representable. Its map to $h_A$ factors through $U$, is objectwise onto $U$, and is relatively affine by base change along the inclusion $U\to h_A$. Thus both $U$ and $h_A$ have the relative affine charts used for continuous cohomology. For an ideal $J$ of $A$ take the subfunctor of $h_A$ killing $J$. These zero loci are relatively affine, vary contravariantly in the ideal, and are determined by the structure map kernel. Killing $1$ requires the zero ring. For an idempotent $e$ the loci killing $e$ or $1-e$ have cohomologically dense union by the idempotent partition property of locConstCoeff. Apply Components.isCohomEquiv_of_connected.
 
For the remaining condition, let $J$ be proper and contain one of $e,1-e$ for every idempotent. Choose a maximal ideal $q$ containing $J$ and realize $A_q$ as a valuation subring $O$ of an algebraically closed field. If $f\colon A\to B$ kills $J$, every $b\notin q$ divides an idempotent $e$ outside $q$ by exists_idempotent_dvd_of_notMem. Then $1-e\in J$, so $f(e)=1$ and $f(b)$ is invertible. Thus $f$ factors through $O$. By surjectivity on valuation-ring points, $y$ lifts to $X$ over $O$. Map along $O\to B$ to see that the point for $f$ belongs to $U$. On this zero locus the inclusion of $U$ is therefore objectwise bijective. The connected component criterion gives the required cohomology equivalence. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=540#L522)

### L545 IsCohomDense.of_affine_cover

Fix $y\in Y(A)$. For each index $i$ with $V_i$ contained in $U$ on tests, take the representable fiber $h_{B_i}\to h_A$ of $V_i$ along $y$. Combine the maps $A\to B_i$ into $A\to\prod_i B_i$. On any valuation subring of an algebraically closed field the hypothesis puts the image of $y$ in one such $V_i$. The corresponding $A$-point lifts from $B_i$, and composing with the product projection gives a point of the product ring. By L522 its image in $h_A$ is cohomologically dense.
 
A test point of that image is represented by $g\colon\prod_i B_i\to C$. At any maximal ideal of $C$, the images of the product coordinate idempotents sum to $1$, so some $g(e_i)$ is outside the ideal. Along any arrow inverting it, the idempotent becomes $1$ and the other coordinates are killed. The map then factors through $B_i$ and the point lies in $V_i$, hence in $U$. Zariski descent for locally constant coefficients makes $U$ cohomologically dense in the preceding image. Use transitivity of density and the identity point of $h_A$ to conclude. [Lean source](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=558#L545)
