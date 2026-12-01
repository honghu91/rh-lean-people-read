# A projective line obtained by gluing two perfect discs

### L17 Typeclass instance L17

The functor abTensor takes the tensor product of the two values at each object. Both values are flat by HasFlatValues.flat, and tensor products of flat modules are flat. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=18#L17)

### L26 monoidAlg

Take the monoid algebra $\mathcal O^\flat[S]$ of the commutative additive monoid $S$. The coefficient embedding makes it a commutative algebra over $\mathcal O^\flat$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L26)

### L30 charTwist

Send the monomial $T^s$ to $\chi(f(s))T^s$. Since $f$ is additive and $\chi$ is multiplicative, these images respect $T^{s+t}=T^sT^t$ and $T^0=1$. The universal property AddMonoidAlgebra.lift extends this assignment linearly to an algebra homomorphism. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=32#L30)

### L36 discToTorus

Use mapDomainAlgHom to change the monomial exponent by $g$. Because $g$ preserves addition and zero, $T^a\mapsto T^{g(a)}$ preserves multiplication and the unit. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L36)

### L40 evalZero

Use AddMonoidAlgebra.lift to send $T^0$ to $1$ and every monomial of positive exponent to zero. The sum of two nonnegative exponents is zero exactly when both are zero, so this assignment is multiplicative. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=41#L40)

### L45 pointOrTorus

For the Boolean index true take the torus algebra $\mathcal O^\flat[\mathbb Q]$, and for false take the point algebra $\mathcal O^\flat$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L45)

### L49 tiltPointsSum

At a test ring $R$, take the disjoint union of $\operatorname{Hom}(\psi(B_a),R^\flat)$ over the indices. A morphism of tests acts by postcomposition on each homomorphism, keeping its index. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L49)

### L53 twoDiscs

Take $\mathcal O^\flat[\mathbb Q_{\ge0}]$ in both Boolean components of tiltPointsSum. The result is the disjoint union of the point functors of the two discs. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L53)

### L57 gluing

Use the universal property of the free abelian group to specify the map on generators. Send a torus point $t$ to its restriction along $T^a\mapsto T^{-a}$ on the disc indexed by false, minus its restriction along $T^a\mapsto T^a$ on the disc indexed by true. Send the point component to the origin of the false disc. Apply $\psi$ to the restriction maps before precomposing. This commutes with postcomposition along test morphisms and gives a natural transformation. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=59#L57)

### L61 evalZero_comp

Both sides send $T^0$ to $1$ and send every monomial with positive exponent to zero. Since they are $\mathcal O^\flat$-algebra maps, they agree. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L61)

### L68 origin

At each test ring send every free generator to the generator given by the origin on the indicated disc. The origin is defined by evalZero, and evalZero_comp shows it is preserved by morphisms of tests. Thus the free extension is natural. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=69#L68)

### L73 projFirst

On free generators keep the point from the true component and send the false component to zero. Morphisms of tests preserve the Boolean index, so the pointwise extensions give a natural map. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=74#L73)

### L78 oneSub

Send a generator $[x]$ to $[x]-[x\circ\Delta_a]$. Postcomposition by a morphism of tests commutes with precomposition by $\Delta_a$, so this extends naturally. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=79#L78)

### L81 charTwist_comp_evalZero

At $T^0$ the twist factor is $\chi(0)=1$. At a positive exponent the twist only changes the coefficient, and evaluating still gives zero. Thus the composite agrees with evalZero on every monomial. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=82#L81)

### L84 charTwist_comp_discToTorus

On $T^a$, twisting by $g$ and then changing the exponent gives $\chi(g(a))T^{g(a)}$. Changing the exponent first and then twisting by the identity on the exponents gives the same result. Thus the maps agree by extensionality on monomials. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=85#L84)

### L87 oneSub_comp_gluing

For a torus generator, charTwist_comp_discToTorus shows that restriction along either sign of the exponents commutes with the corresponding disc twist. Both composites therefore give the original gluing term minus its twisted version. For a point generator, charTwist_comp_evalZero shows the twist fixes the origin of the false disc, so both sides are zero. Equality on all generators gives equality by freeAb.hom_ext. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=89#L87)

### L91 Typeclass instance L91

Two algebra maps out of the torus algebra with the same restriction to the true disc agree on every $T^{|s|}$. The exponents on which they agree form a subgroup because torus monomials are units, so they agree on $T^s$ as well. Hence restriction to the true disc is injective. At each test ring define a left inverse to the gluing map. Send every false-disc generator to the point generator $[*]$ in the source. A true-disc generator in the image of a torus point $t$ determines $t$ uniquely and is sent to $[*]-[t]$. A generator with no such preimage $t$ is sent to $[*]$. On a gluing image of a torus generator the composite gives $[*]-([*]-[t])=[t]$, and on the point generator it gives $[*]$. Thus the components are monomorphisms, and NatTrans.mono_iff_mono_app gives the claim. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=98#L91)

### L103 isCohomEquiv_gluing_tilt

Write $D=\mathcal O^\flat[\mathbb Q_{\ge0}]$, $G(B)=B\otimes_{\mathcal O^\flat}N$ and $\psi(B)=c^\flat\otimes_{\mathcal O^\flat} B$. The two disc algebras, the torus algebra and the point algebra are perfect because multiplication by $p$ on their exponent monoids is bijective and $\mathcal O^\flat$ is perfect. They remain perfect after tensoring with $c^\flat$ by perfectRing_tensor. The acyclicity assumption ac now gives vanishing in positive degree for each component, and isBijective_reprBy_iff identifies degree zero with $G(\psi(B))$. The free abelian functor on the disjoint union has the product of these cohomology groups. For the flat base change assertion, homTiltIso identifies each component with a representable functor. Tensor product commutes with finite products. Checking naturality on pure tensors shows that both free functors satisfy FP.

Before tensoring, the pullback on degree-zero cohomology is given by the following $\mathcal O^\flat$-linear map.
\[
 D\times D\longrightarrow \mathcal O^\flat\times\mathcal O^\flat[\mathbb Q],\qquad
 (y_0,y_1)\longmapsto (y_0(0),y_0(T^{-1})-y_1(T)).
\]
This map is obtained by evaluating on the point and torus generators respectively. Its inverse sends $(a,w)$ to $(a+w_-,a-w_+)$, where $w_+$ is the part of $w$ with nonnegative exponents and $w_-$ is its negative-exponent part with the exponents negated. The constant term belongs to $w_+$, so $w_-(0)=0$. Direct substitution in both orders gives the identity. Applying $(c^\flat\otimes-)\otimes N$ preserves the isomorphism. Thus the map in degree zero is bijective and both sides vanish in positive degrees, making gluing a cohomological equivalence for these coefficients. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=139#L103)

### L144 isCohomEquiv_gluing_generic

The result isAcyclicAt_almostCoeff gives vanishing of the positive cohomology with almost coefficients on perfect rings. Apply isCohomEquiv_gluing_tilt to get flat base change for source and target and bijectivity of the comparison. Apply periodAlg_of_almostCoeff using isPeriodRingPair_OC, flatness of $\mathbb C_p$ over $\mathcal O_C$, and perfectness and torsion-freeness of the tilted test rings. This transfers the comparison to period algebra coefficients. Finally, exists_periodAlg_iso_genericAlg identifies those coefficients with genericCoeff. [Acyclicity on perfect rings for almost coefficients](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean#l62-isacyclicat_almostcoeff) · [Transfer from almost coefficients to period algebras](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l95-coeffcompbijperiodalg_of_almostcoeff) · [Isomorphism with generic-fiber coefficients](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l125-exists_periodalg_iso_genericalg) · [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=150#L144)

### L154 subsingleton_coker_gluing

Gluing is pointwise a monomorphism, and tensoring with the flat functor $S$ preserves its cokernel exact sequence. By isCohomEquiv_iff_subsingleton it suffices that $S\otimes\mathrm{gluing}$ induces bijections in every degree. The dévissage reduces flat $S$ to free abelian functors on disjoint unions of representable point functors. For each representing test $c$ and each algebra $B_b$, a map from $c^\flat\otimes B_b$ into the tilt of a test ring is determined by its two restrictions. Full faithfulness of tilting identifies the first restriction with a morphism of tests out of $c$. The second is a point of $B_b$. The tensor product universal property constructs the inverse. The product formula for free abelian groups identifies the comparison with the product of the base-changed gluing comparisons over $c$. On both point and torus generators the exponent restrictions and evalZero preserve the restriction to $c^\flat$, so this identification commutes with gluing. The hypothesis makes each comparison bijective, hence their product is bijective and every degree of cokernel cohomology vanishes. [Dévissage of the cohomology comparison](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l176-comparisondevissage) · [Reduction to disjoint unions of representables](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l160-devissagebijective_of_sigma_repr) · [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=168#L154)
