# Test rings and cohomology with locally constant coefficients

### L15 IsAICLocal

The class requires $A$ to be a local domain that is absolutely integrally closed. The root property means each monic polynomial of positive degree over $A$ has a root in the ring. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L15)

### L19 IsTest

A test ring is absolutely integrally closed and reduced. It additionally requires that for any $a,b$ there be an idempotent $e$ making $a\mid eb$ and $b\mid (1-e)a$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=20#L19)

### L24 TestRing

Take the commutative rings satisfying `IsTest` and retain every ring homomorphism between them. This is a full subcategory of the category of commutative rings. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L24)

### L28 testIncl

Send each test ring and map to its underlying commutative ring and the same ring map, respectively. This is the inclusion of the full subcategory. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L28)

### L32 PointFunctor

A point functor is a covariant functor on small commutative rings with values in sets of the next universe. Its morphisms are natural transformations. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L32)

### L39 locConstSpec

Send each ring $A$ to the additive group of locally constant $\Lambda$-valued functions on $\operatorname{Spec}(A)$. A ring homomorphism induces a continuous map of spectra in the opposite direction. Precomposition along this map preserves local constancy and pointwise addition. The spectrum map reverses composition, and precomposition reverses it again, giving a covariant functor. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=40#L39)

### L44 locConstCoeff

Include test rings into commutative rings and apply L39 to get the locally constant functions on the spectrum. Use `liftCoeff` to regard the result in the coefficient category for cohomology. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L44)

### L48 mapOnTests

Restrict the natural transformation $u$ along the inclusion of test rings. At a test ring $A$ it is the same component $u_A$, and restriction preserves naturality. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L48)

### L52 HV.map

Apply the free abelian group functor to the restricted natural transformation and pull back in cohomology with coefficients `locConstCoeff`. Each degree gives a homomorphism from cohomology of $Y$ to cohomology of $X$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L52)

### L56 Components

For the locally constant coefficients in L44, the condition `Components` means the pullback of L52 is an isomorphism in every degree. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L56)

### L60 HasCohomDenseImage

Take the pointwise image subfunctor of $u$ on test rings and require `IsCohomDense` for the locally constant coefficients in L44. Thus for each point map from a representable, pull the image subfunctor back along the point map and require the inclusion, after applying the free abelian group functor, to induce cohomology bijections in every degree. [Definition of cohomological density](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean#l149-iscohomdense) · [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L60)

### L64 pointsToBase

An $A$-point is a morphism from $\operatorname{Spec}(A)$ to $X$. Compose with $s$ to get a morphism to $\operatorname{Spec}(R)$ and use the contravariant affine spectrum correspondence to obtain $R\to A$. Compatibility of the correspondence with composition makes this construction natural in $A$. [Lean source · construction](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=65#L64)

### L69 baseRingMap

At a ring $B$, apply the component of $s$ to the point $x$. The result is a point of the representable functor encoding a ring map $R\to B$. Take its underlying homomorphism. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L69)

### L71 baseRingMap_map

Naturality of $s$ implies that pushing $x$ along $f:B\to B'$ and taking the structure map agrees with taking $R\to B$ first and composing with $f$. This is the stated equality. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=72#L71)

### L76 zeroPoints

On each ring $B$ take the points whose structure map sends every element of $I$ to zero. By L71, pushing a point along a ring map sends each such zero to zero. Hence the points form a subfunctor. [Lean source · construction](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L76)

### L80 unitPoints

On each ring $B$ take the points whose structure map sends every element of $I$ to a unit. Ring maps preserve units, so by L71 the property persists after pushing a point along a ring map. This gives the subfunctor. [Lean source · construction](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=81#L80)

### L84 baseChangeOf

Take the fiber product using $s:X\to h_R$ and the map $h_B\to h_R$ induced by $\varphi:R\to B$. Over any ring, a point of this fiber product consists of a point of $X$ and a ring map from $B$, with the two induced maps from $R$ required to agree. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L84)
