# Schwartz–Bruhat functions and local conductors

### L18 schwartzBruhat

For a topological space $X$ and a subset $s$, take the locally constant, compactly supported complex functions on $X$ that vanish outside $s$. The zero function has these properties. Finite linear combinations remain locally constant and vanish outside $s$. Their topological supports are closed and contained in the union of the finitely many original compact supports, so they are compact. The functions form a complex vector subspace. [Lean source · definition and closure under linear combinations](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=20#L16)

### L22 schwartzBruhat.comp

Suppose $X$ is Hausdorff and $f:Y\to X$ is continuous with a continuous left inverse $g$. The image of $f$ is the fixed-point set of $fg$, hence closed. Since $f$ is a homeomorphism onto that image, the inverse image under $f$ of the original compact support is compact, and the topological support of the pullback is closed in it. Local constancy is preserved by continuous composition. If $\phi(f(y))\ne0$, then $f(y)\in s$. Now $g(s)\subseteq t$ and $g(f(y))=y$ give $y\in t$. Thus $\phi\circ f\in\operatorname{SchwartzBruhat}(t)$. [Lean source · closed embedding and the pullback of support](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=25#L22)

### L27 schwartzBruhat.isLocallyConstant_curry

Suppose $f_\gamma:Y\to X$ has left inverse $g_\gamma$, the two families are jointly continuous in parameter and point, and $\phi$ is locally constant with compact support $C$. Fix $\gamma_0$. Give the complex target the discrete topology and consider $(a,b,x)\mapsto\phi(f_a(g_b(x)))$. By continuity and compactness, when $a,b$ are sufficiently close to $\gamma_0$, the value at each point of $C$ agrees with its value at parameter pair $(\gamma_0,\gamma_0)$ at that same point. A finite subcover gives one common parameter neighborhood.

If $\phi(f_b(y))\ne0$, set $x=f_b(y)\in C$ and use $y=g_b(x)$. Comparing $(a,b)$ and $(b,b)$ at this point gives $\phi(f_a(y))=\phi(f_b(y))$. If $\phi(f_a(y))\ne0$, interchange $a,b$. If both values vanish the equality holds as well. Thus on one neighborhood of $\gamma_0$ the whole pullback function is constant as a function of the parameter. [Lean source · a uniform neighborhood on the compact support](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=33#L27)

### L37 integral_mem_of_isLocallyConstant

Assume the parameter space is compact with a finite measure on its Borel sets, and $f$ is a locally constant family of complex-valued functions. Local constancy and compactness make its range finite. Each fiber over a value is measurable. The pointwise integral is the sum of these finitely many function values, with each value weighted by the measure of its fiber. If all values lie in the complex subspace $P$, their linear combination belongs to $P$ as well. [Lean source · integration using the finite range](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=42#L37)

### L47 SemilocalField

These conditions hold for finite products of nonarchimedean local fields. The ring $F$ is a locally compact, separable and completely metrizable commutative topological ring with a Borel additive Haar measure. Specify a compact open subring $\mathcal O$ of measure $1$. Choose $\varpi\in\mathcal O$ invertible in $F$ whose positive integer powers tend to zero. Require also that $\mathcal O$ in $F$ satisfy the valuation-pair condition. [Definition of a valuation pair](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l382-isvaluationpair) · [Lean source · the ring, measure, and integral subring](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=56#L44)

### L61 IsIntegralUnit

Call $x$ an integral unit if $x\in\mathcal O$ and some $s\in\mathcal O$ satisfies $sx=1$. Commutativity makes this a two-sided inverse in $\mathcal O$. [Lean source · definition of an integral unit](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=61#L60)

### L64 invOnUnits

Use $\chi(x)^{-1}$ at integral units and zero elsewhere. This defines the truncated inverse character on all of $F$. [Lean source · inverse character on integral units](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=64#L63)

### L68 TameLocalChar

For a given character $\chi$, tameness supplies a finite commutative residue ring $R$ and a surjective reduction map $\pi:\mathcal O\to R$ with kernel $\varpi\mathcal O$. It also supplies a primitive multiplicative character $\eta$ on $R$. On integral inputs require $\eta(\pi(x))$ to equal the truncated inverse. Thus the inverse character on integral units is read from this finite quotient, and the residue classes of integral nonunits give zero. [Primitivity of a multiplicative character](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l36-isprimitivemulchar) · [Lean source · residue ring and primitive character](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=72#L66)

### L77 isIntegralUnit_iff_isUnit

For $u\in\mathcal O$, if its image in $F$ has an inverse lying in $\mathcal O$, regard that inverse as a subring element. Injectivity of the inclusion implies that the product is the identity in the subring. Conversely, mapping a unit of the subring and its inverse into $F$ gives the integral-unit condition. [Lean source · recognizing units in the integral subring](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=78#L77)

### L81 HasIntegralConductor

The integral conductor condition for an additive character $\psi$ requires continuity. It also requires that triviality on $t\mathcal O$, meaning $\psi(ts)=1$ for every $s\in\mathcal O$, be equivalent to $t\in\mathcal O$. In other words, $\mathcal O$ is its own annihilator under the multiplicative pairing defined using $\psi$. [Lean source · definition of conductor for an additive character](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=82#L80)
