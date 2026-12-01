# Geometric ℓ-adic cohomology and its finite coefficients

### L22 ellAdicCoeff

For a test ring $A$, take the ring of locally constant $\mathbb F_\ell$-valued functions on $\operatorname{Spec}A$, then form its $\ell$-typical Witt vectors. Regard the resulting $\mathbb Z_\ell$-module functor as an abelian-group-valued coefficient functor. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source#L22)

### L26 ellAdicPull

For a map $M\to N$, first take the $\mathbb Z_\ell$-linear pullback in the first variable of Ext and then extend scalars to $\mathbb Q_\ell$. The pullback is Yoneda composition with the degree-zero class of the map, so it is additive in that map. Scalar extension also preserves addition, giving additive dependence on $M\to N$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=27#L26)

### L31 ellAdicPull.comp

On pure tensors the successive pullbacks equal the pullback along the composite with $\alpha$ followed by $\beta$, by `H.map_comp`. Both sides are additive, so induction on tensor expressions gives the equality for every $x$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=32#L31)

### L36 geomPoints

For a scheme $X$ over $\operatorname{Spec}R$, a geometric point over a test ring $B$ consists of $x\in X(B)$ and a ring map $\omega:\Omega\to B$ that induce the same structure over $R$. A morphism of schemes postcomposes $x$ and keeps $\omega$. Since the morphism is over the base, the compatibility condition is preserved. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=38#L36)

### L42 ellAdicCohom

Take the free abelian group functor $N_X$ on the geometric points of $X$ and form $\mathbb Q_\ell\otimes_{\mathbb Z_\ell}\operatorname{Ext}^n(N_X,F)$, where $F$ is the coefficient functor in L22. A scheme morphism induces a map of geometric point functors on the test rings. Pull back along the resulting map by L26, yielding a contravariant functor by the identity and composition laws for pullback. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=43#L42)

### L47 ellAdicCohom.galoisAction

For an $R$-algebra automorphism $g$ of $\Omega$, put $\tau_g(\omega,x)=(\omega\circ g,x)$ on geometric points. The identity automorphism gives the identity map, and $\tau_{gh}=\tau_h\circ\tau_g$. Pullback reverses composition once more, so $\tau_g^*$ defines a representation. When $\Gamma$ acts on $\Omega$ by $R$-algebra automorphisms, compose with the action homomorphism to obtain the representation of $\Gamma$. [Composition law for successive cohomological pullbacks](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean#l31-elladicpullcomp) · [Lean source · definition and representation laws](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=50#L47)

### L52 ellAdicCohom.map_galoisAction

The scheme morphism changes the $x$ component and the transition map for $g$ changes the $\omega$ component. Thus they commute on geometric points. Apply the free abelian group functor and the composition law for pullbacks in L31. The resulting pullbacks commute as well, which is the required equivariance. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=54#L52)

### L59 exists_ellAdicCoeff_modShortExact_pow

For a test ring $A$, let $C$ be the ring of locally constant $\mathbb F_\ell$-valued functions on its spectrum. Since Frobenius on $\mathbb F_\ell$ is the identity, $C$ is perfect. Truncate $W(C)$ to its first $k$ coordinates. The $k$ coordinates assemble into a locally constant function with values in $W_k(\mathbb F_\ell)$. This assembly map `unflip` and coordinate extraction are inverse to each other. Truncation and assembly are natural in the test ring, and their additivity follows at each point from additivity of Witt truncation.

By `truncate_surjective` every truncated vector lifts to a full Witt vector, so truncation is surjective. Its kernel consists of the vectors whose first $k$ coordinates vanish. The Witt reduction lemma identifies this kernel with $\ell^kW(C)$ and makes multiplication by $\ell$ injective, hence multiplication by $\ell^k$ is injective. The lemma `modShortExact_of_isReductionMod` gives a short exact sequence of coefficient functors from the surjectivity, kernel description, and injectivity at each object. [Reduction and the coordinate criterion for Witt vectors](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l218-witt_reduction_spec) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=66#L59)

### L71 exists_ellAdicCoeff_modShortExact

Use the zeroth Witt coordinate as $q$. Witt reduction gives surjectivity, kernel equal to the multiples of $\ell$, and absence of $\ell$-torsion in the Witt coefficients. By `modShortExact_of_isReductionMod`, these conditions at each object give the short exact sequence. Witt reduction also gives $\ell$-adic completeness at each object, so `IsCompleteTorsionFree.isDerivedComplete` gives derived completeness. The derived completeness lemma for cohomology passes it to Ext for every $N$ and every degree. [Short exactness from coefficient reduction](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l94-modshortexact_of_isreductionmod) · [Derived completeness passes to cohomology](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l81-isderivedcompletecohomology) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=76#L71)

### L81 finite_H_ellAdicCoeff

Let $H$ be Ext with integral coefficients and let $q_*$ be the reduction map from L71. The long exact cohomology sequence of the short exact coefficient sequence gives $\ker q_*=\ell H$. For each element of the finite group $H^n(N,\mathbb F_\ell)$ that lies in the image of $q_*$, choose a lift. For the other elements choose any vector, such as zero. Form the finite free $\mathbb Z_\ell$-module $D$ on this finite group as an index set. Define $f:D\to H$ by sending its basis vectors to the chosen vectors.

For every $x\in H$, subtract the image of the basis vector indexed by $q_*(x)$. The difference lies in $\ker q_*$, so $x\in f(D)+\ell H$. The finite product of copies of the complete ring $\mathbb Z_\ell$ gives derived completeness of $D$, and L71 gives derived completeness of $H$. The approximation lemma for derived complete modules upgrades the approximation modulo $\ell$ to an exact preimage. Thus $f$ is surjective and $H$ is finitely generated. [Obtaining exact preimages by approximation in derived complete modules](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=86#L81)

### L91 IsCohomEquiv.bijective_ellAdicPull

Use the same short exact coefficient sequence from L71 for the source and target. Comparison is the identity on coefficients, so it commutes with reduction. Both integral coefficient Ext groups are derived $\ell$-complete in every degree, and the hypothesis gives bijective comparison in every degree with coefficients modulo $\ell$. The comparison lemma for reduction of derived complete modules makes the integral pullbacks bijective. Tensor these isomorphisms with $\mathbb Q_\ell$ to obtain bijectivity of the pullbacks in L26. [Bijective comparison from reduction and derived completeness](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l109-comparisonisbijectiveof_mod) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=94#L91)
