# Restriction to first-order lifts and Galois twisting

### L17 PairRestrictBijective

PairRestrictBijective means that restriction along the functor forgetting the module and the map $B_{S,M}\to T$ gives a bijection on the cohomology of $N$ in every degree. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=18#L17)

### L20 PairRestrictBijective.injective_restrictToPairs

The degree-$n$ condition in $H$ makes the underlying restriction injective. The map restrictToPairs follows this by of, the injective inclusion into the graded direct sum. Hence the composite is injective. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=21#L20)

### L26 PairRestrictBijective.exists_hodgeTateMap_eq

Induct on $h$ to see that contractionPow $h$ is homogeneous of degree $h$. This holds by definition in degree zero. At the induction step, compose with the degree-one contraction class and add degrees by comp_of. Composing with the restriction of a degree-$q$ Hodge class gives a single component of degree $q+h$. Surjectivity of $H$ in that degree gives a preimage $\xi$, whose image in total Ext is the required class. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=29#L26)

### L31 HodgeTatePair.existsUnique_hom

Fix the underlying morphism $f$ of tests. The source module is finite free, so semilinearOfBasis defines the unique semilinear map taking the $i$-th standard basis vector to $v_i$. Pair it with $f$ to get the required morphism. Every morphism with these data has the same underlying map and the same semilinear component, since its values on the basis determine it. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=33#L31)

### L35 HodgeTatePair.isSquareZero_toGeneric

By surjectivity in exact_mulMu_proj, lift $t\in T$ to the thickening and take zero module component in the square-zero extension. This makes $B_{S,M}\to T$ surjective. For an element of its kernel, the first factor lies in the kernel of the thickening projection, and the second factor lies in the module summand of the trivial square-zero extension. In the product of two kernel elements, the first component vanishes by ker_thickeningProj_sq and the second by square-zero multiplication. Thus the kernel has square zero. [The exact sequence for the thickening](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l191-thickeningoverexact_mulmu_proj) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=39#L35)

### L43 IsChartCovered.pairRestrictBijective

Let $V$ be the union of the image subfunctors of all charts. Every field-valued point lies in an open chart, so $V$ contains all points Zariski locally by isLocallyEverything_of_open_cover. The generic-fibre coefficients on tests admit partitions by idempotents by hasPartitions_periodAlg. On pairs, lift each cut along an idempotent by keeping the rank and taking the standard basis to the corresponding standard basis. The universal property of the cut then follows from the universal property on the underlying tests and existsUnique_hom, and the coefficient decomposition is inherited from the tests. Thus hasZariskiDescent_genericOver lets us replace the point functor on tests by $V(T)$ and the one on pairs by its preimage in $X(B_{S,M})$. Both replacements induce cohomology equivalences.

Use HasUnivPoints.isBijective for the remaining restriction. For a $T$-point of a chart on $S$, choose the chart $a$ and its representing map $\zeta:R_a\to T$. Lift each coordinate value to the thickening and take the $i$-th standard basis vector as its module component in the pair $(S,T^n)$. Since the kernel of toGeneric has square zero, etale_polyEval_iff gives a unique lift $s:R_a\to B_{S,T^n}$ with these coordinate values. This point reduces to the given point, and the coefficient object of the pair is the same scalar coefficient object as that of the original test. [A comparison from universal points](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l191-comparisonhasunivpointsisbijective) · [Lifting an étale chart across a square-zero extension](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean#l55-etale_polyeval_iff)

Suppose a point of a target pair $D$ reduces to the image of the given point along $f:S\to D.\mathrm{test}$. Openness of the chart and the square-zero property put the entire lift in the same chart by IsOpenSub.mem_of_isSquareZero. Choose its representing ring map $\psi$. Injectivity of the chart map implies that $\psi$ and the image of $s$ along $f$ have the same reduction. At each coordinate the difference in the thickening component lies in the kernel of the projection, so exact_mulMu_proj writes it uniquely as $\mathrm{mulMu}(t_i)$. The module component gives the target module element $m_i$. A morphism of pairs must therefore take basis vector $i$ to $(t_i,m_i)$, and it exists uniquely by existsUnique_hom. Matching the coordinates and using uniqueness of étale lifting shows that the morphism takes the universal chart point to the prescribed point. This proves the required universal property, and the two cohomology equivalences transfer bijectivity back to the original restriction. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=72#L43)

### L78 PadicTest.structMap_twist

View both sides as ring homomorphisms out of $O_C[1/p]=\mathbb C_p$. They agree on the ring of integers by structMap_coe and the definition of twist. By IsLocalization.ringHom_ext, they agree at every $z$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=80#L78)

### L84 thickeningOver.mulMu_twist

Write $t$ as the projection of an element $x$ of the thickening. By mulMu_thickeningProj, $\mathrm{mulMu}_c(t)$ is obtained by multiplying $x$ by the image of $\mu$. The twisted structure map is the original structure map preceded by the action of $g$ on $A_{\inf}$, by tiltMap_comp on Witt coefficients. The lemma Lift.mu_sq_dvd_smul_mu_sub gives $g^{-1}\mu=\chi(g^{-1})\mu+\mu^2 a$. The term containing $\mu^2$ vanishes in the twisted thickening since $\mu$ lies in the square-zero kernel. Consequently the image of multiplication by $\mu$ under the original map is the image of multiplication by $\chi(g^{-1})\mu$ under the twisted map. Use the unique lift and mulMu_proj_mul to move this scalar multiplication to $T$. The argument of the twisted map is then $c.\mathrm{structMap}(\chi(g^{-1}))\,t$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=93#L84)

### L97 twistGenericCoeff

Each component is the identity on the additive group of the generic-fibre ring $R[1/p]$. Twisting changes the structure maps while the same ring morphisms act on the generic fibres, so the components are natural. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=98#L97)

### L102 HodgeTatePair.galTwist

Twist the underlying test of the pair by $g$ and keep its rank. Twist the test component of a morphism while keeping its semilinear component. The twist on tests preserves identities and composition, and the module maps compose as before. This defines an endofunctor of the pair category. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=103#L102)

### L107 HodgeTatePair.twistForms

For each $(S,n)$ the generic-fibre ring and the free module stay the same. Take the identity on their exterior algebra. The morphisms induce the same maps on these modules before and after twisting, giving naturality. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=108#L107)

### L110 HodgeTatePair.contractionPow_galTwist

Induct on $h$. For $h=0$ the class is the projection onto exterior degree zero. Restriction and composition with the two identity components preserve that projection by map_homClass and homClass_comp. In the induction step, expand contractionPow and use map_comp_assoc and Cocycle.map_cohomClass_restrict to commute restriction with composition. The naturality square of contractionCocycle.cohomClass_naturality moves the coefficient maps past one contraction, since the square is the identity on the underlying components. Apply the induction hypothesis to the remaining $h$ contractions to recover the original class of $h+1$ contractions. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=116#L110)
