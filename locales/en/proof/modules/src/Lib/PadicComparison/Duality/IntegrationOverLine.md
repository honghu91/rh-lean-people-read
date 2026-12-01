# Integration over the projective line, natural operations, and cohomology comparison

### L22 map_restrictAlong_restrictAlong

Let $\psi:D\to C'$ and $\varphi:C'\to C$. Restriction along $\varphi$ followed by restriction along $\psi$ agrees with restriction along $\varphi\circ\psi:D\to C$. This is TotalH.map_map. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=23#L22)

### L27 lineBasis_naturality

Split into the two cases of the Boolean index. For the cup class, etaAt_naturality identifies the two classes as pullbacks of the same natural class to the category of points of the projective line. For the identity class, use map_homClass and composition with the identity. In both cases, L22 combines the successive restrictions and map_comp_assoc combines the compositions of Ext classes. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=33#L27)

### L37 TorsionCoeff.HasLineFormula.bijective_iff_of_hasUnivPoints

The theorem lerayHirsch_naturality gives a commutative square, with compatibility of the two basis elements supplied by L27. The source comparison is bijective componentwise by the comparison on total Ext supplied by $k$. The comparison supplied by $k$ on the category of elements gives the bijection on the target. By Comparison.bijective_iff_of_comm_sq, the horizontal Leray–Hirsch maps are therefore bijective simultaneously. [Naturality of the Leray–Hirsch map](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l88-lerayhirsch_naturality) · [Criterion for bijectivity in the commutative square](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l58-comparisonbijective_iff_of_comm_sq) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=41#L37)

### L43 TorsionCoeff.HasLineFormula.onElements

By lerayHirsch_bijective_of_repr, it suffices to test the representable functors on the category of elements. At every representing object, hasUnivPoints_reprBy_elements supplies the universal-point comparison needed for L37. This transfers the original projective line formula to each required representable functor. [Testing Leray–Hirsch bijectivity on representables](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l172-lerayhirsch_bijective_of_repr) · [Universal points for representables in the category of elements](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l238-hasunivpoints_reprby_elements) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=45#L43)

### L49 TorsionCoeff.HasLineFormula.integrate

Invert the Leray–Hirsch bijection to decompose a class over the line into its coefficients at the constant class and the cup class. Project to the cup-class coefficient, indexed by false. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=50#L49)

### L52 TorsionCoeff.HasLineFormula.integrate_naturality

Surjectivity of the original projective line formula expresses every class as the image of a family of coefficients $w$ under the Leray–Hirsch map. The given commutation identity replaces the action of $f'$ on that image by the componentwise application of $f$ to $w$ followed by the second Leray–Hirsch map. Taking the cup-class coefficient gives the same result on both sides. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=54#L52)

### L56 TorsionCoeff.HasLineFormula.integrate_mul_cupClass

Distribute composition over addition. By lerayHirsch_single, the term containing the cup class has coefficient $y$ at false. Naturality of composition puts the term pulled back from the base in the slot for the identity class. Its coefficient at false is zero. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=60#L56)

### L66 ComparedTheory

In addition to the underlying theory, record an index set $I$, degree-zero Ext classes $b_i$ from the restricted locally constant coefficients to the coefficients of the theory, and projective line formulas for both theories. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=70#L66)

### L75 LineStage

Record a functor to the category of tests over $A$, a theory along that functor with a projective line formula, and a point of $(\mathbf P^1)^d$ over each test ring. The points must be compatible with the test morphisms. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=79#L75)

### L86 NaturalOp

At each stage with $d$ parameters, give an additive operation from total Ext with the pullback of $N$ as source to the corresponding group with $N'$ as source, using the same coefficient theory. The operation commutes with comparison maps given by restriction of the test category and the designated change of coefficients. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=90#L86)

### L96 LineStage.consTautPoint

Restrict the stage to the category of points $(c,p)$ of the projective line. Apply L43 to get the projective line formula for the restricted theory. Place $p$ first and take the other coordinates from the original section at $c$. The definition of morphisms in the point category gives naturality of the first coordinate, and the original section gives naturality of the other coordinates. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=98#L96)

### L102 NaturalOp.integrate

Restrict the input class to the category of points of the projective line, apply the original operation to the stage from L96, and extract the cup-class coefficient. For a comparison of stages, L52 and naturality of the basis move the comparison past integration. Naturality of the original operation then moves it past that operation. Naturality of the identity basis element identifies the remaining comparison with restriction of the input class. This proves commutativity. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=106#L102)

### L110 finite_of_exact

Exactness identifies the kernel of $g$ with the finite image $f(K)$. The image of $g$ lies in the finite group $P$. Apply finite_iff_finite_ker_range. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=112#L110)

### L121 ComparedTheory.IsGood

Require that the Leray–Hirsch map defined by the $b_i$ be bijective at $N$ and that total Ext from $N$ to the locally constant coefficients on the base be finite. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source#L121)

### L123 ComparedTheory.isClosedClass_isGood

For a functor with zero identity morphism, isClosedClass_lerayHirsch gives the Leray–Hirsch property, and H.subsingleton_of_id_eq_zero makes the Ext groups trivial. For a short exact sequence with first term satisfying IsGood, the same closure result gives equivalence of the Leray–Hirsch properties of the second and third terms. The relevant exact segments of total Ext with locally constant coefficients put each of the second and third groups between the other two. Apply L110 in both directions to get equivalence of their finiteness. [Closure of the Leray–Hirsch property in short exact sequences](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l154-isclosedclass_lerayhirsch) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=126#L123)

### L128 ComparedTheory.isGood_of_shortExact

Rotate the long exact comparison sequence from the short exact sequence. At each degree $n+1$, the five lemma transfers bijectivity for the second and third terms to the first. Then bijective_lerayHirsch_iff assembles the componentwise comparisons into the total comparison. For locally constant coefficients, take the exact segment with the total Ext group of the first term in the middle. Apply L110 to obtain finiteness. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=131#L128)

### L133 ComparedTheory.isGood_iff_of_isCohomEquiv

Apply $h$ to the locally constant theory and to $D$, both of which satisfy Zariski descent. Pullback along $\alpha$ is bijective on the respective total Ext groups. By lerayHirsch_mapRange_comp, these pullbacks form a commutative square with the Leray–Hirsch maps, so bijectivity is equivalent for the two maps. The locally constant bijection also transfers finiteness. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=138#L133)

### L140 ComparedTheory.isGood_of_retract

Write $L$ for the locally constant coefficient functor and $B_M$ for the comparison at $M$ given by $D.b$. Set $Q=N/\ell N$. Take the stages with no parameters in the locally constant theory and in $D$. Each natural operation commutes with comparison, since lerayHirsch_naturality constructs the required square from compatibility with each $b_i$. The values of $N$ are flat and the coefficients are torsion of the indicated prime. By comp_abCoker_surjective, $\pi^*$ is surjective in both theories, where $\pi:N\to Q$. [Surjectivity of pullback along the quotient by the prime](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l462-torsioncoeffcomp_abcoker_surjective)

First prove that $B_N$ is surjective. Write a target class as $\pi^*x$, which equals $\sum_i\rho_i(r_i(x))$ by hypothesis. Each $r_i(x)$ lies in the image of $B_{N'}$. Since comparison commutes with $\rho_i$, every summand and therefore the sum lies in the image of $B_N$.

For injectivity, lift a family in the kernel, component by component, to a family $w$ over $Q$. Commutation of comparison with pullback shows that $B_Q(w)$ pulls back to zero along $\pi$. Apply the Ext exact sequence of $0\to N\xrightarrow{\ell}N\to Q\to0$ in the restricted theory to write $B_Q(w)=\delta_D(v)$. By the surjectivity just proved, choose $v=B_N(u)$. Comparison commutes with the connecting map, so $B_Q(w)=B_Q(\delta_L u)$. Apply each $r_i$ and use compatibility with comparison and injectivity of $B_{N'}$ to obtain $r_i(w)=r_i(\delta_Lu)$ componentwise. Now $\sum_i\rho_i r_i=\pi^*$ shows that the original family equals $\pi^*\delta_L u=0$ componentwise.

In the locally constant theory, map the product of $\iota$ copies of total Ext from $N'$ by $(v_i)\mapsto\sum_i\rho_i(v_i)$. Surjectivity of $\pi^*$ and the same summation identity give surjectivity of this map. The product is finite, so total Ext from $N$ with locally constant coefficients is finite. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=157#L140)

### L163 ComparedTheory.isGood_of_integrate_params

Induct on the number $d$ of parameters. For $d=0$, take the natural operations from $N$ back to $Q=\operatorname{relFreeAb}(I.\mathrm{topPoints})$ to be composition with the restrictions of $\beta_i$. Functoriality of restriction makes these operations natural. To apply L140, verify that the sum of the composites is pullback of classes from $Q/\ell Q$ along the quotient map. By isBijective_relFreeAb_taut it suffices to pass to the category of points of $(\mathbf P^1)^m$ and check the equality on the tautological section. Naturality transports both the sum and the quotient map to that stage. The assumed identity with zero parameters then gives the desired formula. [Testing the comparison on the tautological section](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l253-isbijective_relfreeab_taut)

For the passage from $d$ to $d+1$, integrate out the first parameter and replace $\sigma$ by $j\mapsto\sigma(j+1)$. By L52 and lerayHirsch_mapRange_comp, composition with $\beta_i$ and with the section restriction moves inside the integral. Integration also commutes with the finite sum. Take the tautological point in the first projective-line variable, so the assumed formula identifies the integrands. Separate the first factor of the product on the right. The remaining factors and the pullback along the quotient are from the base, so they pull back together by naturality of etaAt and compatibility of restriction with composition. The first factor is the cup class plus the base class from $q'_{\sigma(0)}$. Integration by L56 leaves the product of the other factors, which is the identity required for the induction hypothesis. [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=187#L163)

### L194 ComparedTheory.isGood_topPoints_of_surjective

Let $X=(\mathbf P^1)^m$ be the point functor and set $Q=\operatorname{relFreeAb}(I.\mathrm{topPoints})$. Apply IdealFamily.exists_move_kernel on the test category with two $X$-points. Its hypothesis requires every maximal ideal to occur as the kernel of a test morphism. Apply TestOver.exists_quotient to the ideal and pass both points along the quotient map. The resulting kernel is the ideal itself because a maximal ideal equals its radical. Compatibility of the coordinates follows from the coordinatewise definition of $X$. Use the two tautological points as the moving parameters. The initial kernel is the pullback along the quotient projection of the morphism class of $I.\mathrm{constToZeros}$. [Moving the kernel](/proof/notes?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean#l46-idealfamilyexists_move_kernel) · [Quotient tests at maximal ideals](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l368-testoverexists_quotient)

Restriction to the tautological section in the second category of elements is bijective on total Ext by isBijective_relFreeAb_taut. Its composition with the assumed surjection is surjective. Thus the moved kernel comes from the Leray–Hirsch image of a finitely supported family $\beta$ restricted to the tautological section. For each $i$ in the support, define $T_i$ by using extendToZeros to extend the input class to the zero-locus coefficients at the first group of parameters, then composing with the restriction of $\theta_i$. The definition of zerosEquiv and compatibility of restriction with composition give naturality.

For any stage and second section $q'$, distribute composition over the sum on $i$ to identify it with the composite of the moved kernel and the extended class. The inverse identity of zerosEquiv says that the pullback of the extended class along the initial kernel is the original input pulled back along the quotient projection and the first section. The moving lemma at that stage therefore gives the formula required by L163, with the identity permutation on the coordinates. Apply L163 to deduce IsGood for $D$ at $Q$. [Equivalence and restriction for coefficients on the zero locus](/proof/notes?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean#l33-idealfamilyzerosequiv) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=220#L194)
