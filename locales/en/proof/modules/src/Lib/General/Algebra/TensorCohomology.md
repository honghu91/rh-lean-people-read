# Flat change of coefficients in Ext cohomology

### L17 baseChangeMap_tmul

The change-of-coefficients map is constructed by the tensor product's universal property. On a pure tensor $m\otimes x$, its defining value is the pushforward of $x$ along the coefficient map $v\mapsto m\otimes v$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=18#L17)

### L22 Comparison.pullₗ

Use the cohomological comparison given by restriction along $\phi$, pushforward on coefficients along $\beta$, and pullback along $\alpha$. It preserves addition. To check $S$-linearity, express multiplication by a scalar as a pushforward on coefficients. Each component of $\beta$ is $S$-linear, so the scalar multiplication square commutes. The identity `Comparison.pull_push` passes this commutation to cohomology. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=24#L22)

### L26 baseChangeMap_pull

By additive induction on tensors it suffices to check pure tensors. On $m\otimes y$, one composite first compares and then pushes forward along $v\mapsto m\otimes v$. The other first pushes forward and then compares using the tensored transformation $\beta$. The coefficient square commutes since $(1\otimes\beta)(m\otimes v)=m\otimes\beta(v)$. Apply `Comparison.pull_push` to conclude. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=28#L26)

### L30 push_homReprEquiv_symm

Identify degree-zero Ext with Hom. The element $x$ corresponds to a natural map from the free representable functor to the original coefficients whose value on the identity at $A$ is $x$. Postcomposition with $\beta$ changes this value to $\beta_A(x)$. Transport this composition back to Ext using `mk₀_comp_mk₀`. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=32#L30)

### L34 Ten.freeAb_reprBy

For the free representable functor $\mathbb Z[h_A]$, use `addEquiv₀` and `homReprEquiv` to identify degree-zero Ext with evaluation of the coefficients at $A$. The identification respects scalar multiplication, which is itself a pushforward on coefficients as in L30. Under these identifications the degree-zero change-of-coefficients map is the identity of $M\otimes_S\Phi(A)$. This follows on pure tensors from L17 and L30, then on all tensors by addition. In positive degrees the free representable is projective, so both Ext groups vanish and the maps are bijective. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=38#L34)

### L40 hasFlatBaseChange_reprFunctor

The condition `FP` requires bijective change of coefficients for each choice of scalar rings, flat change-of-coefficients module, coefficient functor, and degree. The bijectivity in L34 applies to these arbitrary data and proves the condition for the free representable functor. [Definition of the flat base change condition](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l48-fp) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=41#L40)

### L45 Ten.devissage

For a short exact sequence $0\to N_1\to N_2\to N_3\to0$, take the long exact Ext sequence in the first variable and tensor each term with $M$. Flatness of $M$ preserves the initial injection and exactness at each subsequent term. The other long exact sequence uses the tensored coefficients. The change-of-coefficients maps supply the vertical arrows.

Each horizontal arrow is Yoneda composition with a degree-zero map or the extension class of the short exact sequence. Both commute with pushforward on coefficients. On a pure tensor the change of coefficients is pushforward along $v\mapsto m\otimes v$, so the squares commute, and addition extends the commutation to all tensors. This gives a map of long exact sequences. The `four_lemma` gives the first $r$ conditions for the quotient from the first $r$ conditions for the middle term and the first $r-1$ conditions for the kernel, with the conditions alternating between injectivity and surjectivity. The `five_lemma` gives equivalence of bijectivity in every degree for the middle term and quotient when it holds for the kernel. For the zero object both Ext groups vanish and comparison is bijective. These are the conditions of `Devissage`. [The dévissage conditions on comparison maps](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l170-devissage) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=56#L45)

### L60 IsAcyclicAt

Restrict the test category along $\phi$ and compare cohomology from the free representable $h_B$ with the restricted cohomology. Use identity maps on the coefficients and on the restricted first argument. The condition is that the comparison be bijective in every degree. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source#L60)

### L66 CoeffCompBij

Whisker $\beta$ on the right by the module-valued functor $F$ to obtain a map of coefficients, and use $\alpha$ as the comparison map on the first argument. The condition is that the induced cohomological comparison be bijective in every degree. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=67#L66)

### L69 Comparison.IsBijective.baseChangeMap_bijective_iff

Use the commuting square for coefficient comparison in each degree. Its top arrow tensors an already bijective comparison with $M$, so it is bijective. The left arrow is change of coefficients for $N$, bijective by `FP` and flatness. It follows that the right change-of-coefficients arrow is bijective exactly when the bottom comparison of the tensored coefficients is bijective. Apply this equivalence in every degree. [Commuting square for base change and comparison](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean#l26-basechangemap_pull) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=72#L69)
