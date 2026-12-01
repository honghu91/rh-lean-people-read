# Cohomology of disjoint unions

### L9 H.sigma_bijective

Induct on the degree $n$, allowing the coefficient functor $F$ to vary. In degree zero, `homEquiv₀` identifies cohomology with morphisms. The equivalence `freeAb.homEquiv` identifies these morphisms with natural transformations from the set-valued functor to the underlying functor of $F$. By the universal property of the disjoint union, specifying such a transformation is equivalent to specifying its restriction to each summand. This is the given map.

For the induction step, take an injective embedding $0\to F\to I$ and write $Q$ for its cokernel. The short exact sequence starting with $F$ gives natural long exact sequences in cohomology for the disjoint union and for each summand. Since $I$ is injective, $H^{n+1}(-,I)=0$. The connecting map from $H^n(-,Q)$ onto $H^{n+1}(-,F)$ is therefore surjective, with kernel the image of $H^n(-,I)$. By induction, the degree-$n$ restriction maps for $I,Q$ are both bijective. Apply `LongExactSeq.Hom.bijective_succ_family` to these compatible kernels and surjections to deduce that the degree-$n+1$ restriction map for $F$ is bijective. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDisjointUnions.lean&view=source&end=17#L9)
