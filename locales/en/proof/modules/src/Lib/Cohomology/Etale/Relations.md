# Relations between maps and cohomological pullbacks

### L15 relationLocus

At an object $A$ take the points of $W(A)$ for which $\sum_i c_i[f_i(A)(x)]=0$. For each arrow $A\to B$, naturality of $f_i$ gives $f_i(B)(W(A\to B)x)=Y(A\to B)f_i(A)x$. Extend $Y(A\to B)$ linearly and apply it to the zero relation to see that the relation remains zero. This is the application of `Cancels.mono`, so these points form a subfunctor. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean&view=source#L15)

### L17 relationLocus_sum_eq_zero

Include the relation subfunctor in $W$ and then apply $\sum_i c_i\mathbb Z[f_i]$. Each generator $[x]$ has image $\sum_i c_i[f_i(x)]$, which is zero by the definition of $x$. The free abelian group extensionality lemma `freeAb.hom_ext` gives the equality on the whole functor. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean&view=source&end=18#L17)

### L22 H.sum_map_eq_zero_of_relationLocus

Write $j$ for the inclusion of the relation subfunctor and take $x\in H^n(Y,F)$. The pullback of the sum is $j^*(\sum_i c_i f_i^*x)=\sum_i c_i(f_i\circ j)^*x$. Cohomology maps respect addition of morphisms between free abelian group functors and respect composition. By `relationLocus_sum_eq_zero` the corresponding sum of morphisms is zero, so this pullback is zero. The inclusion is a cohomological equivalence for the coefficients $F$, hence $j^*$ is injective in degree $n$ and the original sum is zero. [Free abelian group identity on the relation subfunctor](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean#l17-relationlocus_sum_eq_zero) · [Definition of a cohomological equivalence](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean#l102-iscohomequiv) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean&view=source&end=24#L22)
