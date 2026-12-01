# Cyclic subrepresentations and smooth vectors

### L10 cyclicSpan

Fix a vector $y$. Its cyclic subspace $\operatorname{cyclicSpan}(\rho,y)$ is the complex span of the translates $\rho(g)y$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source#L10)

### L12 self_mem_cyclicSpan

At $g=1$ the vector $y=\rho(1)y$ is a generator, hence lies in the cyclic subspace. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=13#L12)

### L15 apply_mem_cyclicSpan

On a generator the identity $\rho(g)\rho(h)y=\rho(gh)y$ gives another generator. By linearity, `Submodule.mapsTo_span` extends the invariance to their whole span. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=16#L15)

### L18 compactMean_mem_cyclicSpan

Let $x$ belong to the cyclic subspace and pass to the quotient of the representation space by that subspace. The cyclic subspace is invariant under every group element, so the images of $\rho(t)\rho(g)x$ are all zero for $t\in K$. In a smooth representation the compact mean can be computed using `map_compactMean_of_const`, so its quotient image is zero as well. The kernel of the quotient map is the cyclic subspace. [Compact mean when the image is constant](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean#l52-map_compactmean_of_const) · [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=21#L18)

### L25 smoothVectorRep

Take the vectors fixed by every element of some neighborhood of the identity. The zero vector has this property. For a sum use the intersection of the two fixing neighborhoods, and scalar multiplication preserves the property by linearity. For $a\in G$, if $x$ is fixed on a neighborhood $U$, then $\rho(a)x$ is fixed on the inverse image of that neighborhood by the continuous map $g\mapsto a^{-1}ga$. Indeed $\rho(g)\rho(a)x=\rho(a)\rho(a^{-1}ga)x$. Thus the vectors form an invariant subspace and give a subrepresentation. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=27#L25)

### L29 Typeclass instance L29

An element of the subrepresentation comes with a neighborhood of the identity fixing its underlying vector. Equality in the subspace follows from equality of underlying vectors, so the same neighborhood fixes the element in the restricted representation. Thus the subrepresentation is smooth. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=30#L29)
