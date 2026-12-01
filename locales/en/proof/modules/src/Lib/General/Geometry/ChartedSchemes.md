# Closedness of comparison isomorphisms and schemes with charts

### L23 Comparison.isClosedClass

Take a comparison $c$ along a functor between the source categories. For an abelian-group-valued functor $N$ on the target category, precompose with $\psi$ and $\psi'$ on the respective source categories. Exactness in these functor categories is tested object by object, so both precomposition functors are exact. Applying $N$ to the components of $\eta$ gives the natural comparison. The `Comparison.devissage` lemma, through its `isClosedClass` component, gives the result. The comparison is bijective in every degree on the zero functor. In a short exact sequence whose first term has this property, the middle term has it if and only if the last term does. [Dévissage lemma for bijective comparisons](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l176-comparisondevissage) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FChartedSchemes.lean&view=source&end=24#L23)

### L28 Comparison.IsBijectiveOn

For a set-valued functor $P$, take the free abelian groups on $P\circ\psi$ and $P\circ\psi'$ as the coefficient objects on the two sides. Apply $P$ to the components of $\eta$ and extend linearly. Together with $c$ this gives the comparison from the cohomology of the first object to that of the second. The property `IsBijectiveOn` requires this map to be bijective in each degree. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FChartedSchemes.lean&view=source#L28)

### L32 IsCharted

Let $k$ be an $R$-algebra. For $Y\to\operatorname{Spec}R$, take its functor of points on $k$-algebras. The class `IsCharted` asserts that this functor has a subfunctor $V$ satisfying `IsCharting`. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FChartedSchemes.lean&view=source&end=33#L32)
