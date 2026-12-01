# The Hecke trace formula on the definite side

### L13 definiteForms

Intersect three spaces of functions. A function $F$ must satisfy $F(\iota(y)x)=\xi(y)F(x)$, be invariant under right translation by the level subgroup $K(\mathfrak N)$, and vanish at each $x$ that fails `IsSignedFrame` with sign matrix $1$. [Lean source](/?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean&view=source&end=14#L13)

### L21 definiteForms.rep

Let the group algebra act by right translation, then restrict the action to the Hecke subalgebra. Right translations preserve the left $\xi$-equivariance. Hecke elements are spanned by elements of $\operatorname{GU}^+$. The lemma `isSignedFrame_mul_iff` shows that right translation by such elements preserves the sign condition on frames and hence the vanishing condition. The `fixedToEigen` property of the Hecke algebra sends right $K(\mathfrak N)$-invariant vectors to right $K(\mathfrak N)$-invariant vectors. Thus the intersection is stable and carries the action by `Representation.subrepresentation`. [Invariance of the signed-frame condition](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l21-issignedframe_mul_iff) · [Group algebra operators preserving fixed vectors](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l32-fixedtoeigen) · [Lean source](/?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean&view=source&end=24#L21)

### L33 trace_definiteForms

Assume the coefficient representation space $W$ is finite-dimensional and the level is neat. Write $K=K(\mathfrak N)$ and $\iota=\operatorname{toFinGL}$. Index the double cosets with definite frames by $i$, with representatives $x_i$. By `finite_isSignedFrame_classes` and openness of the level, this index set is finite. Any finite adelic matrix $g$ can be written as $\iota(y)x k$ with $x$ the representative of its double coset and $k\in K$. By `isSignedFrame_mul_iff`, the frame for $g$ is definite exactly when the frame for $x$ is, in which case $x=x_i$. If two such expressions give the same right orbit under the level, they determine the same $i$ by the double coset condition. The quotient of the two rational matrices, after conjugation by $x_i$, lies in $K$. At sign matrix $1$, neatness forces this quotient to be $1$. Thus exactly one $(i,y)$ is possible in the definite case, and there is no such pair otherwise.

Apply `trace_eq_weighted_sum` to these representatives, with weights $1$ and both twists the identity. The finite fibers are the singletons or empty sets just described. It follows that the space of forms is finite-dimensional and its trace is [General weighted trace formula](/proof/notes?file=src%2FLib%2FShimura%2FTraceFormula%2FTraceFormula.lean#l15-trace_eq_weighted_sum)
$$
\sum_i\sum_y^{\mathrm{fin}} f_a(x_i^{-1}\iota(y)x_i)\,\operatorname{tr}\xi(y),
$$
Here $f_a$ is the coset function associated with the Hecke element. For fixed $i$, neatness also makes $y\mapsto x_i^{-1}\iota(y)x_iK$ injective. The finite support of $f_a$ therefore allows only finitely many $y$.

For each mark $\mu$, send $(i,y,\mu)$ to the rational orbit of $(x_iK,y^{-1},\mu)$. Orbits can coincide only when their first coordinates are in the same double coset. Both first coordinates are then the same chosen representative modulo the level, and neatness forces the rational element linking the two to be $1$. Thus $y$ and $\mu$ agree as well. Each orbit with a nonzero definite term is in the image by moving its first coordinate to some $x_iK$ using the double coset decomposition. By `countTerm_mk`, a nonzero term pulls back to $f_a(x_i^{-1}\iota(y)x_i)\ne0$. There are finitely many $i$ and $\mu$, and for each $i$ only finitely many admissible $y$. This proves that the orbital sum has finite support. [The orbital term at a representative](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l54-countterm_mk)

If $f_a$ vanishes on the relevant coset, both corresponding summands vanish. Otherwise regularity makes the characteristic polynomial $P$ of $y^{-1}$ separable. The character hypothesis gives $\operatorname{tr}\xi(y)=\sum_\mu w(P,\mu)$. Expand this finite sum, reindex by the injection into the orbits, and identify the terms using `countTerm_mk`. This proves the claimed trace identity. [Lean source](/?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean&view=source&end=61#L33)
