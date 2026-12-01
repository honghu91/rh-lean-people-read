# Finite coincidence sets and local Jacobian ratios

### L15 ConstIfCoincident

At a point $x$ over the dual numbers where the two maps agree, require that reducing $x$ to a $k$-point by $\varepsilon\mapsto0$ and extension back to $k[\varepsilon]$ recover $x$. [Lean source](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source#L15)

### L19 IsCoincidenceSet

Require every coincidence over the dual numbers to satisfy L15, each point of the finite set $s$ to be a coincidence, and each field-valued coincidence to be the extension of a point of $s$ along the structure map. [Lean source](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=20#L19)

### L25 exists_isCoincidenceSet

Assume $k$ is algebraically closed and $X$ separated, all coincidences over the dual numbers are constant, and finitely many étale charts cover the field-valued coincidences. At the universal point of each chart, separatedness gives a coincidence ideal $J$. After applying a map from the chart ring, the two images agree exactly when that map kills $J$. The chart ring is a finite-type $k$-algebra and therefore Noetherian, so $J$ has finitely many minimal primes. For each such $\mathfrak p$ use the Nullstellensatz to take a $k$-point $o$ with $\mathfrak p\subseteq\ker o$. Collect these points over all the charts into a finite set. Each kills $J$ and is a coincidence.

Conversely, represent a field-valued coincidence by a map $\phi$ from the ring of a chart covering it to the field. Its prime kernel contains $J$, hence some minimal prime $\mathfrak p$ of that ideal. At the corresponding $o$, any tangent vector killing $J$ gives a coincidence over the dual numbers. It is constant by hypothesis. Injectivity of the chart then makes every $\varepsilon$ component of the ring map zero. By `exists_mem_colon_of_tangent` there is $b\notin\ker o$ with $b\,\ker o\subseteq J$. Since $b\notin\mathfrak p$ and $\mathfrak p$ is prime and contains $J$, obtain $\ker o\subseteq\mathfrak p\subseteq\ker\phi$. By `eq_comp_structureMap_of_ker_le` the map $\phi$ is the extension of $o$ along $k\to K$. The dual-number condition is the original hypothesis, completing the conditions of L19. [Controlling the colon ideal from vanishing of tangent vectors](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean#l10-exists_mem_colon_of_tangent) · [Lean source · finite minimal primes and constant tangent coincidences](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=41#L25)

### L45 HasJacobianRatio

In each $d$-coordinate chart containing $c(w)$, read the coordinates of a tangent vector as the $\varepsilon$ components of its chart coordinates. Require a matrix $N$ of determinant $n$ such that, for every tangent vector based at $w$ and chart arrows $\alpha,\gamma$ representing its images under $u,c$, one has $t\xi(\alpha)-\xi(\gamma)=N(\xi(\alpha)-\xi(\gamma))$. [Lean source](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=48#L45)

### L53 EtaleChart.tangent_mem_range_of_jet

The projections from $k\oplus T^*$ to $k$ and from $k[\varepsilon]$ to $k$ are square-zero extensions. Openness of the chart gives a chart ring map $\gamma$ for $v$ and places every tangent vector at that base point in the chart. Étale uniqueness makes two chart ring maps equal if the base points and $\varepsilon$ coordinates agree. For the tangent vector obtained by evaluating $v$ at $\phi\in T$, coordinate $i$ is the value at $\phi$ of the square-zero component of $\gamma(X_i)$. Equality of these coordinates implies equality of the tangent vectors by étale uniqueness and then equality of $\phi$ by the given injectivity. The coordinate map is linear and injective and therefore a linear isomorphism $D$ by equal dimensions. For any tangent vector at the base point, take the preimage of its coordinates under $D$. Uniqueness again identifies it with the corresponding evaluation vector. Injectivity of the chart also gives the stated coordinate formula. [Lean source · coordinates determine the tangent vector](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=67#L53)

### L72 IsTangentPoly.hasJacobianRatio

Take $T$, the jet $v$ and the linear operator $B$ in the tangent polynomial data. On the tangent vector with parameter $\phi$, the value of $u$ equals the value of $c$ on the vector with parameter $B\phi$, and $c$ is injective on these evaluation vectors. The polynomial identity is $P(t)=P(0)\det(1-tB)$. Since $P(1)\ne0$, the operator $S=1-B$ is invertible and $P(0)\ne0$. By L53 for a source chart, every tangent vector at $w$ is an evaluation vector. At a coincidence injectivity gives $B\phi=\phi$, so $S\phi=0$ and $\phi=0$. The zero-direction evaluation factors through $k$, making that vector constant.

Apply L53 to any target chart containing $c(w)$. It gives $D:T\simeq k^d$ with coordinates $D(B\phi),D(\phi)$ for the two images under $u,c$. Use the matrix of $D(1-tB)S^{-1}D^{-1}$. It sends the difference $-D(S\phi)$ to $D(tB\phi-\phi)$. By multiplicativity of the determinant and invariance under conjugation, the determinant is $\det(1-tB)/\det(1-B)=P(t)/P(1)$. This gives the condition in L45. [Lean source · the Jacobian transformation matrix and its determinant](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=85#L72)
