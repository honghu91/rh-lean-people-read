# Gluing cohomology classes with supports

### L14 relFreeAb.restrict

Use the inclusion of $A$ into $B$. Each point of $A$ that lies in $U$ also lies in $B\cap U$, so the map on generators descends to the relative free abelian groups. This is the natural map from $\mathbb Z[A]/\mathbb Z[A\cap U]$ to $\mathbb Z[B]/\mathbb Z[B\cap U]$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=15#L14)

### L23 relFreeAb.exists_glued_class

Write $H_U^n(A)$ for the degree-$n$ cohomology of the relative free abelian group object $\mathbb Z[A]/\mathbb Z[U\cap A]$ with coefficient object $F$. Suppose the finitely many pieces $W_i$ are in an intersection-closed family $\mathcal S$ of subfunctors, with $H_U^n(A)=0$ for every $A\in\mathcal S$ and $n<d$. Let the degree-$d$ classes agree on pairwise overlaps, and assume that $U\cup\bigcup_iW_i$ is cohomologically dense for $F$. For two subfunctors $A,B$, the Mayer–Vietoris short exact sequence of relative free groups can be checked objectwise. A generator in the intersection maps to $(x,-x)$ in the direct sum, and the two parts of the direct sum are added in the union. Generators lying in $U$ are zero in the quotients. This gives the exact segment
$$
H_U^{n-1}(A\cap B)\longrightarrow H_U^n(A\cup B)
\longrightarrow H_U^n(A)\oplus H_U^n(B)
\longrightarrow H_U^n(A\cap B),
$$
The last map is the difference of the two restrictions. When $n=0$, the first term is zero.

Induct on the number of pieces with two claims. In degrees $n\le d$, a class on the union is determined by its restrictions. In degree $d$, compatible classes on the pieces have a common lift. The relative free group for the empty union is zero. In the induction step take $A=W_0$ and $B=\bigcup_{i>0}W_i$. The induction hypothesis applies to $B$. It applies to $A\cap B$ as the union of the $W_0\cap W_i$, because the family is closed under intersections. If $0<n\le d$, each intersection piece has zero cohomology in degree $n-1$, so $H_U^{n-1}(A\cap B)=0$. Exactness makes the restrictions to $A,B$ determine the class on the union, proving uniqueness. To glue, first glue the later pieces on $B$. The difference between the restrictions of that class and $x_0$ vanishes on each intersection piece, hence on all of $A\cap B$ by uniqueness. Exactness gives a lift to the union. Finally, by the density assumption, `excision` makes $H_U^d(V)\to H_U^d(\bigcup_i W_i)$ an isomorphism. Pull the lift back to $V$ through this isomorphism. [Excision isomorphism for relative cohomology](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean#l134-relfreeabexcision) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=47#L23)

### L51 relFreeAb.prod

The map goes from $\mathbb Z[V\times X]/\mathbb Z[(U\times X)\cup(V\times W)]$ to $(\mathbb Z[V]/\mathbb Z[U])\otimes(\mathbb Z[X]/\mathbb Z[W])$. Send each generator $(x,y)$ to $[x]\otimes[y]$. If $x\in U$ or $y\in W$, the corresponding tensor factor vanishes in the relative quotient. Thus the map kills the generators of the denominator and descends by the cokernel property. The formula on generators commutes with the subfunctor restriction maps, so the construction is natural. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=54#L51)
