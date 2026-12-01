# Closed classes under isomorphisms, finite unions and exact pullback

### L13 IsClosedClass.of_bijective

If the natural transformation $g:E\to Y$ is objectwise bijective, `isoOfAppBijective` makes it a natural isomorphism. The free abelian group functor sends it to an isomorphism. Hence `IsClosedClass.iff_of_isIso` takes $P(\mathbb Z[E])$ to $P(\mathbb Z[Y])$. [Invariance of a closed class under isomorphism](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l155-isclosedclassiff_of_isiso) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FClosedClasses.lean&view=source&end=14#L13)

### L18 IsClosedClass.freeAb_iSup

Suppose $S$ is closed under pairwise intersection and $P(\mathbb Z[V])$ holds for every $V\in S$. Induct on the size of the index set of the finite family. The free abelian group functor on the empty union is zero, so it satisfies $P$. When adding $V$, let $U$ be the old union. The intersection $V\cap U$ is the union of the intersections $V\cap U_i$, which still belong to $S$. Induction gives $P(\mathbb Z[U])$ and $P(\mathbb Z[V\cap U])$. The split short exact sequence for the direct sum and $P(\mathbb Z[V])$ give $P(\mathbb Z[U]\oplus\mathbb Z[V])$. Apply closedness to the `mayer_vietoris_shortExact` sequence. The intersection term and the middle direct sum then give $P(\mathbb Z[U\cup V])$. [Mayer–Vietoris short exact sequence for a union of subfunctors](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l19-mayer_vietoris_shortexact) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FClosedClasses.lean&view=source&end=24#L18)

### L29 IsClosedClass.comap

Suppose $\operatorname{id}_N=0$ for an object $N$. The exact functor $\Phi$ preserves identities and zero maps, so $\operatorname{id}_{\Phi N}=0$ and the zero-object condition gives $P(\Phi N)$. The functor $\Phi$ sends a short exact sequence in the source to one in the target by `map_of_exact`. If the image of the first term satisfies $P$, closedness says that $P$ holds for the image of the middle term if and only if $P$ holds for the image of the last term. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FClosedClasses.lean&view=source&end=31#L29)
