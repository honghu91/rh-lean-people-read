# A class number bound for definite Hermitian spaces from short bases

### L14 Space.card_classes_le

Let $E$ be a CM field with $f$ infinite places. Let the positive integer $N$ belong to the different, and let $K_0$ be the stabilizer of the standard positive definite Hermitian lattice of rank $n$. We bound the size of the double coset space $\Gamma\backslash G_f/K_0$. There is one class in rank zero. Assume $n\ge1$ and set $R=6N(fn)^2$. [Lean source · Class number bound and its hypotheses](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=16#L11)

**Attach two integral matrices to each class.** Choose a representative $g$. The short basis lemma gives $Y_g\in\mathrm{GL}_n(E)$ such that the finite adelic matrix $A_g=g^{-1}Y_g$ is integral at every finite place and every entry of $Y_g$ has modulus at most $R$ at each complex embedding. Set $G_g=Y_g^*Y_g$. For each entry of $A_g^{-1}$ apply approximation using the different to choose $X_g\in M_n(E)$ such that $A_g^{-1}-X_g$ is integral at every finite place and $|\Phi_\tau((X_g)_{ij})|\le(2f)^2N$. Since $g$ is unitary, $G_g=A_g^*A_g$, so the Gram matrix $G_g$ is integral. We also have

$$
A_gX_g=I-A_g(A_g^{-1}-X_g)
$$

which is integral at every finite place. Therefore $G_gX_g=A_g^*(A_gX_g)$ is integral. Attach the pair $(G_g,G_gX_g)$ to the class. [Lemma · Short bases in lattices](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l101-spaceexists_short_basis_stdspace) · [Lemma · Adelic approximation using the different](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l116-exists_rat_near_of_mem_differentideal) · [Lean source · Choose the basis and approximations and check integrality](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=29#L17)

**The pair determines the class.** Suppose $G_g=G_h$ and $G_gX_g=G_hX_h$. Invertibility of the Gram matrix gives $X_g=X_h$. It follows that

$$
A_h A_g^{-1}=A_hX_h+A_h(A_g^{-1}-X_g)
$$

is integral at every finite place. Interchanging $g,h$ proves the same for the inverse. The identity $G_g=G_h$ also makes $\gamma=Y_hY_g^{-1}$ a rational unitary matrix. Thus $A_hA_g^{-1}=h^{-1}\gamma g$ lies in the standard maximal compact subgroup, and $g,h$ represent the same double coset. [Lean source · Equal matrix pairs give rational unitary and integral transformations](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=37#L34)

**Count the pairs.** The triangle inequality applied entrywise to matrix multiplication bounds each entry of $G_g$ at every complex embedding by $nR^2\le R^3$, and each entry of $G_gX_g$ by $n^2R^2(2f)^2N\le R^3$. There are $2n^2$ algebraic integer coordinates in the pair. For two distinct points, some coordinate difference is a nonzero algebraic integer. Its absolute field norm is at least $1$, so its modulus at some complex embedding is at least $1$. Hence the maximum norm over the complex coordinates separates distinct points by at least $1$. Open balls of radius $1/2$ about these points are disjoint and lie in the ball of radius $R^3+1/2$. The ambient real dimension is $4fn^2$, so volume comparison bounds the number of points by $(1+2R^3)^{4fn^2}$. Injectivity gives the class number bound. [Lean source · Bound the complex norms entrywise](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=33#L30) · [Lemma · Counting separated tuples of algebraic integers](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l287-fillingencard_integral_le)

[Lean source](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=37#L14)
