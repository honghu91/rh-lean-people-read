# PEL data and base change of group schemes

### L21 xiForm

For finite adelic vectors $x,y$, conjugate $y$ coordinatewise, take its dot product with $x$, and multiply by the finite adelic image of $\xi$. This gives $\xi\sum_j\overline{y_j}x_j$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=22#L21)

### L26 HasPadding

For an algebraic integer $c$, require a family of algebraic integers $a$ indexed by $\mathrm{Fin}(r-3)$. Their integer linear combinations must span $\mathcal O_E$, and $\bar c c+3+\sum_j\overline{a_j}a_j=r$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=27#L26)

### L32 PEL

The datum consists of $\beta,\mathfrak N\in\mathcal O_E$, $\xi\in E$, a rank, $r$, a degree cutoff index $i$, and two additive subgroups $T$ and $\Lambda$ of the adelic torsion module. Require $\bar\beta=1-\beta$, $r\ge3$, $\mathfrak N\ne0$, and a nonempty rank index set. The subgroup $T$ satisfies the `IsCutDegree` condition with counting bounds $\mathrm{thetaRanks}(T,r)$. If $j\le i$ and $r^j y\in T$, then $\mathfrak N y=0$. Also require $\#T$ to be odd. [Finite-degree condition](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean#l20-iscutdegree) · [Definition of theta ranks](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean#l25-thetaranks)

Test annihilation using $\psi_f(\xi\sum_j\overline{z_j}y_j)$. The torsion class of $y$ belongs to $T$ exactly when it pairs to $1$ with every $z$ of zero torsion class. It belongs to $\Lambda$ exactly when it pairs to $1$ with every $z$ whose class belongs to $\Lambda$. The subgroup $\Lambda$ contains all classes killed by $r$. Both $1,\beta$ must have paddings as in L26. For each specified complex embedding $\Phi_v$, the value $\Phi_v(\xi)$ has real part zero and positive imaginary part. For $v\ne v_0$ require $\Phi_v(\beta)=\Phi_{v_0}(\bar\beta)$, and also require $\Phi_{v_0}(\bar\beta)\ne\Phi_{v_0}(\beta)$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=49#L32)

### L53 PEL.Index

Use $\mathrm{Fin}(D.\mathrm{rank})$ to index the coordinates of vectors and matrices, from $0$ to one less than the rank. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source#L53)

### L56 PEL.levelTorsion

In the adelic torsion module of $D$, take the elements killed by the algebraic integer $\mathfrak N$ specifying the level. This is the kernel of the corresponding scalar operator and is an $\mathcal O_E$-submodule. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source#L56)

### L63 PEL.T_le_levelTorsion

Apply the second condition of `D.degree_spec` at $j=0$. Since $r^0=1$ and $0\le i$, every element of $T$ is killed by $\mathfrak N$ and belongs to the level torsion module. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=64#L63)

### L68 PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT

By `Nat.card_pos_iff`, positive natural-number cardinality implies finiteness. The cardinality of $T$ is odd and hence positive, giving the finite instance. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=69#L68)

### L74 PEL.IsGoodAt

Require that neither $r$ nor $\#T$ lie in the prime ideal $w$. There must be a prime $p$ and an integer $b$ with $p,\beta-b$ in $w$ and with $\beta-b$ coprime to $\bar\beta-b$. The level ideal $(\mathfrak N)$ and the product $w(p,\bar\beta-b)$ must sum to the unit ideal. Finally, there is a second finite place $v\ne w$ with $p,\beta-b\in v$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=76#L74)

### L81 PEL.HasClassLaws

Require the Picard class $c$ to satisfy the parallelogram law. For any test scheme and two of its points $x,y$, the pairing must satisfy $\langle\beta x,y\rangle_c=\langle x,(1-\beta)y\rangle_c$, and pullback at $y$ must give $\langle\beta y,y\rangle_c+c(0)$. [Parallelogram law for a Picard class](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l113-picparallelogramlaw) · [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=83#L81)

### L87 IsGroupBaseChange.pointEquiv

Let $T$ be a test scheme over $S'$. Postcompose a $T$-point of $A'$ with $p$ to get a $T$-point of $A$ over the composite structure map. The base change condition makes this map $O$-linear. Conversely, pair the $T$-point of $A$ with the structure map from $T$ to $S'$. The pullback property gives a unique lift to $A'$. The projection identities and uniqueness show that the two maps are inverses. [Definition of group base change](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l41-isgroupbasechange) · [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=88#L87)

### L92 IsGroupBaseChange.pullSection

Precompose a section of $A$ with $b$ to obtain a point over $S'$ with values in $A$. Precomposition preserves addition and scalar multiplication. Apply the inverse linear equivalence from L87 to get a section of $A'$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=93#L92)

### L95 IsGroupBaseChange.pullSection_comp

By L92 the pulled-back section is the preimage under L87 of the point given by $b$ followed by $z$. Postcomposition with $p$ recovers that point. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=96#L95)

### L100 IsGroupBaseChange.atPoint_picClass_pull

Evaluation of the class at $x$ means pullback along that point. Pullback along $p$ followed by pullback along $x$ is pullback along the composite point, which is exactly the image of $x$ under L87. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=101#L100)

### L105 IsGroupBaseChange.smul_id_comp

Use $A'$ as the test object in L87. The point correspondence sends $\mathrm{id}_{A'}$ to $p$, and linearity sends $m\,\mathrm{id}_{A'}$ to $mp$. This also equals postcomposition of $p$ by multiplication by $m$ on $A$. Taking the underlying scheme morphisms gives the identity. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=106#L105)

### L108 IsGroupBaseChange.nsmul_id_comp

Apply L105 to the image of the natural number $m$ in $O$. Scalar action by this natural-number cast agrees with $m$-fold addition on the additive objects. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=109#L108)

### L111 IsGroupBaseChange.translation_comp

On the point functor of $A'$, translation is addition of the identity point and the section point pulled back from the base. L87 is additive and sends the identity point to $p$. By L95 it sends the section point to evaluation of $z$ on $A'$. Their sum is the point obtained by composing $p$ with translation by $z$. Take the underlying scheme morphisms. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=113#L111)

### L118 IsGroupBaseChange.exists_hom_baseChange

Let $A'$ and $B'$ be the base changes of $A$ along $b$ and of $B$ along $c$, respectively. Let $F$ carry the structures obtained via $c$ to those obtained via $b$ naturally in the test scheme. Use the point correspondence for $B'$ to lift the component of $F$ at $A'$ followed by $p$ and $\chi$ uniquely to $\psi:A'\to B'$. For a test scheme $T$ and a point $u$, the image in $B$ of $u$ followed by $\psi$ is $F_T$ followed by the point corresponding under $h$, then by $\chi$. This follows from naturality and the defining lift. Precomposition, the point correspondences, and $\chi$ preserve addition and $O$-scalars, so injectivity of the point correspondence shows that $\psi$ is linear. Take $T$ to be the base and $u$ to be the pullback of $z$ from L92. The compatibility of $F$ with the structure maps and L95 give equality of the images of the two sections in $B$. Hence the sections agree. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=124#L118)
