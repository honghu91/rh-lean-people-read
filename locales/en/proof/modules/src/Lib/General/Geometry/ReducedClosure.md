# Transition functions for line bundles and reduced closures

### L13 specMap

View the ring homomorphism $\phi:A\to B$ as a morphism of commutative rings. Applying the contravariant spectrum functor gives $\operatorname{Spec}B\to\operatorname{Spec}A$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=14#L13)

### L17 LandsIn

Require the preimage of $U$ to contain the whole of $Y$. Equivalently, every point of $Y$ is sent into $U$ by $t$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L17)

### L21 PointFn

A point function assigns $f_A(t)\in A$ to each commutative ring $A$ and each $A$-point $t:\operatorname{Spec}A\to X$. This is a product over all $(A,t)$, with pointwise ring operations. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L21)

### L23 landsIn_inf

For each source point $y$, membership of $t(y)$ in the intersection is equivalent to membership in both open sets. Distribute the universal quantifier over the two conditions. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L23)

### L25 landsIn_top

The preimage of the whole open set is the whole source. The required inclusion is reflexive. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L25)

### L27 landsIn_preimage

The preimage along $s$ of $t^{-1}(U')$ is the preimage of $U'$ along $t\circ s$, so the two conditions coincide. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L27)

### L29 LandsIn.comp

If the image of $t$ lies in $U$, apply this to $a(z)$ for any $a$ and each source point $z$. It gives $t(a(z))\in U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L29)

### L33 PointFn.IsRegularOn

For a ring homomorphism $\phi:A\to B$ and an $A$-point $t$ landing in $U$, require $f_B(t\circ\operatorname{Spec}\phi)=\phi(f_A(t))$. Regularity on $U$ is this compatibility with every change of the point's coefficient ring. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=34#L33)

### L37 PointFn.evalSection

A point $t$ landing in $U'$ gives pullback of sections from $\Gamma(X,U')$ to $\Gamma(\operatorname{Spec}A,\operatorname{Spec}A)$. The standard isomorphism `Scheme.ΓSpecIso` identifies the latter with $A$, giving evaluation. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=38#L37)

### L42 PointFn.ofSection

For a section $s$, evaluate by L37 at points landing in $U$ and use zero elsewhere. In the first case L37 is a ring homomorphism and preserves zero, addition, and multiplication. All these identities hold at other points because the values are zero. This gives a nonunital ring homomorphism pointwise. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=43#L42)

### L47 LineBundle

Specify an open cover $U_i$ and transition functions $g_{ij}$. They commute with change of rings on pairwise overlaps, satisfy $g_{ii}=1$ on $U_i$, and satisfy $g_{ij}g_{jk}=g_{ik}$ on triple overlaps. Taking the third index equal to the first gives $g_{ij}g_{ji}=1$, so the transitions are invertible on overlaps. Finite intersections of the original covers are covers by distributivity. The corresponding products of transitions satisfy the conditions factor by factor. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=58#L47)

### L65 PointFn.pull

Given an $A$-point $t$ of $Y$, compose it with $p$ to obtain an $A$-point of $X$. Define $(p^*f)_A(t)=f_A(p\circ t)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L65)

### L67 Typeclass instance L67

For each $t:\operatorname{Spec}A\to X$, the structure morphism of $X$ induces $R\to A$, the scalar map at that point. The product of these ring maps gives the structure map of the ring of point functions and its $R$-algebra structure. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=68#L67)

### L72 LineBundle.pull

Use the opens $p^{-1}(U_i)$ and the transition functions $p^*g_{ij}$ of L65. Preimages preserve the cover. By L27 any point landing in the corresponding preimage maps into the original open set. Thus regularity, the diagonal identity, and the triple-overlap law are inherited. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=73#L72)

### L76 LineBundle.one

Use the single open set $X$ and constant transition function $1$. It commutes with change of rings, and the required overlap identities are $1=1$ and $1\cdot1=1$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L76)

### L79 LineBundle.inv

Keep the cover and set $h_{ij}=g_{ji}$. On overlaps $g_{ij}g_{ji}=g_{ii}=1$, so this is the inverse transition. Regularity and the diagonal identity are inherited. The triple-overlap law follows from commutative multiplication and $g_{kj}g_{ji}=g_{ki}$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L79)

### L83 LineBundle.mul

Cover $X$ by $U_i\cap V_a$, since both original covers cover $X$. The transition from $(i,a)$ to $(j,b)$ is $g_{ij}h_{ab}$. Compatibility with change of rings and the diagonal condition hold factorwise. On a triple overlap group the factors by their original bundles and apply their triple-overlap identities. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=84#L83)

### L88 LineBundle.IsSection

Require each $s_i$ to be regular on $U_i$ in the sense of L33. At any ring-valued point landing in both $U_i,U_j$, require $s_i=g_{ij}s_j$ on evaluation. These conditions glue the local sections into a global section. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=89#L88)

### L93 LineBundle.IsFrame

In addition to the section condition of L88, require every $A$-point landing in the chart to give a unit of $A$ as the value of $s_i$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L93)

### L96 LineBundle.IsIsomorphic

By definition $L$ and $M$ are isomorphic if $L\otimes M^{-1}$ has a global frame, meaning a section with unit values as in L93. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L96)

### L99 LineBundle.H0

Inside the $R$-module of families of point functions on the charts, take those satisfying L88 and vanishing off their respective charts. The zero family satisfies these conditions. A change of rings preserves addition and is compatible with the structure scalars, so both addition and scalar multiplication preserve regularity. Distributivity and commutation of scalars with transitions preserve the overlap identities. Both operations preserve zero values off the charts. This gives a submodule. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=101#L99)

### L105 exists_lift_of_dense_preimage

Let $\mathcal I$ be the defining ideal sheaf of the closed immersion $i$, and suppose $X$ is reduced. The vanishing set of the pulled-back ideal is $f^{-1}(\mathrm{im}\,i)$. It is closed and dense by hypothesis, so it is all of $X$. On each affine open of $X$, the pulled-back ideal lies in every prime ideal. The coordinate ring is reduced, so its nilradical and hence that ideal are zero. Thus $f$ kills $\mathcal I$. The universal property of the closed immersion factors $f$ through $i$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=108#L105)

### L111 IsDenseFamily

Take the images in $X$ of the unique points of the copies of $\operatorname{Spec}\mathbb C$. Require this set to be dense in $X$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L111)

### L115 IsSeparatingFamily

Require $X$ to be reduced and use L111 to require density of the family of complex points in $X$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L115)

### L119 exists_reduced_closure

Let $C$ be the topological closure of the images of the complex points. Let $Y$ be the closed subscheme defined by the vanishing ideal sheaf $\mathcal I(C)$, with closed immersion $i:Y\hookrightarrow X$. The image of each complex point lies in $C$, so its unique point lies in the preimage of the closed image. L105 factors it as $i\circ e_z$. On the affine cover of this closed subscheme induced from $X$, the coordinate rings are quotients by the vanishing ideals. These ideals are radical, so the quotient rings and hence $Y$ are reduced. The map $i$ is a topological embedding onto its image, and the original point images are dense in $C$. Thus the lifted points $e_z$ are dense in $Y$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=126#L119)
