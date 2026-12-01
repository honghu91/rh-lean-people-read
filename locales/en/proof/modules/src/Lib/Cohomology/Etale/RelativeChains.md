# Relative free abelian groups, local vanishing, transfer, and excision

### L19 relFreeAb.shortExact

At each object $A$, the map $\mathbb Z[U(A)]\to\mathbb Z[V(A)]$ sends its basis to a subset of the target basis and is therefore injective. The map $\pi_U$ is the objectwise quotient projection by its image, so it is surjective. An element $t$ lies in the kernel exactly when $t$ lies in that image, by eq_zero_iff. The short exact sequence in the functor category follows from exact_of_app. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=20#L19)

### L22 relFreeAb.isCohomEquiv_iff_subsingleton

Apply isCohomEquiv_iff_subsingleton to the short exact sequence from relFreeAb.shortExact. Thus $\mathbb Z[U]\to\mathbb Z[V]$ induces bijections in contravariant Ext in every degree if and only if every $\operatorname{Ext}^n(\mathbb Z[V]/\mathbb Z[U],F)$ is zero. [Cohomology equivalence and Ext vanishing for the quotient](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l135-iscohomequiv_iff_subsingleton) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=23#L22)

### L27 relFreeAb.mk_eq_zero

If $x\in U(A)$, then $[x]$ is the image in $\mathbb Z[V(A)]$ of the corresponding basis element of $\mathbb Z[U(A)]$. By eq_zero_iff for the cokernel, the quotient class of $[x]$ is zero. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L27)

### L29 Typeclass instance L29

The standard basis linearly identifies $\mathbb Z[V(A)]$ with the module of finitely supported integer-valued functions on $V(A)$. Free abelian groups are flat over the integers. Transfer flatness to each functor value by Flat.of_linearEquiv. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L29)

### L31 relFreeAb.mem_of_mk_mem

Choose a representative $t\in\mathbb Z[V(A)]$ of an arbitrary quotient class. Induct on $t$ in the free abelian group. The image of zero lies in $S$, and the images of the generators lie in $S$ by hypothesis. The subgroup $S$ is closed under negation and addition. Hence every quotient class lies in $S$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=32#L31)

### L34 Typeclass instance L34

At each object, extend the assignments $[x]\mapsto[x]$ for $x\in U(A)$ and $[x]\mapsto0$ for $x\notin U(A)$ to a linear map $\mathbb Z[V(A)]\to\mathbb Z[U(A)]$. On the basis it is a left inverse to the subgroup inclusion. Applying split_tfae' to the inclusion and its quotient projection gives a linear section of that projection. The quotient is therefore a retract of a free flat module, so it is flat by Flat.of_retract. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=36#L34)

### L39 freeAb.prod

At the object $A$, send the generator $[(x,y)]\mapsto[x]\otimes[y]$ and extend linearly by the universal property of the free abelian group. Along any morphism the two composites agree on generators, giving the tensor product of the two basis elements of the component images. This proves naturality. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=40#L39)

### L42 Typeclass instance L42

At each object, use the standard basis indexed by $(x,y)$ and the tensor-product basis $[x]\otimes[y]$. In their basis coordinates both modules identify with finitely supported integer-valued functions on the same index set, giving a linear isomorphism. It agrees on generators with freeAb.prod, hence equals it by lift_ext. The components are therefore bijective, so isoOfAppBijective gives the natural isomorphism. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=44#L42)

### L48 relFreeAb.mem_of_map_eq_zero

Let $q:N(A)\to N(A)/S$. On each fiber of $u_A$ the values $q\varphi_A[x]$ agree because their differences belong to $S$. Extend the resulting function to $V(A)$ by zero at points outside the image, and extend linearly to $\lambda:\mathbb Z[V(A)]\to N(A)/S$. On generators, $\lambda\mathbb Z[u_A]=q\varphi_A$. For $y\in U(A)$, if $y=u_Ax$ then the second hypothesis gives $\lambda[y]=0$. At points with no preimage it is zero by definition. If $\pi_U\mathbb Z[u_A]t=0$, then $\mathbb Z[u_A]t$ lies in the image of $\mathbb Z[U(A)]$. Hence $q\varphi_A t=0$, which gives $\varphi_A t\in S$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=53#L48)

### L56 zeroSection

At each object take only the zero element. The components of a morphism of the underlying abelian-group functor are additive, so they preserve zero. This gives a subfunctor of the underlying set-valued functor. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=57#L56)

### L61 locallyZero

For $s\in N(A)$, the morphisms killing it form a subfunctor of the representable functor. For zero this is the whole representable functor, which is dense by IsCohomDense.of_top_le. If the subfunctors killing $s,t$ are cohomologically dense for $F$, their intersection is dense by IsCohomDense.inf. Every morphism in the intersection kills $s-t$. Monotonicity of density then makes the subfunctor killing the difference dense. Containing zero and being closed under differences gives the additive subgroup. [Intersection of two cohomologically dense subfunctors](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l64-iscohomdenseinf) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=63#L61)

### L66 cohomology_eq_zero_of_locallyZero

Use strong induction on $n$ simultaneously for all such functors $N$. Put $M=\mathbb Z[N]/\mathbb Z[\{0\}]$. Sending the generator $[s]$ to $s$ gives an objectwise surjection $M\to N$, with kernel $K$. The zero section is cohomologically dense in $N$, since its pullback along a point consists of the morphisms killing that point. The lemmas IsCohomDense.isCohomEquiv and relFreeAb.isCohomEquiv_iff_subsingleton therefore give vanishing of Ext from $M$ in every degree.
 
Every quotient generator $[s]$ vanishes on the dense subfunctor of morphisms killing $s$, so it is locally zero. By relFreeAb.mem_of_mk_mem all sections of $M$ are locally zero. The same morphisms kill a section of $K$ because the kernel inclusion is injective at each object. For $m<n$, induction gives $\operatorname{Ext}^m(K,F)=0$. Thus the arrow $\operatorname{Ext}^m(M,F)\to\operatorname{Ext}^m(K,F)$ in the long exact sequence is surjective, with zero mapping to zero. By LongExactSeq.f_injective_of_g_surjective the map $\operatorname{Ext}^n(N,F)\to\operatorname{Ext}^n(M,F)$ is injective. For $n=0$ the lower-degree condition is vacuous. The target vanishes, so the original class is zero. [Injectivity from lower-degree surjectivity in the long exact sequence](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l123-longexactseqf_injective_of_g_surjective) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=73#L66)

### L77 LocalIso.isCohomEquiv

Factor $\alpha$ into the objectwise surjection $M\to I$ and inclusion $I\hookrightarrow N$, where $I=\ker(N\to\operatorname{coker}\alpha)$. The cokernel criterion eq_zero_iff gives surjectivity of the first arrow. Its kernel is $\ker\alpha$, whose sections are locally zero by the first hypothesis and injectivity of the kernel inclusion. Every section of the cokernel is represented by a section of $N$, so it is locally zero by the second hypothesis. Apply cohomology_eq_zero_of_locallyZero to get vanishing of Ext in every degree for both kernel and cokernel. On $0\to\ker\alpha\to M\to I\to0$, use isCohomEquiv_quotient_of_acyclic. On $0\to I\to N\to\operatorname{coker}\alpha\to0$, use isCohomEquiv_iff_subsingleton. The resulting equivalences compose. [Ext vanishing for locally zero functors](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean#l66-cohomology_eq_zero_of_locallyzero) · [Equivalence for the quotient with an acyclic kernel](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l142-iscohomequiv_quotient_of_acyclic) · [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=84#L77)

### L89 exists_transfer_map

Let $P$ consist of the pairs in the same fiber of $p$ for which the two families of values of the $f_i$ agree up to permutation. Naturality lets us keep the same permutation after applying any morphism. Let $d_0,d_1$ be the free abelian group maps induced by the projections. Set $Q=\operatorname{coker}(d_0-d_1)$ with quotient projection $m$. The values of $p$ are equal on each fiber, and reindexing the sum by a permutation preserves it. Thus $\mathbb Z[p]$ and $\sum_i\mathbb Z[f_i]$ kill the relations and descend to $l$ and $\nu$, giving the first two identities. For the third, first compose with the surjection $m$. Use $p'\circ f_i=p$ in each summand to obtain $|\iota|$ copies of $\mathbb Z[p]$, then cancel $m$.
 
Assume $\operatorname{im}p$ and $P$ are cohomologically dense for $F$. If $p_A(x)=p_A(y)$, pull $P$ back along the point $(x,y)$ to obtain a dense subfunctor on which $m([x]-[y])$ vanishes. Lift an element of $\ker l$ to $\mathbb Z[V'(A)]$ and apply relFreeAb.mem_of_map_eq_zero with $U=\bot$ and the subgroup of locally zero sections of $Q(A)$. This makes the whole kernel locally zero. For a generator $[z]$ of the cokernel, pull back $\operatorname{im}p$ along $z$. Over this dense subfunctor the generator comes from the image of $l$, so its quotient class is locally zero. Induction on the free abelian group extends this property to every cokernel class. By LocalIso.isCohomEquiv, $l$ is the required cohomology equivalence. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=105#L89)

### L110 relFreeAb.map

First map the generators of the free abelian group by $[x]\mapsto[u_A(x)]$, then project to the target quotient. If $x\in U'(A)$, the hypothesis gives $u_A(x)\in U(A)$. Its image is zero by relFreeAb.mk_eq_zero. These generators impose all the source quotient relations. The cokernel universal property therefore gives the natural morphism on the quotients. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=111#L110)

### L113 relFreeAb.π_map

Applying the quotient morphism after the first projection gives the target quotient class of $[u_A(x)]$ on the generator $[x]$. This agrees with $\pi_U\circ\mathbb Z[u]$ by the defining identity of abCoker.desc. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L113)

### L115 relFreeAb.map_comp

The subfunctor containment condition is preserved by composition. On each quotient generator $[x]$, the composite of the two relative maps and the relative map of the composite both take the quotient class of $(u_A\circ v_A)(x)$. They agree by relFreeAb.hom_ext. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L115)

### L120 relFreeAb.shortExact_triple

Objectwise set $R=\operatorname{im}u\cup U$. For the first arrow, apply relFreeAb.mem_of_map_eq_zero to the kernel with $\varphi=\pi_{u^{-1}U}$ and the zero subgroup. Since $u_A$ is injective, differences of generators in any one fiber vanish, and generators in $u^{-1}U$ vanish in the quotient. Thus the first arrow is injective. The second arrow kills each image generator $[u_A(x)]$ and hence the whole image of the first arrow. Conversely lift an element of the second kernel to $\mathbb Z[V(A)]$ and apply the same lemma with the identity map, $\varphi=\pi_U$, and the image of the first arrow as subgroup. A generator belonging to $R(A)$ comes from $u_A$, so its class lies in the first image, or belongs to $U(A)$, so its class vanishes. Hence the second kernel equals the first image. Finally every target generator $[y]$ comes from the same class in the middle term, proving surjectivity. Apply shortExact_of_app. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=125#L120)

### L127 relFreeAb.isCohomEquiv_of_le

Apply shortExact_triple to the inclusion $U\hookrightarrow V$ and subfunctor $U'$. The preimage is $U'.\mathrm{preimage}(U.\iota)$. Since $\operatorname{im}(U\hookrightarrow V)\cup U'=U$, the second arrow is the desired $\mathbb Z[V]/\mathbb Z[U']\to\mathbb Z[V]/\mathbb Z[U]$. The preimage is cohomologically dense, so the left term has vanishing Ext in every degree by IsCohomDense.isCohomEquiv and relFreeAb.isCohomEquiv_iff_subsingleton. Apply isCohomEquiv_quotient_of_acyclic. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=130#L127)

### L134 relFreeAb.excision

The assumed equality identifies $U'$ with $u^{-1}U$. The third term of shortExact_triple is $\mathbb Z[V]/\mathbb Z[\operatorname{im}u\cup U]$. The union is cohomologically dense, so IsCohomDense.isCohomEquiv and relFreeAb.isCohomEquiv_iff_subsingleton give vanishing of its relative Ext in every degree. Applying isCohomEquiv_iff_subsingleton to the short exact sequence shows that the first arrow gives the desired equivalence. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=136#L134)
