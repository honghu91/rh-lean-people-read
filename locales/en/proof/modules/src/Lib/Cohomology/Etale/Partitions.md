# Dense subfunctors, idempotent partitions, and Zariski descent

### L14 mono_of_app_injective

In the category of sets a morphism is monic exactly when it is injective. Thus each component is monic, and componentwise monicity makes the natural transformation monic. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=15#L14)

### L19 mayer_vietoris_shortExact

The inclusions of $U(A)\cap V(A)$ into $U(A)$ and $V(A)$ and then into $U(A)\cup V(A)$ form a pullback and a pushout at each object. Pointwise pushouts give a pushout in the functor category, and the free abelian group functor preserves it. Its additive pushout is the cokernel of the difference map from the intersection into the direct sum, given on generators by $(x,-x)$. This is exactness at the direct sum. The first component of the difference map includes a subset of the free basis, giving injectivity. Every generator of the union is from at least one piece, so the sum map is surjective. The sequence is short exact. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=23#L19)

### L25 isCohomEquiv_iff_range

Factor $g$ through its pointwise image. Since $g$ is monic, the first arrow of this factorization is pointwise bijective, hence an isomorphism. Identify the image with $U$ by the assumed equality. Free abelian groups preserve the isomorphism. Passing to cohomology, one can cancel composition with its pullback, so the two cohomology equivalence conditions agree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=26#L25)

### L34 IsCohomDense.isCohomEquiv

For every point $y$ of $Y$, pull $U\hookrightarrow Y$ back along $h_A\to Y$. The pullback projection is monic and has image $U_y$, the subfunctor in the density condition. The image criterion and $h$ make each such pullback a cohomology equivalence. Apply the fiberwise bijectivity criterion for the identity coefficient map to conclude that the original inclusion induces a bijection in every degree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=36#L34)

### L40 IsCohomDense.preimage

For any point $x$ of $E$, the pullback of $p^{-1}U$ along its point map is the pullback of $U$ along the point map of $p(x)$ by composition of point maps. The latter induces a cohomology equivalence by density, so $p^{-1}U$ is dense. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=41#L40)

### L44 IsCohomDense.of_top_le

The inequality $\top\le U$ gives $U=\top$. Its preimage at any point is the whole representable functor, so its inclusion is an isomorphism. Isomorphisms induce cohomology equivalences. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=45#L44)

### L49 IsCohomDense.trans

For any $y\in Y(A)$ write $U_y,V_y\subseteq h_A$ for the preimages of $U,V$. Pull $k$ back along $V_y\to V$ and use the dense inclusion to get a cohomology equivalence $U_y\cap V_y\to V_y$. By $h$ the inclusion $V_y\to h_A$ is an equivalence, so the composite from the intersection to $h_A$ is an equivalence. On the other hand, pulling $h$ back along $U_y\to Y$ shows that $U_y\cap V_y\to U_y$ is an equivalence. The image criterion checks the identifications of these pullbacks with intersections pointwise. Cancel the first inclusion in the second factorization to conclude that $U_y\to h_A$ is an equivalence. This is the density condition. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=53#L49)

### L57 IsCohomDense.mono

When $U\le V$, the preimage of $V$ in $U$ is all of $U$, which is dense by the maximal-subfunctor case. Apply transitivity to this preimage and the already dense $U$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=58#L57)

### L60 IsCohomDense.of_preimage_le

Pull back density of $U$ along $p$. Monotonicity of density then gives density of $W$ from $U.\mathrm{preimage}(p)\le W$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=61#L60)

### L64 IsCohomDense.inf

Pull $V$ back along the inclusion of $U$. The result is dense in $U$ by stability under preimage. There it is exactly the preimage of $U\cap V$, since the points already lie in $U$. Apply transitivity with density of $U$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=65#L64)

### L71 H.map_map

Cohomology is contravariant in the first variable. Pullback along $\mathbb Z[v]$ followed by pullback along $\mathbb Z[u]$ is pullback along $\mathbb Z[v]\circ\mathbb Z[u]=\mathbb Z[v\circ u]$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=72#L71)

### L74 IsCohomDense.isCohomEquiv_of_fromPreimage

In the pullback square for $u$ and $W\hookrightarrow Y$, the composite to $Y$ through $W$ is a cohomology equivalence by $h$ and density of $W$. The other composite through $X$ agrees with it by the pullback square. By stability of density under pullback, the inclusion into $X$ is a cohomology equivalence. Cancel that inclusion to obtain a cohomology equivalence for $u$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=76#L74)

### L86 H.push_bijective_of_points

Express the coefficient pushforward as a comparison with the identity on $Y$ in the first variable. For each $y\in Y(A)$ its universal point can be taken to be $(y,\mathrm{id}_A)$. Every compatible point is obtained from this one along the unique specified map $A\to B$. The coefficient comparison at this universal point is $\beta_A$, which is bijective by hypothesis. The universal-point criterion gives a bijection in every degree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=88#L86)

### L92 pointMap_bijective_of_existsUnique

The preimages of $y\in U(D)$ under the point map are exactly the arrows $a:L\to D$ satisfying $a\circ z=y$. Universe lifting and the subtype wrappers preserve this equality criterion. Each such $y$ has exactly one preimage by hypothesis, proving bijectivity at every object. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=95#L92)

### L99 exists_idempotent_dvd_of_notMem

Invert $g$ in the residue field of the maximal ideal $m$ and lift the inverse to get $bg+d=1$ with $d\in m$. Apply the comparability condition to $g,d$ to obtain an idempotent $e$, an equality $f(e)d=ga$, and the divisibility $d\mid(1-f(e))g$. If $f(e)\in m$, both terms of $g=(1-f(e))g+f(e)g$ belong to $m$, a contradiction. Now $f(e)=f(e)(bg+d)=g(bf(e)+a)$, so $g\mid f(e)$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=103#L99)

### L107 elemKillingMaps

At each $B$ take the arrows $f:A\to B$ satisfying $\iota(f)(e)=0$. Postcomposition with an arrow $B\to D$ still kills $e$ by functoriality and preservation of zero. Thus this is a subfunctor. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=108#L107)

### L114 HasPartitions.eq_zero_of_zero_ring

At each $B$ with $Y(B)$ nonempty, $\iota(B)$ is the zero ring. Its diagonal into its square is then bijective. The product condition of HasPartitions makes the diagonal of $F(B)$ bijective as well. This makes every pair of elements of that group equal. Thus the zero coefficient endomorphism is bijective at each such $B$. By L86 it induces an injective map on cohomology in every degree. The induced map is zero, so comparing $x$ with zero gives $x=0$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=117#L114)

### L121 HasPartitions.isCohomDense_partition

Pull back the two subfunctors along any point $k:A\to B$. Inside $h_B$ they are the arrows killing the idempotent $\iota(k)e$ or its complement. It suffices to show the union inclusion for such a pair is a cohomology equivalence. If $e=0$ or $1$, their union is the entire representable and the conclusion is immediate. Otherwise HasPartitions supplies the universal arrows $\pi:A\to B,\rho:A\to D$ killing $e$ and $1-e$, respectively. The ring maps are surjective, with kernels contained in $(e),(1-e)$. These ideals have zero intersection, giving injectivity of the product map. If the given target values lift to $x,y$ respectively, then $x+e(y-x)$ maps to both, since the first arrow kills the idempotent and the second sends it to one. Hence the product ring map is bijective. HasPartitions then gives the bijection $F(A)\to F(B)\times F(D)$.

Unique factorization at each point makes the two subfunctors representable by their universal arrows. Their free abelian group functors are projective, and evaluation at $\pi,\rho$ computes Hom. The Mayer–Vietoris sequence makes restriction from Hom of the union to the two Hom groups injective, since the direct sum of the two pieces surjects onto the union. Its composite with the comparison from $F(A)$ is the already bijective map $F(A)\to F(B)\times F(D)$. Thus the comparison in degree zero is bijective. An arrow in the intersection kills both $e$ and $1-e$, so its target ring is zero. The vanishing result for zero rings gives zero cohomology of the intersection in all degrees. Exactness identifies positive-degree cohomology of the union with that of the direct sum of the projective terms, hence with zero. The representable also has zero positive-degree cohomology. Together with degree-zero bijectivity this gives the cohomology equivalence for the union inclusion. [Mayer–Vietoris short exact sequence for subfunctors](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l19-mayer_vietoris_shortexact) · [Cohomological vanishing on zero-ring points](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l114-haspartitionseq_zero_of_zero_ring) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=137#L121)

### L142 HasPartitions.hasZariskiDescent

Assume $F$ satisfies the idempotent partition condition for $\iota$ and $\eta:\iota\to\kappa$ is objectwise injective. Assume divisibility comparability in $\kappa$ can be witnessed by idempotents from $\iota$. To prove Zariski descent, fix a point $y\in Y(A)$ and let $U_y$ be the preimage at that point. Let $I$ consist of the elements $a$ of $\kappa(A)$ for which the union of the arrows killing $a$ and $U_y$ is dense. Zero belongs to it since every arrow kills zero. For a linear combination take the intersection of the two dense subfunctors. Each arrow in that intersection outside $U_y$ kills both elements and hence their linear combination. By monotonicity of density, $I$ is an ideal.

If $I$ is contained in a maximal ideal $m$, the Zariski local condition supplies $g\notin m$ such that any arrow making $g$ a unit belongs to $U_y$. Use the idempotent divisibility lemma to obtain an idempotent $e$ in $\iota(A)$ with $\eta_A(e)\notin m$ and $g\mid\eta_A(e)$. The idempotent partition union is dense. An arrow killing $e$ also kills $\eta_A(e)$ by naturality. An arrow killing $1-e$ sends $\eta_A(e)$ to $1$ and therefore makes its divisor $g$ a unit, so it belongs to $U_y$. This puts $\eta_A(e)\in I$, a contradiction. Thus $I$ is the unit ideal, so the arrows killing $1$ together with $U_y$ form a dense subfunctor.

To check density of $U_y$ in that union, take a point $f:A\to B$ there. If it already lies in $U_y$, the preimage is the whole $h_B$. If it kills $1$ in $\kappa(A)$, then every composite along $B\to D$ still kills $1$. The trivial kernel of $\eta_D$ makes $\iota(D)$ the zero ring for every such arrow. The zero-ring vanishing result makes the cohomology of $h_B$ and of the preimage of $U_y$ therein zero, giving bijective restriction. Transitivity gives density at the original point and then the cohomology equivalence. This proves Zariski descent. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=153#L142)
