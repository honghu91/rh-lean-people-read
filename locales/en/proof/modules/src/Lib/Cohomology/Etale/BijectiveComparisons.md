# Cohomology comparisons, representable fibers, and Čech descent

### L16 kerComplex

At each object $A$ take $\ker\beta_A$. Naturality restricts the structure maps of $M$ to maps between kernels, which inherit the functor laws. Kernel inclusions give a natural transformation to $M$ with pointwise zero composite with $\beta$. This gives a short complex. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=18#L16)

### L20 kerComplex_shortExact

Objectwise the kernel inclusion is injective with image equal to the kernel of $\alpha_A$, and $\alpha_A$ is surjective by hypothesis. Apply shortExact_of_app to these short exact sequences. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=21#L20)

### L26 exists_acyclic_cover

Take the disjoint union of representables for all pairs $(A,x)$ with $x\in M(A)$, then apply the free abelian group functor. By Yoneda the corresponding generator goes to $x$, giving a natural transformation $g$ that is surjective at each object. The lemma kerComplex_shortExact gives the short exact sequence with kernel $K$. Free abelian representables are projective. By H.sigma_bijective, positive-degree Ext from the disjoint union is the product of the zero groups for these representables. Hence the cover has vanishing positive-degree Ext for every coefficient functor. The term after the connecting map is zero in the contravariant long exact sequence, so every map $\operatorname{Ext}^n(K,F)\to\operatorname{Ext}^{n+1}(M,F)$ is surjective. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=30#L26)

### L34 piAbFunctor.lift

At $A$ take the product group homomorphism with components $f_{i,A}$. Projecting onto the $i$th factor makes naturality along any arrow the naturality of $f_i$. Thus these homomorphisms assemble into a natural transformation. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=35#L34)

### L39 H.pi_bijective

Induct on $n$ with arbitrary first argument $N$. In degree zero, mk₀_bijective identifies Ext with the group of natural transformations. Maps to the product are determined by their projection components, with inverse given by piAbFunctor.lift. At the successor step choose $0\to K\to P\to N\to0$ by exists_acyclic_cover. Take the contravariant long exact sequences for the product coefficients and for each factor. The coefficient projections give morphisms of these sequences. By induction the comparisons on the lower-degree terms for $K,P$ are bijective, and all connecting maps into the successor degree for $N$ are surjective. Apply Hom.bijective_succ_family to get bijectivity of the product comparison in that degree. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=44#L39)

### L48 IsCohomEquiv.of_bijective

By isoOfAppBijective a pointwise bijective transformation is an isomorphism. The free abelian group functor preserves it, and IsCohomEquiv.of_isIso gives the required equivalence. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=49#L48)

### L51 isPullback_iff

Pullbacks of set-valued functors are computed objectwise. At each $B$ the square must commute, and a pair $w\in W(B)$, $x\in E(B)$ with the same image must have a unique $z\in V(B)$ mapping to it. This is the set pullback property. Conversely, the objectwise lifts commute with arrows because both transports lift the same pair and the lift is unique. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=53#L51)

### L55 isPullback_fibreProd

By definition, the fiber product at each $B$ consists of pairs with the same image. The two projections have matching images. Conversely, a matching pair and its equality give an element of the fiber product, unique because its projections specify both entries. Apply isPullback_iff. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=56#L55)

### L58 isPullback_cech

Split a tuple in the next Čech level into its zeroth entry and the remaining $m+1$ entries. Their images in $Y$ agree. Conversely, prepend a matching entry to the remaining tuple to get a tuple in the next level. All entries have the same image in $Y$, and its two projections determine it uniquely. Apply isPullback_iff. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=60#L58)

### L70 Comparison.IsBijective

For a comparison $c$ and a natural transformation $\alpha$ on the first argument, require the pull map along $\alpha$ to be bijective at every natural-number degree. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source#L70)

### L74 isCohomEquiv_iff_isBijective

Use the identity functor and identity coefficient transformation for the comparison. Then pull is the cohomology pullback along $\alpha$ at fixed coefficients. The two conditions require the same bijectivity in every degree. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=75#L74)

### L77 alias L77

The forward direction of isCohomEquiv_iff_isBijective gives bij and its reverse direction gives eqv. These names refer to the two implications of the same equivalence. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source#L77)

### L79 H.push_bijective_of_isIso

Fix $N$ and the degree. The push map is the action of the Ext coefficient functor on $\gamma$. It preserves isomorphisms, so the underlying map is bijective. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=80#L79)

### L82 pointMap_comp

At $B$ take a morphism $f$ of type $A\to B$. By naturality, sending $y$ along $f$ and then applying $p_B$ agrees with taking $p_A(y)$ and sending it along $f$. This is the pointwise identity for composition with pointMap. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=83#L82)

### L85 projective_and_eval_bijective

The point $z$ gives a pointwise bijection identifying $Y$ with the representable functor $h_B$. Applying the free abelian group functor preserves the isomorphism. Its value on the representable is projective, and projectivity transfers across the isomorphism. Transport natural transformations along it and apply the Yoneda isomorphism homReprEquiv. The resulting bijection is evaluation on the free generator of $z$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=88#L85)

### L90 pointMap_id_bijective_of_fullyFaithful

At an arbitrary object $B$, the map associated to the identity point sends a morphism $c\to B$ to its image of type $\psi(c)\to\psi(B)$. Full faithfulness makes this map on Hom sets bijective. Yoneda evaluation and the universe lift ULift are bijective as well, giving bijectivity of each component of pointMap. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=92#L90)

### L98 Comparison.homOfValue

Given $x\in F(A)$, use Yoneda to obtain the natural transformation corresponding to $x$ from the free abelian group on $h_A$. Precompose along $\varphi$ and $u$ and apply the coefficient comparison. The Yoneda correspondence, precomposition, and coefficient map are additive, so the construction is an additive homomorphism in $x$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=99#L98)

### L106 Comparison.IsBijective.trans_iff

By pull_trans and $\gamma=\alpha'\mathbin{\gg}\varphi'^*\alpha$, the composite comparison in each degree is the comparison along $c,\alpha$ followed by that along $c',\alpha'$. The latter is bijective, so the composite is bijective exactly when the former is. Apply this in each degree. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=108#L106)

### L110 Comparison.IsBijective.trans

Apply trans_iff with $h'$ for bijectivity of the second comparison and then use its reverse implication on $h$ for the first. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=111#L110)

### L113 Comparison.isBijective_iff_of_coeff_iso

In each degree pull_push places the two comparisons and the coefficient isomorphisms in a commutative square. By H.push_bijective_of_isIso, the coefficient arrows induce bijections on cohomology. Hence the remaining two arrows are bijective together. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=115#L113)

### L117 Comparison.homOfValue_app

On the free generator $[y]$, freeAbMap gives the arrow corresponding to $u_B(y)$. The Yoneda transformation sends it to $F(u_B(y))(x)$, and applying the component of the coefficient comparison gives the right side. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=118#L117)

### L126 Comparison.isBijective_reprBy_iff

In degree zero, homEquiv₀ and Yoneda identify the source with $F(A)$ and the target with $\operatorname{Hom}(\mathbb Z[Y'],F')$. The definitions of pull and of degree-zero classes identify the comparison with homOfValue. In positive degrees the source is zero by projectivity of $\mathbb Z[h_A]$. In these degrees the comparison is bijective exactly when the target group is zero. Together these are the stated conditions. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=130#L126)

### L134 Comparison.isBijective_of_repr

By projective_and_eval_bijective, $\mathbb Z[Y']$ is projective, so positive-degree Ext vanishes. In degree zero, compose homOfValue with the evaluation bijection at $z$. By homOfValue_app the composite is the assumed coefficient bijection. Thus homOfValue is bijective, and isBijective_reprBy_iff gives the result. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=136#L134)

### L141 Comparison.IsBijective.precomp_of_bijective

A pointwise bijective $p'$ induces a cohomology equivalence by IsCohomEquiv.of_bijective. Compose it with the bijective comparison along $u$. By IsBijective.trans the comparison along $p'\gg u=v$ is bijective. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=143#L141)

### L148 Comparison.bijectiveUpTo_of_cech_pred

Regard the commutative cover square as a morphism in the arrow category. Evaluating a functor on arrows at this morphism induces a comparison. Comparison.devissage gives the stepwise four-lemma property for these comparisons. Apply cech_descent_step: bijectivity in all degrees on the cover sources and the level-$r-1$ conditions on their Čech powers give the level-$r$ condition on their images. The cover assumptions make the maps of free abelian groups from the images to the original targets cohomology equivalences. The comparison square commutes, so BijectiveUpTo.congr transfers the conclusion to $u$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=153#L148)

### L157 Comparison.isBijective_of_fibres

Use forall_bijective_iff_bijectiveUpTo to prove the level-$r$ condition for each $r$. Induct on $r$ with all pullback data allowed to vary. At level zero the conditions are vacuous. In the successor step a point $x\in E(A)$ gives a point map $h_A\to E$. By pointMap_comp and composition of pullback squares, the fiber of $v$ over $x$ is isomorphic to the fiber of $u$ over $t(x)$. Transfer the hypothesis of bijectivity in all degrees along this isomorphism by precomp_of_bijective.

Cover $E$ by the disjoint union of the representables for all points $x$, and cover $E'$ by the disjoint union of the matching fibers of $v$. For the first cover use the identity arrow to lift each point. For the second, place $y\in E'(B)$ in the fiber over $v(y)$ with the identity arrow. Both covers are pointwise surjective. By H.sigma_bijective, the comparison on the cover sources is the product of the fiber comparisons, so it is bijective in each degree. The square of covers commutes because the two fiber projections have matching images in $E$.

At each Čech level the comparison is another pullback of $v$, along the map taking the common image of a tuple in $E$. Objectwise, if a point $y$ of $E'$ has the same image as a tuple of representable points, attach that same $y$ to each entry. The prescribed projections determine the resulting lift because all $E'$ entries in the lifted Čech tuple must agree. The fiber comparisons of this pullback satisfy the conditions already proved for the fibers of $v$, so the induction hypothesis applies. Finally use bijectiveUpTo_of_cech_pred to pass from those conditions to the successor level for $v$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=172#L157)

### L177 Comparison.HasUnivPoints

For each $A$ and $y\in Y(A)$ require a triple $(B,x,s)$ with $x\in Y'(B)$, $s:A\to\varphi B$, and $u_B(x)=Y(s)y$. For any other such pair $(z,f)$, require a unique $g:B\to D$ sending $x$ to $z$ with $\varphi(g)\circ s=f$. Also require that $s$ followed by the coefficient comparison induce a bijection $F(A)\to F'(B)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=178#L177)

### L182 Comparison.HasUnivPoints.isBijective_of_isPullback

By isBijective_of_fibres it suffices to check the fiber of $u$ over each $t(x)$. The universal point condition gives its representing point $(x_0,s)$. Transport to another fiber point corresponds exactly to the unique arrow satisfying the two conditions. The coefficient map is bijective, so isBijective_of_repr gives all-degree bijectivity on this fiber and hence for the pullback comparison. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=186#L182)

### L191 Comparison.HasUnivPoints.isBijective

Apply HasUnivPoints.isBijective_of_isPullback to the identity base change. Its pullback is $u$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=192#L191)

### L196 Comparison.HasUnivPoints.isBijective_subfunctor

Pulling back along $U\hookrightarrow Y$ selects precisely the elements of $Y'$ whose $u$-images belong to $U$. Such a lift to the subfunctor is unique by injectivity of the inclusion, giving the pullback square for the restriction. Apply HasUnivPoints.isBijective_of_isPullback. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=198#L196)

### L200 Comparison.HasUnivPoints.isCohomEquiv_incl_iff

Use the given equality to identify $S$ with the inverse image of $U$. In each degree the cohomology pullbacks along the inclusions commute with the horizontal comparisons. HasUnivPoints.isBijective and isBijective_subfunctor make the horizontal arrows bijective, so the two pullbacks along inclusions are bijective together. This is the equivalence of the cohomology-equivalence conditions. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=203#L200)

### L205 Comparison.isBijective_of_adj

For $y\in Y'(UA)$ take $B=\varphi A$, $s$ the unit $\eta_A$ of the adjunction, and $x=Y'(U\eta_A)y$ as the universal point for the identity map. The adjoint of any $f:A\to UD$ is the unique $g:\varphi A\to D$ with $Ug\circ\eta_A=f$. Functoriality makes this $g$ carry $x$ to the paired $z$. The coefficient arrow composes $F(\varphi\eta_A)$ with the counit action. By the triangle identity it is the identity. Apply HasUnivPoints.isBijective to the resulting universal points. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=208#L205)

### L212 Comparison.bijectiveUpTo_congr

Apply the free abelian group functor to the cover square. Comparison pullbacks give the commutative square of map_pull_eq_pull_map. The two fixed-coefficient arrows are bijective in every degree by $e,e'$, so BijectiveUpTo.congr transfers the level-$r$ condition. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=213#L212)

### L215 Comparison.isBijective_congr

By forall_bijective_iff_bijectiveUpTo, express both all-degree conclusions as the collection of level conditions. Apply bijectiveUpTo_congr for every $r$, then combine them. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=216#L215)
