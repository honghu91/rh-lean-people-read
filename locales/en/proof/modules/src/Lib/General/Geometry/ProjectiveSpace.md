# Projective space and linear systems

### L22 LineBundle.isUnit_transition

At a point in both opens the transition functions satisfy $g_{ij}g_{ji}=g_{ii}=1$. Thus $g_{ij}$ is a unit with inverse $g_{ji}$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=23#L22)

### L25 LineBundle.pull_comp

Pulling back an open along $p$ and then along $q$ is taking its inverse image along $p\circ q$. The transition functions are evaluated at the same composite point, so the two pullbacks agree. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L25)

### L27 LineBundle.pull_id

The inverse image under the identity preserves the opens, and the points and transition values are the same. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L27)

### L32 LineBundle.exists_section_mul

Fix chart $U_i$ of $M$. On $\pi^{-1}U_i\cap\pi^{-1}V_a$ use the regular function $u_{i,a}\cdot\pi^*s_a$. On changing $a$, the transition factors of $L^{-1}$ and of $s$ cancel. Changing the lift of the same base point leaves the value fixed by $H$. Thus exists_ofSection_glue descends it along the fpqc map to a regular function $r_i$ on $U_i$. By definition of ofSection, set its value to zero on ring-valued points outside $U_i$.
 
On $U_i\cap U_j$ the required transition relation for $M$ follows after pullback by multiplying the local expressions. Since $\pi$ is schematically dominant, equality of regular functions can be checked after these pullbacks. Hence $r$ is a section. If $u$ and $s$ are frames, every local product is a unit, so $\pi^{-1}U_i$ lies over the locus where $r_i$ is a unit. Surjectivity of $\pi$ descends that inclusion, so $r$ is a frame. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=44#L32)

### L49 LineBundle.exists_isFrame_of_fpqc

In L32 take the source line bundle to be trivial with constant frame $1$ and the target to be $L$. View $u$ as the required pullback frame. The hypothesis is its fiberwise compatibility, so descent supplies a frame of $L$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=51#L49)

### L53 LineBundle.IsIsomorphic.refl

On overlap $(i,j)$ take the regular function $u_{ij}=g_{ij}$. It is a unit by L22. The transition identities for $K\otimes K^{-1}$ follow by cancellation using the cocycle of $g$. Therefore the $u_{ij}$ form a frame. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=54#L53)

### L56 LineBundle.IsIsomorphic.exists_isFrame

The isomorphism supplies a frame of $L\otimes M^{-1}$. Multiply by the frame of $M$ and use the identity-cover case of L32 to obtain a frame of $L$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=57#L56)

### L59 LineBundle.IsIsomorphic.mul

Take the pointwise product of the frames on the common intersections. Regularity and being a unit are preserved, and multiplying their transition factors gives those of $(L\otimes N)\otimes(M\otimes P)^{-1}$. The product is the required frame. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=61#L59)

### L63 LineBundle.IsSection.pull

Pull back the section and charts along $p$. Evaluating at a pullback point composed with $p$ gives the original regularity and transition conditions. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=64#L63)

### L70 LineBundle.IsFrame.pull

The section property follows from L63. A point in the inverse-image chart maps into the original chart, where the original frame has unit value. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L70)

### L72 LineBundle.IsFrame.inv

Take the unit inverse of the local frame function in every chart. Inversion commutes with ring homomorphisms on units, so the functions remain regular. Inverting the original transition identities gives those of the dual, and the local values are units. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L72)

### L74 LineBundle.IsFrame.mul

On each common chart multiply the two frames. Both local values are units, and products preserve regularity and the section transition law. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L74)

### L80 LineBundle.IsFrame.exists_eq_mul

On each chart divide $s_i$ by the local frame $u_i$. These ratios are regular and agree on overlaps because the transition factors cancel. Use exists_ofSection_glue for the identity map to glue them to a global function $c$ with $s_i=cu_i$ locally. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=82#L80)

### L88 Pic

Take the quotient of indexed line bundles by IsIsomorphic. Reflexivity uses L53. For symmetry invert the given frame and compare with the trivial frame of the self-pairing. Transitivity uses the product of frames from L59 and transfer of a frame by L56, with the common bundle's self-pairing trivialized by L53. This proves the quotient relation is an equivalence. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=90#L88)

### L93 LineBundle.picClass

The class $\operatorname{picClass}(K)$ is the image of $K$ with its chart index set in the quotient of L88. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L93)

### L95 LineBundle.picClass_eq_of_le

On the intersection of chart $i$ of $L$ and chart $a$ of $M$ take the transition function $g_{i,e(a)}$ of $L$. The refinement condition makes it regular and a unit there. By hypothesis the transitions of $M$ are the corresponding transitions of $L$. The cocycle laws then make these functions a frame of $L\otimes M^{-1}$, so the classes coincide. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=97#L95)

### L99 Typeclass instance L99

On representatives define addition by tensor product, negation by duality, and zero by the trivial bundle. By L59 addition respects equivalence, and inversion of frames gives compatibility with duality. Reordering and reassociating chart intersections and using refinement in L95 give commutativity, associativity, and the identity law. The tensor product with the dual is trivial by L53, giving the additive inverse. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=103#L99)

### L105 LineBundle.picClass_eq_iff

Equality of quotient classes implies equivalence of their representatives, and the quotient map identifies equivalent representatives. Here the relation is IsIsomorphic. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L105)

### L107 LineBundle.picClass_mul

Addition of Picard classes is tensor product on representatives, giving the identity by definition. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L107)

### L109 LineBundle.exists_isFrame_of_picClass_eq_zero

The trivial line bundle represents zero. Use L105 to turn equality of classes into isomorphism, then L56 to transfer the constant frame $1$ of the trivial bundle. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=110#L109)

### L114 Pic.pull

Pull back the representative along $p$. By L70 frames pull back, so the isomorphism relation is preserved and the definition descends to classes. Pullback preserves tensor products, so the resulting map is additive. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=115#L114)

### L117 Pic.pull_picClass

By definition the pullback of the class represented by $K$ is represented by $p^*K$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L117)

### L119 Pic.pull_comp

Choose a line bundle representing $c$, apply the composition law L25 for pullbacks, and pass to classes. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L119)

### L121 Pic.pull_id

Choose a line bundle representing $c$. Its pullback under the identity is the same line bundle. Pass to classes. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L121)

### L123 Pic.eq_zero_of_isLocalRing

The closed point of the spectrum of a local ring belongs to some chart of the representative line bundle. That chart contains every generalization of the closed point, so it covers the spectrum. Its transition with itself is $1$. Compare with the single trivial chart by L95 to see that the class is zero. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=125#L123)

### L129 eval₂_mul_of_isHomogeneous

Expand as a sum of monomials. By homogeneity each monomial with nonzero coefficient has total degree $n$, so scaling every variable by $c$ contributes the common factor $c^n$. Factor it out of the sum. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=131#L129)

### L133 ProjSpace.X_mem_homogeneousSubmodule

The variable $X_i$ has total degree one, so it lies in the degree-one homogeneous submodule. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=134#L133)

### L139 ProjSpace

Projective space is $\operatorname{Proj}$ of $\mathbb Z[X_i:i\in\iota]$ graded by total degree. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L139)

### L145 ProjSpace.coordRatio

The fraction $X_j/X_i$ is of degree zero in the homogeneous localization at $X_i$. Regard it as a section on $D_+(X_i)$ and give it value zero on ring-valued points outside that open. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=146#L145)

### L148 ProjSpace.coordRatio_mul

At a point in both $D_+(X_i)$ and $D_+(X_j)$, restrict the three fractions to the common open. Multiplication in the homogeneous localization gives $(X_j/X_i)(X_k/X_j)=X_k/X_i$. Evaluation at a ring-valued point preserves products. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=151#L148)

### L155 ProjSpace.hyperplaneBundle

Take the standard charts $D_+(X_i)$ and transitions of L145. The variables generate the graded algebra and have positive homogeneous degree, so iSup_basicOpen_eq_top' gives the cover. The transitions are regular on the localization charts, $X_i/X_i=1$, and L148 gives the cocycle. This defines the hyperplane bundle. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=159#L155)

### L161 ProjSpace.isAffineOpen_chart

Since $X_i$ is homogeneous of positive degree, isAffineOpen_basicOpen makes its standard open affine. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=162#L161)

### L166 LineBundle.IsHomogCoords

The homogeneous coordinate condition on $v$ is checked for each $j$. A ring-valued point factors through chart $j$ exactly when $v_j$ is a unit. In that case transition coordinate $k$ in the chart has value $v_k v_j^{-1}$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=167#L166)

### L171 LineBundle.IsLinearSystem

A linear system requires each $g_{ij}$ to be regular on chart $i$ and to vanish on ring-valued points outside chart $i$. In chart $i$ the entire row $g_{i,-}$ must satisfy the homogeneous coordinate condition of L166. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=173#L171)

### L178 ProjSpace.isLinearSystem_hyperplaneBundle

The coordinate ratio is regular in its own standard chart and has value zero outside by definition. Fix a point in $D_+(X_i)$. In this affine chart $D_+(X_j)$ corresponds to the basic open of $X_j/X_i$, so the point factors through $D_+(X_j)$ exactly when the ratio is a unit. Division using L148 gives all the ratios in chart $j$. Thus the transition values in row $i$ satisfy L166. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=183#L178)

### L187 LineBundle.IsLinearSystem.ext_of_transition_eq_mul

If the point is in chart $i$ of $L'$ and chart $j$ of $M$, take $k=j$ in the given equality to obtain $M_{ji}L'_{ij}=1$. Both factors are units, so the coordinate criteria place the point also in chart $i$ of $M$ and chart $j$ of $L'$. Using both covers and these inclusions on ring-valued points shows that charts with the same label agree. On the common chart $i$, take $j=i$ to obtain equality of all the transition values. Both are zero outside. Apply LineBundle.ext to identify the systems. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=190#L187)

### L192 LineBundle.IsLinearSystem.isSection

Fix $j$. Each $M_{ij}$ is regular on chart $i$. On overlaps the homogeneous coordinate condition gives $M_{ij}=M_{ik}M_{kj}$, the section transition law for this column. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=193#L192)

### L197 LineBundle.IsLinearSystem.pull

The pullback charts are the inverse images of the original charts, and the transitions are composed with $p$. The original conditions at the image of each test point give regularity, vanishing outside the chart, and the homogeneous coordinate property. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=198#L197)

### L203 LineBundle.IsLinearSystem.mul

The product charts are intersections and their transitions are products, so the transitions are regular. At a point outside an intersection at least one factor has value zero. Inside the chart the product coordinates are products of the two sets of coordinates. A product is a unit exactly when both factors are units, and each normalized ratio is the product of the two normalized ratios. This proves the homogeneous coordinate condition. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=204#L203)

### L206 LineBundle.IsHomogCoords.pull_iff

The chart and transition data of $t$ for $p^*L$ are by definition those of $p\circ t$ for $L$. Thus the homogeneous coordinate conditions agree. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=207#L206)

### L209 LineBundle.IsHomogCoords.smul

Multiplying all coordinates by the unit $u$ preserves which coordinates are units. The common multiplier cancels in all ratios with unit denominator, giving homogeneous coordinates for the same point. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=210#L209)

### L212 LineBundle.IsHomogCoords.map

Since $v_i$ is a unit, the point is in chart $i$, as is its base change along $\phi$. Regularity on the chart makes the normalized coordinates become $\phi(v_j)/\phi(v_i)$. The linear system says this row is a homogeneous coordinate vector for the new point. Multiplying by the unit $\phi(v_i)$ gives $\phi(v)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=214#L212)

### L216 LineBundle.IsHomogCoords.mul

On a product chart, $v_iw_j$ is a unit exactly when both $v_i,w_j$ are units. Multiplying the corresponding ratios for the two coordinate systems then gives the transition values for the product. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=217#L216)

### L219 LineBundle.IsHomogCoords.ne_zero

The closed point of the local spectrum is in some chart. The entire spectrum maps into that chart as well. By L166 its chart coordinate is a unit, hence nonzero. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=220#L219)

### L224 ProjSpace.exists_isHomogCoords

Choose an index $i$ with $v_i$ a unit. Substitute $X_j\mapsto v_j$ in the polynomial ring. Since $v_i$ is invertible, this extends to the degree-zero part of the homogeneous localization at $X_i$, defining a point of affine chart $i$. Its coordinate ratios are $v_j/v_i$. Apply L178 and use L209 to multiply back by $v_i$. Pair the resulting point with the given $b:\operatorname{Spec}A\to S$. The second projection is $b$, and the first retains the required coordinates. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=232#L224)

### L236 LineBundle.IsProjEmbedding

IsProjEmbedding requires $L$ to be a linear system and $s$ to be proper. It further requires two points over the same ring to be equal when they factor through the same chart with all transition coordinates and the base point equal. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=238#L236)

### L243 LineBundle.IsProjEmbedding.eq_of_isHomogCoords

Choose chart $i$ containing $a$. The shared homogeneous coordinates make $v_i$ a unit, so $t$ lies in the same chart. All transition values are the common $v_j/v_i$. Together with agreement of the base point, the point uniqueness in IsProjEmbedding applies. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=245#L243)

### L247 LineBundle.IsProjEmbedding.of_isPullback

Pull the linear system back along the base change by L197. Properness is stable under base change. Points with the same new base point and chart coordinates project to points satisfying the old uniqueness criterion. The projections therefore agree, and the pullback universal property gives equality of the two points. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=249#L247)

### L253 isProjEmbedding_projSpace

First work over $\operatorname{Spec}\mathbb Z$. The hyperplane bundle is a linear system by L178. Finitely many variables give a finite-type graded algebra. Properness of the graded $\operatorname{Proj}$ gives properness over the spectrum of its degree-zero part. The latter is a finite $\mathbb Z$-algebra, so composition is proper.
 
For two points in the same standard chart, compare their ring homomorphisms on the affine open. Each element of the degree-zero homogeneous localization has the form $a/X_i^n$ with $a$ homogeneous of degree $n$. By L129 the value is evaluation of $a$ at the normalized coordinates $X_j/X_i$. So agreement on the ratios gives agreement of the ring maps and the points. Base change along $S\to\operatorname{Spec}\mathbb Z$ and apply L247 to get the product case. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=267#L253)

### L272 LineBundle.exists_picClass_eq_pull_hyperplane

For the section $s_j$ on chart $i$ take the open $W_{ij}$ where its value is a unit. For any $x\in X$ choose a point over it under $p$ and apply the hypothesis to the residue-field point. At least one section component is nonzero and hence a unit. Thus the $W_{ij}$ cover $X$. At any ring-valued point in $W_{ij}$ use L224 with the row of section values as homogeneous coordinates, constructing a point of $\mathbb P^\kappa\times X$ over the original point.
 
The local constructions are compatible with ring homomorphisms by the base-change formula L212. Changing chart $i$ multiplies the whole row by a common unit, so L243 gives the same point by coordinate uniqueness. Glue by exists_hom_of_cover and take the first projection to obtain $f:X\to\mathbb P^\kappa$. For a ring-valued point in any original chart, the unit condition and ratios may be checked on the inverse images of the local cover. Thus the row of section values is a homogeneous coordinate vector for $f^*\mathcal O(1)$.
 
On the intersection of chart $i$ of $L$ and chart $j$ of $f^*\mathcal O(1)$ use the local value of $s_j$ as the frame component. It is regular and a unit. Changing $i$ multiplies by the transition of $L$, while changing $j$ multiplies by the dual transition of the coordinate ratios. Hence these values form a global frame of $L\otimes(f^*\mathcal O(1))^{-1}$. The Picard class equality follows from L105. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=286#L272)

### L290 LineBundle.IsLinearSystem.exists_hom_projSpace

Use the columns $N_{-,k}$ of L192 as global sections. A diagonal entry on each chart is $1$, so L272 applies with no common zero. For the resulting $f$ take $j=(f,s)$ with second projection $s$. Write $M=f^*\mathcal O(1)$. On the intersection of chart $i$ of $N$ and chart $j$ of $M$, L272 gives coordinates $N_{i,-}$, with $N_{ii}=1$. It follows that $M_{jk}=N_{ik}/N_{ij}=M_{ji}N_{ik}$. By L187, $M=N$, identifying the entire pulled-back linear system with $N$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=294#L290)

### L298 HasProjEmbedding

For $s:X\to S$, `HasProjEmbedding s` is a proposition class. Its construction requires a finite index type $I$, a linear system $P$ indexed by $I$, and a proof that $P$ satisfies `IsProjEmbedding` over $s$. The sole constructor expresses the proposition as existence of these data. The source uses `mk_iff` to generate the equivalence. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=299#L298)
