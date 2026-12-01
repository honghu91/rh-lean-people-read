# Line bundle pairings, quasi-finiteness, and lifts of sections

### L23 locallyQuasiFinite_of_pull_picClass

Assume $A$ is proper over $S$, $B$ is separated over $S$, and $N$ is a projective-embedding linear system on $A$. If $f^\ast c=m[N]$ and $m\ne0$, then $N^m$ still gives a projective-embedding linear system, and $f:A\to B$ is proper. For the fiber $V$ over $b\in B$, the class of $N^m$ on $V$ pulls back from $c$ through $\operatorname{Spec}\kappa(b)$ and is therefore zero. Choose a frame and divide the coordinate sections by it to get global functions $a_j$, defining $V\to\mathbb A^{\{j\}}_{\kappa(b)}$. If two test points over the same base have the same affine image, all their $a_j$ values agree. On their respective coordinate charts the section values are $a_j$ times the common frame, and the diagonal transition coordinate of each chart is $1$. Using this coordinate to normalize, the criterion by proportional transition coordinates identifies the pulled-back linear systems. The projective embedding separates the two points, so they agree in $A$ and hence in the fiber by the pullback property. The affine-coordinate map is a monomorphism. It is proper since the fiber is proper and the affine target is separated. A proper monomorphism is a closed immersion, so $V$ is affine. The proper affine fiber is finite, and thus $f$ is locally quasi-finite. [Trivialization when the Picard class is zero](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l109-linebundleexists_isframe_of_picclass_eq_zero) · [Criterion by proportional transition coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l187-linebundleislinearsystemext_of_transition_eq_mul) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=37#L23)

### L43 Pic.ParallelogramLaw.pairing_add_add_pairing_sub

Put $F(t)=t^\ast c$ and expand the pairing. The left side minus the right side is
\[
 [F(x+z+y)+F(x+z-y)-2F(x+z)]-[F(x+y)+F(x-y)-2F(x)].
\]
By the parallelogram law, each bracket is $2F(y)-2F(0)$, so their difference is zero. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=44#L43)

### L49 Pic.ParallelogramLaw.pairing_nsmul_left

Use two-step induction on $m$. At $m=0$ the pairing is zero by definition, and at $m=1$ the equality holds directly. Apply pairing_add_add_pairing_sub to $(m+1)x,x,y$ to obtain $\langle(m+2)x,y\rangle+\langle mx,y\rangle=2\langle(m+1)x,y\rangle$. Substituting both induction identities gives the next one. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=51#L49)

### L53 Pic.ParallelogramLaw.nsmul_class_pairing

Pullback is additive on Picard groups. Expanding the four terms gives $\langle x,y\rangle_{mc}=m\langle x,y\rangle_c$. Then apply pairing_nsmul_left. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=54#L53)

### L58 isGroupBaseChange_counit

The counit of the pullback adjunction gives the base-change square. On a test object $U$, composition with the counit is the inverse of the point bijection in the adjunction. The module structure on points of the pulled-back group is transported through this bijection. Thus composition is $O$-linear on points, giving IsGroupBaseChange. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=59#L58)

### L61 pairing_comm

Expand $\langle x,y\rangle_c=(x+y)^\ast c-x^\ast c-y^\ast c+0^\ast c$. Exchanging $x,y$ preserves their sum and interchanges the two subtracted terms. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L61)

### L63 pairing_comp

An additive morphism $f$ preserves sums and zero. Use composition of pullbacks term by term to replace evaluation of $(f^\ast c)$ at $x+y,x,y,0$ by evaluation of $c$ at the corresponding images. This gives the right side. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=64#L63)

### L66 Properness of the fiber product

The map $A\times_S B\to A$ is the base change of $B\to S$, so it is proper. Compose with the proper map $A\to S$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L66)

### L68 Preservation of abelian schemes by base change

By isGroupBaseChange_counit the pullback is a group base change. Smoothness and properness are preserved by base change. For each $m$ in the abelian-scheme axiom, multiplication by $m$ is compatible with the group base change and the resulting square is a pullback. Surjectivity of the original multiplication-by-$m$ map passes to the pullback. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=71#L68)

### L76 atPoint_section

Pull back $c$ along $T\to\operatorname{Spec}R\to A$. The first pullback to $\operatorname{Spec}R$ lies in the zero Picard group because $R$ is local. Its further pullback to $T$ is zero. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=77#L76)

### L79 atPoint_zero

The zero point is the composite with the zero section of the base. Apply atPoint_section to that section. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L79)

### L87 pull_nsmul_eq_sq_smul

At $m=0$ use atPoint_zero. Write $e$ for the identity morphism, so $e^\ast c=c$. The parallelogram law at $e,e$ gives $[2]^\ast c=4c$. Apply pairing_nsmul_left at $e,e$, expand, and use $0^\ast c=0$ to get
\[
 [m+1]^\ast c-[m]^\ast c-c=m([2]^\ast c-2c)=2mc.
\]
The induction hypothesis gives $[m+1]^\ast c=(m^2+2m+1)c$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=90#L87)

### L100 IsPullbackVia

Require $u$ to be a frame of $L'\otimes(f^\ast L)^{-1}$. For every section $s$, when $t$ lands in chart $i$ of $L'$ and $f\circ t$ lands in chart $a$ of $L$, require the value of $\Phi(s)$ to be $u_{i,a}(t)s_a(f\circ t)$. The formula is pullback followed by the isomorphism furnished by the frame. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=101#L100)

### L105 IsSectionLift

Require the existence of a frame $u$ for which IsPullbackVia holds for $\Phi$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L105)

### L109 IsTranslationLift

In IsSectionLift set both line bundles equal to $L$ and use translation by $z$ as the underlying map. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=110#L109)

### L116 coordSection

Take the family of local functions $i\mapsto L.\mathrm{transition}(i,j)$. The linear-system axioms give regularity and the transition compatibility for a section, with the required zero values off each chart. Hence this family is an element of $H^0(L)$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L116)

### L118 H0_ext

Compare the values on each chart index $i$, test ring, and test point. When the point lands in chart $i$, regularity of both components allows the hypothesis to be applied. At all other points both components vanish by the off-chart condition for $H^0$. Extensionality gives equality of the sections. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=120#L118)

### L122 H0_smul

Expand scalar multiplication on $H^0$. At the test point $t$, map the scalar $a$ into the test ring by composition to $\operatorname{Spec}R$, then multiply the value of the section by this image. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=123#L122)

### L125 IsSectionLift.picClass_eq

The frame $u$ witnessing the lift trivializes $L'\otimes(f^\ast L)^{-1}$. The Picard-class criterion picClass_eq_iff gives $[L']=f^\ast[L]$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=126#L125)

### L130 pullSections

Compose each local component of $s$ with $f$. Since $M=f^\ast L$, regularity and transition compatibility pull back from the original section, and the off-chart condition follows from the inverse-image charts. Local evaluation preserves addition. Since $f$ lies over $\phi$, reading $a\in R$ along $f\circ t$ is the same as reading $\phi(a)$ along $t$. Thus the map is $\phi$-semilinear. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=132#L130)

### L134 exists_isPullbackVia

For each $s$, use exists_section_mul to glue the local products of $F^\ast s$ with the frame $u$ into a global section of $N$. Its local formula is $u_{i,a}s_a(F\circ t)$, preserving addition and $R$-scalar multiplication. On these overlaps apply ext_of_dominant with the identity map, and then H0_ext, to establish global linearity and the lift condition. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=138#L134)

### L140 exists_isSectionLift

By picClass_eq_iff take a frame of $N\otimes(F^\ast L)^{-1}$. Apply exists_isPullbackVia and use the chosen frame as the witness for IsSectionLift. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=141#L140)

### L145 IsSectionLift.pull_eq_of_coordSection

Fix two overlapping charts $i,j$ and a test point. Write $\alpha$ for the image of $a$ in the test ring. For each coordinate $k$, the lift formula and the hypothesis give $\alpha L'_{ik}=u_{ij}(f^\ast L)_{jk}$. Set $k=i$. Since $L'_{ii}=1$, we have $\alpha=u_{ij}(f^\ast L)_{ji}$. Substitute and cancel the unit $u_{ij}$ to get $(f^\ast L)_{jk}=(f^\ast L)_{ji}L'_{ik}$. Apply ext_of_transition_eq_mul on all overlaps. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=149#L145)

### L154 exists_isSectionLift_coordSection

On the overlap of chart $i$ of $N$ and chart $a$ of $F^\ast L$, set $u_{ia}$ to the local component of $s_a$ on chart $i$. The transition formula follows from the section rules for $N$ and the given proportionality. Some local value of $s_j$ is a unit and is a multiple of $u_{ia}$, so $u_{ia}$ is a unit. The functions form a frame of $N\otimes(F^\ast L)^{-1}$. Construct $\Phi$ by exists_isPullbackVia. The local value of $\Phi$ on coordinate $j$ is $u_{ia}(F^\ast L)_{aj}$, exactly the value of $s_j$. Apply ext_of_dominant and H0_ext to get the global equality. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=160#L154)

### L162 isSectionLift_pullSections

The transition functions of $M=f^\ast L$ give the identity frame of $M\otimes(f^\ast L)^{-1}$. They are regular units and obey the cocycle rule. For any $s$, multiplying its expression on another chart by the appropriate transition function gives its expression on the given chart. Thus pullSections satisfies the lift formula for this frame. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=164#L162)

### L166 pullSections_coordSection

The local components of coordinate $i$ are the corresponding transition functions. Section pullback pulls those functions back one by one, giving coordinate $i$ of the pulled-back linear system. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=167#L166)

### L171 IsSectionLift.comp

Take frames $u,v$ for $\Phi,\Theta$. On the intersection of chart $i$ of $L''$, chart $b$ of $g^\ast L'$, and chart $a$ of $(f\circ g)^\ast L$, the product $v_{ib}\,g^\ast u_{ba}$ is a unit. The transition factors from $L'$ occur reciprocally in the two frames. The product therefore agrees as the intermediate chart $b$ varies and follows the transition rule of $L''\otimes((f\circ g)^\ast L)^{-1}$. Use exists_section_mul with the trivial section $1$ on the intermediate cover to glue a frame $w$. The two lift formulas give $\Theta(\Phi(s))_i=w_{ia}(f\circ g)^\ast s_a$ on each intermediate chart. Apply ext_of_dominant to extend equality to the whole overlap. This proves the composition is a lift. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=178#L171)

### L180 IsSectionLift.exists_eq_smul

If two lifts come from $u,v$, use v.exists_eq_mul to write $u$ as a global function $c$ times $v$. Evaluate $c$ at the zero section of $X'$ to get $c_0\in R'$. By HasConstFunctions its value at every test point is the image of $c_0$ under the structure map. The local lift formulas give $\Phi(s)=c_0\Psi(s)$. Apply ext_of_dominant and H0_ext to pass from the local overlaps to the global equality. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=183#L180)

### L185 IsSectionLift.injective

Suppose two sections have equal lifts. On overlaps of the charts of $L'$ with those of $f^\ast L$, their pulled-back values become equal after multiplying by the same frame unit. Cancel the unit. Since $f$ is quasi-compact and schematically dominant, ext_of_dominant descends the equality to the charts of $L$. Apply H0_ext to conclude that the original sections agree. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=187#L185)
