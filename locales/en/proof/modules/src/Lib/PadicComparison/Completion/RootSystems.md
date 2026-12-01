# Derived completeness, period rings, and systems of roots

### L30 IsDerivedComplete

A $W$-module $X$ is derived $\pi$-complete if the sequence difference map $D_\pi(x)_j=x_j-\pi x_{j+1}$ is bijective on $\mathbb N\to X$. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L30)

### L32 IsDerivedComplete.of_isAdicComplete

Completeness for $(\pi)$ includes separatedness. Separatedness makes the sequence difference map injective, and completeness makes it surjective. These give derived completeness. [Separatedness gives injectivity of the difference map](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l13-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l13) · [Completeness gives surjectivity of the difference map](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l17-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l17) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=33#L32)

### L35 IsDerivedComplete.exists_eq_of_approx

Let $E,X$ be derived $\pi$-complete, let $f:E\to X$ be linear, and let $g:F\to X$ be any map. The sequence difference map on the source is surjective and the one on the target is injective. Linearity makes $f$ commute with multiplication by $\pi$. If each $g(x)$ can be written as $f(n)+\pi g(y)$, the successive approximation lemma gives membership of every $g(x)$ in the image of $f$. [Successive approximation gives membership in the image](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l26-mem_range_of_approx) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=37#L35)

### L39 IsDerivedComplete.pi

Exchange the two arguments in $\mathbb N\to(\iota\to X)$. The difference map is then $D_\pi$ on each $\iota$-coordinate. Apply the inverse of $D_\pi$ in each coordinate and exchange the arguments back to obtain the inverse on the product. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=40#L39)

### L45 IsDerivedComplete.of_retract

Suppose $E$ is derived $\pi$-complete and the linear maps $a:E\to X$ and $b:X\to E$ satisfy $ab=\pi^m$, where $m$ is a natural number. Write $D=D_\pi$ and set
$$g(y,u)_j=\sum_{i<m}\pi^i y_{j+i}+a(u_{j+m}).$$
Telescoping the finite sum and using $ab=\pi^m$ gives $g(Dx,bx)=x$, where $bx$ denotes componentwise application. If $Dx=Dx'$, then $D(bx)=D(bx')$. Injectivity on $E$ gives $bx=bx'$, so $x=x'$. Given $y$, choose $u$ in the sequence module of $E$ satisfying $Du=by$. Taking the difference of consecutive terms gives $Dg(y,u)_j=y_j-\pi^m y_{j+m}+a((Du)_{j+m})=y_j$. When $m=0$ the finite sum is empty and the same identities hold. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=51#L45)

### L53 IsDerivedComplete.congr

In the retract lemma take $m=0$, and use the linear equivalence and its inverse as $a,b$. Their composite is the identity, which is multiplication by $\pi^0$. [Derived completeness for a composite equal to a scalar power](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l45-isderivedcompleteof_retract) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=54#L53)

### L59 IsDerivedComplete.baseChange

Let $W$ be a discrete valuation ring with uniformizer $\pi$. Assume $W$ and the finite-rank $W$-module $X$ are derived $\pi$-complete, and the $W$-algebra $S$ is derived complete for the image of $\pi$ in $S$. Choose a maximal linearly independent family in $X$. Finite rank makes the family finite, and the linear combination map $\tau:W^I\to X$ is injective. First show that there are $m,r$ such that every $y$ admits some $z$ with $\pi^m(r+\pi^m(y+\pi z))\in\operatorname{im}\tau$. Otherwise for every $j,t$ choose a $y_j(t)$ for which the expression is outside the image for every $z$. Recursively put $t_0=0$ and $t_{j+1}=t_j+\pi^j y_j(t_j)$. Surjectivity of the difference map lets us solve $u_j-\pi u_{j+1}=y_j(t_j)$, and induction gives $u_0=t_j+\pi^j u_j$. Maximality gives a nonzero $o$ with $ou_0\in\operatorname{im}\tau$. If $u_0$ is already in the image, take $o=1$. Otherwise adjoining $u_0$ gives a dependence relation whose coefficient on it is nonzero, yielding the required $o$. Over the discrete valuation ring, $o$ is a unit times $\pi^j$. Cancel the unit and take this $j$, $t=t_j$, and $z=u_{j+1}$. This contradicts the chosen counterexample.
 
Subtract the preceding relations for $y$ and $0$ to get $\pi^{2m}y=\tau(v)+\pi\cdot\pi^{2m}(z_0-z_y)$. Apply successive approximation to $y\mapsto\pi^{2m}y$ using derived completeness of $W^I$ and $X$. This gives $\pi^{2m}X\subseteq\operatorname{im}\tau$. Since $\tau$ is injective, this uniquely defines a linear map $b:X\to W^I$ with $\tau b=\pi^{2m}$. After tensoring with $S$, finiteness gives $S\otimes_W W^I\simeq S^I$, and the right side is derived complete. The composite of the two tensored maps is multiplication by the image of $\pi^{2m}$ in $S$. The retract lemma therefore gives derived completeness of $S\otimes_W X$. [Successive approximation for derived complete modules](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [Completeness for a composite equal to a scalar power](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l45-isderivedcompleteof_retract) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=77#L59)

### L81 IsDerivedComplete.cohomology

Suppose every $\Phi(A)$ is derived $a$-complete. Take the sequence difference map objectwise on the countable product of the coefficient functor. Identifying each underlying module with its universe lift shows that the map at each object is bijective and therefore defines a natural isomorphism. Pushforward on cohomology carries this isomorphism to a bijection. Under the comparison between cohomology of products and products of cohomology, that bijection is the difference map of $H^n(N,\Phi)$, since coefficient pushforward preserves subtraction and scalar action. The difference map is thus bijective. [Comparison of cohomology with products](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l39-hpi_bijective) · [An isomorphism induces cohomology bijections](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l79-hpush_bijective_of_isiso) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=85#L81)

### L89 ModShortExact

The condition $\operatorname{ModShortExact}(a,q)$ requires that the composite of multiplication by $a$ with $q$ be zero and that the corresponding short complex be short exact. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=90#L89)

### L94 modShortExact_of_isReductionMod

At each object identify multiplication by the natural number with scalar multiplication by $(m:S)$. Regularity gives injectivity of the first arrow. Reduction modulo $m$ gives surjectivity of the second and identifies its kernel with the image of the first. Objectwise exactness gives a short exact sequence of functors, and the exact universe lift preserves it. [Objectwise criterion for a short exact sequence of functors](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l69-shortexact_of_app) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=98#L94)

### L100 ModShortExact.exists_smul_eq_of_push_eq_zero

The covariant long exact cohomology sequence is exact at pushforward along $q$. If $q_*(x)=0$, then $x$ is in the image of the preceding arrow, which is multiplication by $a$. Choose a preimage $y$. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=101#L100)

### L109 Comparison.IsBijective.of_mod

On each side take the short exact sequence of multiplication by $a$ followed by the corresponding reduction. The comparison is compatible with reduction, so it gives a map of the covariant long exact sequences. Write $b_n$ for the full comparison and $k_n$ for the reduction comparison, which is bijective in every degree. If $b_n(x)=0$, injectivity of $k_n$ forces the reduction of $x$ to be zero, so $x=az$ and $ab_n(z)=0$. When $n=0$, the start of the long exact sequence says that multiplication by $a$ is injective, so $b_0(z)=0$. When $n>0$, the class $b_n(z)$ is in the image of the preceding connecting map from reduced cohomology. Surjectivity of $k_{n-1}$ lifts a preimage to the source. Subtract its connecting image from $z$. This correction is killed by $a$, so the adjusted $z$ still satisfies $x=az$ and lies in the kernel. Thus multiplication by $a$ on the kernel is surjective, which by hypothesis gives derived completeness of the source cohomology. Apply successive approximation to the kernel inclusion with the zero map from target to source cohomology. Both cohomology groups are derived complete, and every kernel element is an $a$-multiple of another kernel element. Hence the kernel vanishes. [Naturality of covariant long exact sequences](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l131-comparisonpull_hom_covariant)
 
Given $y$ in the target, use $k_n$ to lift its reduction. The connecting image of the lift vanishes under $b_{n+1}$ and hence vanishes by the injectivity just proved. Exactness gives some $z$ such that $y-b_n(z)$ has zero reduction, that is, $y=b_n(z)+aw$. Every $y$ has such an approximation and both groups are derived complete. Successive approximation therefore makes $b_n$ surjective. [Lifting a preimage in a comparison of long exact sequences](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l91-longexactseqhomexists_preimage_mod_f) · [Successive approximation for derived complete modules](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=119#L109)

### L121 IsCompleteTorsionFree.isDerivedComplete

The completeness part of the complete torsion-free condition gives $p$-adic completeness. Restricting the scalars on $B$ to $S$ preserves completeness for $p$, which gives derived completeness. [Adic completeness after restricting scalars](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean#l122-isadiccomplete_over_base) · [Adic completeness implies derived completeness](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l32-isderivedcompleteof_isadiccomplete) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=122#L121)

### L124 IsCompleteTorsionFree.isSMulRegular_natCast

The equality $(p:S)x=(p:S)y$ on $B$ is the same as equality of natural number multiples $p x=p y$. Cancel $p$ using the absence of $p$-torsion in IsCompleteTorsionFree. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=125#L124)

### L131 IsBijOnCompletion

The condition says that $j$ induces a bijection on adic completions for the ideal $(p)$ of $W$. The induced map is AdicCompletion.map. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L131)

### L137 IsBijOnCompletion.of_dvd_sub_of_pow_dvd

Suppose $\kappa:B\to C$ has the property that every $y\in C$ admits $x\in B$ with $p\mid y-\kappa(x)$, and that it reflects divisibility by all $p^n$. The second condition gives injectivity of the map modulo $p^n$. The first condition gives surjectivity modulo $p$ and can be used repeatedly. If $y-\kappa(x)=p^n z$, choose $w$ with $p\mid z-\kappa(w)$. Then $x+p^n w$ maps to $y$ modulo $p^{n+1}$. Thus the map on each quotient is bijective. The inverses commute with the quotient transitions, so taking the inverse limit gives a bijection on completions. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=143#L137)

### L145 isBijOnCompletion_completion

For the canonical map from $B$ to its $p$-adic completion, the first level gives approximation modulo $p$. Each quotient of the completion identifies with the corresponding quotient of the original ring, so the map reflects divisibility by every power of $p$. Apply the criterion for bijectivity on completions. [Divisibility criterion for bijectivity on completions](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l137-isbijoncompletionof_dvd_sub_of_pow_dvd) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=147#L145)

### L152 IsBijOnCompletion.linearMap_comp_bijective

Use hats for $(p)$-adic completions. Given $g:X\to Y$, use $Y\simeq\widehat Y$ and bijectivity of $\widehat j$ to construct the extension
$$E\longrightarrow\widehat E\xrightarrow{\widehat j^{-1}}\widehat X\xrightarrow{\widehat g}\widehat Y\xrightarrow{\sim}Y.$$
The canonical completion maps commute with linear maps, so composing the extension with $j$ recovers $g$. Conversely, if $g=k\circ j$, then $\widehat g=\widehat k\circ\widehat j$, and the displayed map becomes $k$. The extension construction is a two-sided inverse of precomposition. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=156#L152)

### L160 IsReductionMod.comp_algebraMap

Given a target value, choose a preimage under $q$ in the completion and approximate it modulo $p$ by an element from $B$. The difference is a multiple of $p$, so additivity gives the same value under $q$. This proves surjectivity of the composite. It kills $b$ exactly when the image of $b$ is a multiple of $p$. By reflection of divisibility, this holds exactly when $p\mid b$, so the kernel of the composite is $pB$. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=163#L160)

### L173 FP.isBijective_of_isReductionMod

Let $W$ be a discrete valuation ring with uniformizer $p$. Assume $S$ is flat over $W$, and $W,S$ and all values of the coefficient functors $\Theta,X$ are $p$-adically complete and $p$-torsion-free. Let $N$ satisfy flat base change and let $j$ be the coefficient comparison after extending scalars. At each object take the quotient $q:X\to X/pX$. It is reduction modulo $p$, so by hypothesis $qj$ is also such a reduction. Flatness of $S$ preserves the absence of $p$-torsion in $\Theta$ after tensoring. Thus $qj$ and $q$ give two short exact sequences, with the identity comparison on their common quotient. The target cohomology is derived complete by objectwise completeness. If multiplication by $p$ on the kernel of the comparison is surjective, the hypothesis gives finite rank for the original cohomology over $W$. This group is derived complete by objectwise completeness, and the finite-rank base change lemma makes it derived complete after extension to $S$. The flat base change bijection transfers this property to the source cohomology. The reduction criterion now gives bijectivity in each degree. [Objectwise short exact sequence for reduction](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l94-modshortexact_of_isreductionmod) · [Derived completeness of cohomology](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l81-isderivedcompletecohomology) · [Base change of derived completeness in finite rank](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l59-isderivedcompletebasechange) · [Bijectivity from the reduction comparison](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l109-comparisonisbijectiveof_mod) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=189#L173)

### L195 algCompletion.of

Take the canonical algebra map from each commutative $S$-algebra to its $p$-adic completion. For any algebra morphism, applying the original morphism and then the canonical map agrees with applying the canonical map and then the induced morphism on completions. This is naturality. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=196#L195)

### L199 moduleCompletion

On objects take $p$-adic module completion. On morphisms use AdicCompletion.map and restrict scalars to $S$. The induced maps on completions respect identities and composition. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=200#L199)

### L202 Instance L202

Check preservation of addition by extensionality of maps on completions. On elements from the original module, the canonical map on the target sends $(f+g)(x)$ to the sum of the canonical images of $f(x)$ and $g(x)$. Hence the induced map of the sum is the sum of the induced maps. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L202)

### L206 moduleCompletionIso

Regard the canonical algebra completion map as a module map and complete it as a module map. The lemma on completion makes the resulting natural transformation objectwise bijective. The algebra completion is already a $p$-adically complete $S$-module, so its canonical map to its module completion is a natural isomorphism as well. Compose with the inverse of the latter isomorphism to identify the module completion with the underlying module of the algebra completion. [The canonical map induces a bijection on completions](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l145-isbijoncompletion_completion) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=209#L206)

### L218 Function.Bijective.map_prod

The map $X\to Y\times Z$ given by $f,g$ is a bijective module morphism, hence an isomorphism. Thus the cone with apex $X$ is a product cone. Since $U$ preserves finite products, its image is a limit cone in sets. Comparison with the usual binary product of sets gives a bijection whose components are $U(f),U(g)$. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=222#L218)

### L226 bijective_prod_tilt

The standard multiplicative equivalence identifies the underlying set of each tilt with sequences in the original complete ring satisfying $x_{j+1}^p=x_j$. Apply the bijection $c\to d\times d'$ entrywise, then split a sequence of pairs into two sequences. Injectivity and preservation of powers in each component make compatibility of the original sequence equivalent to compatibility in both components. The bijection therefore restricts to the compatible sequences and transfers to the tilts. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=231#L226)

### L239 IsPeriodRingPair

A period ring pair requires that $S$ be $p$-torsion-free and $p$-adically complete, that the image of $\xi$ in $S$ be divisible by $p$, and that the image of $\tau$ along $A_{\inf}\to S\to K$ be a unit. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=241#L239)

### L245 isPeriodRingPair_OC

The ring $\mathcal O_C$ is a $p$-adically complete domain of characteristic zero, so it has no $p$-torsion. Fontaine's map sends $\xi$ to zero, which is divisible by $p$. It sends $\tau$ to a nonzero element, so the image in the field $\mathbb C_p$ is a unit. [ξ vanishes under Fontaine's map](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l124-theta_xi) · [τ is nonzero under Fontaine's map](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l115-theta_tau_ne_zero) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=246#L245)

### L251 hasPartitions_periodAlg

The idempotent quotient lemma for test rings gives the splitting condition. If two morphisms of test rings give a bijection to the product of the underlying target sets, the product lemma for tilting transfers it to the tilts. Witt vector maps act coordinatewise, so pairing the coefficient sequences transfers the bijection to Witt vectors. Scalar extension, completion of modules, and tensoring with $K$ preserve finite biproducts. Apply preservation of paired bijections under product-preserving functors to these operations. The natural isomorphism between module completion and the underlying module of algebra completion identifies the result with the period functor, and $\theta$ then transfers it to $\Psi$. Forgetting structure and applying the universe lift preserve the bijection, giving the product condition for the coefficients. [Idempotent quotients of test rings](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l107-padictestexists_isidemquotient) · [Tilting preserves paired bijectivity](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l226-bijective_prod_tilt) · [Product-preserving functors preserve paired bijectivity](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l218-functionbijectivemap_prod) · [Comparison of module and algebra completions](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l206-modulecompletioniso) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=261#L251)

### L267 IsPeriodRingPair.pFlat_smul_eq_zero

The action of $p^\flat$ is multiplication by the tensor image of $\xi$, since $p^\flat$ is its image in $\mathcal O^\flat$. As $p\mid\xi$ holds for the image in $S$, the tensor image of $\xi$ is divisible by $p$. The element $p$ vanishes from the $\mathcal O^\flat$ side, so the scalar annihilates every $x$. [Definition of p♭](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l207-pflat) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=269#L267)

### L277 epsNonneg

Compose the rational power character epsPow for $\epsilon$ with $\mathbb Q_{\ge0}\hookrightarrow\mathbb Q$. The result is a multiplicative character on the additive monoid of nonnegative rationals. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L277)

### L280 underlyingSet

Take the underlying set of the commutative $\mathcal O_C$-algebra and lift it by one universe. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L280)

### L284 rootSystems

Send the object $A$ to the set of monoid homomorphisms $r$ from the additive monoid of nonnegative rationals to the multiplicative monoid $(A,\cdot,1)$. Let $e_A(a)$ be the image of $(\epsilon^a)^\sharp$ in $A$. It is such a homomorphism by multiplicativity of the rational power character and of untilting. An arrow $(f,k):A\to B$ sends $r$ to $e_B^k(f\circ r)$. The identity has exponent zero. For the following arrow $(g,\ell)$, the map $g$ preserves the structure map, so $g\circ e_B=e_{B'}$. The two actions give $e_{B'}^{k+\ell}(g\circ f\circ r)$, which is the action of the composite. [Power character on nonnegative rationals](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l277-epsnonneg) · [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=286#L284)

### L289 rootSystems.atOne

At each object take $r\mapsto r(1)$. Evaluating the rational power character at $1$ and then using the untilting formula gives value $1$ for $e_B$ at $1$. Thus multiplication by $e_B^k$ leaves this coordinate unchanged. Evaluation after applying the arrow gives exactly $f(r(1))$, which proves naturality. [Value of the rational power character at 1](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean#l79-epspow_one) · [Untilting the chosen tilted unit](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean#l83-untilt_epstilt) · [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=290#L289)

### L294 rootSystemsAt

Take the fiber product of evaluation of a root system at $1$ and the point map defined by $y\in\psi(A)$. At a test object $B$, an element is a map $f:A\to B$ together with a character $r$ satisfying $r(1)=\psi(f)(y)$. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=295#L294)

### L299 RootSystemsAreLines

For each $A$ and unit $y\in\psi(A)$, project the fiber product of root systems to the representable $\operatorname{Hom}(A,-)$ along the first coordinate. The line condition requires the induced cohomological pullback to be bijective in every degree. The root systems are on the product category, with coefficients obtained by restricting $F$ along the first projection. [Cohomological definition of the line condition](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l276-isline) · [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=300#L299)
