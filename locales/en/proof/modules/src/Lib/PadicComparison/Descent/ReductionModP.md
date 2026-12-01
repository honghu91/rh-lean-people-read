# Reduction modulo p and coefficient constructions for comparison

### L23 asModules

Regard each commutative $S$-algebra as an associative algebra, then take its underlying $S$-module. Postcompose the given functor $\Phi$ with these two forgetful functors. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L23)

### L26 tensorWith

Send $X$ to $M\otimes_S X$, with $T$ acting on the left factor. Send a morphism to $1_M\otimes f$. Tensor functoriality gives preservation of identities and composition. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=27#L26)

### L29 Instance L29

The tensor functor is additive. On pure tensors, both $1\otimes(f+g)$ and $(1\otimes f)+(1\otimes g)$ send $m\otimes x$ to $m\otimes(fx+gx)$. Pure tensors generate, so the maps agree. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L29)

### L34 tensorWith.mk

At each object take the additive map $x\mapsto m\otimes x$. Along a morphism, the tensor map sends $m\otimes x$ to $m\otimes f(x)$, which proves naturality. Regard these maps as a transformation of the underlying abelian-group-valued coefficient functors. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=35#L34)

### L39 baseChangeMap

For $m,z$, push the cohomology class $z$ forward along the coefficient map $x\mapsto m\otimes x$. This is additive in both entries because the tensor is additive in $m$ and cohomological pushforward is additive in the coefficient map. The identity $sm\otimes x=m\otimes sx$ and functoriality of pushforward give the $S$-balancing relation, so the tensor universal property produces an additive map. On pure tensors $tm\otimes x=t(m\otimes x)$ is compatible with pushforward. Additivity extends this identity to all tensors and proves $T$-linearity. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=44#L39)

### L48 FP

Fix the first cohomology variable $N$. The flat base change condition requires that $M\otimes_S H^n(N,\Phi)\to H^n(N,M\otimes_S\Phi)$ be bijective for every map of commutative rings $S\to T$, every $T$-module $M$ that is flat over $S$ with compatible scalar actions, every $S$-module-valued coefficient functor $\Phi$, and every degree $n$. [Base change map on cohomology](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l39-basechangemap) · [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=50#L48)

### L56 coeffMap

Postcompose the natural transformation with the functor taking underlying abelian groups and the required universe lift. Functoriality gives the resulting transformation of coefficient functors. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L56)

### L60 Comparison.ofModuleHom

Use $\varphi$ as the functor for comparison and the image of $\beta$ under coeffMap as the coefficient map. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L60)

### L64 Comparison.restrict

Restrict the coefficient functor along $\varphi$ and take the identity of the restricted functor as the coefficient map. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L64)

### L68 algBaseChange

Send $B$ to $T\otimes_S B$ and an $S$-algebra morphism $f$ to $1_T\otimes f$. The pure tensor formulas give preservation of multiplication, the unit, and scalars from $T$. Tensor functoriality gives the identity and composition laws. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L68)

### L71 not_isUnit_p

If $p$ were a unit, all its powers would be units and hence divide $1-0$. The separatedness in adic completeness would give $1=0$, contradicting nontriviality. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=72#L71)

### L78 IsCell

A cell is an absolutely integrally closed valuation domain that is $(p)$-adically complete and satisfies $p\ne0$. The preceding lemma for nontrivial complete rings implies that $p$ is a nonunit. [The nonunit lemma for a nontrivial complete ring](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l71-not_isunit_p) · [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=79#L78)

### L83 PadicTest

Take a nonempty index set and a family of cells indexed by it. Each component carries a commutative ring and a cell structure. Supply a ring homomorphism from $\mathcal O_C$ to the product of the component rings. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=89#L83)

### L98 PadicTest.ProdRing

Take the Cartesian product of the components $c.\mathrm{Cell}(i)$, with ring operations defined coordinatewise. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L98)

### L100 PadicTest.Instance L100

The test's structure homomorphism $\mathcal O_C\to\prod_i\mathrm{Cell}(i)$ makes the product an algebra via RingHom.toAlgebra. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L100)

### L102 PadicTest.Instance L102

A morphism from $c$ to $d$ is an $\mathcal O_C$-algebra homomorphism between their product rings. The identity is the identity homomorphism. Composition and its laws are inherited from algebra homomorphisms. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=103#L102)

### L105 PadicTest.Instance L105

Choose an index using nonemptiness. Its component is a nontrivial domain. The product's $0$ and $1$ differ in this coordinate. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L105)

### L107 PadicTest.isAdicComplete_prodRing

Divisibility by $p^n$ in the product holds exactly when it holds in every coordinate. An element divisible by every $p^n$ therefore vanishes in every coordinate by separatedness. For compatible approximations modulo the powers, choose a limit in each component by its precompleteness. These limits form an element of the product satisfying the required congruences modulo $p^n$ coordinatewise. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=109#L107)

### L112 PadicTest.TiltRing

Take the inverse limit of the quotient ring modulo $p$ along Frobenius. The tilt of the test consists of sequences satisfying $x_{n+1}^p=x_n$. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L112)

### L114 PadicTest.Instance L114

Reduce the structure map of the test and apply it to each component of a compatible sequence. This gives a ring homomorphism $\mathcal O^\flat\to c^\flat$ and hence the indicated algebra structure. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L114)

### L118 PadicTest.twist

Precompose the structure map with the ring automorphism given by $g$ on $\mathcal O_C$. Each original morphism is still compatible with the new structure maps because both sides of its original compatibility equation are precomposed with the same automorphism. The underlying maps retain their identities and composition. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=119#L118)

### L123 PadicTest.algFunctor

Take the product ring with the specified $\mathcal O_C$-structure and send each morphism to the same algebra homomorphism. This inherits the functor laws. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L123)

### L127 PadicTest.ringFunctor

Forget the $\mathcal O_C$-algebra structure after algFunctor to obtain the underlying commutative ring functor of the tests. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L127)

### L130 PadicTest.tilt

On objects take the tilt, and on arrows apply the induced ring map modulo $p$ componentwise to Frobenius-compatible sequences. The original arrow commutes with the $\mathcal O_C$ structure map, so the tilted square commutes as well. Preservation of identities and composition gives the required functor. [Tilting a composite](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l27-tiltmap_comp) · [Tilting the identity](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l25-tiltmap_id) · [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=131#L130)

### L139 algCompletion

Take the $(p)$-adic completion of each $S$-algebra, and use the map induced on completion by an algebra homomorphism. Compatibility with scalars and the two functor laws can be checked on each quotient of the completion. On each quotient the map is induced by the original arrow modulo $p^n$. The quotient map from the original algebra is surjective, so the equations follow there. Equality at all levels gives equality in the completion. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=141#L139)

### L145 Instance L145

The ring $\mathcal O_C$ already has the domain, valuation, completeness, and absolute integral closedness properties. Characteristic zero gives $p\ne0$, which supplies the remaining cell condition. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L145)

### L147 Instance L147

The zeroth Witt coordinate is a ring homomorphism $A_{\inf}\to\mathcal O^\flat$. Use it to make $\mathcal O^\flat$ an $A_{\inf}$-algebra. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L147)

### L149 Instance L149

Fontaine's map $\theta:A_{\inf}\to\mathcal O_C$ is a ring homomorphism. Use it to make $\mathcal O_C$ an $A_{\inf}$-algebra. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L149)

### L153 wittFunctor

For a $k$-algebra $b$ take $W(b)$ with the $S$-structure map $S\to W(k)\to W(b)$. For an arrow $b\to b'$ take the Witt map on each coordinate. Its scalar compatibility follows coordinatewise from that of the original arrow. Witt maps also preserve identities and composition. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=155#L153)

### L159 periodAlg

Take $W(b)$, then extend scalars along $A_{\inf}\to T$, and then complete at $(p)$. Thus the value on objects is $\widehat{T\otimes_{A_{\inf}}W(b)}$. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L159)

### L163 testPoints

Start with the functor of points over $R$. A $p$-adic test yields an $R$-algebra via its structure ring. Restrict the functor of points to these tests to obtain the points over each test's product ring. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=164#L163)

### L168 exists_compatible_roots

Absolute integral closedness gives roots of every positive integer order for each unit. A root of a unit is a unit. Thus the unit group, written additively, is a divisible $\mathbb Z$-module. By Baer's criterion, homomorphisms to this module extend along the injection $\mathbb Z\hookrightarrow\mathbb Q$. Start with the map sending the integer $n$ to $x^n$. The extension still takes the value $x$ at $1$. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=172#L168)

### L179 exists_ringHom_of_locallyConstant

For a locally constant function $x$, at each prime $\mathfrak q$ take the image of $x(\mathfrak q)$ in $S_{\mathfrak q}$. On an open neighborhood of $\mathfrak q$, the function $x$ has constant value $x(\mathfrak q)$, so the section has denominator $1$ there. The values thus form a global section of the structure sheaf. Ring operations are preserved pointwise, giving a ring map into global sections. Identify global sections with $S$ by the affine global sections isomorphism. In the stalk the value remains the prescribed localization. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=184#L179)

### L189 locConst_comap_surjective

By generation by clopen indicators, it suffices to lift the indicator of each clopen set with an arbitrary constant value. Let the clopen be specified by an idempotent $y$ of $S'$. Apply comparability to $y,1-y$ to get an idempotent $e$ of $S$ with $y\mid f(e)(1-y)$ and $1-y\mid(1-f(e))y$. Multiplying the first divisibility equation by $1-y$ gives $f(e)(1-y)=0$. Multiplying the second by $y$ gives $(1-f(e))y=0$. Hence $f(e)=y$. The indicator of the clopen for $e$ with the same constant value pulls back to the desired function. [Generation by clopen indicators](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l21-locallyconstant_mem_of_indicator) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=192#L189)

### L196 locConstAlg

On objects take the locally constant functions from $\operatorname{Spec}S$ to $\mathbb F_p$, with pointwise ring and algebra operations. On ring homomorphisms, precompose with the induced continuous map on spectra. The two contravariant operations compose to give the stated covariant functor. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=197#L196)

### L199 Instance L199

Since $\mathcal O^\flat$ has characteristic $p$, use ZMod.algebra for the standard algebra structure from $\mathbb F_p$. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L199)

### L201 Derived instance L201

$C^\flat=\operatorname{Frac}(O^\flat)$. The ring $O^\flat$ already has an $\mathbb F_p$-algebra structure from `ZMod.algebra`. Composing the structure map with the embedding in the fraction field gives the $\mathbb F_p$-algebra structure on $C^\flat$. This composition identity also gives the scalar tower $\mathbb F_p\to O^\flat\to C^\flat$. [Lean source · instance](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L201)

### L203 perfectRing_locConstAlg

In $\mathbb F_p$ the $p$-th power of each element is itself. Thus raising locally constant functions to the $p$-th power is pointwise the identity, hence bijective by extensionality. This proves perfection. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=204#L203)

### L207 pFlat

Use the zeroth Witt coordinate of $\xi$, its image modulo $p$, and denote it by pFlat. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L207)

### L210 IsPerfectTorsionFree

For an $\mathcal O^\flat$-algebra require that Frobenius be bijective and scalar multiplication by pFlat be injective. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L210)

### L213 IsReductionMod

Require $f$ to be surjective and its zero fiber to equal the image of scalar multiplication by $m$. Equivalently, for every $a$, $f(a)=0$ if and only if there is a $b$ with $a=m\cdot b$. [Lean source · definition](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L213)

### L218 witt_reduction_spec

If $S$ is the zero ring, the Witt ring is also the zero ring, so surjectivity, exactness, completeness, and the coordinate criterion all follow. Otherwise the map $M\to S$ gives characteristic $p$ on $S$. The zeroth coordinate is surjective by the Teichmüller lift. The Witt coordinate criterion says that membership in $(p^k)$ is equivalent to the first $k$ coordinates vanishing. Taking $k=1$ identifies the kernel of the zeroth coordinate and proves that it is reduction modulo $p$. Perfection gives injectivity of multiplication by $p$ and the $p$-adic completeness of the Witt ring. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=225#L218)

### L230 pFlat_ne_zero

If the zeroth coordinate pFlat vanished, the Witt divisibility criterion would give $p\mid\xi$, contradicting the established nondivisibility. [Nondivisibility of ξ by p](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l164-not_p_dvd_xi) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L230)

### L232 not_isUnit_pFlat

If pFlat were a unit, the unit criterion for the zeroth Witt coordinate would make $\xi$ a unit, contradicting the primality of $\xi$. [Unit criterion for the zeroth Witt coordinate](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l27-ainfisunit_iff_isunit_constantcoeff) · [Primality of ξ](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l230-ainfprime_xi) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=233#L232)

### L235 IsReductionMod.lTensor

Reduction modulo the scalar gives an exact sequence $M\xrightarrow{m}M\xrightarrow{f}M'\to0$. By right exactness of left tensoring, the map $1\otimes f$ is still surjective with kernel the image of $1\otimes m$. This last map is multiplication by $m$, so the tensor map is also reduction modulo $m$. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=237#L235)

### L239 IsReductionMod.bijective_rTensor

By right exactness of tensoring, $f\otimes1$ is still surjective, with kernel the image of multiplication by $m$. Since $m$ annihilates $L$, moving $m$ to the $L$ factor shows that multiplication by $m$ vanishes on pure tensors. Its image is zero, proving injectivity. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=241#L239)

### L243 tmul_ext

Use tensor induction. Both maps preserve zero and addition, and they agree on pure tensors by hypothesis. Function extensionality yields equality of the maps. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=245#L243)

### L247 Instance L247

Over a Bézout domain, flatness is equivalent to vanishing of the torsion submodule. The given torsion-freeness makes that submodule zero, so the module is flat. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=248#L247)

### L250 isTorsionFree_of_dvd_pow

Take a nonzero $t\in S$. If $t x=0$, write the divisibility relation $t\mid\pi^n$ using a quotient and multiply the equality by that quotient to get $\pi^n x=0$. Multiplication by $\pi$ is injective, so its powers are injective and $x=0$. This proves torsion-freeness. [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=251#L250)

### L253 isSMulRegular_tensor_of_flat_mod

Suppose $O$ and $M'$ are reductions modulo $m$ of $S$ and $M$, respectively, that $M'$ is flat over $O$, and that $m$ acts injectively on $L$ and $M$. Take the free module $P=S^{(L)}$ surjecting onto $L$, with kernel $J$. If $j\in J\cap mP$, write $j=mp$. Since $m$ acts injectively on $L$, the image of $p$ in $L$ is zero, so $p\in J$. Thus $J\cap mP=mJ$, and reduction modulo $m$ gives an injection $J/mJ\to P/mP$. By $O=S/mS$, flatness of $M'$ over $O$, and tensor base change, the map $J\otimes_S M'\to P\otimes_S M'$ is injective as well. Now take $u\in L\otimes_S M$ killed by $m$ and lift it to $v\in P\otimes_S M$. By right exactness, $mv$ comes from some $w\in J\otimes_S M$. Its image in $P\otimes_S M'$ is zero, so the injection just proved implies that $w$ has zero image in $J\otimes_S M'$. Apply right exactness to $M\to M'$ to get $w=mw_0$. Consequently $v$ minus the image of $w_0$ in $P\otimes_S M$ is killed by $m$. Since $P$ is free and $m$ acts injectively on $M$, the difference is zero, and hence $u=0$. [Tensoring preserves reduction modulo a scalar](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l235-isreductionmodltensor) · [Lean source · proof](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=263#L253)
