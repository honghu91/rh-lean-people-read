# Ext, comparisons, and Čech constructions in functor categories

### L18 Type class instance

A functor $F:D\to T$ acts as a function on objects by sending $A$ to $F.\mathrm{obj}(A)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L18)

### L21 Type class instance

A natural transformation $F\to G$ acts as a function of objects by taking its component $F(A)\to G(A)$ at $A$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L21)

### L24 Type class instance

A subfunctor $U\subseteq F$ acts as a function of objects by taking the set $U(A)\subseteq F(A)$ at $A$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L24)

### L27 AbFunctor

`AbFunctor C` is the category of covariant functors from $C$ to abelian groups, with natural transformations as morphisms. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L27)

### L31 HasH

`HasH C` asserts that the Ext groups in the abelian-group-valued functor category exist in the larger universe specified by `HasExt`. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L31)

### L37 cech

At each $A$ take $(m+1)$-tuples $(e_i)$ for which all the $p_A(e_i)$ agree. A morphism $f:A\to B$ applies $E(f)$ coordinatewise. Since $p_B E(f)=Y(f)p_A$, the images again have a common image. Identity and composition follow coordinatewise from the functor laws of $E$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=38#L37)

### L41 cech.proj

At each $A$ take the $j$th entry of the tuple. The Čech functor applies $E$ coordinatewise on morphisms, so projection commutes with them. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L41)

### L45 sigma

At $A$ take the disjoint union $\coprod_i X_i(A)$. For $f:A\to B$, send $(i,x)$ to $(i,X_i(f)x)$. The index stays fixed, so both functor laws follow from those of $X_i$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L45)

### L48 sigma.ι

At $A$ send $x\in X_i(A)$ to $(i,x)$. The maps of the disjoint union preserve $i$, giving naturality. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L48)

### L53 Type class instance

Apply `HasExt.standard` to the functor category of abelian groups to obtain Ext in the chosen universe, giving `HasH C`. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L53)

### L57 H

Define $H(N,F,n)$ as $\operatorname{Ext}^n(N,F)$ in the category of functors to abelian groups. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L57)

### L61 freeAb

Postcompose the set-valued functor $Y$ with the free abelian group functor. Its value at $A$ is $\mathbb Z[Y(A)]$, and the action on morphisms and transformations extends the corresponding maps on generators. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L61)

### L65 liftCoeff

`liftCoeff` postcomposes $F$ with `uliftFunctor`, lifting the coefficient groups and their morphisms to the larger universe. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L65)

### L69 reprFunctor

`reprFunctor` is the co-Yoneda functor with a universe lift. To $A$ in $C^{\mathrm{op}}$ it associates the covariant functor $B\mapsto\operatorname{Hom}_C(A,B)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L69)

### L72 reprBy

`reprBy A` is the value of `reprFunctor` on the opposite object $A$, the covariant set-valued functor represented by $A$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L72)

### L76 reprMap

Apply the co-Yoneda functor to $f^{\mathrm{op}}$ for $f:A\to B$. The resulting map $h_B\to h_A$ sends $g:B\to T$ to $g\circ f$ at each object $T$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L76)

### L80 restrictAlong

Restriction along $\phi:C'\to C$ sends $N$ to $N\circ\phi$. A natural transformation uses its old component at $\phi(A)$. This is the precomposition functor. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L80)

### L83 H.map

View $\alpha:N'\to N$ as the degree-zero Ext class `mk₀ α`, then use Yoneda precomposition. By $0+n=n$ this gives the additive degree-$n$ map $H(N,F,n)\to H(N',F,n)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L83)

### L86 H.push

View $\beta:F\to F'$ as a degree-zero Ext class and postcompose classes in $\operatorname{Ext}^n(N,F)$ with it. Reading the resulting degree by $n+0=n$ gives an additive map to $\operatorname{Ext}^n(N,F')$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L86)

### L90 H.pushHom

Send each $\beta:F\to G$ to the degree-$n$ map given by `H.push`. By `mk₀_add` and additivity of Yoneda composition in the second factor, $\beta+\gamma$ is sent to the sum of their induced maps. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L90)

### L94 CoeffAction

An $R$-coefficient action is a ring homomorphism $R\to\operatorname{End}(F)$. Multiplication of endomorphisms is composition of natural transformations. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L94)

### L96 Type class instance

Use `CoeffAction.act` to send $r\in R$ to an endomorphism of $F$, then use the covariant action on the second Ext variable to get a group endomorphism of $H(N,F,n)$. Functoriality gives compatibility with multiplication and identity, and `map_add` gives additivity. The resulting ring action on the additive group defines the module structure. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=98#L96)

### L102 IsCohomEquiv

The map $\alpha:N'\to N$ is a cohomology equivalence for coefficients $F$ if `H.map` along $\alpha$ is bijective for every natural number $n$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L102)

### L106 Comparison

A comparison from coefficients $F$ on $C$ to coefficients $F'$ on $C'$ consists of a functor $\phi:C'\to C$ and a natural transformation $F\circ\phi\to F'$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L106)

### L109 Comparison.id

For the identity comparison take $\phi=\mathrm{id}_C$ and the identity natural transformation of $F$ for the coefficient map. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L109)

### L113 Comparison.pull

First restrict the Ext class along $\phi$, restricting both arguments. Then push forward along $F\circ\phi\to F'$ and pull back along $\alpha:N'\to N\circ\phi$. Composing these additive maps in degree $n$ defines `Comparison.pull`. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=115#L113)

### L119 toArrowFunctor

Given $p:F\to G$, take the arrow $p_A$ at object $A$. For $f:A\to B$ take the square whose sides come from $F(f),G(f)$. It commutes by naturality of $p$, and the functor laws follow from $F,G$. This is evaluation on the arrow category. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L119)

### L123 cechFunctor

First turn $p:E\to Y$ into the family of arrows $p_A$ indexed by objects $A$. Apply the Čech construction to take the $(m+1)$-fold fiber power. On a morphism of arrows, apply the source map of the commutative square in every coordinate. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L123)

### L127 fibreProd

At $A$ take all $(w,e)\in W(A)\times E(A)$ with $u_A(w)=p_A(e)$. For $f:A\to B$ use $(W(f)w,E(f)e)$. Naturality of $u,p$ preserves the common-image condition, and identity and composition hold in each coordinate. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=128#L127)

### L131 fibreProd.fst

Take the $W(A)$ entry of a fiber-product element. Because the morphisms of the fiber product act coordinatewise, the first projection is natural. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L131)

### L134 fibreProd.snd

Take the $E(A)$ entry of a fiber-product element. Because the morphisms of the fiber product act coordinatewise, the second projection is natural. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L134)

### L137 pointMap

For $y\in Y(A)$ take its inverse image under the co-Yoneda equivalence `uliftCoyonedaEquiv` with universe lift. At $B$ this sends $f:A\to B$ to $Y(f)y$. Naturality follows from the composition law for $Y$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L137)

### L141 sigma.desc

Given $f_i:X_i\to Y$, send an element $(i,x)$ of the disjoint union at $A$ to $(f_i)_A(x)$. Morphisms preserve the index, so each naturality square is the corresponding square for $f_i$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=142#L141)

### L145 CategoryTheory.Subfunctor.whisker

At $A\in C'$ use $U(\phi(A))\subseteq Y(\phi(A))$. Closure under $f$ is the subfunctor condition for $U$ applied to $\phi(f)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L145)

### L149 IsCohomDense

For each object $A$ and point $y\in Y(A)$, take the inverse image of $U$ along the corresponding map $h_A\to Y$. After applying the free abelian group functor, require the inclusion of this subfunctor to induce Ext bijections with coefficients $F$ in every degree. This defines `IsCohomDense`. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L149)

### L153 IsIdemQuotient

For $\pi:A\to B$ and $e\in\iota(A)$ require $\iota(\pi)e=0$. Whenever $f:A\to B'$ satisfies $\iota(f)e=0$, there must be a unique $g:B\to B'$ with $g\circ\pi=f$. Also require surjectivity of $\iota(\pi)$ and inclusion of its kernel in the principal ideal $(e)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=154#L153)

### L158 HasPartitions

`HasPartitions` specifies two properties. Every object $A$ and every idempotent $e$ in $\iota(A)$ other than $1$ admit a quotient arrow satisfying `IsIdemQuotient`. Also, if $A\to B_1,B_2$ jointly induce a bijection to the product on the underlying rings, they jointly induce a bijection to the product on the values of $F$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=161#L158)

### L165 IsLocallyEverything

For each $A$, each $y\in Y(A)$, and each maximal ideal $\mathfrak m$ of $\iota(A)$, require an $a\notin\mathfrak m$ such that every test morphism $f:A\to B$ making $a$ a unit satisfies $Y(f)y\in U(B)$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=166#L165)

### L170 HasZariskiDescent

`HasZariskiDescent` requires every subfunctor satisfying `IsLocallyEverything` to be cohomologically dense for coefficients $F$, in the sense of `IsCohomDense`. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L170)

### L172 IsLocallyEverything.whisker

Given $A\in C'$, $y\in Y(\phi(A))$, and a maximal ideal of $\iota(\phi(A))$, apply the original condition at $\phi(A)$ to obtain $a$. If $f:A\to B$ makes $a$ a unit, apply the original condition to $\phi(f)$. It gives $Y(\phi(f))y\in U(\phi(B))$, the required restricted membership. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=173#L172)

### L176 IsPointwiseSurjective

`IsPointwiseSurjective` requires that the component $p_A:E(A)\to Y(A)$ of $p:E\to Y$ be surjective at each object $A$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L176)

### L181 freeAbMap

Apply the free abelian group map objectwise to $u:Y'\to Y\circ\phi$, sending the generator $y$ to the generator for $u_A(y)$. The objectwise definition identifies the target with $(\mathbb Z[Y])\circ\phi$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L181)

### L185 IsComparableRing

For $f:A\to R$, `IsComparableRing` requires every pair $a,b\in R$ to admit an idempotent $e$ in $A$ with $a\mid f(e)b$ and $b\mid (1-f(e))a$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=186#L185)

### L190 Cancels

In the free abelian group on $V$, use $[v_i]$ for the generator of $v_i$. Define `Cancels` by $\sum_{i\in I}m_i[v_i]=0$. Comparing coefficients in the free basis, this is equivalent to the integers summing to zero in every fiber. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L190)

### L192 Cancels.mono

Since $v'$ factors through $v$, prescribing $v_i\mapsto[v'_i]$ on the image of $v$ is independent of the choice of $i$. Use zero at the remaining points and extend by the universal property to a homomorphism $\mathbb Z[V]\to\mathbb Z[V']$. Applying it to $\sum_i m_i[v_i]=0$ gives $\sum_i m_i[v'_i]=0$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=193#L192)

### L197 piAbFunctor

At $A$ take the product group $\prod_iF_i(A)$. On $f:A\to B$ apply $F_i(f)$ to each factor. The product map is a group homomorphism, and the functor laws follow coordinatewise from $F_i$. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L197)

### L200 piAbFunctor.π

At $A$ use the $i$th projection homomorphism of the product. The coordinatewise definition of morphisms makes it commute with $F_i(f)$, hence natural. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L200)

### L203 AllBijective

For a family $f_i:A_i\to B_i$ whose types depend on $i$, `AllBijective` means every $f_i$ is bijective. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L203)

### L207 isoOfAppBijective

Each $\gamma_A$ is an isomorphism after forgetting to sets because its underlying map is bijective. The forgetful functor reflects isomorphisms, so each $\gamma_A$ is an isomorphism in $D$. By `NatTrans.isIso_iff_isIso_app`, $\gamma$ is an isomorphism, and `asIso` gives the required natural isomorphism. [Lean source](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=209#L207)
