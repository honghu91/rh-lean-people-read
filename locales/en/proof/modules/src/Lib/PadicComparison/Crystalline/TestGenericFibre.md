# Divided-power envelopes, Witt lifts, and generic fibres

### L18 frobModPd

Compose the quotient map $S\to S/pS$ with Frobenius on $S/pS$ to get $x\mapsto\overline{x^p}$. For $x\in\mathfrak d(S)$ we have $p!\mid x^p$ and $p\mid p!$, so the image is zero. By the universal property of the quotient, the ring map factors through $S/\mathfrak d(S)\to S/pS$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=19#L18)

### L25 IsCompleteTorsionFree.p_mem_pdIdeal

Fix $n\ge0$ and write $n!=p^v m$ with $v=v_p(n!)$ and with $m$ relatively prime to $p$. By $p$-adic completeness, $pS$ lies in the Jacobson radical of $S$. Bézout's identity gives a multiple of the coprime factor equal to $1$ plus an element of $pS$, so $m$ is a unit in $S$. Hence $n!\mid p^v$. The bound $v\le n$ from `padicValNat_factorial_le` gives $n!\mid p^n$. This holds for every $n$, which means $p\in\mathfrak d(S)$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=28#L25)

### L30 IsCompleteTorsionFree.isLocalHom_pdQuotientMk

For $x\in\mathfrak d(S)$ we have $x^p\in pS$ because $p\mid p!\mid x^p$. Completeness puts $pS$ in the Jacobson radical. This ideal is radical, so it also contains $x$. Then $\mathfrak d(S)\subseteq\operatorname{Jac}(S)$ implies by `isLocalHom_of_le_jacobson_bot` that the quotient map reflects units. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=32#L30)

### L37 IsCompleteTorsionFree.monoidHom_lift_bijective

Suppose $S$ is $p$-torsion-free and $p$-adically complete, and $M$ is a commutative monoid on which taking $p$th powers is bijective. If $S$ is the zero ring, each side has a unique monoid homomorphism. Otherwise completeness makes $p$ a nonunit. Factor reduction into $S\to S/pS$ and $S/pS\to S/\mathfrak d(S)$, with the second map defined because $p\in\mathfrak d(S)$. Multiplicative perfection is the inverse limit of the repeated $p$th power map. Since this power map is bijective on $M$, a homomorphism from $M$ to a monoid lifts uniquely to its multiplicative perfection. Completeness identifies the multiplicative perfections of $S$ and $S/pS$, so the first reduction induces a bijection on homomorphisms. The inverse for the second reduction sends $f:M\to S/\mathfrak d(S)$ to $m\mapsto\mathrm{frobModPd}(f(m^{1/p}))$. On quotient representatives, the Frobenius map and the reduction between the two quotients compose in either order to give the $p$th power map. Thus $f(m^{1/p})^p=f(m)$ verifies both inverse identities. Compose the two bijections. [Frobenius from the divided-power quotient](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l18-frobmodpd) · [The divided-power ideal contains p](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l25-iscompletetorsionfreep_mem_pdideal) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=45#L37)

### L50 IsCompleteTorsionFree.existsUnique_witt_lift

Let $b$ be perfect with $p=0$ and let $f:b\to S/\mathfrak d(S)$ be a ring map. For the zero ring $S$, the required lift is the unique ring map. Otherwise $p$-adic completeness makes $S/pS$ nonzero. Thus the composite $b\to S/\mathfrak d(S)\to S/pS$ forces $b$ to be nonzero, so $b$ has characteristic $p$. Since $b$ is perfect, the universal property of perfection lifts $\mathrm{frobModPd}\circ f$ to the perfection $S^\flat$ of $S/pS$. Then take $p$th roots in that perfection to obtain $\tau:b\to S^\flat$. Define the lift by
$$
g=\theta\circ W(\tau)
$$
Here $\theta$ is Fontaine's map. Modulo $p$, $\theta$ reads the zeroth perfection component of the zeroth Witt coordinate. Thus, if $r^p=x_0$, then $g(x)$ modulo $p$ is $\mathrm{frobModPd}(f(r))$. Its further reduction modulo $\mathfrak d(S)$ is $f(r)^p=f(x_0)$.

If two ring maps satisfy the reduction condition, their restrictions to Teichmüller representatives give multiplicative monoid homomorphisms with the same reduction modulo $\mathfrak d(S)$. Uniqueness of the monoid lift makes these homomorphisms equal. The maps on Witt vectors into $S$ are determined by their values on Teichmüller representatives, since those values determine the maps on finite Teichmüller expansions and $S$ is $p$-adically separated. The two lifts therefore agree. [Unique lifting of monoid homomorphisms](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l37-iscompletetorsionfreemonoidhom_lift_bijective) · [Extensionality for Witt ring homomorphisms](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l33-witt_hom_ext) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=60#L50)

### L67 IsBijOnCompletion.comp_bijective

Let $\kappa:C\to W$ be an $S$-algebra map that induces a bijection modulo every power of $p$, and let $X$ be a $p$-adically complete $S$-algebra. Regard completeness of $X$ along $S\to X$ as completeness of the underlying $S$-module. The linear extension theorem makes precomposition along $\kappa$ a bijection on $S$-linear maps and gives uniqueness for algebra maps. For an $S$-algebra map $f:C\to X$, take its linear extension $G:W\to X$. Since $\kappa(1)=1$, we have $G(1)=1$. For fixed $t\in C$, the maps $y\mapsto G(\kappa(t)y)$ and $y\mapsto G(\kappa(t))G(y)$ agree on $\kappa(C)$ by multiplicativity of $f$. Uniqueness of linear extension makes them equal on $W$. Now fix any $x\in W$. Commutativity gives $G(x\kappa(t))=G(x)G(\kappa(t))$ for every $t$. Apply the same uniqueness to the linear maps $G(xy)$ and $G(x)G(y)$. They agree for all $y$, so $G$ is the required algebra map. [Linear extension into a complete target](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l152-isbijoncompletionlinearmap_comp_bijective) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=74#L67)

### L76 The underlying type of a crystalline test algebra

As a type, a crystalline test object $E$ is the type of elements of its underlying commutative $S$-algebra. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source#L76)

### L78 Cancellation by positive integers

For a positive integer $n$, `p_mem_pdIdeal` gives $n!\mid p^n$, and $n\mid n!$. If $nx=ny$, write $p^n=nc$ and multiply by $c$ to obtain $p^n x=p^n y$. The element $p$ acts regularly in the test algebra, so $p^n$ acts regularly. Cancelling gives $x=y$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=79#L78)

### L81 CrysTest.p_eq_zero_mod_pdIdeal

Apply `p_mem_pdIdeal` to $E$ to get $p\in\mathfrak d(E)$. Thus $p$ vanishes in $E/\mathfrak d(E)$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=82#L81)

### L88 preEnvelope

Inside $T\otimes_{\mathbb Z}\mathbb Q$, take the elements $x^n\otimes (n!)^{-1}$ for every $x\in J$ and $n\ge0$. Their generated $T$-subalgebra, which includes the image of $T$, is `preEnvelope`. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source#L88)

### L92 Envelope

Let $E$ be the $p$-adic completion of `preEnvelope`. The element $p$ is a unit in the ambient ring $T\otimes_{\mathbb Z}\mathbb Q$. For elements of the subalgebra with $p x=p y$, cancel $p$ in the ambient ring and use injectivity of the inclusion to obtain $x=y$. Thus $p$ acts regularly before completion. Apply `isCompleteTorsionFree_completion` to obtain completeness and $p$-torsion-freeness of $E$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=94#L92)

### L99 Envelope.existsUnique_lift

Use $h:T\to B$ to give $B$ a $T$-algebra structure. For a generator $x^n\otimes (n!)^{-1}$ of `preEnvelope`, the divided-power hypothesis gives $h(x)^n=n!c$ for some $c\in B$. Its image in $B\otimes_{\mathbb Z}\mathbb Q$ is $(n!c)\otimes(n!)^{-1}=c\otimes1$. The whole pre-envelope therefore maps into the image of $B\to B\otimes\mathbb Q$. By `HasUniqueDiv` this inclusion is injective. Its inverse on its image gives the algebra map $F:\mathrm{preEnvelope}\to B$ extending $h$. The lemma `IsBijOnCompletion.comp_bijective` extends $F$ uniquely to the $p$-adic completion, giving the map from the envelope to $B$.

For any other extension of $h$, its restriction to the pre-envelope agrees with $F$. In fact each element $x$ of the pre-envelope lies in $T\otimes\mathbb Q$. By `IsLocalizedModule.surj` there is a nonzero integer $m$ such that $mx$ comes from $T$. Both maps agree on $mx$, and $B$ is torsion-free over the integers, so we may cancel $m$. Uniqueness of the extension across completion finishes the proof. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=109#L99)

### L113 Envelope.algebraMap_mem_pdIdeal

For $x\in J$ and any $n$, the pre-envelope contains $y_n=x^n\otimes(n!)^{-1}$. The tensor-product identity makes $n!y_n$ equal to the image of $x^n$. Hence the image of $x$ lies in the divided-power ideal of the pre-envelope. The lemma `pdIdeal_le_comap` passes the divisibility condition to the completion. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=115#L113)

### L117 powers_le_comap_powers

For $x\in\operatorname{powers}(p)$ write $x=p^j$. A ring map $f$ preserves natural numbers and powers, so $f(x)=p^j$ lies in the submonoid of powers of $p$ in the target. Equivalently, $x$ is in the preimage of that submonoid. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=118#L117)

### L121 PadicTest.GenericRing

For the test object $c$, `GenericRing` is the localization of $c.\mathrm{ProdRing}$ at the multiplicative set $\{1,p,p^2,\ldots\}$, namely $c.\mathrm{ProdRing}[1/p]$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source#L121)

### L123 PadicTest.eq_zero_of_algebraMap_genericRing

If $x$ becomes zero in $c.\mathrm{GenericRing}$, the equality criterion `IsLocalization.Away.exists_of_eq` for localization supplies some $j$ with $p^j x=0$. Multiplication by $p$ is injective in the test ring, so all its powers act injectively, giving $x=0$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=125#L123)
