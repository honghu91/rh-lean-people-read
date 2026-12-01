# Adelic reduction, vacuum data, and characters at a finite modulus

Let $E$ be a CM number field and $\widehat{\mathcal O}_E$ its integral finite adele ring. Write $e_S$ for the coordinate idempotent of a set $S$ of finite places. Checking integrality and evaluating residue classes turns functions at the modulus into finite-adelic functions, which act on Weil data through the Schrödinger model. [Action of a finite function on the full datum](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean)

### L19 Modulus

A modulus $\mathfrak m$ is a nonzero ideal of $\mathcal O_E$ whose prime support is disjoint from its conjugate. Equivalently, if the prime ideal $w$ contains $\mathfrak m$, then $\bar w$ does not contain $\mathfrak m$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=22#L17)

### L33 Modulus.ResRing

The residue ring of the modulus is $R_{\mathfrak m}=\mathcal O_E/\mathfrak m$, with the operations inherited from the ring of integers. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=33#L32)

### L35 Finiteness of the residue ring

The ring $\mathcal O_E$ is a finite-rank free $\mathbb Z$-module. The nonzero ideal contains a nonzero element $a$. Multiplication by $a$ gives a full-rank sublattice $a\mathcal O_E$ of $\mathcal O_E$. The quotient modulo $a\mathcal O_E$ is finite and surjects onto $R_{\mathfrak m}$, which is therefore finite. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=36#L35)

### L39 Modulus.places

The support $S$ consists of the finite prime ideals satisfying $\mathfrak m\subseteq w$, namely the finite places dividing $\mathfrak m$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=39#L38)

### L50 Finiteness of the support of the modulus

A nonzero ideal in a Dedekind ring has finitely many prime factors, so $S$ is finite. The unit ideal has empty support. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=51#L50)

### L55 Modulus.reduction

Use the reduction $\operatorname{red}_{\mathfrak m}:\widehat{\mathcal O}_E\to R_{\mathfrak m}$ from integral finite adeles to the residue ring. One may reduce modulo the local ideal powers at places dividing $\mathfrak m$ and then combine the results by the Chinese remainder isomorphism. The map extends the usual reduction on integers and has kernel $\mathfrak m\widehat{\mathcal O}_E$. [Integral-adelic reduction and existence of a generating idèle](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l67-exists_reduction_and_idele_generator) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=55#L53)

### L59 Modulus.liftFn

For a residue-vector function $\Psi$, first check coordinatewise integrality of $e_Sx$ for the finite-adelic vector $x$. If it is integral, take $\Psi(\operatorname{red}_{\mathfrak m}(e_Sx))$ with reduction in each coordinate. Otherwise take zero. At fixed $x$ this is linear in $\Psi$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=60#L57)

### L66 modDatum

Take a real Fock vector $v$ and a matrix function $\Psi$ at modulus $\mathfrak m$. Read $\Psi$ as a residue-vector function on the Hom space and lift it to finite adeles. Act on the adelic vacuum by this function on the support of the modulus. Finally use the archimedean integrated action with $v$ to obtain $\operatorname{modDatum}(\Psi,v)$. [Definition of the archimedean integrated action](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l136-spaceintegrated) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=67#L64)

### L71 modKernel

Convert $P$ to its Fock vector $v_P$ and use it with the finite function $\Psi$ to form the datum of L66. Evaluate the dual-pair theta kernel for characters $a,b$ on this datum to obtain $\theta_{a,b}[\Psi,P](g,h)$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=71#L69)

### L80 Modulus.generator

Choose a finite idèle $t$ equal to $1$ off the support, whose component at every $w\in S$ generates the local ideal $\mathfrak m\mathcal O_{E,w}$. Then $t$ is integral, and $t$ generates the kernel of reduction in $\widehat{\mathcal O}_E$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=80#L78)

### L84 Modulus.disjoint_places_star

If both $w$ and $\bar w$ belong to the support, both prime ideals contain $\mathfrak m$, contrary to the defining disjointness from its conjugate. Thus $S\cap\bar S=\varnothing$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=84#L84)

### L88 Modulus.reduction_algebraMap

Embed $a\in\mathcal O_E$ diagonally into the integral adeles and then reduce. The result is the class of $a$ in $\mathcal O_E/\mathfrak m$. This is the compatibility required of the chosen reduction. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=88#L86)

### L90 Modulus.reduction_surjective

Each residue class has a global integral representative $a$. Apply L88 to the integral-adelic image of $a$ to recover the class. Thus reduction is surjective. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=90#L90)

### L94 Modulus.isValuationPair_resRing

First work in the integral finite adele ring with arbitrary $a,b$. At each place the integer ring is a valuation ring, so at least one of the two principal ideals generated by the elements contains the other. Choose a generator of the larger ideal at each place and use the integral-adelic idempotent $e$ indicating the places where $b$ is chosen. Then $(1-e)a+eb$ generates a principal ideal containing both $a,b$. Lift any two residue classes to integral adeles, apply this property, and pass along surjective reduction. This preserves idempotence, divisibility, and the linear combination, giving the residue-ring claim. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=95#L92)

### L99 Modulus.generator_spec

The idèle $t$ is integral and equals $1$ off the support. For an integral finite adele $x$, the condition $\operatorname{red}_{\mathfrak m}(x)=0$ is equivalent to $x\in t\widehat{\mathcal O}_E$, or to integrality of $t^{-1}x$. These properties hold by the choice of kernel generator. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=100#L97)

### L102 Modulus.valued_generator

If $\mathfrak m$ has multiplicity $a_w$ at $w$, the local generator is a uniformizer to power $a_w$ times a unit. Its multiplicative valuation is the uniformizer valuation to power $a_w$, written $\operatorname{exp}(-a_w)$ in the given normalization. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=102#L102)

### L109 Modulus.reduction_eq_zero_iff

An integral finite adele $x$ reduces to zero exactly when its component at each place in the support lies in the local extension of the ideal. There is no further condition off the support. These $x$ form the ideal generated by $\mathfrak m$ in the integral finite adele ring. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=109#L107)

### L111 Modulus.reduction_congr

If two integral finite adeles $x,y$ agree on $S$, their difference is zero there. Dividing by $t$ preserves integrality off $S$ because $t=1$ there. Thus $t^{-1}(x-y)$ is integral. By L99 their difference reduces to zero, so the reductions agree. [Lean source · The support of $t$ makes reduction depend only on $S$](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=113#L111)

### L115 Modulus.reduction_idem_mul

The finite adele $e_S x$ agrees with $x$ on $S$ and remains integral. Thus L111 gives $\operatorname{red}_{\mathfrak m}(e_Sx)=\operatorname{red}_{\mathfrak m}(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=116#L115)

### L119 Modulus.liftFn_one

The lift of the constant function $1$ equals $1$ when the input is integral at every place in the support and zero otherwise. This is the integral-box indicator for $S$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=119#L118)

### L121 Modulus.liftFn_single

Suppose the integral center $x_0$ has residue class $r$. The lift of the point indicator $1_r$ equals $1$ precisely when $x$ is integral on $S$ and $e_Sx$ has the same residue class as $x_0$. By L99 and L115 this means that $x-x_0$ lies on $S$ in the local lattice of $t\widehat{\mathcal O}_E$. This last condition already makes $x$ integral on $S$. Hence the lift is the coset indicator with center $x_0$ and scale $t$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=125#L121)

### L127 Modulus.apply_reduction_eq_of_algebraMap

Suppose $f\circ\operatorname{red}_{\mathfrak m}$ and the ring homomorphism $g$ agree on global integers. Take a nonzero $a$ in $\mathfrak m$. Given an integral finite adele $x$, choose a global integer $b$ by approximation modulo the integral lattice so that $x-b\in a\widehat{\mathcal O}_E$. Both maps on integral adeles vanish on the diagonal image of $a$, so each takes the same value at $x$ and $b$. The maps agree at $b$ and consequently agree at $x$. [Approximating a finite adele by a global integer modulo the integral lattice](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l118-exists_dvd_sub_algebramap) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=131#L127)

### L133 Modulus.factor_reduction

If $\mathfrak n\subseteq\mathfrak m$, reduce modulo $\mathfrak n$ and then map to the quotient modulo $\mathfrak m$. On global integers this agrees with reduction directly modulo $\mathfrak m$. Apply L127 to extend the equality to integral finite adeles. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=134#L133)

### L146 The lifted function is Schwartz–Bruhat at the modulus

The lift depends only on $e_Sx$, and its nonzero points are integral on $S$. Thus the projected support is contained in the compact integral lattice. Expand $\Psi$ in point indicators on the finite residue space. By L121 each lift is the indicator of a coset of an open lattice, hence locally constant. The finite sum is locally constant as well. [The three local Schwartz–Bruhat conditions](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l38-isschwartzbruhat) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=150#L146)

### L154 Modulus.localInner_liftFn

The local pairing integrates over vectors integral off $S$. The product of the two lifted functions also requires integrality on $S$, so the integral is over $K=\widehat{\mathcal O}_E^n$, of Haar volume $1$. Reduction from $K$ to $R_{\mathfrak m}^n$ is surjective. Each fiber is a translate of the same kernel, so the fibers have equal Haar masses with total $1$. Hence

$$
\big\langle\operatorname{lift}\Psi,\operatorname{lift}\Psi'\big\rangle_S
=\frac{1}{|R_{\mathfrak m}|^n}\sum_{r\in R_{\mathfrak m}^n}\overline{\Psi(r)}\Psi'(r).
$$

[Integration domain for the local finite pairing](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l99-localinner) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=163#L152)

### L167 Modulus.primAddChar

Lift $r\in R_{\mathfrak m}$ to an integral adele $\tilde r$ and put $\psi_{\mathfrak m}(r)=\psi_0(t^{-1}\tilde r)$. For two lifts, the difference divided by $t$ is integral, where $\psi_0$ is trivial. The value is independent of the lift. Self-duality for the finite additive pairing gives primitivity. [Self-duality of the integral finite adeles for the character](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=168#L165)

### L172 Modulus.primAddChar_reduction

For the reduction of an integral adele $x$, take $x$ itself as lift. It gives $\psi_{\mathfrak m}(\operatorname{red}_{\mathfrak m}x)=\psi_0(t^{-1}x)$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=173#L170)

### L177 Modulus.isPrimitive_primAddChar

For $r\ne0$, its integral lift $x$ lies outside the kernel of reduction, so $t^{-1}x$ is nonintegral. Character self-duality gives an integral $u$ with $\psi_0(t^{-1}xu)\ne1$. This equals $\psi_{\mathfrak m}(r\operatorname{red}(u))$. Hence the character of multiplication by every nonzero $r$ is nontrivial. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=177#L175)

### L182 Modulus.name_char_eq_translate_projOn

For an integral finite vector $u$, use the residue function $\Psi(r)=\psi_{\mathfrak m}(r\cdot\operatorname{red}u)$. By L172 its lift is the box indicator times $x\mapsto\psi_0(b\cdot x)$, where $b=e_St^{-1}u$. As $S$ and $\bar S$ are disjoint, the finite Schrödinger operator at $\bar b$ modulates the integral-box indicator by exactly that character.

Use the action on the full datum of a single Schrödinger translate of the box indicator to get

$$
\operatorname{name}_S(\operatorname{lift}\Psi)f
=\varrho(\operatorname{finVec}\bar b)P^S f.
$$

[Translation on the conjugate support acts by the character](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l207-isschwartzbruhatschrodingeract_star) · [A single Schrödinger translation acts by a Heisenberg operator after projection](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l85-spacename_schrodingeract_boxindicator) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=187#L179)
