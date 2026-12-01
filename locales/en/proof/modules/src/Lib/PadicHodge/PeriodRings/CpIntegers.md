# Tilting, Fontaine's map, and the integers of the p-adic complex field

### L20 tiltMap

The map $f$ preserves the integer $p$, so it induces $R/p\to R'/p$. This map commutes with taking $p$th powers and therefore acts componentwise on the two inverse limits along Frobenius. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L20)

### L22 coeff_tiltMap

The $n$th component is $y\bmod p$. By the definition of tiltMap, it maps to $f(y)\bmod p$, the $n$th component of $\mathrm{tiltMap}(f)(x)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=23#L22)

### L25 tiltMap_id

The identity homomorphism induces the identity on $R/p$. Applying it to every component leaves $x$ equal to its original value. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L25)

### L27 tiltMap_comp

Compare the maps component by component by Perfection.ext. If the $n$th component is represented by $y\in R$, both composites give the component represented by $g(f(y))$ in $R''/p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=29#L27)

### L33 witt_hom_ext

For any Witt vector $w$ and index $n$, its first $n+1$ coefficients give the finite approximation $\sum_{i=0}^n p^i[F^{-i}(w_i)]$, where $F$ is Frobenius on the base ring and brackets denote Teichmüller lifts. The Witt-vector expansion theorem gives an error divisible by $p^{n+1}$. The homomorphisms agree on each Teichmüller term and preserve $p$, so the difference of their values on $w$ is divisible by every $p^n$. The target is $p$-adically separated, so the difference vanishes. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=36#L33)

### L40 untilt_tiltMap

Put $x_n=F^{-n}(x)$, where $F$ is the automorphism taking $p$th powers on the tilt. Then $x_n^\sharp$ lifts the $n$th component of $x$ and $(x_n^\sharp)^{p^n}=x^\sharp$. By coeff_tiltMap, $f(x_n^\sharp)$ lifts the $n$th component of the image under the tilt map, and its $p^n$th power is $f(x^\sharp)$. These lifts meet the characterization teichmuller_spec, so the untilt of the image is $f(x^\sharp)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=41#L40)

### L43 fontaineTheta_map_tiltMap

View the two sides as ring homomorphisms from the Witt ring of the tilt to $R'$. The Witt map preserves Teichmüller representatives and Fontaine's map $\theta$ takes such a representative to its untilt. Since untilting commutes with maps of tilts, the two homomorphisms agree on every representative. Extensionality for Witt homomorphisms gives the equality. [Naturality of untilting](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l40-untilt_tiltmap) · [Extensionality for Witt homomorphisms](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l33-witt_hom_ext) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=45#L43)

### L49 untilt_dvd_iff

Let $R$ be a $p$-adically complete integrally closed domain in which $p$ is a nonunit. The multiplicative perfection isomorphism identifies tilt elements $x,y$ with sequences in $R$ satisfying $x_{n+1}^p=x_n$ and $y_{n+1}^p=y_n$. Untilting takes the zeroth component. If $x_0\mid y_0$, then $x_n^{p^n}\mid y_n^{p^n}$. If every $x_n$ is nonzero, then $(y_n/x_n)^{p^n}$ is in $R$, so $y_n/x_n$ is integral over $R$. Integral closedness gives $y_n=x_n e_n$ with $e_n\in R$. Comparing adjacent powers and cancelling $x_n$ gives $e_{n+1}^p=e_n$, so $(e_n)$ is the required quotient in the tilt. If some $x_n$ is zero, compatibility of powers and the domain property make all $x_n$ zero, then all $y_n$ zero as well. Take $1$ as the quotient. The converse follows from multiplicativity of untilting. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=56#L49)

### L58 untilt_surjective_of_isAIC

Start with any $r\in R$ and successively choose a $p$th root. Absolute integral closedness supplies a choice at each step. Reduction modulo $p$ gives a compatible sequence in the tilt. Under the isomorphism with multiplicative perfection, its untilt is the zeroth term $r$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=60#L58)

### L62 fontaineTheta_surjective_of_isAIC

For any $r\in R$, surjectivity of untilting gives an $x$ with $x^\sharp=r$. Fontaine's map sends its Teichmüller representative $[x]$ to $x^\sharp$, so the map is surjective. [Surjectivity of untilting for absolutely integrally closed rings](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l58-untilt_surjective_of_isaic) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=63#L62)

### L68 The tilt of a complete valuation ring is a domain

Since $p$ is a nonunit in $R$, the quotient $R/p$ is nonzero. The ring homomorphism to the zeroth component then shows the tilt is nonzero. Apply untilt_dvd_iff to $0\mid x$. Since $0^\sharp=0$, we have $x^\sharp=0$ exactly when $x=0$. If $xy=0$, untilting gives $x^\sharp y^\sharp=0$. At least one factor vanishes in the domain $R$, so the tilt has no zero divisors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=69#L68)

### L71 Valuation-ring structure on the tilt

In the valuation ring $R$, divisibility compares $x^\sharp$ and $y^\sharp$. By untilt_dvd_iff this comparability passes to the tilt. Total divisibility makes it a valuation ring. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L71)

### L74 Gp

Define $G_p$ as the group of algebra automorphisms of $\overline{\mathbb Q}_p$ over $\mathbb Q_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L74)

### L77 OC

Take the type of elements of the valuation subring of $\mathbb C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L77)

### L80 intQpBar

Take the valuation subring for the given valuation on $\overline{\mathbb Q}_p$. It consists of elements whose valuation is at most $1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L80)

### L82 mem_OC

Membership in the integer ring means that the valuation is at most $1$. By the norm formula for the valuation this is $\|x\|\le1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L82)

### L84 valuation_intQpBar_le_iff

The original valuation and the valuation recovered from its valuation subring are equivalent. They therefore give the same comparison of elements. The comparison for the original valuation is the norm comparison here. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=85#L84)

### L87 valuation_intQpBar_lt_one_iff

Apply valuation_intQpBar_le_iff to $1$ and $z$. Negate both order comparisons and use totality of the order to obtain the equivalence with strict inequalities. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=88#L87)

### L90 Galois isometries of the algebraic closure

The spectral norm is invariant under algebra automorphisms. The action of every $g$ is additive and preserves the norm, hence preserves the distance. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=91#L90)

### L93 Uniform continuity of each algebraic Galois automorphism

For fixed $g$ the action is an isometry and hence uniformly continuous. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=94#L93)

### L96 Galois isometries on the completion

The action is isometric on the dense subfield $\overline{\mathbb Q}_p$. Its extension to the completion remains isometric by the theorem on completing an isometry. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L96)

### L98 smul_coe_Cp

By the definition of the action on the completion, acting on an original element before embedding gives the same result as embedding it and acting in $\mathbb C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L98)

### L101 Joint continuity of the Galois action

Every $g$ acts on $\mathbb C_p$ by a $1$-Lipschitz map. The orbit of each point in the dense subfield $\overline{\mathbb Q}_p$ is locally constant as a function of the Galois element, and hence continuous after embedding in the completion. At $(g_0,x_0)$ choose an algebraic $y$ close to $x_0$. For nearby $(g,x)$, isometry and the triangle inequality give $d(gx,g_0x_0)\le d(x,y)+d(gy,g_0y)+d(y,x_0)$. First make the approximation error small. Then take $x$ close enough to $x_0$ and $g$ close enough to $g_0$ to make the sum arbitrarily small. This proves joint continuity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=103#L101)

### L105 completionAction

For each $g$, extend its ring homomorphism on $\overline{\mathbb Q}_p$ continuously by mapRingHom. The extension is the action already defined on the completion. It preserves $1$ and multiplication as a ring homomorphism, so the action is by semiring homomorphisms. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=107#L105)

### L109 norm_smul_Cp

Apply isometry to $x$ and $0$. The action fixes $0$, so it preserves distance to $0$ and hence the norm. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L109)

### L111 Uniform continuity of multiplication by an integer scalar

For $a\in\mathbb Z_p$, the action is scalar multiplication by its underlying $p$-adic number $a$. Scalar multiplication by a fixed such number is uniformly continuous. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L111)

### L115 OC.dvd_iff_norm_le

In a valuation ring, $x\mid y$ exactly when the valuation of $y$ is at most that of $x$. The norm formula writes this comparison as $\|y\|\le\|x\|$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=116#L115)

### L118 Galois action on the integer subring

The Galois action preserves the norm, so it preserves the integer subring defined by $\|x\|\le1$. Restrict the action by semiring homomorphisms on $\mathbb C_p$ to this invariant subring. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=119#L118)

### L121 OC.coe_smul

The action on the integer subring applies the action to the underlying element and records that the resulting element still belongs to the subring. Taking the underlying element gives $g\cdot x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L121)

### L125 cyclotomicGp

Use the existing cyclotomic character cycChar for the action of $G_p$ on $\overline{\mathbb Q}_p$. Its values record the action on roots of unity of $p$-power order. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L125)

### L127 The prime is a nonunit

A unit divides $1$. Since $\|p\|<1=\|1\|$, the divisibility criterion OC.dvd_iff_norm_le says that $p$ does not divide $1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L127)

### L129 OC.exists_dvd_pow

If $s$ is a nonunit, the divisibility criterion and $\|s\|\le1$ imply $\|s\|<1$. Since $t\ne0$, we have $\|t\|>0$. Choose $n$ large enough that $\|s\|^n<\|t\|$. The divisibility criterion then gives $t\mid s^n$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=130#L129)

### L132 Recovering the field by inverting the prime

The element $p$ is nonzero in $\mathbb C_p$, so all its powers are units there. For any $z\in\mathbb C_p$, use $p>1$ to choose $n$ with $\|z\|<p^n$. Since $\|p\|=p^{-1}$, the element $zp^n$ has norm at most $1$ and belongs to $O_C$, giving a fraction representation. If two integers have the same image in the target, the inclusion is injective and they already agree. Take multiplier $1$ in the localization's equality criterion. These are the localization conditions for inverting one element. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=133#L132)

### L135 p-adic completeness of the integers

For every $n$, by OC.dvd_iff_norm_le the ideal $(p)^n=(p^n)$ is the closed ball centred at $0$ of radius $\|p\|^n$. Since $0<\|p\|<1$, these balls form a neighbourhood basis at zero, so the valuation topology equals the $p$-adic topology. The integer ring is closed in the complete field $\mathbb C_p$, hence complete. The identification of topologies gives $p$-adic completeness. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=139#L135)

### L141 Absolute integral closedness of the integers

The field $\mathbb C_p$ is algebraically closed and its valuation subring is integrally closed in it. A monic polynomial of positive degree has a root in $\mathbb C_p$. The root is integral over $O_C$ and therefore belongs to $O_C$. This is the criterion IsAIC.of_isIntegrallyClosedIn. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L141)
