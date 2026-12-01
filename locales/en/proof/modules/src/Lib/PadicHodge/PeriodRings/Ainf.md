# Tilting, Witt vectors, and Fontaine's map

### L16 mk_complex_eq_mk_padicAlgCl

The cardinality of $\mathbb C$ is the continuum. Since $\overline{\mathbb Q}_p$ is a nonzero $\mathbb Q_p$-vector space, continuum_le_cardinal_of_module gives the continuum as a lower bound. The cardinality of the algebraic extension is at most $\max(|\mathbb Q_p|,\aleph_0)$. Since $\mathbb Q_p$ is constructed from a quotient of rational sequences, its cardinality is at most $|\mathbb Q^{\mathbb N}|$, the continuum. The bounds give equality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=18#L16)

### L24 FrobGal

FrobGal is the direct product of the multiplicative form of $(\mathbb N,+)$ with $G_p$. On a period ring equipped with Frobenius, $(n,g)$ acts by $g$ followed by $\varphi^n$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L24)

### L28 OFlat

OFlat is the inverse limit PreTilt of $\mathcal O_C/p$ along the $p$-th power map. Its commutative ring, characteristic $p$, perfectness, domain, and valuation-ring structures come from the corresponding instances for PreTilt. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=29#L28)

### L32 Ainf

The ring $A_{\inf}$ consists of $p$-typical Witt vectors over $\mathcal O^\flat$, namely WittVector $p$ OFlat. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L32)

### L35 CFlat

Let $C^\flat$ be the fraction field of the domain $\mathcal O^\flat$. The existing FractionRing instances supply the field, algebra over $\mathcal O^\flat$, fraction field, faithful scalar action, and characteristic $p$ structures. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=36#L35)

### L39 WittCFlat

WittCFlat is the ring of $p$-typical Witt vectors over $C^\flat$. The WittVector instances make it a commutative domain. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L39)

### L43 theta

Define theta to be the Fontaine homomorphism fontaineTheta from $A_{\inf}$ to the ring of integers $\mathcal O_C$ of $\mathbb C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L43)

### L45 theta_teichmuller

Apply fontaineTheta_teichmuller to $x\in\mathcal O^\flat$ to get $\theta([x])=x^\sharp$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=46#L45)

### L48 Typeclass instance L48

In the multiplicative notation for the additive monoid $G$, the $p$-th power is multiplication by $p$. Since $p>0$, the scalar in $\mathbb Q_{\ge0}$ is nonzero, and multiplication by $p$ is bijective with inverse multiplication by $1/p$. This gives the PerfectRing instance. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=49#L48)

### L53 exists_tilt_lift_of_character

For rational $s$, take its positive denominator $d$. Then $ds$ is an integer and $a(1)=1$, so $a(s)^d=1$. Hence $a(s)$ is a root of unity of norm $1$, and $a$ takes values in $\mathcal O_C$. Division by powers of $p$ in $\mathbb Q$ gives compatible roots. The maps liftMonoidHom and reduction give a multiplicative homomorphism $\chi$ to $\mathcal O^\flat$ whose coordinate $n$ is the image of $a(s/p^n)$ modulo $p$. By teichmuller₀_mapMonoidHom_idealQuotientMk, the untilt of this compatible sequence is $a(s)$, since the chosen lifts all have $p^n$-th power $a(s)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=56#L53)

### L60 epsPow

Both $\mathbb C$ and $\overline{\mathbb Q}_p$ are algebraically closed fields of characteristic zero and cardinality the continuum. Use IsAlgClosed.ringEquiv_of_equiv_of_charZero to choose a ring isomorphism. Transport $s\mapsto\exp(2\pi\mathrm{i}s)$ through the isomorphism and $\overline{\mathbb Q}_p\hookrightarrow\mathbb C_p$ into $\mathbb C_p$. The exponential addition formula gives a multiplicative homomorphism, with value one at $s=1$. Apply exists_tilt_lift_of_character and choose the resulting lift as epsPow. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=63#L60)

### L67 isPrimitiveRoot_untilt_epsPow

By the defining property of epsPow, $(\mathrm{epsPow}(s))^\sharp$ is the image of $\exp(2\pi\mathrm{i}s)$ under the chosen field isomorphism and inclusion. By isPrimitiveRoot_exp_rat the complex root has order the reduced denominator. Both maps are injective, so map_of_injective preserves the order. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=69#L67)

### L73 epsRoot

Define epsRoot as $\mathrm{epsPow}(1/p)$. Its untilt is a primitive $p$-th root of unity by isPrimitiveRoot_untilt_epsPow. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L73)

### L77 epsTilt

Define epsTilt as $\mathrm{epsRoot}^p$, the compatible sequence of roots given by $\mathrm{epsPow}(1)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L77)

### L79 epsPow_one

Since $p$ is a nonzero natural number, multiplying $1/p$ by $p$ gives $1$. Express this as a $p$-th power in multiplicative notation for the rationals and use multiplicativity of epsPow to obtain $\mathrm{epsPow}(1)=\mathrm{epsRoot}^p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=80#L79)

### L83 untilt_epsTilt

By epsPow_one, epsTilt is $\mathrm{epsPow}(1)$. Its untilt is a primitive root of order one, so it is $1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=84#L83)

### L87 tau

Define $\tau$ as the Teichmüller lift of $\mathrm{epsRoot}$ minus $1$, namely $[\varepsilon^{1/p}]-1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L87)

### L90 mu

Define $\mu$ as the Teichmüller lift of $\mathrm{epsTilt}$ minus $1$, namely $[\varepsilon]-1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L90)

### L93 xi

Define $\xi$ as $\sum_{i=0}^{p-1}[\varepsilon^{1/p}]^i$, summed in $A_{\inf}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L93)

### L96 xi_mul_tau

Set $v=[\varepsilon^{1/p}]$. By geom_sum_mul, $\bigl(\sum_{i=0}^{p-1}v^i\bigr)(v-1)=v^p-1$. The Teichmüller lift preserves powers, so the right side is $[\varepsilon]-1=\mu$ and the left side is $\xi\tau$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L96)

### L100 OFlat.isAIC

Use subscripts for coordinates of $\mathcal O^\flat$ in $\mathcal O_C/p$ and for coefficientwise reduction. First prove an auxiliary result. Given a coordinate $n$, an element $w\in\mathcal O^\flat$, a fallback $b$, and any monic polynomial $g$ of degree $d$ over the ring modulo $p$, there is $a\in\mathcal O^\flat$ with
$g(w_n)\mid ((w-a)_n)^d$，
and we can take $a=b$ when $d=0$, while $g(a_n)=0$ when $d>0$. Induct on $d$. In degree zero, $g=1$. For the successor step, absolute integral closedness of $\mathcal O_C$ passes to the quotient. Each coordinate projection is surjective because Frobenius is surjective on the quotient. Thus write $g=(X-b'_n)q$ with $b'\in\mathcal O^\flat$ and $q$ monic of the preceding degree $d$. Apply induction to $q$ with fallback $b'$ to get $a' \in\mathcal O^\flat$. Both $b'_n$ and $a'_n$ are roots of $g$, since the latter is a root of $q$ or satisfies $a'=b'$. In the valuation ring $\mathcal O^\flat$, one of $w-b'$ and $w-a'$ divides the other. Choose $a$ from the two roots so its difference from the test element is divisible by both differences. Then $w_n-b'_n$ divides $(w-a)_n$ and $q(w_n)$ divides $((w-a)_n)^d$. Multiplying gives the desired divisibility for the successor step.

Now let $f$ be monic of degree $d>0$. Starting at $a_0=0$, apply the auxiliary result at coordinate $j$ to construct $a_{j+1}$ with $f_j((a_{j+1})_j)=0$ and $f_j((a_j)_j)\mid((a_j-a_{j+1})_j)^d$. Define $x_n=(a_{n+d+1})_n$. To verify compatibility, set $j=n+d+1$. Since $a_j$ is already a root at coordinate $j-1$, taking $p$-th powers of the divisibility at coordinate $j$ gives $((a_j-a_{j+1})_{j-1})^d=0$. Since $p^d\ge d$, descending another $d$ coordinates yields $(a_j-a_{j+1})_n=0$, so $x_{n+1}^p=(a_{j+1})_n=(a_j)_n=x_n$. Finally $a_{n+d+1}$ is a root of $f_{n+d}$ at coordinate $n+d$. Descending to $n$ gives $f_n(x_n)=0$. All coordinates vanish, so $f(x)=0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=115#L100)

### L122 frobEnd

Let $\varphi$ be the ring endomorphism given by $(1,1_{G_p})$ under the FrobGal action. Use MulSemiringAction.toRingHom to obtain frobEnd. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L122)

### L125 Typeclass instance L125

Use $\mathbb Z_p\simeq W(\mathbb F_p)$ and then the Witt-vector map induced by the canonical ring homomorphism from $\mathbb F_p=\mathbb Z/p$ to $R$. The composite gives the $\mathbb Z_p$-algebra structure. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=126#L125)

### L129 Typeclass instance L129

Apply WittVector.map to the structure map $A\to S$ to get a unital ring homomorphism $W(A)\to W(S)$. Use RingHom.toAlgebra for the algebra structure. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=130#L129)

### L133 actOFlat

Let $(n,g)$ act on $\mathcal O^\flat$ by the map induced by $g$ on the tilt followed by $n$ iterates of Frobenius. Tilting respects composition, ring homomorphisms commute with the $p$-th power map, and the $n+n'$-fold Frobenius is the composite of the two iterates. Together with the identity action of both factors, these give the identity and composition laws for actionOfHoms. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=136#L133)

### L138 Typeclass instance L138

Restrict the FrobGal ring action along the monoid embedding $g\mapsto(0,g)$ to $G_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=139#L138)

### L141 FrobGal.smulCommClass_gal

For any $g\in G_p$, apply the scalar commutation law for FrobGal to $(0,g)$. This gives commutation with $N$ scalars on restriction, via SMul.comp.smulCommClass. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=142#L141)

### L144 FrobGal.smul_def

In the direct product, $(n,g)=(1,1_{G_p})^n(0,g)$. By smul_iterate_apply and the action law, the first factor acts by $n$ iterations of frobEnd, and the second acts by $g$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=145#L144)

### L147 smul_frobEnd

In the direct product $(0,g)$ and $(1,1_{G_p})$ commute. Combining the actions as actions of the corresponding products gives $g\varphi(x)=\varphi(gx)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L147)

### L151 OFlat.untiltRoot

Perfectness makes Frobenius invertible. Apply inverse Frobenius $n$ times to $x$, taking the unique $p^n$-th root, and then untilt to get an element of $\mathcal O_C$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L151)

### L153 OFlat.mk_untiltRoot

Inverse Frobenius shifts the compatible sequence by one coordinate. The reduction of the untilt modulo $p$ is coordinate zero. After $n$ shifts, it is coordinate $n$ of $x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L153)

### L157 wittVector_map_algebraMap

Composing $f$ with $\mathbb F_p\to R$ gives the standard map $\mathbb F_p\to S$ by ext_zmod. Apply functoriality of WittVector.map and precompose with $\mathbb Z_p\simeq W(\mathbb F_p)$ to obtain compatibility of the $\mathbb Z_p$-algebra maps. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=158#L157)

### L160 Typeclass instance L160

Each $m$ acts on $W(R)$ by WittVector.map on the ring map given by $m$ on $R$. By wittVector_map_algebraMap this preserves the $\mathbb Z_p$ structure map, hence is a $\mathbb Z_p$-algebra homomorphism and preserves $\mathbb Z_p$-scalar multiplication. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=161#L160)

### L163 Typeclass instance L163

Write the scalar action of $a\in\mathbb Z_p$ on $S$ as multiplication by the image of the scalar in $A_{\inf}$. The $M$-action on $S$ is compatible with the $A_{\inf}$-action. In $A_{\inf}$ it commutes with $\mathbb Z_p$ scalars and so fixes the image of the scalar. This gives the commutation law on $S$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=165#L163)

### L167 Typeclass instance L167

The map $W(R)\to W(S)$ preserves the $\mathbb Z_p$ structure map by wittVector_map_algebraMap. Thus it is a $\mathbb Z_p$-algebra homomorphism, and IsScalarTower.of_algHom gives the scalar tower. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=168#L167)

### L170 OFlat.frobEnd_apply

The operator frobEnd uses the action of $(1,1_{G_p})$ in FrobGal. By actOFlat the Galois identity fixes $x$ and the single Frobenius iterate gives $x^p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L170)

### L174 Typeclass instance L174

In the distributivity identity for the FrobGal action with $S$ scalars, take the element $(0,g)$ from the second factor. This is the distributivity law for the restricted $G_p$-action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=175#L174)

### L177 frobEnd_algebraMap

The algebra structure map is compatible with the FrobGal action. Apply smul_algebraMap_eq_algebraMap_smul to $(1,1_{G_p})$, the element defining frobEnd. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=178#L177)

### L180 Typeclass instance L180

By IsFractionRing.mulSemiringAction, extend the $G$-action on $\mathcal O^\flat$ to the fraction field. Each group element acts invertibly and preserves nonzero denominators, sending $a/b$ to $g(a)/g(b)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L180)

### L182 Derived instance L182

The $\mathbb Z_p$-algebra structure on $W(C^\flat)$ comes from $\mathbb Z_p\simeq W(\mathbb F_p)$ and the Witt-vector map for $\mathbb F_p\to C^\flat$. The map $O^\flat\to C^\flat$ induces the algebra structure over $A_{\inf}=W(O^\flat)$. Since the Witt functor preserves composition, the two $\mathbb Z_p$ maps to $W(C^\flat)$ agree, giving the scalar tower. Lift the $G$-action on $C^\flat$ coefficientwise to Witt vectors. Functoriality supplies the ring maps and action laws. Each coefficient ring endomorphism fixes the image of $\mathbb F_p$, so the lifted map fixes the image of $\mathbb Z_p$ and commutes with $\mathbb Z_p$-scalar multiplication. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=183#L182)

### L185 Typeclass instance L185

The structure map $A_{\inf}\to W(C^\flat)$ is induced coefficientwise by $\mathcal O^\flat\to C^\flat$. The latter commutes with the $G$-action, so the two actions commute with the embedding on every coordinate. Use smulDistribClass_of_tower for the scalar compatibility instance. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=186#L185)

### L188 Typeclass instance L188

The residue map $\mathcal O^\flat\to\kappa(\mathcal O^\flat)$ preserves the unit, the codomain is a nontrivial field, and the source has prime characteristic $p$. By CharP.of_ringHom_of_ne_zero, the codomain also has characteristic $p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L188)

### L190 Typeclass instance L190

By OFlat.isAIC, every monic polynomial of positive degree over $\mathcal O^\flat$ has a root. By IsAIC.of_isLocalization this property passes to the fraction field by localization at the non-zero-divisors. Then IsAIC.isAlgClosed gives that $C^\flat$ is algebraically closed. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L190)
