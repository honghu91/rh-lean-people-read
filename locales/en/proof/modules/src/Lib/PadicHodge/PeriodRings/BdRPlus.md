# The kernel and discrete valuation of Fontaine's period rings

### L19 injective_Amax_BPlus

By Amax.p_mem_nonZeroDivisors, multiplication by $p$ is injective on $A_{\max}$, so every power of it is a non-zero-divisor. Apply IsLocalization.injective to the multiplicative set of these powers to obtain injectivity of $A_{\max}\to B^+$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=20#L19)

### L22 BPlus.exists_p_pow_mul_eq_amax

By IsLocalization.Away.surj, write $y\in B^+=A_{\max}[1/p]$ as $b/p^m$. Multiply by the denominator and use commutativity and preservation of natural numbers by the structure map to obtain $p^my=b$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=23#L22)

### L25 tau_dvd_xi_sub_p

For every $j$, Frobenius fixes $p$, and theta_iterate_frobEnd_xi gives $\theta(\varphi^{j+1}\xi)=p$. Thus $\theta(\varphi^{j+1}(\xi-p))=0$. Apply tau_dvd_of_theta_frobEnd to get the divisibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=26#L25)

### L30 amaxImage.p_pow_mul_mem_of_dvd_mu

By $\mu=\xi\tau$, tau_dvd_xi_sub_p, and the hypothesis that the chosen divisor divides the product, choose $t$ with $\xi(\xi-p)=et$. Put $g=X(X-1)$ with $X=\xi/p$ in $A_{\max}$. Then $p^2g=et$. Choose $c\in A_{\max}$ mapping to $e^ny$, and clear the denominator of $p^{2n}y$ to write $p^m p^{2n}y=b$ with $b\in A_{\max}$. In $B^+$ this gives $g^nb=p^m t^nc$. By injective_Amax_BPlus the identity also holds in $A_{\max}$. Since $g^n$ is the value of the monic polynomial $(T(T-1))^n$ at $X$, Amax.p_pow_dvd_of_monic_mul yields $p^m\mid b$. Write $b=p^mb'$ and cancel the unit $p^m$ in $B^+$ to see that $p^{2n}y$ is the image of $b'$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=37#L30)

### L41 BPlus.exists_Ainf_approx

Write $p^m y=b$ with $b\in A_{\max}$. Apply Amax.exists_algebraMap_eq_p_pow_mul_sub to find $d,c,w$ with $p^d b=c+p^{d+m+k+2n}w$ and $c\in A_{\inf}$. Applying Amax.exists_p_pow_mul_eq_add first with $\tau\mid\xi-p$ and then with $\xi\mid\xi-p\cdot0$ gives $p^n w=a+\tau^nz$ and $p^n z=e+\xi^nx$ with $a,e\in A_{\inf}$ and $x,z\in A_{\max}$. Substitution gives $p^{2n}w=p^na+\tau^ne+\mu^nx$. Substitute in $p^db$ and map into $B^+$. The witnesses are the exponent $d+m$, the constant term $c+p^{d+m+k}(p^na+\tau^ne)$, and the image of $x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=47#L41)

### L49 BPlus.iterate_frobEnd_algebraMap

Induct on $j$. The zeroth iterate is the identity. In the successor step, Frobenius commutes with $A_{\inf}\to B^+$, so the extra Frobenius can be applied in $A_{\inf}$ before using the induction hypothesis. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=50#L49)

### L54 BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero

Apply BPlus.exists_Ainf_approx with $k=0,n=1$ to write $p^m y=a+p^m\mu z$. Every $\theta\varphi^{s(j)}$ kills $\mu$ by theta_iterate_frobEnd_mu, so the hypothesis gives $\nu\mid\mu$. Apply $\theta_{B^+}\varphi^{s(j)}$ to the approximation. The left side vanishes by hypothesis on $y$, and the error vanishes as well. Compatibility of Frobenius and $\theta$ with the structure maps gives $\theta(\varphi^{s(j)}a)=0$. The hypothesis now yields $\nu\mid a$, so the image of $\nu$ divides the right side and hence $p^my$. Cancel the unit $p^m$ in $B^+$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=58#L54)

### L62 thetaBPlus_eq_zero_iff

In BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero take $s(j)=0$ and $\nu=\xi$. Its hypothesis in $A_{\inf}$ is the forward implication of theta_eq_zero_iff_xi_dvd. Conversely, when $y$ is a multiple of $\xi$, $\theta_{B^+}(\xi)=\theta(\xi)=0$ and multiplicativity give $\theta_{B^+}(y)=0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=63#L62)

### L66 BPlus.eq_zero_of_forall_pow_dvd

Suppose $y\ne0$. Clear denominators to obtain $p^m y=b\in A_{\max}$ with $b\ne0$. Since $A_{\max}$ is $p$-adically separated, there is a power of $p$ that fails to divide $b$. By exists_eq_pow_mul_of_not_forall_dvd write $b=p^kc$ with $p\nmid c$. In $B^+$, $c$ and $y$ differ by a unit that is a power of $p$, and $\xi-pa=p(X-a)$. The given divisibility therefore yields $c=(X-a)^nw$ with $w\in B^+$ for each $n$. Clear the denominator of $w$ to write $p^\ell w=d\in A_{\max}$. Injectivity then gives $(X-a)^nd=p^\ell c$ in $A_{\max}$. Since $(T-a)^n$ is monic, Amax.p_pow_dvd_of_monic_mul gives $d=p^\ell d'$. Cancel $p^\ell$ in $B^+$ and use injectivity again to obtain $(X-a)^n\mid c$ in $A_{\max}$.

By Amax.exists_reduction_mod_p the reduction map modulo $p$, denoted $F$, has target $(A_{\inf}/(p,\xi))[T]$, sends $X-a$ to $T-\bar a$, and satisfies $F(c)\ne0$. Thus every $(T-\bar a)^n$ divides $F(c)$. Taking $n$ to be one more than the multiplicity of $\bar a$ as a root of $F(c)$ contradicts pow_rootMultiplicity_not_dvd. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=75#L66)

### L77 Typeclass instance L77

If $a,a'\in A_{\inf}$ have equal images in $A_{\max}$, the image of $a-a'$ is divisible by every $p^n$. By Amax.mem_span_pow_of_p_pow_dvd we have $a-a'\in(p,\xi)^n$ for all $n$. Use the $(p,\xi)$-adic separatedness of $A_{\inf}$ to obtain $a=a'$. Composing with the injection $A_{\max}\to B^+$ gives an injective structure map, so FaithfulSMul.of_injective supplies a faithful scalar action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=79#L77)

### L81 BPlus.mu_ne_zero

The zeroth Witt coefficient of $\mu$ is nonzero by constantCoeff_mu_ne_zero, so $\mu\ne0$ in $A_{\inf}$. Injectivity of the structure map $A_{\inf}\to B^+$ preserves this nonvanishing. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L81)

### L85 thetaEquiv

The lemma thetaBPlus_eq_zero_iff identifies $\ker\theta_{B^+}$ with the principal ideal $(\xi)$. Use equality of the ideals to identify the two quotient rings. The algebra isomorphism theorem and surjectivity of $\theta_{B^+}$ then give $B^+/(\xi)\simeq_{\mathbb Q_p}\mathbb C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=86#L85)

### L90 thetaBdR

The first projection AdicCompletion.evalOneₐ of the $\xi$-adic completion maps $B_{\mathrm{dR}}^+$ into $B^+/(\xi)$. Through the structure map from $B^+$ it preserves $\mathbb Q_p$ scalars, so it is a $\mathbb Q_p$-algebra map. Composing it with thetaEquiv defines $\theta_{\mathrm{dR}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L90)

### L94 thetaBdR_algebraMap_BPlus

For $y\in B^+$ the first projection sends its image in the completion to its residue class in $B^+/(\xi)$. By definition thetaEquiv sends this class to $\theta_{B^+}(y)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L94)

### L96 thetaBdR_ainf

Use thetaBdR_algebraMap_BPlus to evaluate the image of $a$ in the completion as $\theta_{B^+}(a)$. By thetaBPlus_ainf this is the image of $\theta(a)$ in $\mathbb C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L96)

### L100 BdRPlus.xi_pow_dvd_iff

Apply pow_dvd_iff to the completion at the principal ideal $(\xi)$. An element coming from $B^+$ is divisible by $\xi^n$ in the completion exactly when it is divisible by $\xi^n$ in $B^+$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=101#L100)

### L105 BdRPlus.exists_xi_pow_dvd_sub

Apply exists_approx to the $(\xi)$-adic completion. Represent the residue of $x$ at level $n$ by $y$ in $B^+$. Then $x-y$ is divisible by $\xi^n$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=106#L105)

### L110 BdRPlus.exists_Ainf_approx

Choose $z\in B^+$ so that $x-z$ is divisible by $\xi^n$. By BPlus.exists_Ainf_approx choose $m,a,v$ satisfying $p^m z=a+p^m\mu^nv$. In the completion this gives $p^m x-a=p^m(x-z)+p^m\mu^nv$. The first term is divisible by $\xi^n$ by choice of $z$, and the second by $\mu=\xi\tau$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=114#L110)

### L117 thetaBdR_eq_zero_iff

Choose $y\in B^+$ with $x-y=\xi c$. By $\theta_{\mathrm{dR}}(\xi)=0$ and thetaBdR_algebraMap_BPlus, $\theta_{\mathrm{dR}}(x)=\theta_{B^+}(y)$. Also, in the completion $\xi\mid x$ is equivalent to $\xi\mid y$. Transfer the latter condition to $B^+$ by BdRPlus.xi_pow_dvd_iff with $n=1$, then apply thetaBPlus_eq_zero_iff. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=119#L117)

### L121 BdRPlus.isUnit_iff

A unit maps to a unit and hence to a nonzero element of $\mathbb C_p$. Conversely, if $\theta_{\mathrm{dR}}(x)\ne0$, use thetaBPlus_surjective to take $b\in B^+$ with $\theta_{B^+}(b)=\theta_{\mathrm{dR}}(x)^{-1}$. Then $xb-1$ lies in the kernel of $\theta_{\mathrm{dR}}$ and is divisible by $\xi$ by thetaBdR_eq_zero_iff. Completeness for $(\xi)$ and isUnit_of_dvd_sub give that $xb$ is a unit, so its factor $x$ is a unit too. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=123#L121)

### L125 BdRPlus.exists_associated_xi_pow

If every $\xi^n$ divides $x$, separatedness of the completion yields $x=0$. For nonzero $x$, apply exists_eq_pow_mul_of_not_forall_dvd to write $x=\xi^n u$ with $\xi\nmid u$. By thetaBdR_eq_zero_iff and BdRPlus.isUnit_iff, $u$ is a unit. Thus $x$ and $\xi^n$ are associates. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=127#L125)

### L129 Typeclass instance L129

If $y\in B^+$ has zero image in $B_{\mathrm{dR}}^+$, every $\xi^n$ divides the image. Pull this divisibility back by BdRPlus.xi_pow_dvd_iff and apply BPlus.eq_zero_of_forall_pow_dvd with $a=0$ to get $y=0$. The $R$-algebra map is therefore injective. Compose with the injection $R\to B^+$ given by the faithful $R$-action and apply FaithfulSMul.of_injective. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=130#L129)

### L133 BdRPlus.prime_xi

The element $\xi$ is nonzero in $A_{\inf}$ and remains nonzero in $B_{\mathrm{dR}}^+$ by faithfulness. It maps to zero under $\theta_{\mathrm{dR}}$, so it is a nonunit. If $\xi\mid xy$, thetaBdR_eq_zero_iff gives $\theta_{\mathrm{dR}}(x)\theta_{\mathrm{dR}}(y)=0$. The target field has no zero divisors, so at least one image vanishes. The same equivalence gives $\xi\mid x$ or $\xi\mid y$, completing the three conditions for primality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L133)

### L135 Typeclass instance L135

By prime_xi, $\xi\ne0$, so the ring is nontrivial. If $x,y\ne0$, exists_associated_xi_pow makes them associates of $\xi^m,\xi^n$, respectively, and their product is associated to $\xi^{m+n}$. Since $A_{\inf}$ is a domain and $\xi\ne0$, the power is nonzero in $A_{\inf}$. Its image in $B_{\mathrm{dR}}^+$ is nonzero by injectivity, hence so is its associate $xy$. Apply NoZeroDivisors.to_isDomain. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=137#L135)

### L139 Typeclass instance L139

By prime_xi, $\xi$ is irreducible. By exists_associated_xi_pow, every nonzero element is associated to a nonnegative power of it. Apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=140#L139)

### L142 Typeclass instance L142

The scalar action of $B^+$ on the domain $B_{\mathrm{dR}}^+$ is faithful, so the structure map is injective. Transfer the domain property to $B^+$ via IsDomain.of_faithfulSMul. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L142)

### L144 Typeclass instance L144

The map $A_{\max}\to B^+$ is an injective ring homomorphism and $B^+$ is a domain. Apply Function.Injective.isDomain to transfer the domain property to $A_{\max}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L144)

### L146 Typeclass instance L146

The unital homomorphism $\theta_{A_{\max}}$ takes values in the ring of integers of $\mathbb C_p$, which has characteristic zero. Transfer characteristic zero to $A_{\max}$ using RingHom.charZero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L146)

### L148 Typeclass instance L148

We have $B_{\mathrm{cris}}=B^+[1/\mu]$. The ring $B^+$ is a domain and BPlus.mu_ne_zero gives $\mu\ne0$. Apply the lemma that localization of a domain at powers of a nonzero element is a domain. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L148)

### L151 injective_BPlus_Bcris

Since $\mu$ is nonzero in the domain $B^+$, every $\mu^n$ is a non-zero-divisor. Apply IsLocalization.injective to the multiplicative set of these powers. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=152#L151)

### L154 Amax.nonempty_adicBasis

Present the maximal ideal $I=(p)$ as $(0,p)$ and use $0,p$ as the ordered generators in Lift.exists_adicBasis, starting with the empty vector set. The first regularity condition is $0=0$. If $p$ times $a$ is zero, Amax.p_mem_nonZeroDivisors gives $a=0$, which is a multiple of $0$. The second condition follows. Use the $I$-adic completeness of $\Lambda$ to obtain the topological basis. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=156#L154)
