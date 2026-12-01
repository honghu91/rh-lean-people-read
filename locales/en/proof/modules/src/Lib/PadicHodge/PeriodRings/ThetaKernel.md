# The kernel of Fontaine's map, Witt-vector equations, and completeness

### L18 toWittResidue

On each Witt coordinate apply the quotient map from $\mathcal O^\flat$ to its residue field. The Witt-vector functor gives the ring homomorphism, and wittVector_map_algebraMap gives compatibility with the $\mathbb Z_p$ structure maps. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=19#L18)

### L23 Witt.p_dvd_iff

By ker_constantCoeff, the kernel of the zeroth-coordinate map is the principal ideal $(p)$. Membership in this ideal is equivalent to divisibility by $p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=24#L23)

### L27 Ainf.isUnit_iff_isUnit_constantCoeff

For the forward implication, constantCoeff is a ring homomorphism and preserves units. For the converse, mkUnit constructs a Witt unit with the specified vector as its underlying element when the zeroth coordinate is a unit. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=28#L27)

### L30 Witt.exists_map_sub_mul_map_eq

Write $\Phi(b)=W(F)b-sW(G)b$. The map is additive and commutes with multiplication by $p$. For any $x$, use surjectivity to solve $F(t)-s_0G(t)=x_0$ and take the Teichmüller lift of $t$. Then $x-\Phi([t])$ has zeroth coordinate zero and is divisible by $p$ by p_dvd_iff. The Witt ring is complete and separated for $(p)$, so mem_range_of_approx turns the successive approximations modulo $p$ into an exact solution. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=33#L30)

### L40 Witt.artin_schreier_witt

In characteristic $p$, Witt Frobenius acts coordinatewise by the $p$-th power on the base ring. Absolute integral closedness gives a root of the monic equation $T^p-s_0T-a_0=0$, so $t\mapsto t^p-s_0t$ is surjective. Apply L30 to lift to Witt vectors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=42#L40)

### L44 Witt.pow_dvd_sub_iff_coeff_eq

By mem_span_p_pow_iff_le_coeff_eq_zero, $a-c$ belongs to $(p^m)$ exactly when its first $m$ coordinates vanish. By le_coeff_eq_iff_le_sub_coeff_eq_zero, this is equivalent to agreement of the corresponding coordinates of $a,c$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=45#L44)

### L47 Witt.mem_span_pair_iff

The zeroth-coordinate map is surjective with kernel $(p)$. Therefore $(p,c)$ is the inverse image of the principal ideal $(c_0)$ in the base ring. Membership in that ideal means $c_0\mid a_0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=49#L47)

### L53 Witt.dvd_of_mem_of_constantCoeff_dvd

By L47, for each $x\in I$ write $x=cb+py$. Since $c\in I$, we have $py\in I$, and saturation gives $y\in I$. For the additive map given by multiplication by $c$, repeat the decomposition on the remainder $y$. The $p$-adic completeness and separatedness of the Witt ring allow mem_range_of_approx to produce $x=cb'$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=57#L53)

### L61 frobEnd_eq_frobenius

By frobEnd_apply, Frobenius defined by the action takes the $p$-th power in Witt coordinate $i$. Witt Frobenius has the same coordinate formula over a base ring of characteristic $p$. Coordinatewise equality proves the claim. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L61)

### L63 smul_teichmuller

The action on Witt vectors is induced by maps of the base ring. By map_teichmuller it can be applied inside the Teichmüller brackets. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L63)

### L65 frobEnd_teichmuller

By L63, the action inside the brackets sends $t$ to $t^p$. Multiplicativity of the Teichmüller lift gives $[t^p]=[t]^p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=66#L65)

### L68 untilt_frobGal_smul

The action of $(n,g)$ on the tilt applies $g$ and then takes the $p^n$-th power. The untilt is multiplicative and commutes with $g$, so the result after untilting is $(g(t^\sharp))^{p^n}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=69#L68)

### L71 theta_smul

By fontaineTheta_map_tiltMap, the Witt-vector map induced by $g$ on the tilt commutes with $\theta$. The Frobenius exponent is zero, so the action is that of $g$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=72#L71)

### L74 constantCoeff_frobEnd

The coordinate formula for frobEnd gives $a_0^p$ in coordinate zero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L74)

### L79 associated_smul_of_dvd

The hypothesis gives $a\mid ga$, and for $g^{-1}$ it gives $a\mid g^{-1}a$. Apply $g$ to the latter to obtain $ga\mid a$. By associated_of_dvd_dvd the two elements are associates. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=80#L79)

### L86 Typeclass instance L86

The $\mathbb Z_p$ structure map uses the equivalence with $W(\mathbb F_p)$ and the map induced by $\mathbb F_p\to k$. Injectivity follows from castHom_injective and preservation of injectivity by the Witt-vector functor, giving a faithful scalar action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=87#L86)

### L91 theta_eq_zero_iff_dvd_of_untilt_dvd

Let $I=\ker\theta$. This ideal is $p$-saturated because $\theta(p)=p\ne0$ and $\mathcal O_{\mathbb C_p}$ is a domain. For $x\in I$, mk_fontaineTheta identifies the reduction of $x_0^\sharp$ modulo $p$ with that of $\theta(x)$, so $p\mid x_0^\sharp$. The hypothesis and untilt_dvd_iff then give $c_0\mid x_0$. By L53, $c\mid x$. The converse uses $\theta(c)=0$ and multiplicativity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=94#L91)

### L96 Typeclass instance L96

The embedding of $\mathcal O^\flat$ into its fraction field $C^\flat$ is injective, so the induced Witt-vector map is injective. Apply faithfulSMul_iff_algebraMap_injective. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L96)

### L98 isUnit_WittCFlat_of_not_p_dvd

By L23, $a_0\ne0$, so the image of $a_0$ in $C^\flat$ is invertible. By L27 this makes the Witt vector a unit in $W(C^\flat)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=99#L98)

### L103 exists_algebraMap_eq_of_frobenius_eq

Read $\varphi(a)=a$ coordinatewise to obtain $a_i^p=a_i$ for every $a_i$. The nonzero polynomial $X^p-X$ splits over $\mathbb F_p$, so mem_range_of_isRoot shows that all its roots in the domain $k$ come from $\mathbb F_p$. Choose a preimage for each coordinate and form a vector in $W(\mathbb F_p)$. Its equivalence with $\mathbb Z_p$ gives the required $c$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=106#L103)

### L108 frobEnd_bijective

By L61, frobEnd is Witt Frobenius. The base ring $\mathcal O^\flat$ is perfect, so frobenius_bijective gives bijectivity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=109#L108)

### L111 theta_surjective

Apply fontaineTheta_surjective_of_isAIC, since the target $\mathcal O_{\mathbb C_p}$ of Fontaine's map is absolutely integrally closed. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L111)

### L113 frobEnd_tau

By L65, $\varphi([\varepsilon^{1/p}]-1)$ equals $[(\varepsilon^{1/p})^p]-1$, namely $\mu$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L113)

### L115 theta_tau_ne_zero

We have $\theta(\tau)=(\varepsilon^{1/p})^\sharp-1$. By isPrimitiveRoot_untilt_epsPow the first term is a root of unity of order $p>1$, so the difference is nonzero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=116#L115)

### L118 theta_iterate_frobEnd_mu

Iterating L65 gives $\varphi^j(\mu)=[\varepsilon^{p^j}]-1$. Since $\varepsilon^\sharp=1$ and the untilt preserves multiplication, applying $\theta$ yields zero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=119#L118)

### L121 theta_iterate_frobEnd_xi

The expression $\varphi^{j+1}(\xi)$ is a geometric sum of $p$ terms. By L118, $\theta$ sends its base to $\theta(\varphi^j([\varepsilon]))=1$. The resulting sum is $p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=122#L121)

### L124 theta_xi

Apply $\theta$ to $\xi\tau=\mu$. By L118 the product maps to zero. L115 says the second factor has nonzero image, and the target is a domain, so $\theta(\xi)=0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=125#L124)

### L127 toWittResidue_tau

By L113 and L118, $\theta(\varphi(\tau))=0$, so $\tau$ is a nonunit, using that Frobenius and Fontaine's map preserve units. By L27, $\tau_0=\varepsilon^{1/p}-1$ is also a nonunit. Thus $\varepsilon^{1/p}$ has residue $1$. Naturality of the Teichmüller lift then makes the Witt residue of $\tau$ zero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=128#L127)

### L130 associated_p_xi_sub_teichmuller

The difference $\xi-[\xi_0]$ has zeroth coordinate zero, so L23 writes it as $pu$. By L127, $[\varepsilon^{1/p}]$ maps to $1$ in the Witt residue ring, so $\xi$ maps to $p$. Its zeroth coordinate vanishes there, hence $[\xi_0]$ maps to zero. The difference identity becomes $p=p\bar u$. Cancel the nonzero $p$ in that ring to get $\bar u=1$. In particular $u_0$ has residue $1$, so $u_0$ is a unit. L27 gives that $u$ is a unit as well. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=133#L130)

### L137 untilt_constantCoeff_xi_dvd_p

Apply $\theta$ to the association in L130. By L124 the image of the difference is $-\xi_0^\sharp$, and the image of $p$ is $p$. Take the divisibility in the required direction and discard the sign. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=138#L137)

### L142 toWittResidue_smul_of_isFrob

The hypothesis says that for each integer $y$ in $\overline{\mathbb Q}_p$, the norm of $g^{-1}y-y^{p^m}$ is less than $1$. This extends to integers in $\mathbb C_p$ by density. In an ultrametric field the closed unit ball is open, the ball of norm less than $1$ is closed, and the difference map is continuous.

In each Witt coordinate take $x=a_i$. If $(m,g)x$ and $x$ have distinct residues, their difference is a unit of $\mathcal O^\flat$. By L27, $[(m,g)x]-[x]$ is then a unit as well. Apply $\theta$ to the difference. By L68 the image is $y^{p^m}-g^{-1}y$ with $y=g(x^\sharp)$ integral. Its norm is strictly less than $1$, whereas a unit has norm $1$. Thus the residues agree in every coordinate. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=148#L142)

### L150 not_p_dvd_tau

Suppose $p\mid\tau$. By L23, $\varepsilon^{1/p}-1=\tau_0=0$, hence $\tau=0$ by the definition of the Teichmüller lift. This contradicts L115. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L150)

### L154 constantCoeff_mu_ne_zero

By L150, $\tau_0\ne0$. L113 and L74 give $\mu_0=\tau_0^p$, which is nonzero since the tilt is a domain. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=155#L154)

### L159 theta_eq_zero_iff_xi_dvd

Take $c=\xi$ in L91. Its hypotheses follow from L124 and L137, respectively. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=160#L159)

### L164 not_p_dvd_xi

Since $\xi\tau=\mu$, divisibility of $\xi$ by $p$ would imply divisibility of $\mu$. This contradicts L23 and L154. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L164)

### L166 OFlat.exists_dvd_pow

By untilt_dvd_iff, the tests of divisibility into $1$ and of divisibility by the element into zero pass to the untilt, so they detect units and nonvanishing. In $\mathcal O_{\mathbb C_p}$, $t^\sharp\ne0$ and the norm of $u^\sharp$ is less than $1$. By OC.exists_dvd_pow, $t^\sharp\mid (u^\sharp)^n$. Pull back using multiplicativity of the untilt and the divisibility criterion. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=167#L166)

### L171 OFlat.isHausdorff_and_shiftDiff_surjective

Let $\mu_0$ be the zeroth Witt coordinate of $\mu$. For every $k$, L166 and L154 give $N_k$ with $\mu_0^{p^k}\mid t^{N_k}$. At coordinate $k$ of the inverse limit, $\mu_0^{p^k}$ maps to coordinate zero of $\mu_0$, which is the image of $\theta(\mu)$ modulo $p$ and is zero. Thus every $t_k$ is nilpotent. If $t^n$ divides $x$ for all $n$, take $n=N_k$ at coordinate $k$ to obtain $x_k=0$. Hence $x=0$.

For the right side sequence $b$, solve $(1-t_k S)u_k=b_k$ at coordinate $k$, where $S$ shifts the sequence by one index. Since $t_k S$ is nilpotent, $1-t_kS$ is invertible and the solution is unique. Taking $p$-th powers entrywise in the equation at level $k+1$ gives the equation at level $k$. Uniqueness gives $u_{k+1}^p=u_k$. At each sequence index the solutions therefore assemble into an element of the tilt, and together solve the shift-difference equation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=182#L171)

### L185 mu_dvd_of_theta_frobEnd

Let $I=\bigcap_{j\ge0}\ker(\theta\varphi^j)$. L118 gives $\mu\in I$. The ideal $I$ is saturated for $p$ because $\varphi$ fixes $p$ and $p\ne0$ in $\mathcal O_{\mathbb C_p}$. By L53 it is enough to show $\mu_0\mid x_0$ for every $x\in I$.

If the required divisibility fails, totality of divisibility in the valuation ring gives $\mu_0=x_0 c$ with $c$ a nonunit. Prove $c^{p^n}\mid\mu_0$ for every such factorization by induction on $n$. The case $n=0$ is the original identity. By $x\in I$ and L159, write $x=\xi b$. Comparing zeroth coordinates using $\xi\tau=\mu$ and cancelling $\xi_0\ne0$ yields $\tau_0=b_0 c$. Take $p$-th powers to get $\mu_0=(\varphi b)_0 c^p$. For each $j\ge0$, $\theta(\varphi^{j+1}(x))=0$ and $\theta(\varphi^{j+1}(\xi))=p\ne0$ give $\theta(\varphi^j(\varphi b))=0$, so $\varphi b\in I$. Apply induction to $\varphi b,c^p$ to obtain the next step. Thus every natural-number power of $c$ divides $\mu_0$ because $p^n$ is unbounded in $n$. The $(c)$-adic separatedness in L171 gives $\mu_0=0$, contradicting L154. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=196#L185)

### L200 tau_dvd_of_theta_frobEnd

Apply L185 to $\varphi(a)$ to get $\mu\mid\varphi(a)$. By L113, $\mu=\varphi(\tau)$. Use bijectivity from L108 to pull back the divisibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=201#L200)

### L204 Ainf.prime_p

By p_nonzero, $p$ is nonzero. Its zeroth coordinate is zero, so L27 gives that it is a nonunit. If $p\mid xy$, then $x_0y_0=0$. The tilt is a domain, so $x_0$ or $y_0$ vanishes. Apply L23. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L204)

### L206 Ainf.mem_radical_of_not_isUnit

By L27 and L23, $a_0$ is a nonunit and $\delta_0\ne0$. By L166, some $n$ satisfies $\delta_0\mid a_0^n$. By L47, $a^n\in(p,\delta)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=207#L206)

### L209 Ainf.exists_frobEnd_sub_xi_pow_mul_eq

The ring $\mathcal O^\flat$ is absolutely integrally closed, so Witt.artin_schreier_witt solves $\varphi(c)-\xi^n c=x$. Use L61 to identify the Frobenius. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=210#L209)

### L214 dvd_of_approx

Put $I=\bigcap_m(p^m,\delta)$. It contains $\delta$. The case $m=1$ and L47 show that $\delta_0$ divides the zeroth coordinate of each member. The ideal is saturated for $p$. If $pz\in I$, then for every $m$, $pz\in(p^{m+1},\delta)$ gives $\delta\mid p(z+bp^m)$ for some coefficient. By primality of $p$ from L204 and $p\nmid\delta$, an equality $p(z+bp^m)=\delta v$ implies $p\mid v$. Cancel $p$ to obtain $\delta\mid z+bp^m$, proving $z\in I$.

By L206, $a,c$ belong to the radical of $(p,\delta)$, also the radical of $(p^m,\delta)$. Finite generation of $(a,c)$ gives for each $m$ some $N$ with $(a,c)^N\subseteq(p^m,\delta)$. Use the approximation of order $N$ and add $\delta x$ to obtain $y\in(p^m,\delta)$. Hence $y\in I$, and L53 gives divisibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=221#L214)

### L223 Ainf.shiftDiff_surjective

Transpose the Witt coordinates of the sequence $b_n$ to obtain a Witt vector over the pointwise perfect ring $\mathbb N\to\mathcal O^\flat$. Use identity and shift for $F,G$, take the coefficient $a$ as a constant sequence, and apply L30. Surjectivity modulo $p$ follows from L171 because $a_0$ is a nonunit by L27. Evaluating the Witt solution at every sequence index gives $x_n$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=227#L223)

### L230 Ainf.prime_xi

The element $\xi$ is nonzero by L164. It maps to zero under $\theta$ by L124, so it is a nonunit. If $\xi\mid xy$, then $\theta(x)\theta(y)=0$ in the domain $\mathcal O_{\mathbb C_p}$. At least one factor has zero image, and L159 gives the corresponding divisibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L230)

### L232 associated_smul_tau

Both $\varphi$ and $\theta$ commute with the Galois action. By L113 and L118, every positive Frobenius iterate of $g\tau$ is killed by $\theta$. By L200, $\tau\mid g\tau$. Use L79 for all $g$ to obtain association. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=233#L232)

### L235 smul_xi_mem_span

Galois equivariance and L159 give $\xi\mid g\xi$. Taking zeroth coordinates yields $\xi_0\mid(g\xi)_0$. After the action of $(n,g)$, the zeroth coordinate is $(g\xi)_0^{p^n}$ and is still divisible by $\xi_0$. Apply L47. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=236#L235)

### L240 Ainf.isAdicComplete_span_pair

By L223, the shift-difference maps of both generators are surjective. The lemma isPrecomplete_of_shiftDiff_surjective gives existence of limits. For separatedness, suppose $x\ne0$ is in every power of $(a,c)$. By exists_eq_pow_p_mul write $x=p^n y$ with $p\nmid y$. L204 and L164 give $p\nmid\xi y$. With $\delta=\xi y$, use the zero approximation at every order in L214 to obtain $\xi y\mid p^n y$. Cancel $y\ne0$ in the domain to obtain $\xi\mid p^n$. By L159, $\theta(p^n)=0$, contrary to characteristic zero in the target. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=246#L240)

### L248 Ainf.isAdicComplete_span_singleton

In L240 set both generators equal to $a$. The resulting ideal is $(a)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=249#L248)

### L251 Typeclass instance L251

The zeroth coordinate of $p$ is zero, so it is a nonunit. The image of $\xi$ under $\theta$ vanishes, so it too is a nonunit. Apply L240. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L251)
