# Reduction of crystalline cocycles and Hodge–Tate projectors

### L26 pPowMultiples

The group pPowMultiples $T$ $m$ is the image of the $\mathbb Z_p$-linear map $x\mapsto p^m x$, taken as an additive subgroup. It is $p^mT$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source#L26)

### L30 index_pPowMultiples

The index is the cardinality of $T/p^mT$. By QuotSMulTop.equivQuotTensor, this quotient is base change along $\mathbb Z_p\to\mathbb Z_p/(p^m)$. Extending the finite basis identifies it with a product of $\operatorname{finrank}_{\mathbb Z_p}T$ copies of $\mathbb Z_p/(p^m)$. The map toZModPow onto $\mathbb Z/(p^m)$ has kernel $(p^m)$, so each factor has $p^m$ elements. Multiplying their cardinalities gives the formula. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=33#L30)

### L37 zmodPowToUnits

The kernel of toZModPow is $(p^m)$, so it descends to $\mathbb Z_p/(p^m)$. Compose with rootPowHom, which sends an exponent modulo $p^m$ to the corresponding root of unity, writing the target group additively. The quotient by the kernel and the order of the chosen root give injectivity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=38#L37)

### L40 map_cyclotomicGp_smul

The equality $p^n f(x)=0$ makes $f(x)$ a $p^n$-th root of unity in multiplicative notation. The lemma map_cycChar_smul expresses the left side using multiplication on $f(x)$ by an integer representative of the reduced cyclotomic character. By cycCharMod_eq_iff_unitsRep, the Galois action on such roots of unity raises them to the power given by that same representative. Thus the two sides agree. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=42#L40)

### L46 nsmul_zmodPowToUnits

In $\mathbb Z_p/(p^m)$ we have $p^m x=0$. Since zmodPowToUnits preserves repeated addition, $p^m$ kills its image as well. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=47#L46)

### L54 crysCocycles.continuous_comp

By eventually_eq_pow_smul, along nearOne we eventually have $x(k)\in p^mT$. The open embedding $j$ identifies this filter with the identity neighbourhood filter of $\Gamma$. The cocycle law gives $x(gk)=x(g)+\rho(g)x(k)$. Since $\rho(g)$ is linear, the second term lies in $p^mT$. The image of $q$ is killed by $p^m$, so $q$ is zero on $p^mT$. Consequently $q(x(gk))=q(x(g))$ holds for all $g$ and all elements of some identity neighbourhood of $1$. By isLocallyConstant_of_eventually_mul, $q\circ x$ is locally constant and hence continuous. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=57#L54)

### L63 IsPotCrys.reducedCocycle

Send a crystalline cocycle $x$ to $q\circ x$. Since $\ker q=p^mT$, the image of $q$ is killed by $p^m$, so crysCocycles.continuous_comp gives continuity. At $gh$, apply the cocycle identity for $x$, the additivity of $q$, and the equivariance of $q$ to get the cocycle identity for $q\circ x$ in $V$. The construction is additive in $x$, giving the map to $Z^1(V)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=65#L63)

### L70 IsPotCrys.ker_reducedCocycle

A zero reduction means that for every $g$ we have $c(g)\in\ker q=p^m T$. Choose $d(g)$ with $c(g)=p^m d(g)$ pointwise. Since $p^m$ is nonzero, crysCocycles.of_smul deduces from $p^m d$ being crystalline that $d$ is crystalline. Hence $c$ lies in $p^mZ_f(T)$. Conversely each element of this subgroup takes values in $p^mT=\ker q$ and has zero reduction. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=72#L70)

### L77 IsPotCrys.holdsCorestrictions

Each coboundary in $V$ is the reduction by $q$ of the coboundary of some element of $T$, by surjectivity and equivariance of $q$. Coboundaries lie in crysCocycles, so the reduced image contains them.

For a reduced cocycle $y$ on $U$, choose a crystalline lift $c$ and period witness $Y$ with $1\otimes c(u)=D(u)Y-Y$, where $D$ denotes the period-tensor action. By exists_coset_section, choose a continuous section $s$ of the finite coset set $\Gamma/U$, sending the identity coset to $1$. Put $a(x,g)=s(x)^{-1}g\,s(g^{-1}x)\in U$. The induced cocycle is $\widetilde y(g)(x)=\rho_V(s(x))y(a(x,g))$. It is continuous. The identity $a(x,gh)=a(x,g)a(g^{-1}x,h)$ and the cocycle law for $y$ give the induced cocycle law. Evaluating at the identity coset on $u\in U$ recovers $y(u)$, so this is the lift used for corestriction.

Sum $\widetilde y$ over the cosets. Put $Y'=\sum_x D(s(x))Y$. In computing $D(g)Y'$, reindex by $x\mapsto g^{-1}x$ to obtain
$D(g)Y'-Y'=\sum_x D(s(x))(D(a(x,g))Y-Y)$。
Substitute the witness equation for $Y$. The right side becomes $1\otimes\sum_x \rho(s(x))c(a(x,g))$. Thus this $T$-valued sum is a crystalline cocycle. Equivariance of $q$ identifies its reduction with the coset sum of $\widetilde y$, giving the second condition of HoldsCorestrictions. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=89#L77)

### L99 exists_uniform_trace_sum_eq_jump

**A uniform denominator.** By Lift.uniform_period_bound, for fixed $\Gamma,n$ take $e\in A_{\max}$ whose image in $B_{\mathrm{cris}}$ is a unit. For each suitable lattice and basis there are matrices $U,U'$ with period-tensor invariant columns of $U$ and $UU'=e\,1$. The element $e$ is nonzero in $B_{\mathrm{dR}}$, so in $B_{\mathrm{dR}}^+$ it can be written $\xi^m\delta$ with $\delta$ a unit. Use CoeffRing.exists_mem_of_mem_adjoin to choose a coefficient ring $R$ containing the integers of $\mathrm{localFieldOf}(\Gamma)$. Let $O\colon A_{\max}\otimes_{\mathbb Z_p}R\to B_{\mathrm{dR}}^+$ be multiplication.

Let $N=A_{\max}+\xi^{m+1}B_{\mathrm{dR}}^+$, taking the image of the first summand. By BdRPlus.exists_Ainf_approx, for each $y$ some power of $p$ brings $O(y)$ into $N$. Since $R$ is a finite $\mathbb Z_p$-module, $(A_{\max}\otimes R)/O^{-1}(N)$ is finitely generated over $A_{\max}$. By End.isNilpotent_iff_of_finite there is a common exponent $c$ with $p^c O(y)\in N$ for every $y$. Put $\kappa=p^{2m}\delta p^c$, a unit since the prime is invertible in the de Rham period ring and has nonzero residue. In particular $\theta_{\mathrm{dR}}(\kappa)\ne0$.

If $O(y)=e z$, write $p^c e z=a+\xi^{m+1}v$ with $a\in A_{\max}$. Then $a=\xi^m(\delta p^cz-\xi v)$ in $B_{\mathrm{dR}}^+$. By BdRPlus.xi_pow_dvd_iff the divisibility holds in $B^+$, so write $a=\xi^m a'$ with $a'\in B^+$. Since $\xi\mid\mu$, the lemma amaxImage.p_pow_mul_mem_of_dvd_mu says that $p^{2m}a'$ comes from $A_{\max}$. Cancel the nonzero $\xi^m$ in the completion and use $\theta_{\mathrm{dR}}(\xi)=0$. This identifies $\theta_{\mathrm{dR}}(\kappa z)$ with the image of that $A_{\max}$ element under $\theta_{A_{\max}}$, in $\mathcal O_C$ and hence of norm at most one.

**Projector vectors.** Use the matrices $U,U'$ for the given lattice $T$ and basis $\varepsilon$. Since $e$ is invertible in $B_{\mathrm{dR}}$, so is $U$. By exists_hodge_frame, choose an algebraically integral matrix $Y$ of determinant one and $W\in\mathrm{GL}(B_{\mathrm{dR}}^+)$ with $UY=W\operatorname{diag}(t_{\mathrm{per}}^{k_i})$ still invariant. The filter is $\top$, so every entry of $Y$ is fixed by all $j(g)$ and has norm at most one. The choice of $R$ lifts $Y$ to a matrix $y$ over $A_{\max}\otimes_{\mathbb Z_p}R$ with $O(y)=Y$. Let $D(k)$ be diagonal with entries $1_{k_i=w}$ and set $Z=W D(k)W^{-1}[\!x\!]_\varepsilon$.

Since $D(k)$ commutes with $\operatorname{diag}(t_{\mathrm{per}}^{k_i})$, conjugating $D(k)$ by $UY$ gives $W D(k)W^{-1}$. Also $\det Y=1$, so $O(\operatorname{adj}y)=Y^{-1}$. With $UU'=e\,1$, the image of $U y D(k)\operatorname{adj}(y)U'[\!x\!]_\varepsilon$ is $eZ$. Compute first in the fraction field, then descend the equality using injectivity of $B_{\mathrm{dR}}^+$. Set $z_s=\theta_{\mathrm{dR}}(\kappa Z_s)$, which satisfies $\|z_s\|\le1$ by the preceding bound.

**Reading the multiplicity.** For the target representation $r$, use IsPotCrys.exists_isHodgeTateFrame to take a frame $P$, weights $k'_i$, and semilinear forms $b_i$ given by the rows of $P^{-1}$. On the source lattice, apply hasJumps_of_rows to the rows $\beta_\ell$ of $\theta_{\mathrm{dR}}(W)^{-1}$, of weights $k_\ell$. Put $F(y)=P^{-1}\gamma(u(y))$. Its $(i,j)$ entry is the composite of $b_i$ with the equivariant map $y\mapsto u(y)e_j$, so it is a form of weight $k'_i$ on the source. By hodgeTateMaps.mem_span_same_weight it lies in the span of the $\beta_\ell$ of weight $k'_i$. For each such $\beta_\ell$, take the $\ell$-th entry of $W^{-1}Z=D(k)W^{-1}[\!x\!]_\varepsilon$ and apply $\theta_{\mathrm{dR}}$ to obtain
$\sum_s\theta_{\mathrm{dR}}(Z_s)\beta_\ell(\varepsilon_s)=1_{k_\ell=w}\beta_\ell(x)$。
Extend linearly to the span of forms of this weight. Entry by entry, the result is $\sum_s\theta_{\mathrm{dR}}(Z_s)F(\varepsilon_s)=D(k')F(x)$.

Multiply by $P$ on the left and take traces. Since $u(x)=1$ and trace is cyclic, the trace on the right is $\operatorname{tr}D(k')$, the multiplicity of weight $w$ by HasJumps. The trace sum on the left lacks the factor $\theta_{\mathrm{dR}}(\kappa)$. Choose the constant $t=\theta_{\mathrm{dR}}(\kappa)^{-1}$ to cancel the common factor in the $z_s$. Then $t\sum_s z_s\gamma(\operatorname{tr}u(\varepsilon_s))$ is the stated multiplicity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=153#L99)
