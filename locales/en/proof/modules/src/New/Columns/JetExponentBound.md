# Marked places and local divisibility along the chain of lifts

The jet of a lift combines derivative factors from different places. When Frobenius at an inert prime pairs two top places, the direct bound incurs an extra coupling term. We identify the places at which Hecke operators can be used, then compare the coupling bounds at each derivative order with the local divisibility requirements.

## Orbits and markings at inert primes

### L15 Data.instUbCastRealRrLogLx₁

Let $p$ be prime and put $\mathfrak r=\lceil\log_p m\rceil$. Since $p\ge2$ and $m$ is a power of two at most $2^s$, we have $p^s\ge m$. Thus $\mathfrak r\le s\le\log x_1$. On the logarithmic scale this gives the upper bound $\log\log x_1$ for $\mathfrak r$. [Lean source · Compare powers and apply the scale bound](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=17#L15)

### L21 Data.IsServed.m_dvd_orderOf

Put $q=-p$ and $o=\operatorname{ord}(\operatorname{place}(q))$. A served prime is inert, so $p\nmid N_1d$ and $q^o\equiv1\bmod N_1$. The parameters satisfy $m=2^u$, $s=22u$, and $2^{s+1}\mid N_1$. The lemma on two-adic orders gives divisibility of $(q-1)o$ or $(q+1)o$ by $2^s$. Since $p$ is nonshort, neither $p-1$ nor $p+1$ is divisible by $m$. The applicable factor $q\pm1$ therefore has two-adic order less than $u$. Additivity of the order on products gives $v_2(o)\ge s-(u-1)\ge u$, hence $m\mid o$. [Restriction on the order from a two-adic congruence](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l77-two_pow_dvd_or_of_pow_eq_one) · [Lean source · Isolating the factor $m$ from the nonshort hypothesis](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=28#L19)

### L30 Data.le_loss

The expression $fa(\log b)^2/p$ is the loss before the correction for short primes. The correction factor is $1$ or $m$, and $m\ge1$, so this expression is at most $\operatorname{loss}(p)$. [Lean source · Comparing the factors in the definition](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L30)

### L34 Data.placeOfInt_mul_mem_tops_iff

Suppose $e$ is odd and $\tau$ is a top place. Since $-p^e=(-p)^e$, the class of $\operatorname{place}(-p^e)$ modulo $N_0$ is the $e$-th power of the class of $\operatorname{place}(-p)$. The class of $\tau$ is $1$. The product remains a top place exactly when the power is $1$, or equivalently when $o_0\mid e$. [Lean source · Odd powers and the order in the unit group](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=36#L32)

### L40 Data.p_mem_inducedPlace

Fix a $p$-adic embedding $\iota$. The place induced by $\tau$ is the pullback of the $p$-adic maximal ideal along $\iota\circ\Phi_\tau$. Each embedding fixes the integer $p$, and $|p|_p<1$. Thus the induced prime ideal contains $p$. [Lean source · Membership in the prime ideal induced by an embedding](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L40)

### L42 Data.inducedPlace_mul

Multiplication by $\tau$ in the group of infinite places corresponds to composing the embedding $\Phi_\sigma$ with the field automorphism represented by $\tau$. Taking the pullback of the $p$-adic maximal ideal moves the induced finite place by that automorphism, giving $l(\sigma\tau)=\tau\cdot l(\sigma)$. [Lean source · Unfolding the pullback and multiplication of embeddings](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=43#L42)

### L51 Data.inducedPlace_neg_pow_mul_of_odd

Suppose $p$ is inert and $e$ odd. The element $\operatorname{place}(-p^e)$ is an odd power of the Frobenius representative $\operatorname{place}(-p)$. The decomposition-group formula for an inert prime says that it sends a place above $p$ to its complex conjugate. Compatibility of multiplication with induced places gives $l(\operatorname{place}(-p^e)\sigma)=\overline{l(\sigma)}$. [Odd powers of the inert Frobenius representative](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l124-parameterssmul_eq_star_iff_inert) · [Lean source · Applying the formula to the induced place](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=53#L49)

### L57 Data.exists_isMarked

Suppose $p<x_1$ is served. For a top place $\tau$ set $e=o_0$. This is odd and $o_0\mid e$, so $\operatorname{place}(-p^e)\tau$ is again a top place and induces $\overline{l(\tau)}$. The two finite places are distinct. If they were equal, this odd power of the Frobenius representative would fix $l(\tau)$ and hence equal an even power of the representative. Its order is divisible by the even number $m$, so it cannot divide the difference between an odd and an even exponent. [The elements fixing a finite place are the even powers](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l119-parameterssmul_eq_iff_inert) · [Lean source · An odd power preserves top places and exchanges the two finite places](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=62#L55)

Thus the finite places induced by top places form pairs of distinct conjugates. Choose a linear order on the finite places and select the smaller member of each pair. The resulting $\Lambda$ is disjoint from its conjugate, every selected place comes from a top place, and every top place is covered by a selected pair. This is a full marking. [Lean source · Selecting one member of each conjugate pair](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=62#L57)

### L66 Data.inducedPlace_eq_or_star_iff

Write $\sigma=v\tau$. If $l(\sigma)=l(\tau)$, then $v$ fixes $l(\tau)$ and is an even power of $\operatorname{place}(-p)$. If $l(\sigma)=\overline{l(\tau)}$, the local orbit formula makes $v$ an odd power. Conversely an even or odd power gives the respective equality. The disjunction therefore holds exactly when $\sigma$ lies in the entire Frobenius orbit of $\tau$. [Powers fixing or conjugating the finite place](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l119-parameterssmul_eq_iff_inert "Starts at the first subsection for these definitions or lemmas") · [Lean source · Applying the orbit formula to $\sigma/\tau$](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=68#L64)

### L70 Data.IsMarked.card_le

Every marked place is induced by some top place. There are at most $f$ top places, so $|\Lambda|\le f$. [Lean source · The top places cover the marked set](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=71#L70)

### L73 Data.IsMarked.not_dvd_gProd_mul_N

The marking requires $p<x_1$, whereas the two $g_i$ and $N$ are primes at least $x_1$. Thus $p$ differs from all three primes, in particular $p\ne N$, and $p$ divides neither $g_0g_1$ nor $g_0g_1N$. [Lean source · Separating the primes by scale and using divisibility of a product](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=75#L73)

### L79 Data.IsMarked.notMem_thick

If $l(\sigma)$ or its conjugate belongs to $\Lambda$, it is in the same conjugate pair as the place $l(\tau)$ induced by a top place. The orbit formula gives $\operatorname{place}(-p)^i\sigma=\tau$. If $\sigma$ were a thick place, its class modulo $N_0$ would be $-1$, while the class of $\tau$ is $1$. The class of $\operatorname{place}(-p)^i$ modulo $N_0$ would then be $-1$. The generator has odd order $o_0$ modulo $N_0$, so raising to the $o_0$-th power gives $1=-1$, contradicting the distinctness of those classes modulo $N_0$. [Lean source · The marked orbit, the class of a thick place, and odd order](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=84#L77)

### L88 Data.IsMarked.sum_inducedPlace_sub_star_eq_zero

Reindex the sum over marked values of $l(\sigma)$ by $\sigma\mapsto\operatorname{place}(-p)\sigma$. The new infinite place induces $\overline{l(\sigma)}$. If this place is marked, both infinite places lie outside the thick set, so their integer weights $w_j$ agree. Otherwise both corresponding restricted summands are zero. The reindexed sum is therefore exactly the sum over marked values of $\overline{l(\sigma)}$. Their difference is zero. [Lean source · Reindexing by a bijection and comparing the marked weights](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=92#L86)

### L94 Data.IsMarked.p_mem

A marked place is induced by a top place under the $p$-adic embedding. Since $p$ belongs to every induced prime ideal, $p\in l$. [Lean source · Obtaining an inducing place from the marking](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L94)

### L96 Data.IsMarked.valuation_p

Since $l$ is marked, $p$ is served. Thus $p$ is inert and $p\nmid N_1d$. The ramification index at $l$ is $1$, so the normalized additive valuation of $p$ is $1$. Lean writes the corresponding multiplicative valuation as $\operatorname{exp}(-1)$. [The normalized valuation of the prime](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l100-parametersintvaluation_p) · [Lean source · Applying the valuation formula after excluding conductor factors](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=97#L96)

### L99 Data.IsMarked.star_ne

The marked set is disjoint from its conjugate. If $l=\bar l$ and $l$ were marked, it would also belong to the conjugate set. Thus $l\ne\bar l$, which is the condition that the place is split here. [Lean source · Splitting from disjointness of the two sets](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L99)

### L101 Data.IsMarked.maxCompactAt_le_columnLevel

Both $l,\bar l$ lie above $p$, and $p\nmid g_0g_1N$. By $\pi_G\bar\pi_G=g_0g_1$ and $\pi\bar\pi=N$, both places avoid the support of $\bar\pi_G\pi$. The local maximal compact subgroup supported at this split pair has identity components at every place constrained by the principal level, so it is contained in the principal level modulo $\bar\pi_G\pi$. That principal level is contained in the stage-zero column level. [Lean source · Avoiding the support and comparing the two levels](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=104#L101)

### L108 Data.IsMarked.markOperator

For each $l\in\Lambda$ set $A_l=a\,|\{\tau\in\mathcal T:l(\tau)=l\}|$. The marked operator is $Y_l=p^{A_l}T_{l,\mathfrak r}$. The column level contains the local maximal compact subgroup at $l$, so the column forms are spherical there. The split Hecke operator preserves the level space and restricts to a linear endomorphism of the column space. Now restrict scalars to the valuation ring $\mathcal O_\iota$ of the embedding. [Definition of the marking exponent](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l98-datamarkexponent) · [Lean source · The Hecke parameter, level restriction, and rescaling](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=111#L106)

## Jet lower bounds at each stage

### L115 Data.jetExponent

Let $n=n_{j+1}$ and let $L$ be the total number of boxes in columns of height less than $n$. Write $\omega_p=(1-\chi_K(p))/2$ and $H=\lfloor\log_p L\rfloor$. Given the set $S$ of infinite places whose height-one columns are excluded from the coupling, let $C_\sigma(e)$ be the coupling count for $\sigma$ and $\operatorname{place}(-p^e)\sigma$. Define

$$
J_j(p,S)=\left(\frac{1}{p-1}-\rho_p\right)L
-\omega_p\sum_{\substack{0\le e\le H\\e\ {\rm odd}\ \text{or}\ p=d}}\sum_\sigma C_\sigma(e)
-fn^3(H+1).
$$

The first term is the contribution before coupling, the second accounts for coupling by place and derivative order, and the last is the error in counting lattice points. Here $\rho_p$ is the nonsplit correction in the jet norm bound. [Formula for the coupling count](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l69-couplingcount) · [Lean source · The three terms of the exponent](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=118#L113) · [Schur jet norm bound](/proof/notes?file=src%2FNew%2FCurve%2FJetDivisibility.lean#l65-norm_schurjet_le)

### L121 Data.IsCollision.ne_and_odd_and_dvd

A collision requires both $\tau$ and $\operatorname{place}(-p^e)\tau$ to be top places, so both classes modulo $N_0$ are $1$. If $p=d$, this gives $d^e=-1$, contrary to the parameter congruence. Thus $p\ne d$ and the definition of a collision forces $e$ to be odd. Preservation of the top places then gives $o_0\mid e$. [Powers of $d$ are distinct from $-1$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one) · [Lean source · Deriving the three restrictions from the two top places](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=122#L120)

### L128 Data.collisionSum_le

Assume every collision has $e\ge o$. For fixed $\tau$, each order $e$ contributes at most one term $a/p^e$. Majorize by the geometric series over all $e\ge o$, whose sum is $a p^{-o}/(1-p^{-1})\le2a/p^o$. Summing over the $f$ places gives $\mathrm{coll}\le2fa/p^o$. [Lean source · Bounding the geometric tail above the cutoff](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=133#L126)

### L138 Data.mul_collisionSum_le_loss

Suppose $p<x_1$ is nonsplit and unserved. If $p$ is short, every collision has $e\ge1$, so $m\,\mathrm{coll}\le2mfa/p\le\operatorname{loss}(p)$. If $p$ is nonshort and there is a collision, then $p\ne d$ and hence $p$ is inert. Since $o_0\mid e$ and $e$ is odd, $o_0$ is odd. The only remaining way for the prime to be unserved is $o_0>\mathfrak r$. Every collision thus has $e\ge\mathfrak r+1$. The geometric tail bound and $p^{\mathfrak r}\ge m$ give $m\,\mathrm{coll}\le2fa/p\le\operatorname{loss}(p)$. Both estimates use $(\log b)^2\ge2$. [Lean source · Short primes and collisions beyond the cutoff](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=144#L135)

### L148 Data.IsFullMark.collisionSum_evenPlaces_eq_zero

A full marking places exactly one member of the pair induced by each top place in $\Lambda$. A collision has odd exponent, and its prime is nonsplit and distinct from $d$, hence inert. Its two endpoints then induce conjugate places. One endpoint lies in the excluded set $S=\{\sigma:l(\sigma)\in\Lambda\}$. Thus there are no collisions outside $S$ and the collision sum vanishes. [Lean source · Full marking and odd conjugation force every term to vanish](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=151#L146)

### L155 Data.lowColumns_lowBoxes_bounds

Fix $j<m$. Let $r_\sigma$ count the columns of heights from $2$ through $n_{j+1}-1$, and let $B_\sigma$ count their boxes. Since $n_{j+1}>k$, the height-$k$ columns occur in both sums. Their number is $w_1(\sigma)-\lfloor(k+t+1)/2\rfloor\ge w(\sigma)$, where $w$ is the nominal weight. Thus $B_\sigma\ge kw(\sigma)$. In the other direction the number of columns at height $k$ is at most $w(\sigma)$ plus the rounding and gap allowances in the integer weight. At other heights the column count is at most the common gap $h_{\rm gap}$. There are at most $n_m$ heights, and the box count adds a factor of the height. The scale bounds absorb the allowances in each sum into $x^{60}$, yielding $r_\sigma\le w(\sigma)+x^{60}$ and $B_\sigma\le kw(\sigma)+x^{60}$. [Lower bound from the nominal weight](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l29-datanominalweight_le_w_sub) · [Upper comparison of the integer and nominal weights](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l36-dataw_le_nominalweight_add) · [Lean source · A lower bound from height $k$ and upper bounds by summing over heights](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=163#L153)

### L168 Data.le_jetExponent

**The uncoupled box count.** Fix $j<m$, a nonsplit prime $p<x_1$, and an exclusion set $S$. Put $u=a/(pm)$. At $\sigma$ set $A_\sigma=\kappa_\sigma(1)$ and $t_\sigma=A_\sigma\mathbf1_{\sigma\notin S}$, with $B_\sigma,r_\sigma$ as above. The total is $L=\sum_\sigma(A_\sigma+B_\sigma)$. In the series over positive $e$ with odd exponent or $p=d$, the sum of $L/p^e$ times $\omega_p$ equals the uncoupled main term in the definition. The local demand at order $e$ comes from

$$
(A_\sigma/p^e-w(\sigma'))_++k(w(\sigma)/p^e-w(\sigma'))_+,
\qquad \sigma'=\operatorname{place}(-p^e)\sigma.
$$

For $p^e>L$, both terms vanish, since $A_\sigma,kw(\sigma)\le L$ and $w(\sigma')\ge a/x_1\ge1$. [Geometric sum over the allowed exponents](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l96-hassum_live_inv_pow) · [Lean source · Splitting the box count and truncating the local demands](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=191#L165)

**Comparing coupling with local demand.** First take an allowed exponent $1\le e\le H$. The first coupling term is $\min(t_\sigma/p^e,r_{\sigma'}+t_{\sigma'})$. If $t_\sigma,t_{\sigma'}$ are both nonzero, there is a collision. Bound that coupling term by $a/p^e$ and the height-one positive part by $A_\sigma/p^e$. If $t_\sigma>0$ and $t_{\sigma'}=0$, then $r_{\sigma'}\le w(\sigma')+x^{60}$, so the coupling plus the height-one positive part is at most $A_\sigma/p^e+x^{60}$. If $\sigma\in S\cap\mathcal T$, the coupling term is zero, and $L\ge a>p$ ensures that $e=1$ is within the cutoff. At that exponent, the amount left after the height-one positive part is at least $\min(a/p,w(\sigma'))\ge a/x_1$. At a place without height-one columns, both the height-one coupling and the corresponding positive part vanish. [Lean source · The four cases for height one](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=204#L192)

The coupling term $\min(B_\sigma/p^e,B_{\sigma'})$ plus $k(w(\sigma)/p^e-w(\sigma'))_+$ is at most $B_\sigma/p^e+x^{60}$. If the positive part vanishes, use $\min\le B_\sigma/p^e$. If it is positive, use $B_{\sigma'}\le kw(\sigma')+x^{60}$ to cancel $kw(\sigma')$ and then use $kw(\sigma)\le B_\sigma$. The middle term satisfies $r_\sigma/p^e\le u$, and $x^{60}\le u$. A coupling term is also present at $e=0,p=d$. Then $\sigma'=\operatorname{place}(-1)\sigma$, so the two ends cannot both be top places and cannot both be thick places. When $p=d$, the non-height-one column count at every place satisfies $r_\sigma\le u$. Thus each of the first two coupling terms is at most $u$. One endpoint is outside the thick set, so $\min(B_\sigma,B_{\sigma'})\le u$. The order-zero coupling count is at most $3u\le4u$. [Lean source · Counting columns and boxes at both ends, including order zero](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=204#L192)

**Summation.** Sum the comparisons over all places and orders. The total collision loss is at most $\mathrm{coll}(p,S)$. For each excluded top place, order one retains $\omega_pa/x_1$. The error for each order in the cutoff is at most $4fu$, in addition to $fn^3(H+1)$ from the definition. The scale bounds $n^3\le u$ and $5(H+1)\le(\log b)^2$ give a total error at most $fu(\log b)^2$. Subtracting the local demands from the uncoupled main term yields

$$
J_j(p,S)\ge\operatorname{gain}(p)/m-\mathrm{coll}(p,S)
+\omega_p|\mathcal T\cap S|a/x_1-fa(\log b)^2/(pm).
$$

[Lean source · Summing the termwise inequalities and bounding the common error](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=191#L171)

[Lean source](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=204#L168)

### L208 Data.IsMarked.sum_lowColumns_le

Suppose $j<m$ and set $S=\{\sigma:l(\sigma)\in\Lambda\}$. Every place in $S$ lies outside the thick set, so $r_\sigma\le a/x_1+x^{60}$. If $p\le m$, the scale comparison gives $\mathfrak r\,r_\sigma\le a/(pm)$. If $p>m$, then $\mathfrak r=1$. The existence of a marked place forces $o_0\le1$. The class of $\operatorname{place}(-p)$ modulo $N_0$ is then $1$. Every $\sigma\in S$ lies in the Frobenius orbit of a top place, hence is itself a top place. Thus $\mathfrak r\,r_\sigma\le a/(pm)+\mathbf1_{\sigma\in\mathcal T}a/x_1$ in this case. [Lean source · Comparing $p$ with $m$ and bounding each place](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=221#L215)

Sum over $S$ and add $|\Lambda|\delta_p$. Use $|S|,|\Lambda|\le f$, $\delta_p=\mathfrak r f(n_m+\mathfrak r)$, and the scale bounds to get $fa/(pm)+f\delta_p\le fa(\log b)^2/(pm)\le\operatorname{loss}(p)/m$. The remaining term is $|\mathcal T\cap S|a/x_1$, the contribution available to offset it in the jet lower bound. [Lean source · Summing, bounding the size of the marked set, and absorbing the cost](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=214#L206)

[Lean source](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=221#L208)
