# Packing Frobenius pairs and retaining a large coefficient

Given the degrees at all places, allocate degrees to pairings, then differentiate in the corresponding variables. This forces a large coefficient among finitely many theta factors and supplies the lower bound needed for local divisibility. [Application to twelve jets](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l33-datadepth_indicator_jet)

### L14 IsFrobPacking

Set $\operatorname{pr}_j(\sigma)=(-p^j)\sigma$. At each place choose an exponent $i_\sigma$ and a multiplicity $y_\sigma$. If $y_\sigma>0$, require that $p$ be inert and $i_\sigma$ odd. No positive-multiplicity source may reach the same target $\operatorname{pr}_{i_\sigma}(\sigma)$ at an odd exponent strictly smaller than $i_\sigma$. The load at any place, its outgoing contribution $p^{i_\sigma}y_\sigma$ plus the sum of incoming multiplicities $y$, must be at most its original degree $n_\sigma$. [Lean source · Admissible sources, smaller exponents, and capacity](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=16#L12)

### L18 Data.ne_d_of_placeClass_eq

Suppose the place classes before and after pairing agree. Assume $p=d$. Since $d$ is coprime to the base modulus $N_0$, the class of the place multiplier is represented by $-d^e$. Canceling the common place class gives $d^e\equiv-1\pmod{N_0}$, contradicting the power congruence for the base-field prime. Thus $p\ne d$. [Powers of the base-field prime avoid minus one](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one) · [Lean source · Canceling the place class and excluding $d$](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=21#L18)

### L23 Data.summable_localAsk

The nominal weight is nonnegative, so $(y/p^e-w)^+$ is at most $|y|/p^e$. Use the same permitted indices on both sides. The majorant is a subseries of a nonnegative geometric series, so comparison gives summability. [Lean source · Majorizing the positive part by a geometric series](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=26#L23)

### L29 Data.depthLossInt

Put $c=\lceil60b/k\rceil$ and $\ell=(n-c)_+$. Define $D(n)=\bigl(\prod_{j=1}^c(\ell+j)\bigr)^2$. The square combines the two factorial valuation losses in one integer. [Lean source · The rising factorial](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=29#L28)

### L34 Data.exists_isFrobPacking

Let $p$ be a prime with $\chi_K(p)\ne1$ and assume $w_\sigma\le n_\sigma\le w_\sigma+x^{42}$. Set $A_\sigma=\prod_{j=1}^c((n_\sigma-c)_++j)$, so $D(n_\sigma)=A_\sigma^2$. The target bound is $L=F(p)+\sum_\sigma v_p(D(n_\sigma))$. For $p>k$ we bound $\sum_\sigma(v_p(n_\sigma!)-y_\sigma)$. For $p\le k$ we bound $\sum_\sigma((1/(p-1)-\rho_p)n_\sigma+4b_2-y_\sigma)$. [Forced part of the valuation](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l24-dataforcedpart)

**The case $p>k$.** The scale bounds exclude $p=d$, so $p$ is inert. Take $i_\sigma=1$ and set

$$
y_\sigma=\min\!\left(n_{\operatorname{pr}_1\sigma},
\left\lfloor\frac{(n_\sigma-c)_+}{p}\right\rfloor\right).
$$

At place $\sigma$, the outgoing load is at most $(n_\sigma-c)_+$. The pairing map is a permutation, so there is at most one incoming term. Its multiplicity is at most both $c$ and $n_\sigma$. Indeed $n_\sigma\le2b$ and $p>k$ give $\lfloor(n_\sigma-c)_+/p\rfloor\le c$. Thus the total load is at most $n_\sigma$. There is no smaller positive odd exponent. For the valuation use [Upper bound on the nominal weight plus its error](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l25-datanominalweight_add_le)

$$
v_p(n_\sigma!)\le
v_p(A_\sigma)+v_p((n_\sigma-c)_+!),\qquad
v_p(\ell!)=\lfloor\ell/p\rfloor+v_p(\lfloor\ell/p\rfloor!)
$$

The last factorial has valuation at most $v_p(A_\sigma)$ since $\lfloor\ell/p\rfloor\le c$ and $c!\mid A_\sigma$. After subtracting $y_\sigma$, the term besides the two valuation losses is $\bigl(\lfloor\ell/p\rfloor-n_{\operatorname{pr}_1\sigma}\bigr)^+$. Since $c\ge x^{42}$, this is bounded by the $e=1$ term of the forced valuation, using the nominal weight as an upper bound on the truncated input and a lower bound on the target degree. Sum over all places. [Lean source · The choice for large primes and factorial estimates](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=59#L46)

**The case $p\le k$.** Write $g$ for the place multiplier of $\operatorname{pr}_1$. Only in the inert case choose an odd exponent $0<i_\sigma<s$ from a thick place to a thick place. Then $\operatorname{pr}_{i_\sigma}$ is multiplication by $g^{i_\sigma}$. The scales give $2^s>(p+1)2s$, so the order of $g$ modulo $2^{s+1}$ exceeds $2s$. If $\sigma,g^i\sigma,g^j\sigma$ were thick with $0<i<j\le2s$, the three-term condition would make $g^i$ the identity modulo this modulus, a contradiction. Thus each source has at most one eligible exponent. If present take $y_\sigma=\lfloor n_\sigma/p^{i_\sigma}\rfloor$, and otherwise take zero.

If another positive source reaches the same target at a smaller odd exponent $j<i_\sigma$, it must equal $g^{i_\sigma-j}\sigma$, giving the excluded third thick place. Equal exponents force equal sources. Thus a place has at most one positive incoming term. A place with an incoming term cannot also send a positive pairing, since the two-step path would reach exponent $i_\sigma+i_t\le2s$, again violating the three-term condition. The floor enforces the capacity at an outgoing-only place. For an incoming-only place the endpoints have the same nominal weight, with $x^{42}\le w_\sigma$ and $p^{i_\sigma}\ge2$. Thus the incoming multiplicity fits within the target capacity. [Order bound modulo a power of two](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l86-two_pow_le_of_pow_eq_one) · [Comparing parameters on logarithmic scales](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l121-datale_of_haslogbound) · [Lean source · The three-term condition, uniqueness, and capacity](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=75#L60)

The filtered geometric sum gives $(1/(p-1)-\rho_p)n_\sigma$. Bound each term by the positive part, the selected $y_\sigma$, and the error $\delta_e=c/(p2^{e+1})$. For $e<s$ the scales give $2(b_2+a/x_1)\le\delta_e$. An inert thick-to-thick term is accounted for by $y_\sigma$, with floor error less than $1$. With a thin source the whole term is at most $a/x_1+x^{42}$. With a thin target the amount left after the forced positive part is also at most $a/x_1+x^{42}$. At the ramified prime, equality of the thick place classes and the preceding lemma exclude thick-to-thick terms. The ramified positive parts and geometric sum both carry the factor $1/2$.

For $e\ge s$, the bounds $n_\sigma\le2b$, $p\ge13$, $k\le2^s$, and $c\ge60b/k$ give $n_\sigma/p^e\le8b/(p4^e)\le\delta_e$. The total error is at most $\sum_{e\ge0}\delta_e=c/p$. Finally $c!\mid A_\sigma$, so $2v_p(A_\sigma)\ge2\lfloor c/p\rfloor\ge c/p+4b_2$, using $c/p\ge4(b_2+a/x_1)$ and $a/x_1\ge1$ for the last bound. Sum the estimates over the places. [Sum of the filtered geometric series](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l96-hassum_live_inv_pow) · [Same-class partners exclude the ramified prime](/proof/notes?file=src%2FNew%2FCurve%2FDepthPairs.lean#l18-datane_d_of_placeclass_eq) · [Lean source · Geometric sum and the errors at small and large exponents](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=92#L76)

[Lean source](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=92#L34)

### L101 exists_hasLargeSplit_of_pairs

Let $p$ be nonsplit, with $\Theta\in\mathrm{thetaProducts}(1,1)$ and $\Theta(0)=1$. Suppose one copy of $N$ bounds each coefficient of $\Theta$ and five bound those of $\Theta^{-1}$. This means each exponent splits into the stated number of summands with product of $N$-values at least the coefficient norm. Given admissible Frobenius pairs, put [Bounding coefficients by splitting exponents](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l26-iscarriedby) · [Conditions on the Frobenius pairs](/proof/notes?file=src%2FNew%2FCurve%2FDepthPairs.lean#l14-isfrobpacking)

$$
\tau=\sum_\sigma y_\sigma\,\delta_{\operatorname{pr}_{i_\sigma}\sigma},
\qquad b_0=\sum_\sigma y_\sigma p^{i_\sigma}\delta_\sigma ,
\qquad b=b_0+\tau\le n.
$$

At the normalizing scale $\varpi$ set $F=\Theta(\varpi z)$. With a chosen pairing, $p$ is inert, and the normal form gives $F=\exp(\kappa\Psi)V$ with $|\kappa|=p^{1-1/(p-1)}>1$. The constant terms give $V(0)=1$. Differentiate in the incoming variable for each pair. If $Q$ is the integral factor accumulated so far, then

$$
\partial_x(Q F)=\kappa R F,\qquad
R=Q\partial_x\Psi+\kappa^{-1}\bigl(\partial_xQ+Q\,\partial_xV/V\bigr).
$$

The second part is integral and reduces to zero because $|\kappa|>1$ and $V(0)=1$. Assign weight $1$ to the positive-multiplicity source variables and $p^{\max i}$ to all others, taking the maximum over all place exponents. The exact derivative support puts a term at exponent $p^{i_\sigma}$ of the chosen source variable in $\partial_x\bar\Psi$. Unselected variables cannot supply a term of equally low weight. For selected sources, smaller exponents are excluded by packing, and at the same exponent the partner map is injective. Thus the chosen term is uniquely lowest. Multiplying at each step preserves the unique lowest term and its nonzero coefficient. We get $\partial^\tau F=\kappa^{|\tau|}QF$, and the coefficient of $Q$ at $b_0$ is a unit. With no pairs take $Q=1$. [Exact derivative support for the theta product](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l86-parametersthetaproducts_normal_form) · [Lean source · Preserving the unique lowest term through differentiation](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=146#L128)

Use the coefficient at $b_0$ in $Q=(QF)F^{-1}$ and the ultrametric inequality to choose $\beta+\gamma=b_0$ for which the product of the norms of $(QF)_\beta$ and $(F^{-1})_\gamma$ is at least one. Express the former using $F_{\beta+\tau}$. Differentiation contributes $(\beta+\tau)!/\beta!$, whose norm is at most $|\tau!|_p$ because dividing by $\tau!$ gives a product of integer binomial coefficients. The product of the norms of $F_{\beta+\tau}$ and $(F^{-1})_\gamma$ is therefore at least $|\kappa|^{|\tau|}/|\tau!|_p$. Undo the scale. Since $\beta+\tau+\gamma=b$, this contributes $|\varpi|^{-|b|}=p^{\rho_p|b|}$. Join the one-part split for $\beta+\tau$ to the five-part split for $\gamma$, giving six parts of exponent $b$ with the required lower bound. The capacity gives $b,\tau\le n$, and summing the defining counts gives their total degrees. [Lean source · A term with large norm, the factorial estimate, and the six-part split](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=127#L107)

[Lean source](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=146#L101)
