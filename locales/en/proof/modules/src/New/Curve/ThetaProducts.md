# Frobenius pairings in theta products along tight frames

### L19 sum_pow_eq_zero_of_null

Work in characteristic $p$, where either $e=2$ or $e=1$ and the condition $\rho$ holds. Suppose $\sum_i L_i^{p^j}L_i=0$ for odd $j$, and for all $j$ if $\rho$ holds. Iterate $t_i-t_i^{p^e}=L_i$. Since $t_i^{p^n}=0$ for $n\ge B$, we have $t_i=\sum_{a<B}L_i^{p^{ea}}$. Expand $t_i^{p+1}$ and $t_i^{p+p^e}$ accordingly and sum over $i$. Each resulting sum has the form

$$
\sum_i L_i^{p^a}L_i^{p^b}
=\left(\sum_i L_i^{p^{|a-b|}}L_i\right)^{p^{\min(a,b)}}.
$$

For $e=2$, the two Frobenius exponents in each term have opposite parity, so $|a-b|$ is odd. For $e=1$ with $\rho$, the hypothesis allows every exponent difference. Thus each inner sum vanishes, giving both desired power-sum identities. [Lean source · Iteration and the Frobenius map in characteristic $p$](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=25#L16)

### L30 coeff_sum_frob_ne_zero_iff

Iterate the identity $t_i-t_i^{p^2}=\sum_v r_{vi}X_{v,c}$ using the $p^2$th power. The constant term of $t_i$ is zero, so sufficiently high powers give no contribution in any fixed degree. The $p$th power is

$$
t_i^p=\sum_{a\ge0}\sum_v r_{vi}^{p^{2a+1}}\,X_{v,c}^{p^{2a+1}} .
$$

Multiply by $r_{xi}$ and sum over $i$. Distinct pairs $(a,v)$ give distinct monomials. Hence the coefficient is nonzero exactly when the pairing sum $\sum_i r_{vi}^{p^{2a+1}}r_{xi}$ is nonzero. [Lean source · Truncating at a fixed degree and comparing coefficients](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=39#L27)

### L48 Parameters.thetaProducts

Take a tight frame $w_i$ of length $M$. For each frame index $i$ and column $k$, take the Taylor series of the translated theta section $U_{y_{ik}}\theta$ on the curve and substitute the linear form $\sum_\tau\iota_p(b\,\overline{\Phi_\tau(w_i)})z_{\tau k}$. Multiply all these factors. Require $p\nmid Mn$, $|\iota_p(b)|=r$, and $n\delta y_{ik}$ in the curve lattice. These products form $\mathrm{thetaProducts}(\delta,r)$. [Lean source · Frames, translations, and the product conditions](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=51#L45)

### L57 Parameters.exists_frame_rows_frob

Suppose $p$ is nonsplit and $\beta$ lies in the valuation ring at $p$. Each prime factor of $N_1$ splits in the base field, so $N_1$ is a $p$-adic unit. Frame integrality makes $N_1 w_i$ an algebraic integer, so $z_{\tau i}=\beta\iota_p(\overline{\Phi_\tau(w_i)})$ is integral. Take any coefficient map to a ring of characteristic $p$ that kills elements of norm at most $p^{((p/d)-1)/2}$. For odd $j$, and for all $j$ if $p=d$, Frobenius sends the $p^j$th power of the conjugated coordinate to the unconjugated coordinate at $\operatorname{pr}_j(\tau)=(-p^j)\tau$. In the ramified case the map kills $\sqrt{-d}$ of norm $p^{-1/2}$, so conjugation on the base field gives the same value. Hermitian orthogonality of the tight frame gives

$$
\sum_i \bar z_{\tau i}^{p^j}\bar z_{\tau' i}
=\mathbf1_{\tau'=\operatorname{pr}_j(\tau)}\,
\bar\beta^{p^j+1}\,M .
$$

The bars denote images under the coefficient map. Clear denominators with $N_1$ before applying Frobenius and then cancel it because it remains a unit. [Lean source · Clearing denominators before applying Frobenius and frame orthogonality](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=77#L53)

### L86 Parameters.thetaProducts_normal_form

**Normalizing the factors.** At a nonsplit $p$, the formal parameter theorem for the curve gives $\varpi,\pi$ with $|\varpi|=p^{-\rho_p}$ and $|\pi|=p^{((p/d)-1)/2}$. For $\Theta\in\mathrm{thetaProducts}(1,r)$ with $r\le1$, each translated one-variable factor becomes $\exp(\kappa\psi)$ times an integral series at scale $\varpi$. Absorb the unit scaling into the common factor $\beta$ of the frame coordinates. Substitute each linear form $\ell_{ik}$ into $\psi$ and sum to get $\Psi$ with constant term zero. The product of the integral factors is $V$, giving $\Theta(\varpi z)=\exp(\kappa\Psi(z))V(z)$. [Normal form on the CM curve](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l132-cmlatticeexists_formal_parameter) · [Lean source · Expanding the product along the frame](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=107#L79)

**Integrality under vanishing pairings.** Substitute integral series $Z$ with zero constant terms. For a target coefficient of total degree at most $B$, reduce modulo $\pi$ and truncate to exponents coordinatewise at most the target exponent. This quotient has characteristic $p$. Each substituted $S_i$ satisfies $S_i-S_i^{p^e}=\ell_i(Z)$, and sufficiently high Frobenius powers vanish after truncation. Expand $\sum_i\ell_i(Z)^{p^j+1}$ using the frame pairing formula to get a constant times the place-pairing sum. For $j\le\lfloor\log_p B\rfloor$ of the permitted parity, the pairing sum vanishes by hypothesis. Larger $j$ give degrees above the cutoff. The power-sum lemma gives $\sum_i S_i^{p+1}=\sum_i S_i^{p+p^e}=0$. The pairing at $j=0$ kills the extra square term in the ramified case.

Hence the coefficients of $\Psi(Z)$ in the chosen range are divisible by $\pi$. Since $\|\kappa\|=p^{(1-(p/d))/2-1/(p-1)}$, we have $|\kappa\pi|=p^{-1/(p-1)}$. The bound $|n!|_p\ge p^{-n/(p-1)}$ makes each term $(\kappa\Psi(Z))^n/n!$ integral in that range. Multiplying by the integral factor $V(Z)$ proves the truncated integrality. [Integrality condition for vanishing pairings](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l101-isintegralonnullcone) · [Vanishing power sums from vanishing pairings](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l19-sum_pow_eq_zero_of_null) · [Lean source · The truncated quotient and vanishing pairings](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=127#L108) · [Lean source · The factorial bound for the exponential](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=135#L128)

**Derivative support in the inert case with $r=1$.** Now $e=2$ and the square term vanishes. After reduction, $S^{p+p^2}$ has zero derivative, while $S^{p+1}$ has derivative $S^p dS$ and $dS=d\ell$. Thus $\partial_x\bar\Psi$ is a unit factor times $\sum_i r_{xi}S_i^p$. The Frobenius coefficient formula and tight-frame pairing show that the nonzero monomials are precisely $z_y^{p^j}$ with $j$ odd, $\operatorname{pr}_j(y)$ the place of $x$, and the same column index. The coefficients are units because $r=1$, $p\nmid M$, and the one-variable normal form has unit $u_1$. [Exact coefficients of the Frobenius powers](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l30-coeff_sum_frob_ne_zero_iff) · [Tight-frame pairing formula](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l57-parametersexists_frame_rows_frob) · [Lean source · Differentiating and identifying the support by frame orthogonality](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=143#L136)

[Lean source](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=143#L86)
