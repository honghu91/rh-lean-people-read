# Theta under complex multiplication, Chowla–Selberg areas, and formal group coefficients

### L38 CMLattice.complex_multiplication_theta

Put $K=\mathbb Q(\sqrt{-d})$, with initial lattice $\Lambda_C=\Omega_0\mathcal O_K$, and let $D=C^\sigma$ be the Galois conjugate over $K$. Write $\Lambda_D=v\mathfrak a$. Squaring is bijective on the class group, so choose a nonzero integral ideal $\mathfrak c$ with $[\mathfrak c]^2=[\mathfrak a]$. Absorb a generator of the principal fractional ideal $\mathfrak c^2/\mathfrak a$ into the scale to get $\Lambda_D=v'\mathfrak c^2$. Put $e=N(\mathfrak c)>0$ and $\Omega=v'e$. The area formula gives $\mathrm{area}(D)=|\Omega|^2\sqrt d/2$. Since $e\in\mathfrak c$, we have $\Omega e=v'e^2\in\Lambda_D$. The lattice is contained in $\Omega e^{-1}\mathcal O_K$. [Bijectivity of squaring on the class group](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l43-quadfieldclassgroup_sq_bijective) · [Absorbing a generator of a principal fractional ideal](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l225-quadfieldexists_eq_scaledideal_mul_of_mk_eq_one)

For each finite set $S\subset K$, the conjugation theorem for twisted translations selects a period $u_S\in\Lambda_D$ giving all the Taylor series identities on $S$ simultaneously. Write $u_S=\Omega a_S$. Then $a_S\in e^{-1}\mathcal O_K$ and the translation point is $x\Omega a_S$. The finite adelic images of the $a_S$ lie in the compact set $e^{-1}\widehat{\mathcal O}_K$. The finite subsets ordered by inclusion form a directed set, so the net has a cluster point $\beta$. This gives the required family of multipliers and cluster point. [Conjugation theorem for twisted theta translations](/proof/notes?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean#l77-cmlatticeexists_taylorvia_twistedtranslate_theta) · [Lean source](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=55#L38)

### L60 hasSum_ideal_classes

For each fractional ideal representative $\mathfrak b_c$, send $y\in\mathfrak b_c$ to $(y)\mathfrak b_c^{-1}$. This is integral because $(y)\subseteq\mathfrak b_c$. Its absolute norm is $|N_{K/\mathbb Q}(y)|/N(\mathfrak b_c)$ by multiplicativity. Use HasSum.tsum_fiberwise to regroup each sum by the fibers of this map, then sum over the finite index set of $c$.

Fix a nonzero integral ideal $I$. The fiber is nonempty exactly when $I\mathfrak b_c$ is principal, which occurs for the unique $c$ representing $[I]^{-1}$. For a nonzero generator $z$, the generators are the distinct products $u z$ with $u\in\mathcal O_K^\times$. The constant sum on the fiber is $\operatorname{Nat.card}(\mathcal O_K^\times)f(NI)$ by tsum_const, which uses cardinality zero in the infinite case. For the zero ideal all terms vanish by $f(0)=0$. This gives the prescribed weights and total $\sum_c S_c$. [Lean source](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=76#L60)

### L82 CMLattice.chowla_selberg

Let $h$ be the class number and $k=2/\sqrt d$. Choose one fractional ideal $\mathfrak a_c$ per class and replace it by $\mathfrak b_c=\mathfrak a_{c^2}/\mathfrak a_c$. Each $\mathfrak b_c$ still represents $c$. Since squaring permutes the classes, these ideals multiply to the unit ideal. Take CM data $D_c$ with lattice $u_c\mathfrak b_c\Lambda_C$ and choose
$$
u^{12h}=\prod_c u_c^{12}\Delta(D_c),\qquad \Delta(D_c)=a_1(D_c)^4-64.
$$
The exponent is positive since $h>0$, so a root exists. At any given $p$-adic embedding each discriminant has norm $1$. Isogeny integrality puts every element of each $u_c\mathfrak b_c$ in the valuation ring. Since $\prod_c\mathfrak b_c=(1)$, the image of $\prod_c u_c$ is integral. The reverse lattice relations give integrality of the inverse factors in the same way, so the image of $\prod_c u_c^{-1}$ is integral. Therefore $\prod_c u_c$ has norm $1$, and the defining identity for $u^{12h}$ gives $\|\iota_p u\|=1$. [Local unit property of the curve discriminant](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l106-cmlatticenorm_disc_eq_one) · [Integrality of isogeny multipliers](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l163-cmlatticenorm_le_one_of_isogeny)

For every $\sigma$, conjugate both lattice inclusions to obtain $\Lambda_{D_c^\sigma}=\sigma(u_c)\mathfrak b_c\Lambda_{C^\sigma}$. The fractional ideal parts still run once through the classes. Combine the area formula, $\prod_c N(\mathfrak b_c)=1$, and the identity for $u^{12h}$ to obtain [Conjugating the lattice inclusion for an isogeny](/proof/notes?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean#l19-conj_isogeny_mem_lattice)
$$
\prod_c \mathrm{area}(D_c^\sigma)|\Delta(D_c^\sigma)|^{1/6}
=\left(\mathrm{area}(C^\sigma)|\sigma u|^2\right)^h.
$$
For example, raising both sides to the sixth power verifies the equality factor by factor, and both sides are positive.

Apply Kronecker's first limit formula to each lattice of $E_c=D_c^\sigma$ and write $F_c(s)$ for the resulting function. Its value at $1$ is $\pi k$ and its right derivative is $\pi k$ times [Kronecker's first limit formula](/proof/notes?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean#l25-kronecker_limit)
$$
2\gamma-\log\!\frac{\mathrm{area}(E_c)}{k\pi^2}-\tfrac16\log|\Delta(E_c)|.
$$
For $1<s<2$, the area formula writes the normalized squared lengths for each lattice as $|N(y)|/N(\mathfrak b)$. By L60 and quadratic zeta factorization, $\sum_c F_c(s)=w\,\zeta_1(s)L(s,\chi_K)$, where $w=|\mathcal O_K^\times|$ and $\zeta_1(s)=(s-1)\zeta(s)$. Comparing the continuous values at $1$ gives $w L(1,\chi_K)=h\pi k$. Comparing right derivatives and using $\zeta_1'(1)=\gamma$ gives $\gamma+\operatorname{Re}(L'/L)(1,\chi_K)$ as the average of the displayed bracketed terms. Take logarithms of the product identity for areas and substitute this average to obtain [Zeta factorization for the quadratic field](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l63-quadfieldeulerprod_one_eq_zeta_mul)
$$
\log\!\left(\mathrm{area}(C^\sigma)|\sigma u|^2\right)
=\gamma-\operatorname{Re}(L'/L)(1,\chi_K)+\log(k\pi^2).
$$
The areas are positive, and the discriminants and $u$ are nonzero. The logarithms are therefore defined. Exponentiation gives the asserted constant. [Lean source](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=128#L82)

### L135 CMLattice.one_le_norm_coeff_translatedWp_nonsplit

Let $h$ denote the hypothesis that the derivative of every series in $\mathcal O[[\phi]]$ has coefficient at $X^{p-1}$ of norm less than one. Put $x=\operatorname{taylorVia}_{\iota_p}(\mathrm{translatedWp})$, let $y$ be the corresponding derivative-coordinate series, and set $A=\iota_p(a_1)$. The constant terms vanish and $y_1=1$. The curve and differentiation identities give $x'=2y+Ax$ and $y'=1+3x^2-Ay$. Thus $x$ is divisible by $X^2$ with $x_2=1$. If $p=2$, apply $h$ to $-y$, whose derivative has degree-one coefficient $A$, to get $|A|_p<1$. Since $|2|_p<1$, it follows that $|A^4-64|_p<1$, contrary to the discriminant being a unit. Thus $p=2m+1$ is odd.

If $|[X^{p-1}]x|_p<1$, prove by induction for all $j\le m$ that $|[X^{p-1}]x^j|_p<1$. The cases $j=0,1$ hold by positivity of the coefficient degree and the assumption. The curve equation gives $(x')^2=4x^3+A^2x^2+4x$, and differentiation gives $x''=6x^2+A^2x+2$. Hence
$$
(x^n x')'-(n+1)A^2 x^{n+1}-(4n+2)x^n=(4n+6)x^{n+2}.
$$
When $n+2\le m$, the prime $p$ does not divide $4n+6=2(2n+3)$, so this scalar has norm $1$. The series $x^n x'$ belongs to $\mathcal O[[\phi]]$. By $h$ the selected coefficient of its derivative has norm less than $1$. The other two terms also have norm less than $1$ there, by the induction hypotheses and integrality of their scalars. The ultrametric triangle inequality completes the induction. But $[X^{p-1}]x^m=x_2^m=1$, a contradiction. Hence $|[X^{p-1}]x|_p\ge1$.

Set $a=\iota_p(\sqrt{-d})$. The CM theta logarithm theorem gives $L''=L_2+x$. Since $\sqrt{-d}$ is integral, $f=(d L-L(aX))'\in\mathcal O[[\phi]]$. Using $a^2=-d$, the coefficient of $X^{p-1}$ in $f'$ is $d(1+a^{p-1})[X^{p-1}]x$. The degree is positive, so $L_2$ does not contribute. If $\chi_K(p)=1$, the Legendre-symbol identity gives $\bar a^{p-1}=1$ in the residue field. Thus $\bar a\ne0$ and $d(1+a^{p-1})$ is a unit, using the odd residue characteristic $p$. This contradicts $h$ and the coefficient lower bound just proved. [Integrality properties of the CM theta logarithm](/proof/notes?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean#l144-cmlatticeexists_log_theta) · [Legendre-symbol formula for the square root](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l45-quadfieldlegendresym_eq_pow_of_sq_eq_neg) · [Lean source](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=161#L135)

### L172 CMLattice.exists_unit_coeff_degree_le

Write $x=\xi(Z)$, where $\xi$ is the translated Weierstrass series after taking coefficients via $\iota_p$. The coefficients of $x$ are integral by $h_Z$. Substitute $Z$ into $y^2+a_1xy=x^3+x$ and compare quadratic coefficients. The linear coefficient of $y=\phi(Z)$ is $1$, and the constant and linear coefficients of $x$ are zero. Hence $[X^2]x=1$, so the residual series $\bar x$ has order exactly two.

Pullback along the degree-$q$ isogeny makes $\sigma(az)^2$ a degree-$2q$ section. Its monomial height bound and the theta polynomial expansion theorem give a polynomial $Q$ with locally integral coefficients and the identity [Theta polynomial expansion for a section with a height bound](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l85-cmlatticeexists_eq_theta_pow_mul_of_norm_le)
$$
\sigma(az)^2=\theta(z)^{2q}Q(\xi(z))
$$
This holds on Taylor series at zero, and the special value formula for even sections gives $\sigma(at)^2=Q_q\sigma(t)^{2q}$. To see that $Q_q$ is a local unit, use that $\theta(az)$ is a degree-$q$ section and $\chi(2t)=-1$. Its period law at $-t$, together with evenness and odd $q$, gives $\theta(at)=0$. The same period law at $0$, compared with that for $\theta^q$, gives $\theta(2at)=\theta(2t)^q$. Using $\theta(2z)=\theta(z)^4-\sigma(z)^4$ and $\theta(t)=\theta(at)=0$ gives $\sigma(at)^4=\sigma(t)^{4q}$. Since $\sigma(t)\ne0$, we have $Q_q^2=1$. Let $R$ be the integral polynomial obtained from $Q$ via $\iota_p$. Thus the degree-$q$ coefficient of $\bar R$ is nonzero.

By integrality under isogeny rescaling, the Taylor series quotient $\theta(aX)/\theta(X)^q$ belongs to $\mathcal O[[\phi]]$. Substitute $Z$ to get an integral series $v$. Substitute $Z$ in $\sigma^2=\theta^2\xi$ and the preceding polynomial identity. Use $Z(g)=\iota_p(a) Z$ and cancel the theta powers with constant coefficient $1$ to obtain $x(g)v^2=R(x)$. Thus $\bar x(\bar g)\mid\bar R(\bar x)$ in the residue-field power series ring. The degree-$q$ coefficient of $\bar R$ is nonzero, giving $\bar R\mid X^q$. Substitution of $\bar x$ gives $\bar R(\bar x)\mid\bar x^q$, and since $\bar x$ has order two, $\bar x^q\mid X^{2q}$. If all coefficients of $g$ through degree $q$ were nonunits, they would reduce to zero. Then $X^{q+1}\mid\bar g$ and hence $X^{2(q+1)}\mid\bar x(\bar g)$. This contradicts $\bar x(\bar g)\mid X^{2q}$. [Integrality of the parameter and theta quotient after isogeny rescaling](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l149-cmlatticerescale_translatedwpderiv_mem) · [Lean source](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=204#L172)
