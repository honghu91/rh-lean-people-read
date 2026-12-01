# Orbital integrals, the root cone, and formal degree

Let $N$ be the number of coordinates, $G=U(\operatorname{diag}\varepsilon)$, $K$ its maximal compact subgroup, and $l=2\lambda$. Write $m_\nu$ for a product of weight minors, $\Lambda=\lambda+\rho-2\rho_c$ for the weight of the lowest $K$-type, and $\mu=\lambda+\rho$ for the shifted parameter. Use the parameter and Haar normalizations of the coefficient construction. [Discrete series coefficients and formal degree](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l118-hcparamformaldegree) · [Weyl characters and $K$-type multiplicities](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean)

### L28 Orbital.IsConeSeriesMultiple

Given an exponent $a$ and Laurent polynomials $D,P$, require a coefficient function $t$ on integer exponents with $P_\gamma=\sum_\beta D_\beta t(\gamma-\beta)$ and $t(a)=1$. If $t(\gamma)\ne0$, the exponent $\gamma$ must occur in the support of an alternant whose starting exponent $\xi$ satisfies $\xi-a$ in the root cone. The support of $D$ is finite, so the convolution defining each coefficient is a finite sum. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=29#L26)

### L36 Orbital.exists_laurent_orbital_integral

Assume gap $500N^3+10N^5$. Write $V_c$ for the product over the positive compact roots, $\delta_c$ for its leading exponent, and $D$ for the product over the reversed noncompact roots raised to $M=4N^2+1$. When there are no repeated coordinates in any same-sign block, take an integer exponent $\gamma$, use a sign-preserving permutation to put it in the form $\nu+\delta_c$ with dominant weight, with associated permutation sign $s_\gamma$. Set $s_\gamma=0$ for repeated coordinates in a same-sign block. Put $X_\gamma=s_\gamma\chi_\nu$. By the compact Weyl formula, the torus restriction of $V_c X_\gamma$ is the alternant of $\gamma$. For a Laurent polynomial $Q$, the corresponding linear combination of $X_\gamma$ is a continuous class function. After multiplying by $V_c$, its torus restriction is the Weyl antisymmetrization of $Q$. In particular, apply this to $Q=V_cR$. The antisymmetry of $V_c$ makes the resulting class function restrict to the Weyl symmetrization of $R$. [Passage from exponents to dominant weights](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l127-orbitalexists_sign_iskdominant) · [Compact Weyl character formula](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean#l43-orbitalweyl_character_ktypechar) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=68#L31)

Let $\varphi$ be continuous and suppose the class function $d$ restricts to the Laurent polynomial $D$ on the torus. Then

$$
\langle X_\gamma,d\varphi\rangle_K
=\sum_\beta D_\beta \langle X_{\gamma-\beta},\varphi\rangle_K .
$$

Move the multiplication operator by taking $\bar d$ in the first argument. On the unit circle, conjugation negates monomial exponents. Multiplication by $\bar d$ commutes with Weyl antisymmetrization because $d$ is a class function, so multiplication by the conjugate of the torus polynomial $D$ gives the indicated shift of the exponent in the first argument. The averaging identity for the zero weight and the Weyl denominator formula then give $\langle X_\gamma,X_\eta\rangle$ as the coefficient at $\gamma$ in the alternant of $\eta$. Thus the dominant characters $\chi_\nu$ form an orthonormal family. Laurent polynomials approximate continuous functions uniformly on the torus. Weyl averaging preserves approximation to an invariant function, and the averaged polynomials have the class-function representations just constructed. Hence the characters span a dense subspace of the continuous class functions. [Torus approximation and determination by coefficients](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l82-orbitaldenserange_toruseval) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=85#L69)

For integration over $g$, write $k\in K$ as $y\operatorname{diag}(x)y^{-1}$. Set $u=y^{-1}g$ and $z=u^{-1}\operatorname{diag}(x)u$, and let $p,q$ be the positive and negative block sizes. For $F(T)=\prod_{\varepsilon_j=-1}(T-x_j)$, the matrix $F(\operatorname{diag}x)$ is supported on the positive block. The modulus of the positive-block determinant of $F(z)$ is therefore

$$
|\det \operatorname{blockDiag}(u)|
\prod_{\varepsilon_i=1,\ \varepsilon_j=-1}|x_i-x_j|.
$$

The two positive-block determinants from $u$ and $u^{-1}$ are conjugate by the unitary relation. The product of their moduli equals the modulus of the block-diagonal determinant. Also $\|F(z)\|\le(2\|z\|)^q$, so the modulus of its positive-block determinant is at most $(2\|z\|)^{pq}$. The block-diagonal determinant has modulus at least $(\|u\|/2)^2$. The noncompact root product is thus bounded by $(2\|z\|)^{pq}(2/\|u\|)^2$. With decay exponent $pqM$ for $\psi_\lambda(z)$, the factor $\|z\|^{pqM}$ cancels. This gives $|D(x)\psi_\lambda(g^{-1}kg)|\le 2^{2pqM}(2/\|g\|)^{2M}$, because $y$ is standard unitary. The bound is uniform in $k$ and $2M>8N^2+1$, so it is integrable in $g$. [Decay of the coefficient](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l52-norm_dscoeff_le_pow) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=105#L86)

Set $h(k)=\deg_\lambda\int_G d(k)\psi_\lambda(g^{-1}kg)\,dg$. The uniform integrable bound gives continuity, and a Haar change of variables gives conjugation invariance. Integrate over $g$ in the coefficient-shift formula and apply the $K$-type multiplicity theorem to get

$$
\langle X_\gamma,h\rangle_K
=\sum_\beta D_\beta t(\gamma-\beta),\qquad
t(\gamma)=s_\gamma\,m(\nu_\gamma),
$$

Here $m(\nu)$ is a nonnegative integer multiplicity. The coefficients of $D$ are integers, so the coefficients of $h$ in the orthonormal character family are integers as well. They are square summable by Bessel's inequality, hence only finitely many are nonzero. Density among class functions and full support of Haar measure imply that $h$ equals the corresponding finite character sum. Multiplying by $V_c$ yields an antisymmetric Laurent polynomial $P$ whose torus restriction is $V_cD$ times the normalized orbital integral. The lowest weight has multiplicity one, giving $t(\Lambda+\delta_c)=1$. A nonzero multiplicity requires $\nu-\Lambda$ in the root cone, giving the required alternant support for $t$. [Integer multiplicities and the root cone for compact types](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean#l128-orbitalexists_ktype_multiplicity) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=135#L106)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=135#L36)

### L147 Orbital.offOrbitIntegral

In the compact unitary group $U(N)$ take the complement of the triangular open orbit attached to the signed unitary group. Given a matrix $A$, integrate $m_{-\Lambda_0}(k^*Jk)/m_{-\mu}(k^*Ak)$ over this complement, where $J=\operatorname{diag}\varepsilon$ and $\Lambda_0=\lambda-\rho$ is the lowest weight for the compact form. Denote the integral by $\operatorname{Off}(A)$. [Definition of the triangular open orbit](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l16-openorbit) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=149#L145)

### L154 Orbital.orbital_eq_char_sub_offOrbitIntegral

Suppose the torus point $x$ makes $A=Jx$ strictly accretive. On the invertible matrices take

$$
F(y)=m_{-\Lambda_0}(y^*Jy)/m_{-\mu}(y^*Ay).
$$

For an upper triangular $b$ in the ordering of $l$, the substitution $y\mapsto yb$ multiplies both matrices on the left by $b^*$ and on the right by $b$. The triangular weight laws give $F(yb)=|\operatorname{diagChar}_{2\rho}(b)|^2F(y)$ since $\mu-\Lambda_0=2\rho$. Thus the open-orbit change of variables gives $\int_G F=\int_{U(N)}F-\operatorname{Off}(A)$. [Open-orbit change of variables](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l93-integral_haar_eq_integral_openorbit) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=175#L151)

For $g\in G$, use the block-diagonal factor $J$ when computing $\psi_\lambda(g^{-1}xg)$. The remaining factor $g^*Ag$ is strictly accretive. In the numerator $m_\Lambda(Jk)$ equals $m_\Lambda(J)m_\Lambda(k)$. Expand the integral and use the Haar substitution $gk$. The factor $|m_\Lambda(k)|^2/c_\Lambda$ integrates to one on $K$, giving

$$
\int_G F=\sigma\int_G\psi_\lambda(g^{-1}xg)\,dg,\qquad
\sigma=m_{-\Lambda_0}(J)/m_\Lambda(J).
$$

The diagonal entries of $J$ are $\pm1$, so $|\sigma|=1$. [Factorization independence of the Flensted–Jensen integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l121-dscoeff_eq_flenstedjensen) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=183#L177)

On the full compact group, evaluate $\psi_{\lambda,\mathrm{comp}}(y^{-1}xy)$ with block factor $y^{-1}J^{-1}y$ and strictly accretive remaining factor $y^{-1}Ay$. Expand the Flensted–Jensen integral and set $v=yk$, so the denominator depends only on $v$. The weight projection integral in $k$ replaces the product of the two numerator factors by $c_{\Lambda_0}m_{\Lambda_0}(v^{-1}J^{-1}v)$. The negative-weight formula makes the remaining integral $\int_{U(N)}F$. On the compact group the coefficient $\psi$ equals $m_{\Lambda_0}$, so the initial conjugation average is $c_{\Lambda_0}\chi_{\Lambda_0}(x)$. Substituting these two expressions gives the compact character minus the integral over the complement of the open orbit. [Weight projection integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l191-isholofweightintegral_mul_conj_weightminors) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=192#L184)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=192#L154)

### L199 Orbital.coeff_eq_zero_of_low_level

Suppose $P(x)=Q(x)\operatorname{Off}(Jx)$ on the torus points with $Jx$ strictly accretive. Choose integer order coordinates $o$ with $o_i<o_j$ whenever $l_i>l_j$, and put $L=\langle o,\mu\rangle+h$. Suppose a nonzero coefficient of $P$ occurs at a level strictly below the level of every support exponent of the other polynomial shifted by this constant. Then the least level $b=\min_{\gamma:P_\gamma\ne0}\langle o,\gamma\rangle$ also satisfies that bound. Each exponent $\beta$ of $Q$ therefore has $\langle o,\beta\rangle+L>b$. We prove that the coefficients of $P$ at level $b$ all vanish, a contradiction. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=210#L196)

Fix any integer perturbation vector $e$ and set $A(z)=\operatorname{diag}(z^{so_i+e_i})$ for a sufficiently large natural number $s$. For $z$ on the unit circle near $z=1$, this gives the torus point $x_i=\varepsilon_i z^{so_i+e_i}$ and $A(z)$ is strictly accretive. The complement integral is analytic in $A$ on the accretive domain. Its denominator minors are nonzero there, and the compact integration parameters allow local analytic integration. Both sides of the one-variable equality are analytic near the positive real axis, where these diagonal matrices are positive. The equality on the unit circle accumulating at one extends by the identity theorem along the positive axis to $z=1/2$. Evaluating at $1/2$, set $t=2^{-s}$. The monomial factor involving $s$ is $t^{\langle o,\gamma\rangle}$, and the perturbation contributes $2^{-\langle e,\gamma\rangle}$. [Lean source · Analytic continuation along the diagonal curve](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=231#L222) · [Lean source · Evaluation of the Laurent polynomials](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=243#L241)

Every $k$ outside the open orbit has a nonzero cross-sign entry $k_{ij}$, since block-diagonal compact elements belong to the open orbit. The complement is compact. Hence there is a single positive constant $r$ valid for every $k$, using an entry of that kind to give

$$
|k_{ij}|^{2h}2^{\langle e,\mu\rangle-Ch}
\ \ge\ r\,|m_{-\Lambda_0}(k^*Jk)|,
$$

Here $C\ge2\max_i|e_i|$. Apply the weight-minor estimate for diagonal congruence with slope gaps to the denominator. Use weight $-\mu$, diagonal exponent $-(so+e)$, and scale $s-C$. The cross-sign gaps of $\mu$ are at least $h$, and the strict ordering of $o$ gives the corresponding inequalities for the diagonal exponents. Thus $|m_{-\mu}(k^*A(1/2)k)|$ bounds the left side of the displayed inequality times $2^{sL}$ from below. Integrating yields $|\operatorname{Off}(A(1/2))|\le r^{-1}t^L$. [Lower bound for weight minors under diagonal congruence](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l144-le_norm_weightminors_twopowdiagconj) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=240#L210)

Multiply $P=Q\operatorname{Off}$ by $t^{-b}$ and let $t\to0$. The right side tends to zero, since each exponent of $Q$ satisfies $\langle o,\beta\rangle+L-b>0$. On the left only the terms at level $b$ remain, so for every $e$ we get

$$
\sum_{\langle o,\gamma\rangle=b}P_\gamma\,m_\gamma(J)\,2^{-\langle e,\gamma\rangle}=0 .
$$

As $e$ varies, the functions $2^{-\langle e,\gamma\rangle}$ are distinct multiplicative characters, hence linearly independent. All $m_\gamma(J)$ are nonzero. Every coefficient at level $b$ therefore vanishes, contradicting its choice. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=221#L203)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=243#L199)

### L252 Orbital.dotProduct_add_gain_le_comp_perm

Suppose larger $b_i$ are paired with strictly smaller $o_i$. The coordinates of $o$ are integers, so increasing or decreasing one coordinate $o_i$ by one still leaves the order weakly opposite. Apply the rearrangement inequality to each of the modified vectors $o$ to get

$$
\langle o,b\circ w\rangle-\langle o,b\rangle
\ge b_i-b_{w(i)},\qquad
\langle o,b\circ w\rangle-\langle o,b\rangle
\ge -(b_i-b_{w(i)}).
$$

Take the larger of the two lower bounds to obtain the absolute-value gain. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=256#L250)

### L265 Orbital.harish_chandra_degree_and_orbital

Set $h_0=500N^3+10N^5$ and $M=4N^2$. Put $o_i=\#\{j:l_j>l_i\}$ and $\kappa=\mu+o=\lambda+(N-1)/2$. Let $D$ be the product over the reversed noncompact roots, $\delta$ its leading exponent, and $s=(-1)^{pq}$ the sign of reversing all noncompact roots. Then $D=s V_{\mathrm{nc}}$. Put $b=\kappa+M\delta$. Counting compact and noncompact roots gives $\Lambda+\delta_c=\kappa-\delta$, and adding the full compact root rank to the lowest weight of the compact form gives $\kappa$. Write

$$
E_\varepsilon=D^M\operatorname{alternant}_\varepsilon(\kappa),
\qquad E_1=D^M\operatorname{alternant}_1(\kappa),
\qquad c=\deg_\lambda\,c_{\Lambda_0}s/\sigma .
$$

At torus points with $Jx$ strictly accretive, substitute $P=V_cD^{M+1}\deg_\lambda\int\psi_\lambda$ and the orbital integral formula. Since $V_cD=sV_{\rm all}$, this yields

$$
P-cE_1=-\frac{\deg_\lambda s}{\sigma}\,V_{\rm all}D^M\operatorname{Off}(Jx).
$$

Here $V_{\rm all}$ is the Weyl denominator for all compact-form roots. [Laurent polynomial representation of the orbital integral](#l36-orbitalexists_laurent_orbital_integral) · [Subtracting the integral on the complement of the open orbit](#l154-orbitalorbital_eq_char_sub_offorbitintegral) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=287#L258)

Grade the exponents by $\langle o,\gamma\rangle$. The two terms of each linear root factor have degrees differing by at most $N-1$. Counting the factors gives $(M+1)N^3<h_0$ as a bound on the drop from the leading term of $V_{\rm all}D^M$ to any term in its support. The leading exponent of $V_{\rm all}$ is the full reversed-root rank $o$. Its leading degree together with that of $D^M$, plus $\langle o,\mu\rangle$, is exactly $\langle o,b\rangle$. The low-level vanishing lemma applied to the preceding equality therefore makes every coefficient of $P-cE_1$ at level at most $\langle o,b\rangle$ vanish. [Leading terms of the root products](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l58-orbitalrootprod_mem_leadingmonomials) · [Vanishing at low levels](#l199-orbitalcoeff_eq_zero_of_low_level) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=293#L288)

The extra permutations in $E_1$ change signs. For each such $w$ there is an $i$ of opposite sign to $w(i)$, giving $|\kappa_i-\kappa_{w(i)}|\ge h_0$. The strengthened rearrangement inequality gives $\langle o,\kappa\circ w\rangle\ge\langle o,\kappa\rangle+h_0$. Every support term of $D^M$ drops by less than $h_0$ from its leading level, so these permutations contribute strictly above $\langle o,b\rangle$. Thus the low-level coefficients of $P$ and $cE_\varepsilon$ agree. [Rearrangement inequality with a gain](#l252-orbitaldotproduct_add_gain_le_comp_perm) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=342#L332)

To determine all coefficients from the low levels, use the root-cone convolution for $P$. Suppose a term comes from an exponent $\beta$ of $D^k$ and a coefficient-function exponent $\gamma-\beta$. The root-cone condition gives a sign-preserving $w$ for which the level of $(\gamma-\beta)\circ w$ is at most the level of the starting exponent $a$. The same permutation preserves $D$, so $\beta\circ w$ is still an exponent of $D^k$. Its level is at most $\langle o,k\delta\rangle$, with equality only at exponent $k\delta$. For $P$ use $k=M+1$ and $a=\kappa-\delta$, and for $E_\varepsilon$ use $k=M$ and $a=\kappa$. In both cases $a+k\delta=b$, so a sign-preserving permutation brings each nonzero coefficient to a low level. The Weyl antisymmetry of the two polynomials therefore gives $P=cE_\varepsilon$. [Root-cone convolution condition](#l28-orbitalisconeseriesmultiple) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=317#L298)

Now take exponent $b$. Its coordinates are strictly ordered by $l$. When $\kappa_i-\kappa_j>MN$, the difference exceeds the possible change from $M\delta$. When the positive difference is at most $MN$, the gap condition makes the two signs equal and excludes an intervening parameter of opposite sign, so the two coordinates of $\delta$ agree. For $w\ne1$, the rearrangement gain thus gives the level of $b\circ w$ strictly above $\langle o,b\rangle$. A nonzero contribution to the convolution at this exponent must have $w=1$ and $\beta=k\delta$. Therefore $P_b=(E_\varepsilon)_b=1$. From $P=cE_\varepsilon$ we get $c=1$. Taking moduli gives $\deg_\lambda=c_{\Lambda_0}^{-1}$, which by the Weyl dimension formula is $\prod_{\lambda_j<\lambda_i}(\lambda_i-\lambda_j)/\prod_{r<N}r!$. [Weyl dimension formula](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l115-weyl_dimension_formula) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=322#L294)

Finally let the coordinates of $x$ be distinct and set $\Theta(x)=\deg_\lambda\int_G\psi_\lambda(g^{-1}xg)\,dg$. Cancel $D^M$ in $P=E_\varepsilon$ to get $sV_{\rm all}(x)\Theta(x)=\operatorname{alternant}_\varepsilon(\kappa)(x)$. Replace $x$ by $x\circ\tau$ and sum over all permutations after multiplying by their signs. The factor from permuting $V_{\rm all}$ is $\operatorname{sgn}(\tau)$. Expanding the alternant, each full permutation occurs $|W_K|$ times, once for every sign-preserving permutation it can be paired with. Thus

$$
sV_{\rm all}(x)\sum_\tau\Theta(x\circ\tau)
=|W_K|\,\operatorname{alternant}_1(\kappa)(x).
$$

Since $V_{\rm all}(x)\ne0$, divide by it and apply the full compact Weyl formula to get $|W_K|\chi_{\Lambda_0}(x)$ on the right. Conjugating identifies $\deg_\lambda\overline{\psi_\lambda}$ with $e_\lambda$ and gives the asserted stable sum of orbital integrals. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=331#L318)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=342#L265)
