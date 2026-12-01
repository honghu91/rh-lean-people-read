# Sparse theta sums and isolation near a maximum

Use finite Fourier averaging to express the theta kernel as a real matrix coefficient plus a decaying tail. Circle averaging and holomorphic reproduction then detect the approximation at a point near maximum modulus. [Application of the sparse approximation to the carrier](/proof/notes?file=src%2FNew%2FRows%2FNaturalFormNear.lean#l65-dataexists_fnatural_approx)

### L21 one_le_maxOpNorm

At each place, the inverse of a unitary matrix is its conjugate transpose conjugated by the sign matrix. Its inverse therefore has the same operator norm. By $\|u\|\|u^{-1}\|\ge1$ we get $\|u\|\ge1$. Take the maximum over the archimedean places. [Lean source · The norm at each place and its maximum](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=22#L21)

### L30 integral_mul_holMinorsPi_le

Let $f$ be the number of archimedean places, $n$ the local rank, $2fn^3\le m\le B$, and $B\ge10^{13}$. Let $w,k$ be dominant weights with gaps at least $300m$, and suppose the absolute values of the components of $k$ are at most $B$. Write the holomorphic minor coefficients as $M_w,M_k$. These are discrete-series matrix coefficients with the corresponding shifted doubled parameters. In particular

$$
I_k=\int |M_k|^2
=\prod_\tau (\operatorname{formalDegree}(k_\tau))^{-1}>0 .
$$

Set $c=10n^3$. If the continuous function $A$ satisfies $|A(u)|\le C\max_\tau\|u_\tau\|^N$ for $N\le6m$, pick a place $\tau_0$ attaining the maximum. Use decay of power $c+N$ at that place and power $c$ elsewhere. The extra decay absorbs the growth of $A$, giving

$$
|A(u)M_w(u)|
\le C\,2^N I_k\prod_\tau\operatorname{formalDegree}(k_\tau)
\left(2/\|u_\tau\|\right)^c.
$$

Each single-place integral is bounded by the formal-degree tail estimate with doubled-parameter bound $2\lfloor B\rfloor+n$. Apply Fubini to the product and combine the constants using $2fn^3\le m$ and $B\ge10^{13}$. This gives the bound $C B^{7m}I_k$ for the integral and proves that $AM_w$ is integrable. [Lean source · Decay and formal degrees across the places](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=56#L26)

### L62 isolation

Let $F$ be holomorphic of weight $k$, with $F(z)\ne0$ and $|F(x)|\le2|F(z)|$ everywhere. Let $t_\theta$ be the archimedean diagonal circle action and set $x_\theta=z(t_\theta,1)$. The compact group weight transformation gives $|F(x_\theta)|=|F(z)|$. The hypothesis provides, for each $\theta$, a holomorphic function $K_\theta$ of weight $k-w$ within $\epsilon\max\|u\|^{6m}$ of the same reference function $K_{\rm ref}$ and satisfying

$$
\int \overline{F(x_\theta(u,1))}\,K_\theta(u)M_w(u)\,du=0 .
$$

Fix the test function $K_{0}$ at $\theta=0$. Its difference from any $K_\theta$ is bounded by $2\epsilon\max\|u\|^{6m}$. After replacing the test by $K_{0}$, L30 bounds the integral error by $4\epsilon |F(z)| B^{7m} I_k$. Multiply by the unit-modulus phase compensating for the compact weight and take the circle average. The circle integral uses the fixed $K_0$, whose difference from the bounded reference function is controlled, so L30 gives the integrability needed for Fubini. Holomorphic circle averaging then replaces the factor from $F$ by $\overline{F(z)M_k(u)}$. [The integral bound for holomorphic minors](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l30-integral_mul_holminorspi_le) · [Lean source · Weight rotations, error, and Fubini](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=80#L58) · [Holomorphic circle averaging](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l46-isholofweightcircle_mean_holminorspi)

The function $K_{0}M_w$ is holomorphic of weight $k$. Reproduction gives its pairing with $\overline{M_k}$ as $I_k K_{0}(1)$. Divide by $|F(z)|I_k>0$ to get $|K_{0}(1)|\le4\epsilon B^{7m}$. Finally $|K_{\rm ref}(1)-K_{0}(1)|\le\epsilon$ gives $|K_{\rm ref}(1)|\le(4B^{7m}+1)\epsilon$. [Holomorphic reproduction](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l58-isholofweightintegral_mul_conj_holminorspi) · [Lean source · Estimating the value at the identity](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=84#L81)

[Lean source](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=84#L62)

### L99 firstMinimum_mul_le_hom

Let $N\ne0$ belong to the different ideal. The short-basis lemma gives an $E$-basis in the lattice of $S$ of lengths at most $R/\lambda_S$, with $R=6N(fn)^2$. If $Z$ is a nonzero matrix in the Hom lattice, there is a basis vector $e$ with $Ze\ne0$ because the basis spans. Integrality of the Hom lattice puts $Ze$ in the lattice of $T$. The archimedean operator norms are bounded by $\#n\#n'$ times the Hom vector norm. Hence

$$
\lambda_T\le \|Ze\|\le nn'\,\|Z\|_{\mathrm{Hom}}\,R/\lambda_S.
$$

The bound holds for all nonzero vectors of the Hom lattice. Solving the right-hand inequality gives a lower bound at most one, so it also holds for the first minimum truncated at one. [Short basis of the lattice](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l83-spaceexists_short_basis) · [Lean source · A basis vector with nonzero image](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=112#L96)

### L118 dataInner_traceChar

Lift the residual matrix $t$ to an integral adele. The finite datum from the trace character is the corresponding Heisenberg translate of the projected finite vacuum. Commute that translation with the Heisenberg action at $z$. The commutation factor is the standard finite additive character evaluated on the trace, namely $\Psi_t(\alpha^{-1}z_f)$. The remaining finite inner product is the vacuum value at $z_f$. The archimedean inner product is $\langle v,\rho(z_\infty)w\rangle$. The tensor product inner product multiplies these three factors, giving the formula. [Lean source · Lifting, commuting translations, and computing the trace](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=128#L114)

### L133 norm_modKernel_sub_realInner_le

Fix $(g,h)$ and a homogeneous polynomial $Q$ of degree $d$ with Fock vector $v$. For each trace character $\Psi_t$ of the modulus, let $\theta_t(g,h)$ be the corresponding theta value at $(g,h)$. Choose the finite datum

$$
\Psi=\mathop{\mathbb E}_{t}\overline{\theta_t(g,h)}\,\Psi_t.
$$

This gives a finite Fourier average of products of two theta values. Use the lattice expansion of the theta inner product and L118. Trace character orthogonality retains precisely the lattice terms with zero reduction modulo the modulus. At the zero lattice vector the finite vacuum is one, giving the leading term $\langle v,\Omega(u,u')v\rangle$. For every other surviving term, finite vacuum support and $c\,\alpha\mathfrak m\widehat{\mathcal O}\subseteq\widehat{\mathcal O}$ put the lattice vector, scaled by $c$, in the Hom lattice moved to $(g,h)$. [Lean source · The Fourier average and the zero lattice vector](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=161#L130)

The first-minimum hypothesis gives real length at least $m$ for every nonzero term, and a distance at least $m$ between any two distinct vectors by taking their difference. The real dimension is $2fnn'$, so $q>fnn'$ permits the separated-point estimate with exponent $2q$, yielding $\sum_{y\ne0}\|y\|^{-2q}\le(5/m)^{2q}$. The homogeneous Fock matrix coefficient has decay of order $2q$ with factor $(4(d+2q))^q$ and growth of order at most $3q$ in the operator norm. The operator norm of the Hom action is at most $\|u\|\|u'\|$, and the finite vacuum has modulus at most one. Multiplying the bounds gives an error at most

$$
\left(\frac{100(d+2q)}{m^2}\right)^q
(\|u\|\|u'\|)^{3q}\,\|v\|^2 .
$$

[Summation over separated points](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l141-tsum_inv_pow_le_of_separated) · [Gaussian decay of Fock coefficients](/proof/notes?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean#l13-norm_realinner_realheisop_le) · [Lean source · Combining the estimates](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=171#L155)

[Lean source](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=171#L133)
