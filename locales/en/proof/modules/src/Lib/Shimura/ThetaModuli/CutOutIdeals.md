# Finite degree tests and algebraic flatness of the closure

### L16 Typeclass instance L16

With finitely many variables, the exponent vectors of total degree $d$ form a finite set by finite_of_degree_eq. Use its Fintype instance on the subtype. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source#L16)

### L20 IsCutDegree

The condition IsCutDegree requires that for every monomial ideal $M$, if at most $\sigma(i)$ monomials of degree $r^i$ are outside $M$ for each $i\le d$, then the same bound holds for every $i$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=21#L20)

### L25 thetaRanks

The value thetaRanks takes Nat.card of the subtype of elements satisfying $r^j y\in T$ and then takes its natural-number square root. For a finite subtype this is the integer part of the square root of its cardinality. Here $r^j y$ denotes repeated addition. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=26#L25)

### L30 eventually_isCutDegree

Strengthen the assertion for any monomial ideal $N$. Seek a single threshold $d$ such that for every $M\supseteq N$ the bounds at $i\le d$ imply all the bounds. In finitely many variables, strict enlargement of monomial ideals permits Noetherian induction on $N$. If $N$ already satisfies every bound, the complement shrinks on enlarging the ideal, so every $M\supseteq N$ satisfies them. Otherwise choose $i$ such that $N$ omits more than $\sigma(i)$ degree-$r^i$ monomials. For each such $m$ outside $N$, the ideal $N+ (m)$ is strictly bigger and has a threshold by induction. There are finitely many such $m$, so take $d$ at least all their thresholds and $i$. Every qualifying $M$ contains at least one such $m$, since otherwise it would omit all of them in that degree. For that monomial we have $M\supseteq N+(m)$, and induction yields all bounds. Take $N$ to be the least monomial ideal. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=37#L30)

### L42 imageMod

The map imageMod takes the image of a polynomial submodule under the $A$-linear quotient map $A[X_J]\to A[X_J]/T$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source#L42)

### L46 IsCutOut

The condition IsCutOut requires $X_c-1\in I$. For each $j$, the image of the homogeneous polynomials of degree $r^j$ in the quotient must have dimension $\sigma(j)$. For each $j\le i$, a homogeneous polynomial of that degree belongs to $I$ exactly when it vanishes at every $p(a)$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=49#L46)

### L52 restrictSupport_le_homogeneousSubmodule

The homogeneous submodule of degree $d$ consists of polynomials supported on the exponent set of degree $d$. Removing $M$ from that set gives a subset, so apply restrictSupport_mono. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=54#L52)

### L59 Typeclass instance L59

By homogeneousSubmodule_fg the submodule of homogeneous polynomials of degree $d$ in finitely many variables is finitely generated. This supplies the Module.Finite instance. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source#L59)

### L64 map_eq_and_flat_of_isCutOut

Put $U=T\cap\varphi^{-1}I_0$, using $\varphi$ also for the coefficient map. Let $W$ consist of the leading exponents of nonzero reductions $g^\varphi$ of homogeneous $g\in U$. Multiplication by $X^n$ preserves membership in $U$ and homogeneity, and adds $n$ to the leading exponent of the reduction. Thus $W$ is a monomial ideal. Write $S_d$ for the degree-$d$ standard exponents outside $W$.

**Generation.** For each degree-$d$ exponent $m$ in $W$, choose a witness $g_m$. The coefficient matrix $G_{m,m'}=[X^{m'}]g_m$ is lower triangular after reduction by $\varphi$ in the chosen monomial order, with nonzero diagonal. Thus $\varphi(\det G)$ is a unit in $k$. Since $\varphi$ is local, $\det G$ is a unit in $A$, and the image of $G$ remains invertible under every $\rho\colon A\to B$. For a homogeneous form of degree $d$, solve the linear system and subtract a linear combination of the $g_m^\rho$ to remove simultaneously all coefficients in $W$. The remainder is homogeneous and supported on $S_d$. If the image of $U$ lies in $N\subset B[X_J]$, the remainder is congruent to the original form modulo $N$. In particular in the fibre of $\varphi$ and in each $\psi_n$ fibre, the images of $S_{r^j}$ span the homogeneous part of dimension $\sigma(j)$.

**Counting monomials.** By IsCutDegree it suffices to show $|S_{r^j}|\le \sigma(j)$ when $j\le i$. Put $s=\sigma(j)$ and choose $s$ monomials $X^{e_b}$ from $S_{r^j}$ giving a basis of the homogeneous part modulo $I_0$. Suppose one more monomial $X^m$ is available. Since $j\le i$, a homogeneous combination is zero modulo $I_0$ exactly when it vanishes at all the $\varphi(P(a))$. By minors_eq_zero_iff choose $s$ points $a_\ell$ whose reduced evaluation matrix on the $X^{e_b}$ has nonzero determinant. Form the determinant $g$ with first row $(X^m,X^{e_0},\dots)$ and remaining rows the evaluations of these monomials at $P(a_\ell)$. Expanding along the first row shows that $g$ is supported on $S_{r^j}$ and its reduced $X^m$ coefficient is the nonzero determinant just obtained. On the other hand, under $\varphi$ or any $\psi_n$, the $s+1$ monomials are linearly dependent in a space of dimension $s$. The evaluation criterion then makes the determinant with any additional evaluation row zero. Thus the reductions of $g$ belong to their respective ideals, giving $g\in U$ by the definition of $T$. The leading exponent of $g^\varphi$ would then lie in both $W$ and $S_{r^j}$, a contradiction.

**Independence and equality of ideals.** In each fibre the subspace supported on $S_{r^j}$ has dimension $|S_{r^j}|$. Its image in the quotient spans a subspace of dimension $\sigma(j)$. By the dimension bound the quotient map is injective on this support subspace, as in disjoint_ker_of_finrank_le. Thus a polynomial over $A$ supported on $S_{r^j}$ and lying in $T$ maps to zero in every $\psi_n$ fibre. Apply the joint injectivity $Z$ coefficient by coefficient to conclude that the original polynomial vanishes. Likewise a polynomial over $k$ supported on $S_{r^j}$ and lying in $I_0$ is zero. Since $X_c-1\in U$, homogenize each polynomial of degree at most $j$ to degree $r^j$ using $X_c$, possible since $r>1$. This preserves its class modulo any ideal containing the image of $U$. Then use generation to choose a standard remainder. For $f\in T$, take its remainder over $A$ modulo $U$. The remainder belongs to $T$ and vanishes by independence, so $f\in U$. The extended ideal generated by $\varphi(T)$ is therefore contained in $I_0$. Conversely for $f\in I_0$ take its remainder over $k$ modulo the extension of $T$. By the inclusion just proved the remainder is in $I_0$ and also vanishes, so $f$ belongs to the extended ideal.

**Flatness.** Given any finite relation $\sum_\ell b_\ell x_\ell=0$ in $A[X_J]/T$, choose representatives and a common upper bound $j$ for their total degrees. Replace them all by remainders $s_\ell$ on the same support set $S_{r^j}$. The sum $\sum_\ell b_\ell s_\ell$ belongs to $T$ with this support and hence already vanishes in the polynomial ring. That ring is free and flat as an $A$-module. By Flat.isTrivialRelation_of_sum_smul_eq_zero there is a factorization $s_\ell=\sum_t a_{\ell t}y_t$ with $\sum_\ell b_\ell a_{\ell t}=0$ for each $t$. Map the $y_t$ to the quotient to obtain a trivial factorization of the original relation. Apply Flat.of_forall_isTrivialRelation. [Lean source](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=125#L64)
