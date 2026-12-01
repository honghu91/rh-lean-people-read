# Parameters and error budget for the main arithmetic-geometric inequality

### L15 Parameters.c

Let $P_0=\Phi_{N_0}$ be the cyclotomic polynomial and let $C$ be the constant from the existence theorem for the generator with the required conjugate jets. The constant used to set the initial scales is

$$
C+2d+6+N_0+|\ell_d|
+\sum_{\xi\text{ is a primitive }N_0\text{ th root of unity}}\bigl|\log|P_0'(\xi)|\bigr|,
$$

where $\ell_d$ is the Chowla–Selberg constant. [Lean source · A constant depending only on the initial parameters](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=17#L12)

### L22 Data

The admissible data consist of real logarithmic scales $L_X=\log x,L_B=\log b,L_{X_1}=\log x_1$ and natural numbers $s,m,r$, together with the fields and conditions below. The scales satisfy

$$
10^{12}P.c\le\log L_B,\quad
100\log L_B\le L_X,\quad
10^6L_X\le L_{X_1},\quad
10^6L_{X_1}\le L_B,\quad
6\log L_{X_1}\le\log L_B .
$$

We have $s\le32L_X$, with $m$ between $\sqrt{x}$ and $2\sqrt{x}$ and $r$ between $x^5$ and $3x^5$, including the endpoints. There is a natural number $e$ such that $m=2^{e+1}$ and $s=22(e+1)$. In addition, $r$ is a positive power of $3$. [Lean source · Logarithmic scales and integer rank parameters](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=34#L22)

For every common divisor of $N_1$ and $N_0\,3^{\lfloor\log_3s\rfloor+5}$, the class of each thick place modulo that divisor is $-1$. The thick places also satisfy a three-term condition. Let $\phi$ be the map taking a place to its class modulo $2^s$. If $0<i<j\le324s$ and thick places $\sigma,\tau,\rho$ satisfy $\phi(\tau/\sigma)^j=\phi(\rho/\sigma)^i$, then $\phi(\tau/\sigma)=1$. [Lean source · Residue classes of the thick places and the three-term condition](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=37#L35)

The data provide two distinct primes $g_0,g_1$ in $[b^{10},b^{11}]$. Both are congruent to $1$ modulo $N_1d$ and satisfy $M_\omega^2\mid g_i-1$. The quadratic field has an algebraic integer $\pi_G$ with $\pi_G\overline{\pi_G}=g_0g_1$. Finally, for every $100L_B\le U\le2^s$, there must be a prime $p\equiv1\pmod{M_\omega^2}$ with logarithm in $[U,U+\sqrt{L_B}]$. These windows allow the later choice of a level prime at the required scale. [Lean source · The designated primes and the prime-window condition](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=45#L38)

[Lean source](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=45#L22)

### L52 Data.x

The first analytic cutoff scale is $x=\exp(L_X)$. [Lean source · Recover $x$ from its logarithm](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=52#L51)

### L55 Data.x₁

The second analytic cutoff scale is $x_1=\exp(L_{X_1})$. It is used later to assign a weight to the places outside the thick set. [Lean source · Recover $x_1$ from its logarithm](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=55#L54)

### L58 Data.b

The scale used in the construction is $b=\exp(L_B)$. [Lean source · Recover $b$ from its logarithm](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=58#L57)

### L62 Data.E

For the exponent $s$ in the data, set $E=K(\zeta)$, where $K=\mathbb Q(\sqrt{-d})$ and $\zeta$ is a primitive root of unity of order $N_1$. The number field, characteristic zero, and CM field structures on $E$ are inherited from the field attached to the parameters. [Lean source · Choose the number field using the exponent](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=62#L60)

### L66 Data.Φ

Let $\Phi$ be the set of infinite places of $E$. In this construction the Galois group of $E/K$ identifies it with $(\mathbb Z/N_1\mathbb Z)^\times$, giving multiplication and residue classes for the places. [Lean source · Type of the infinite places](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=66#L64) · [Identification of places with residue classes](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l127-parametersgalofplace "Starts at the first subsection for these definitions or lemmas")

### L69 Data.N₁

At exponent $s$, take the conductor $N_1=3^{\lfloor\log_3 s\rfloor+5}2^s N_0$. [Lean source · The conductor in the data](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=69#L68) · [Conductor formula in the tower](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l41-towerdeg "Starts at the first subsection for these definitions or lemmas")

### L72 Data.f

The number of infinite places of $E$ is denoted by $f$. [Lean source · Number of infinite places](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=72#L71)

### L75 Data.cycloConductor

The cyclotomic field of conductor $N_1d$ contains $E$. This conductor is divisible by the conductor of $K$ and by the order of the root of unity adjoined to it. [Lean source · Cyclotomic conductor](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=75#L74) · [Proof of the embedding into the cyclotomic field](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l20-dataalgebramap_mem_cyclofield)

### L78 Data.rootDisc

Use the root discriminant $|\Delta_E|^{1/[E:\mathbb Q]}$ of $E$. [Lean source · Root discriminant](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=78#L77)

### L82 Data.k

The initial rank parameter is $k=(r+1)-m$, with truncated subtraction in the natural numbers. [Lean source · Rank $k$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=82#L80)

### L85 Data.t

The rank difference parameter for the lifts is $t=5r$. [Lean source · Rank difference parameter $t$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=85#L84)

### L88 Data.roundUp

Define $\operatorname{roundUp}(y)=N_1\max(0,\lceil y/N_1\rceil)$, the least nonnegative multiple $N_1k$ at least as large as $y$. [Lean source · Round up to a multiple of the conductor](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=88#L87)

### L92 Data.h₂

Take the half-gap between consecutive integral weights to be $h_2=r^8$. [Lean source · Half the weight gap](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=92#L90)

### L95 Data.h

The full weight gap is $h=2h_2$. [Lean source · Weight gap](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=95#L94)

### L98 Data.reducedHalfGap

Subtract $\lfloor(t+1)/2\rfloor$ from $h_2$, using subtraction truncated at zero. [Lean source · Reduced half-gap](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=98#L97)

### L101 Data.a

The order cutoff is $a=\operatorname{roundUp}(xb)$. Thus $a$ is the least multiple of $N_1$ at least as large as $xb$. [Lean source · Order cutoff](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=101#L100)

### L105 Data.b₁

The base integral weight at a thick place is $b_1=\operatorname{roundUp}(a/x)$. [Lean source · Base weight at a thick place](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=105#L103)

### L109 Data.b₂

At the remaining places the base integral weight is $b_2=\operatorname{roundUp}(a/x_1)$. [Lean source · Base weight at the other places](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=109#L107)

### L113 Data.placeOfInt

For an integer $j$ coprime to $N_1$, take the infinite place corresponding to its unit class modulo $N_1$. In the other case take the identity of the place group. This defines the map on all integers. [Lean source · Map integers to places](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=113#L111)

### L116 Data.n

The rank at stage $j$ is $n_j=k+j(t+1)$. [Lean source · Ranks at each stage](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=116#L115)

### L119 Data.posRank

The number of positive basis directions in $W_j$ is $k+j-1$, with subtraction truncated in the natural numbers. [Lean source · Number of positive directions](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=119#L118)

### L121 Primality instance for the designated primes

The data contain a proof of primality for $(D.g_j)$. This field supplies a typeclass instance so that lemmas about local fields and group orders can use it directly. [Lean source · Obtain the primality witness from the data](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=121#L121)

### L124 Data.gProd

Put $g=g_0g_1$. Both factors are nonzero primes, so $g$ is nonzero. [Lean source · Product of the designated primes](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=124#L123)

### L127 Data.tops

The top places form the finite set of infinite places with class $1$ modulo $N_0$. [Lean source · Definition of the top places](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=127#L126)

### L131 Data.w

At the infinite place $\sigma$, select $b_1$ for a thick place and $b_2$ otherwise. Add $jh+h_2$ to obtain the integral weight $w_j(\sigma)$ at stage $j$. [Lean source · Integral weights at each stage](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=131#L129)

### L134 Data.nominalWeight

The real nominal weight is $a/x$ at a thick place and $a/x_1$ elsewhere. It is the corresponding base weight before rounding up. [Lean source · Nominal weight](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=134#L133)

### L138 Data.primeSum

For a real number $y$ and a place $\sigma$, let $w$ denote the nominal weight. The prime-power sum is

$$
\operatorname{Ask}(y,\sigma)=
\sum_{1\le\nu\le a}
\lambda_{d,1}(\nu)
\max\left(\frac y\nu-w\bigl(\operatorname{placeOfInt}(-\nu)\sigma\bigr),0\right).
$$

The positive part comes from cutting off jets of low order according to the local weight. The factor $\lambda_{d,1}$ at $\nu$ uses the von Mangoldt function and the quadratic character. [Lean source · Prime-power sum cut off by the weights](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=139#L136) · [Definition of the prime-power weight](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l25-lambdaclass)

### L143 Data.budget

Take the total error budget to be $\mathcal B=fa(\log b)^3$. [Lean source · Total budget](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=143#L141)

### L147 Data.jetSize

Put $\Omega=P.\mathrm{bigOmega}(s)$. The logarithmic size term for a jet of order $j$ is $\log(j!)-j\log(\Omega/g)$. [Lean source · Factorial and volume normalization](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=147#L145)

### L151 Data.dirCost

At each infinite place $\sigma$, evaluate the jet size at the integral weight $w_0(\sigma)$ for stage zero and subtract the prime-power sum at the nominal weight $w(\sigma)$. Sum over the places to obtain the cost of one direction

$$
\mathsf U=\sum_\sigma\bigl(\operatorname{jetSize}(w_0(\sigma))-\operatorname{Ask}(w(\sigma),\sigma)\bigr).
$$

[Lean source · Cost of one direction](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=151#L149)
