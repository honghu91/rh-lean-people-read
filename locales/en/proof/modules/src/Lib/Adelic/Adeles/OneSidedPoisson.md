# A one-sided Poisson inequality on the adeles

Average a periodic function on the compact quotient by rational points using a continuous weight. Then recover its pointwise value by Fourier inversion with absolutely summable coefficients. [Proof · Pointwise Fourier inversion on the compact quotient](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion)

The characters of the adelic quotient come from rational points. They separate points by the criterion for the annihilator of the rational points. [Proof · Dual families of characters from the scalar and matrix pairings](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean)

### L16 IsDualFamily.sum_le_of_fourier

Let $G=\mathbb A_E$ for a totally complex number field $E$, and embed the rational points $\Gamma=E$ diagonally. Normalize the measure on $G$ so that $\Gamma$ has covolume one. The quotient $X=G/\Gamma$ has probability Haar measure. Standard adelic self-duality indexes the characters of $X$ by $E$. Suppose $F\ge0$ is integrable, lower semicontinuous at the finite set $T$ of rational points, and the sum of $|\widehat F(\xi)|$ over any finite set is at most $S$. We show $\sum_{t\in T}F(t)\le S$. [The characters indexed by rational points](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l30-isdualfamily_ratadeles) · [Lean source · Hypotheses and conclusion of the inequality](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=19#L13)

Take $m<\sum_{t\in T}F(t)$. Lower semicontinuity at the finitely many points gives a neighborhood $U$ of zero with $\sum_{t\in T}F(t+z)>m$ for every $z\in U$. On $X$ choose a continuous function $0\le a\le1$ supported in the image of $U$ and satisfying $a(0)=1$. Thus $\int_X a>0$. Define

$$
H(x)=\int_G a(\overline{x+y})F(y)\,dy.
$$

The function $H$ is periodic and continuous, with continuity following by domination by $F$. [Lean source · Choose a nonnegative cutoff and define the convolution on the quotient](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=30#L19)

Compute the Fourier coefficients of $H$ by integration over the quotient. Interchanging the integrals and translating the quotient variable gives $\widehat H(\xi)=\widehat a(\xi)\widehat F(-\xi)$ when Fourier coefficients use the inverse character. Since $|\widehat a(\xi)|\le\int_X a$, the sum of the absolute values of any finite set of coefficients is at most $S\int_X a$. Therefore the coefficients are absolutely summable, and Fourier inversion gives $H(0)\le S\int_X a$. [Lean source · Factor the coefficients and apply absolute convergence and inversion](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=40#L27)

On the other hand, expand $H(0)$ along the rational lattice to get

$$
H(0)=\int_X a(\bar y)\sum_{\gamma\in\Gamma}F(y+\gamma)\,d\bar y .
$$

Where $a$ is nonzero we can take a representative $y\in U$. All terms of the sum are nonnegative, and it is at least the finite sum of translates $\sum_{t\in T}F(y+t)>m$. Hence $H(0)\ge m\int_X a$. Comparing the two bounds and cancelling the positive factor $\int_X a$ gives $m\le S$. Let $m$ tend up to the required finite sum. [Lean source · Expand over the quotient and compare with the finite sum](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=47#L41)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=47#L16)
