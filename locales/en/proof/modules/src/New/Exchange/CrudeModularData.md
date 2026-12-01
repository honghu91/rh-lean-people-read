# Data of the definite theta chain and integrality over residue rings

### L28 Data.isLiftWeight_kappa

At stage $j$ the rank is $n_j=k+j(t+1)$. The diagram has columns only at heights one, $k$, and higher heights congruent to $k$ modulo $t+1$. By the spacing of the ranks, no column height lies strictly between $n_j,n_{j+1}$. In the initial stage the number of columns of height $k$ is $w_1-\lfloor n_1/2\rfloor$. Its sum with the baseline exponent $\lfloor n_1/2\rfloor-w_1$ is zero. For subsequent stages the number at height $n_j$ is $h-(t+1)$. Since $w_{j+1}-w_j=h$ and $n_{j+1}-n_{j-1}=2(t+1)$, adding this number to the baseline gives $\lfloor n_{j-1}/2\rfloor-w_j$, precisely $e_j$. These are the adjacent-rank lift weight conditions. [Lean source · Checking column heights and exponents](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=31#L25)

### L35 Data.homX

Take the standard positive definite Hermitian spaces on $X_j,X_{j+1}$, and form the Hermitian space of linear maps from the first to the second. It supplies the Weil model for this step. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=35#L33)

### L40 Data.liftKernel

Use the lift weight in L28, the column level, and the chain character at stage $j+1$ including its tame twist. The two rank twists, by the source and target ranks, provide the weights matching the two exponents of the kernel. The jet scale $\bar\pi_G\,\mathrm{per}$ then specifies the kernel of the theta lift at step $j+1$. [Lean source · Weight instances and scale](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=44#L37)

### L48 Data.Translations

A translation tuple specifies a finite adelic matrix at each stage, with rows indexed by $X_{j+1}$ and columns by $X_j$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=48#L46)

### L52 Data.translateDatum

Apply the finite Heisenberg translation with parameter $x_j$ to the normalized integral vacuum in the corresponding Hom space. The result is the datum at that stage. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=53#L50)

### L57 Data.chainComb

For every translation tuple $x$, its data $\Phi(x)$ give a chain of $j$ lifts. Take the finite sum of the corresponding linear maps weighted by the finitely supported coefficients $\Psi(x)$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=58#L55)

### L62 Data.Bμ

Include the column forms into the initial space, then use L57 to sum the full-length chains for translated vacua with their coefficients. Finally restrict to algebraic forms on $Y_m$. The composite is $B_\mu$ with the specified coefficients. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=62#L60)

### L66 span_piGBar

Since $\pi_G\bar\pi_G=g_0g_1$, the finite support of the principal ideal of $\bar\pi_G$ lies over $g_0g_1$. The chosen places are precisely those where this element reduces to zero. The factorization and the local multiplicity condition at the chosen primes give additive valuation one at each of these places and zero elsewhere. Thus $(\bar\pi_G)$ equals the product of the chosen prime ideals with exponent one. [Lean source · Comparing reduction and local valuations of the ideals](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=70#L64)

### L73 Data.inducedPlace

Compose the embedding representing the infinite place $\sigma$ with the chosen $p$-adic embedding and take the induced prime of $E$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=73#L72)

### L77 Data.IsMarked

The marked set $\Lambda$ must be disjoint from its conjugate. Each marked prime must be induced by a top infinite place. A nonempty marking requires $p$ to satisfy the served-prime condition. The data also require $p$ to be a nonsplit prime in the specified range. [Lean source · Structure](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=81#L75)

### L85 Data.IsFullMark

In addition to L77, require the marking to contain the prime induced by each top infinite place or its conjugate. [Lean source · Structure](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=86#L83)

### L90 Data.integralColumns

Pull the integral module at the given embedding back to the column space. A column form in this module has value of Weyl gauge at most one at every group element. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=91#L88)

### L95 Data.evenPlaces

Select the infinite places whose induced $p$-adic place belongs to $\Lambda$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=95#L93)

### L98 Data.markExponent

Count the top infinite places inducing the fixed place $l$, then multiply by the datum's parameter $a$ to obtain the exponent at that place. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=98#L97)

### L102 Data.lowColumns

At the place $\tau$, sum the numbers of columns at heights below $n_{j+1}$, omitting height one. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=102#L100)

### L106 Data.lowBoxes

Weight each column counted in L102 by its height. The sum is the total number of boxes in those columns. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=106#L104)

### L111 Modulus.card_resRing_le

If a positive integer $k$ belongs to the modulus ideal, then $(k)$ lies in that ideal. The absolute norm of the modulus therefore divides the norm of the principal ideal, which is $k^{[E:\mathbb Q]}$. The former norm is the order of the residue ring. For the totally imaginary field $[E:\mathbb Q]=2f$, giving the bound. [Lean source · Ideal divisibility and the absolute norm of a principal ideal](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=113#L111)

### L121 Parameters.smul_vacuumDatum_mem_standardData

Assume $qN$ lies in the modulus ideal, that the values of $\Psi$ are integral away from $q$, and that $l\nmid q$. Expand $\Psi$ by finite Fourier inversion. The character terms give finite Heisenberg translates of the integral vacuum with root-of-unity factors. The expansion theorem supplies the denominator-clearing factor $\mathrm N((N))^{nn'}=N^{2f nn'}$ and gives integrality of the coordinates of each translation parameter after multiplication by $N$ at places away from $q$.

Since $l\nmid q$, in the embedding at $l$ each cleared coefficient is integral, and the corresponding translation belongs to the generating family of $\operatorname{standardData}(N)$. Summing shows that the scaled vacuum datum multiplied by $N^{2f nn'}$ belongs to that module. [Denominator formula for the finite Fourier expansion](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l19-isadmissiblecomb_name) · [Lean source · Placing the translates in the standard data module](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=128#L118)

### L133 Parameters.isAdmissibleComb_vacuumDatum

Suppose the modulus of every complex conjugate of each value $\Psi(x)$ is at most $M$. Apply the finite Fourier expansion again. The conjugates of the Fourier kernel values still have modulus one, and the normalization divides by the number of Fourier indices. The triangle inequality therefore bounds the sum of absolute values of the transformed coefficients by $\sum_x|\sigma(\Psi(x))|$. Replacing each character by its vacuum translate with the root-of-unity factor preserves the bound. Collecting repeated terms can only decrease it. There are $|\mathcal O_E/\mathfrak m|^{nn'}$ points in the matrix coordinates. Multiplying the number of points by $M$ gives the required bound on the admissible combination under every automorphism. [Lean source · Expanding and bounding the total modulus of the coefficients](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=139#L130)
