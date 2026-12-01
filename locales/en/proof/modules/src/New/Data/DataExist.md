# Arithmetic data for the main inequality

The data specify the scales, split auxiliary primes, and thick positions. Construct a set avoiding the specified three-term relations and a pair of prime ideals with principal product. Then verify that both constructions fit the same scale conditions. [Full conditions on the arithmetic data](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

Frobenius acting on the quadratic integers determines the norms of the prime ideals. The thick positions come from the group of infinite places of the cyclotomic extension. A bound from the two-adic valuation controls the order of the generator. [Proof · Decomposition of primes in the quadratic field](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l92-quadfieldq_eq_iff_legendresym_ne_neg_one) · [Proof · Infinite places of the cyclotomic extension](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l120-无穷位的交换群结构) · [Proof · Lower bound for the order modulo a power of two](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l86-two_pow_le_of_pow_eq_one)

## Two discrete constructions

### L20 exists_three_term_free

Let $\phi:G\to H$ be a homomorphism of abelian groups. Take $g,c\in G$ and $L>0$, and assume the order of $\phi(g)$ is at least $(LM)^n$. Construct a set $T$ in the coset $c\langle g\rangle$ with the following properties.

$$
|T|\ge \frac{M^n}{nM^2},\qquad
\phi(\tau/\sigma)^j=\phi(\rho/\sigma)^i
\ \Longrightarrow\ \phi(\tau/\sigma)=1
$$

These hold for $\sigma,\tau,\rho\in T$ and $0<i<j\le L$. If $n=0$, take a singleton. If $M=0<n$, take the empty set. In both cases the displayed lower bound has zero denominator and Lean evaluates it as zero. Now assume $n,M>0$.

**Choose many lattice points on a single sphere.** In the box $\{0,\ldots,M-1\}^n$ there are at most $n(M-1)^2+1\le nM^2$ possible squared norms. One sphere therefore contains at least $M^n/(nM^2)$ lattice points. Define the encoding below.

$$
e(v)=\sum_{\ell=0}^{n-1}v_\ell(LM)^\ell
$$

This is the base-$LM$ encoding. Take the images $cg^{e(v)}$ of the chosen lattice points. When $LM>1$, the encoding is injective on the box and takes values below $(LM)^n$. When $LM=1$, the box has just one point and its encoding is zero. The order of $\phi(g)$ ensures that the images stay distinct even after applying $\phi$, so $T$ retains the same cardinality lower bound. [Lean source · A largest sphere and injectivity of the encoding](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=28#L16)

**Exclude the specified ratios.** Let $\sigma,\tau,\rho$ come from lattice points $u,v,w$. The group relation is equivalent to $\phi(g)^{j e(v)}=\phi(g)^{i e(w)+(j-i)e(u)}$. In each exponent the digits are at most $j(M-1)<LM$, so no carries occur and both exponents are less than $(LM)^n$. The order bound makes the exponents equal. Comparing digits gives the coordinate identity $jv=iw+(j-i)u$. Set $t=i/j\in(0,1)$. Then $v=(1-t)u+tw$ and the three squared norms agree. Apply the following identity.

$$
\|(1-t)u+tw\|^2
=(1-t)\|u\|^2+t\|w\|^2-t(1-t)\|u-w\|^2
$$

This forces $u=w=v$ and hence $\phi(\tau/\sigma)=1$. The same sphere and encoding work for all permitted $i,j$. [Lean source · Equality of the exponents without carries and the squared norm argument](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=36#L29)

[Lean source](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=36#L20)

### L41 exists_mul_principal

Let the number field $K$ have class number $h$, and suppose there are $h+1$ pairs $(I_i,J_i)$ of nonzero prime ideals, each pair with principal product. Apply the pigeonhole principle to the ideal classes of the first factors. Choose $i\ne j$ with $[I_i]=[I_j]$. Since $[I_j][J_j]=1$, also $[I_i][J_j]=1$, so $I_iJ_j$ is principal. [Lean source · Multiplication of ideal classes and the pigeonhole principle](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=45#L38)

## Assemble data satisfying the scale conditions

### L49 exists_data

Fix parameters $P=(N_0,d)$ and $0<\varepsilon<1/100$. Write $x$ for the large scale, put $t=\log x$, $\delta=\varepsilon/6$, and $W=e^{\delta t}$, and set the two logarithmic scales as follows.

$$
\log x_1=W,\qquad \log b=W^6 .
$$

Fix an integer $n>\max(99N_0d/\delta,6)$. As $t$ tends to infinity, $W$ eventually dominates any fixed power of $t$. Thus $W\ge(10^6t)^2$ and $\log b\ge 10^6\log x_1$, and $\log\log b=\varepsilon t$ is sufficiently large. The inequality $100\varepsilon<1$ gives $100\log\log b\le t$, and $6\log\log x_1=\log\log b$. These relations verify the scale conditions. [Lean source · Fix the exponent and collect the eventual inequalities](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=60#L47) · [Lean source · Populate the scale fields](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=104#L92)

**Ranks and the modulus for the prime windows.** Bracket $e^{t/2}$ between consecutive powers of two. Write $m=2^{a+1}$ for the larger one and set $s=22(a+1)$. Then $e^{t/2}\le m\le2e^{t/2}$ and $s=22\log(m)/\log 2\le32t$ for sufficiently large $t$. Similarly choose the power of three $r$ with $e^{5t}\le r\le3e^{5t}$. Define the following moduli.

$$
c_s=\lfloor\log_3 s\rfloor+5,\quad
N_1=N_0\,3^{c_s}2^s,\quad
Q=M_\omega^2=(N_0d)^{2(s+6)} .
$$

Using $s\le32t$ and $n\delta>99N_0d$ gives $\log Q=2(s+6)\log(N_0d)\le n\delta t$ for large $t$, which is equivalent to $Q\le W^n$. We also have $2^s\le Q$. Apply the auxiliary-prime window lemma with modulus $Q$. For $100\log b\le U\le2^s$, its hypotheses $W\le U\le W^n$ hold. The width $W$ supplied by the lemma is at most $\sqrt{\log b}=W^3$. This verifies the required prime windows. [Proof · Auxiliary primes in long windows](/proof/notes?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean#l69-exists_prime_modeq_one_log_mem) · [Lean source · Choose consecutive powers and bound the modulus](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=74#L61) · [Lean source · Compare the window widths](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=103#L101)

**A principal product from two split primes.** Let $K=\mathbb Q(\sqrt{-d})$ have class number $h$. For $i=0,\ldots,h$ choose the starting points $U_i=10W^6+2iW$. For sufficiently large $W$, we have $W\le U_i\le W^n$ and $U_i+W\le11W^6$. The windows of width $W$ are pairwise disjoint. Choose $p_i\equiv1\bmod Q$ in each. Since $N_1d\mid M_\omega$, we have $p_i\equiv1\bmod N_1d$. This gives $\chi_K(p_i)=1$, so $p_i$ splits in $K$ into the two prime ideals $I_i,J_i$ with product $(p_i)$. Applying the preceding class-group lemma to these pairs gives $i\ne j$ and $I_iJ_j=(\pi_G)$. Taking norms gives $\pi_G\bar\pi_G=p_ip_j$. Set $g_0=p_i,g_1=p_j$ in the data to obtain the two distinct primes with the required congruences and bounds $b^{10}\le g_\ell\le b^{11}$. [Lean source · Disjoint windows, splitting, and selection by ideal class](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=83#L75) · [Divisibility relations among the moduli](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l68-parametersm%CF%89 "Starts at the first subsection for these definitions or lemmas") · [Lean source · Sizes of the primes and the norm of the product](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=99#L92)

**The set of thick positions.** Write $B_0=N_0\,3^{c_s}$. Multiply the infinite place indexed by $-1$ by the nonnegative powers of the place indexed by $B_0+1$. The class of every resulting place modulo $B_0$ is $-1$, so the congruences at the divisors required by the data hold. Map the place classes to the unit group modulo $2^{s+1}$. Let $o$ be the order of the image of $B_0+1$. The two-adic valuation bound gives $2^s\le(B_0+2)o$. [Lemma · Lower bound for the order modulo a power of two](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l86-two_pow_le_of_pow_eq_one) · [Residue class of the integer indexing a place](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l193-parameterstwo_pow_dvd_n%E2%82%81 "Starts at the first subsection for these definitions or lemmas") · [Lean source · The coset of places and its generator](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=94#L84)

To apply the sphere construction, choose a power of two $J=2^k$ satisfying the following inequalities.

$$
J^n\le 2^s/W\le (2J)^n.
$$

Such a $J$ exists because $m\ge e^{t/2}$ gives $2^s=m^{22}\ge e^{11t}\ge W$. Set $L=324s$. By $3^{c_s}\le243s$ and $s\le32t$, for fixed $P,n$ the quantity $L^n(B_0+2)$ is at most a fixed multiple of $t^{n+1}$, which is eventually at most $W$. The resulting order bound is as follows.

$$
(LJ)^n
\le \frac{2^s L^n}{W}
\le \frac{2^s}{B_0+2}
\le o.
$$

The sphere construction gives thick positions $T$ with the prescribed congruences and the exclusion of the specified three-term relations. Its cardinality bound is $|T|\ge J^n/(nJ^2)\ge 2^s/(2^n n W J^2)$. Since $J^n\le2^s/W\le W^n$, it follows that $J\le W$. For large $t$, we have $2^n n 3^{c_s}\le W$, so $2^n n 3^{c_s}J^2\le W^3\le W^5$. Substitution gives the following bound.

$$
|T|\ge \frac{3^{c_s}2^s}{W^6}=\frac{\operatorname{towerDeg}(s)}{\log b}.
$$

This is the required lower bound on the number of thick positions. Insert $T$, the two primes, $\pi_G$, the ranks, and the three scales into the data record. [Lean source · Order bound for the carry-free exponent calculation](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=91#L84) · [Lean source · From sphere cardinality to the number of thick positions](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=108#L104)

[Lean source](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=108#L49)
