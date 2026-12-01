# Twisted Voronoi congruences and a uniform Stickelberger integer

### L15 Nat.ModEq.coprime_of_modEq_one

A natural number $a$ congruent to $1$ modulo $b$ has greatest common divisor with $b$ equal to $\gcd(1,b)=1$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=16#L15)

### L21 smul_bernoulli_mem_lifts

Let $N\ge1$ and let $B_n(T)$ be the Bernoulli polynomial. Induct strongly on $n$ to show that $(n+1)!N^n B_n(T/N)$ has integer coefficients. Use the recurrence
$$
B_n(X)=X^n-\frac{1}{n+1}\sum_{k<n}\binom{n+1}{k}B_k(X).
$$
After multiplication by $(n+1)! N^n$, the leading term becomes $(n+1)!T^n$. Each lower term is $(k+1)!N^k B_k(T/N)$ times the integer $\frac{n!}{(k+1)!}N^{n-k}\binom{n+1}{k}$ since $k+1\le n$. The induction hypothesis gives integral coefficients for the lower terms, and for $n=0$ the sum is empty. Thus the rational polynomial has integer coefficients. [Lean source](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=26#L21)

### L31 IsStickelbergerBound

The property for a natural number $X$ has two conditions. For each prime $\ell$, there is a $c\equiv1\pmod N$ coprime to $\ell$ such that $(c^e-1)(c^{e+1}-1)\mid X$. Also, for each $c\equiv1\pmod N$, each characteristic-zero domain $O$, and each character $\psi$ modulo $N$ with $\psi(-1)=-(-1)^e$, there is $w\in O$ such that for every positive integer $m$ coprime to $c$,
$$
(c^{e+1}-1)X\equiv 2w\sum_{0\le a<Nm}
   \left\lfloor\frac{ca}{Nm}\right\rfloor a^e\psi(a)\pmod{mO}.
$$
The same $w$ works for all such $m$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=34#L31)

### L43 LFunction_neg_nat_eq_zero_iff

Since $e\ge1$, apply the reflection lemma for zeros of Dirichlet $L$-functions at $s=-e$. If $L(\chi,-e)=0$, either the Gamma factor for $\chi$ has a pole there or $L(\chi^{-1},1+e)=0$. The latter case is excluded by nonvanishing at $\operatorname{Re}(1+e)>1$. Conversely, at a pole the formalized Gamma factor has value $0$, so the completed $L$-function quotient identity gives $L(\chi,-e)=0$. The Gamma factor is $\Gamma_{\mathbb R}(s)$ for even $\chi$ and $\Gamma_{\mathbb R}(s+1)$ for odd $\chi$. The pole occurs when $e$ is even in the first case and $e$ is odd in the second. These are precisely $\chi(-1)=(-1)^e$. [Reflection of zeros for possibly imprimitive characters](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l27-lfunction_one_sub_eq_zero) · [Lean source](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=49#L43)

### L58 voronoi_congruence

Put $f=Nm\ne0$. Since $c\equiv1\pmod N$ and $(c,m)=1$, we have $(c,f)=1$. Multiplication by $c$ permutes the residues modulo $f$. For $0\le t<f$ write $k_t=\lfloor ct/f\rfloor$ and let $u_t=ct-fk_t$ be the standard residue of $ct$. Since $u_t\equiv t\pmod N$, we have $\chi(u_t)=\chi(t)$. Binomial expansion gives
$$
u_t^{e+1}\equiv c^{e+1}t^{e+1}-(e+1)c^e f\,k_t\,t^e\pmod{f^2O}.
$$
Multiply each term by $\chi(t)$ and sum, using the permutation $t\mapsto u_t$ to obtain
$$
(c^{e+1}-1)\sum_t \chi(t)t^{e+1}
 \equiv (e+1)c^e f\sum_t k_t\,t^e\chi(t)\pmod{f^2O}.
$$

[Lean source](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=66#L58)

### L70 exists_isStickelbergerBound

Use L21 to take the integral polynomial $P(T)=(e+3)!N^{e+2}B_{e+2}(T/N)$. Set $D=(e+3)!(e+2)N$ and $b(t)=P'(t)$. The derivative and difference identities for Bernoulli polynomials give
$$
b(t)=DN^e B_{e+1}(t/N),\qquad
P(t+N)-P(t)=D t^{e+1}.
$$
For a residue $t$ modulo $N$ set $g(t)=2b(t_{\rm rep})+(-1)^e1_{t=1}+1_{t=-1}$, with $t_{\rm rep}\in[0,N)$. Index rows and columns by $U=(\mathbb Z/N)^\times$ and set $T_{s,t}=g(t/s)$. For any coefficient-ring character $\psi$, the vector $(\psi(t))_{t\in U}$ has eigenvalue
$$
\lambda_\psi=\sum_{t\bmod N}\psi(t)g(t)
=2 B_\psi+(-1)^e+\psi(-1),\qquad
 B_\psi=\sum_{0\le t<N}\psi(t)b(t).
$$
In row $s$ replace $t$ by $su$ and use $\psi(su)=\psi(s)\psi(u)$ to obtain the first equality. A Dirichlet character vanishes on nonunit residues, so the sum can include all residues.

For a complex character $\chi$, the Hurwitz formula $\zeta(-e,x)=-B_{e+1}(x)/(e+1)$ and the Hurwitz expansion of $L(\chi,-e)$ give $B_\chi=-D(e+1)L(\chi,-e)$. By L43, if $\chi(-1)=(-1)^e$, then $B_\chi=0$ and $\lambda_\chi=2(-1)^e\ne0$. In the other parity the correction terms cancel and $B_\chi\ne0$. Every complex character therefore has nonzero eigenvalue. Character orthogonality makes the complex characters of the finite abelian group $U$ a basis of its function space. Consequently $T$ has nonzero determinant.

Set $c_1=1+N$, $c_2=1+2N$ and take
$$
X=|\det T|\prod_{i=1}^2(c_i^e-1)(c_i^{e+1}-1).
$$
Since $e,N\ge1$, all the factors are positive. Both $c_1,c_2$ are congruent to $1$ modulo $N$, and $2c_1-c_2=1$. Every prime is coprime to at least one of them. Use that $c_i$ to obtain the first divisibility condition.

Now fix $O,c,\psi$ satisfying the hypotheses of the second condition. Multiply the eigenvector identity by the adjugate and take the identity coordinate. Since $\psi(1)=1$, this gives $\lambda_\psi\mid\det T$ in $O$ and hence $\lambda_\psi\mid X$. The parity condition gives $\lambda_\psi=2B_\psi$, so write $X=2u B_\psi$ for $u\in O$ independent of $m$. For any allowed $m$ put $f=Nm$. Split the same sum $\sum_{0\le t<N+f}\psi(t)P(t)$ into lengths $N,f$ in one order and lengths $f,N$ in the other. Both lengths are multiples of the period, giving
$$
D\sum_{0\le t<f}\psi(t)t^{e+1}
 =\sum_{0\le t<N}\psi(t)\bigl(P(t+f)-P(t)\bigr)
 \equiv f B_\psi\pmod{f^2O}.
$$
The congruence uses the expansion of the integer polynomial, $P(t+f)\equiv P(t)+f b(t)\pmod{f^2O}$. Multiply the congruence of L58 by $D$ and substitute the preceding relation. Since $f\ne0$ and $O$ is a characteristic-zero domain, cancel one factor of $f$. If
$$
S=\sum_{0\le t<f}\left\lfloor\frac{ct}{f}\right\rfloor t^e\psi(t),
$$
then $(c^{e+1}-1)B_\psi\equiv D(e+1)c^e S\pmod{fO}$, and thus also modulo $mO$. Multiply by $2u$ and set $w=uD(e+1)c^e$ to obtain the second condition.

Finally bound the size. Set $M=DN^e(e+1)!$, $d=\varphi(N)$, and $Y=N+e+3$. For $0\le t\le N$ the Fourier expansion of the Bernoulli polynomial converges absolutely since $e+1\ge2$. Bounding the terms gives
$$
|B_{e+1}(t/N)|\le
\frac{2(e+1)!}{(2\pi)^{e+1}}\sum_{n\ge1}n^{-(e+1)}
<17(e+1)! .
$$
Thus $|b(t)|<17M$ and each matrix entry has modulus at most $34M+2\le64M$. Expanding the determinant gives $|\det T|\le d!(64M)^d$. By $a\le2^a$ and $a!\le a^a$,
$$
64M\le 2^{6+(e+3)^2+(e+2)+N(e+1)+(e+1)^2}\le 2^{4Y^2}.
$$
Since $d\le N\le Y$, we have $|\det T|\le2^{Y^2+4Y^3}$. The product of the four remaining factors is at most $(c_1c_2)^{2e+1}\le2^{6Y^2}$. Combining these gives $X\le2^{4Y^3+7Y^2}\le2^{Y^6}$, with the last inequality from $Y\ge5$. [The twisted Voronoi congruence](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l58-voronoi_congruence) · [Trivial zeros at negative integers](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l43-lfunction_neg_nat_eq_zero_iff) · [Lean source](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=117#L70)
