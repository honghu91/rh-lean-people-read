# Root strings of spherical Hecke polynomials and orthogonality

### L32 IsExponent.eq_zero_of_eq_zero_on_spherical

Let $(\operatorname{torusChar}(\theta),\ell)$ be an exponent, with each $\theta_i$ trivial on units and $|\theta_i(\varpi)|$ nonincreasing. Suppose $\ell$ vanishes on the spherical vectors. We show $\ell=0$.

Let $P_m$ have block function $i\mapsto\min(i,m)$. The group $P_0$ is the integral general linear group, and $P_N$ is the Iwahori of matrices upper triangular after reduction. For $k\in P_N$, the diagonal entries are units. Normalize them to $1$ by a diagonal unit to get a pro-p Iwahori element. The factorization applies to every element of $P_N$, and the exponent is invariant under both factors since the $\theta_i$ are trivial on units, so $\ell$ is invariant under $P_N$. It suffices to prove inductively from $m=0$ that $\ell$ vanishes on each $P_m$-fixed space, and then average over $P_N$. [Exponent on diagonal units and the pro-p Iwahori subgroup](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l110-isexponentapply_diaggl_unit) · [Lean source · Invariance under the full Iwahori subgroup](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=43#L32)

Assume $\ell$ vanishes on the $P_m$-fixed vectors. Let $x$ be fixed by the subgroup of $P_m$ preserving the $m$th coordinate line after reduction. This line stabilizer lies in $P_{m+1}$, so this includes vectors fixed by $P_{m+1}$. Write $b_i=\ell(\rho(P_{(m\,i)})x)$ and $a_i=(q-1)q^i b_i$, with $q$ the residue-field cardinality. The column orbit count gives a $P_m$ average with $\ell$ value $\sum_{i\ge m}a_i$, so that sum is zero. It also gives a vector $z$ fixed by the corresponding block subgroup whose off-diagonal entries in row $m$ vanish after reduction, satisfying

$$
\ell(\rho(P_{(m\,i)})z)=a_i+(1-q^{-1})\sum_{h>i}a_h\qquad(i\ge m).
$$

[The two column orbit sums](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean#l125-exists_line_orbit_sums) · [Lean source · Orbit counts for the inner induction](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=49#L44)

Induct on the threshold $j$ to show that if $b_i$ vanishes for all $i\ge j$, then $b_m=0$. The case $j=0$ is immediate. Suppose $b_i=0$ for $i>j$ and assume $b_m\ne0$. The equation $\sum_{i\ge m}a_i=0$ forces $j>m$. Take $D$ with sole nonidentity coordinate $\varpi^{-1}$ at $m$, and set

$$
x^*=\theta_j(\varpi)\rho(D)z-q^N(1-q^{-1})x.
$$

Conjugate an element preserving the original line by $D^{-1}(\cdot)D$. Its off-diagonal entries in column $m$ stay integral after division by $\varpi$, and the off-diagonal entries in row $m$ enter the maximal ideal after multiplication by $\varpi$. The other required block conditions are unchanged. Thus $x^*$ is still fixed by the original line stabilizer. Move $\rho(D)$ past the permutation to coordinate $i$ and apply the monomial translation formula for the exponent factor $q^{N-1-i}/\theta_i(\varpi)$. In $b_i^*$ both terms vanish for $i>j$. At $i=j$ they cancel using $a_j=(q-1)q^j b_j$. Induction gives $b_m^*=0$. The orbit formula and $\sum_{i\ge m}a_i=0$ give $\ell(\rho(P_{(m\,m)})z)=q^{-1}a_m$. Substitute into $b_m^*=0$ and cancel the nonzero value $b_m$ to get $\theta_j(\varpi)=q\theta_m(\varpi)$. This contradicts the nonincrease of absolute values since $j>m$ and $q>1$. [Valuations and eigenvalues in monomial translation](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l117-isexponentapply_monomial_translate) · [Lean source · A new fixed vector and the sorting contradiction](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=62#L50)

Take $j=N$, for which the tail condition is empty. Thus the functional vanishes on the vectors fixed by the original line stabilizer, in particular on the $P_{m+1}$-fixed vectors. Induction from the spherical space to $P_N$ and the established $P_N$-invariance of $\ell$ give $\ell=0$. [Lean source · The endpoints of the two inductions](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=62#L42)

[Lean source](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=62#L32)

### L65 HasRootString

Given polynomials $P,R$, complex numbers $q,d$, and length $t$, the condition asks for a polynomial $W$ with

$$
P(dX)=\left(\prod_{i=0}^{t-1}(X-q^i)\right)W(X),\qquad W\mid R.
$$

When $d\ne0$, this lists the roots $d,dq,\ldots,dq^{t-1}$ of $P$ and records divisibility of the remaining factor. [Lean source · Root strings and the remaining factor](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=66#L64)

### L79 chain_lemma

Let $x\ne0$ be a spherical common eigenvector of a smooth unitary representation with $T_jx=t_jx$ and $P(X)=\sum_j(-1)^jq^{\binom j2}t_jX^{N-j}$. Let $\beta=\operatorname{diag}(\varpi,1,\ldots,1)$, let $I$ be the pro-p Iwahori subgroup, and let $P_I$ be its normalized average. Write $n=N-1$. On the $I$-fixed space use

$$
U=q^nP_I\rho(\beta)P_I,\qquad U'=q^nP_I\rho(\beta^{-1})P_I .
$$

The operator $U$ is the unnormalized Hecke operator for $I\beta I$. Unitarity and self-adjointness of averaging make $U'$ the adjoint of $U$. For a polynomial $G$, the adjoint of $G(U)$ is $\bar G(U')$, where $\bar G$ conjugates the coefficients. This follows by Horner expansion. [The Hecke operator for the first coordinate](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l64-heckecoset_mulsingle_zero_eq) · [Lean source · The two compressed operators and polynomial adjoints](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=118#L83)

**Recurrences from the two lattice counts.** Write $s_j=T^1_jx$. Then $s_0=x$ and $s_{n+1}=0$, since a lattice containing the first basis vector has codimension at most $n$. Each $s_j$ is $I$-fixed. Use the hyperplane count with $r=0$ and $\psi=P_I$ to obtain

$$
U s_j=q^j(t_{j+1}x-s_{j+1})\qquad(0\le j\le n).
$$

Apply the same count in the inverse-transpose representation. Set $D=\operatorname{diag}(1,\varpi^{-1},\ldots,\varpi^{-1})$ and take $\psi=P_I\rho(D^{-1})$. Inverse transpose turns the first-row operations in the count into first-column operations. Conjugating by $D^{-1}$ multiplies the entries below the diagonal by $\varpi$, so $P_I$ removes their action. By lattice duality, $T_j^1$ in the inverse-transpose representation gives $\rho(D)s_{n-j}$, and the full $T_j^0$ gives $\rho(D\beta^{-1})t_{N-j}x$. Substituting into the count yields

$$
U' s_j=q^{-j}t_j U'x-q^{n-j}s_{j-1}\qquad(1\le j\le n).
$$

Use $T_0^0x=T_0^1x=x$ in the two duality formulas to obtain $x=t_N\rho(D\beta^{-1})x=\rho(D)s_n$. Hence $t_N\ne0$, $U'x=q^nt_N^{-1}s_n$, and $UU'x=q^{2n}x$. It follows from the recurrences and these endpoints that both $U,U'$ preserve $V=\operatorname{span}\{s_0,\ldots,s_n\}$. [Hyperplane count](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l115-partialhecke_hyperplane_count) · [Inverse-transpose duality of lattices](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l173-partialhecke_dual) · [Lean source · The two recurrences and their endpoint conditions](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=120#L88)

**Divided-difference identities.** Put $a_j=(-1)^jq^{\binom j2}t_j$ and $p_m(X)=\sum_{j=0}^m a_jX^{m-j}$. Using $t_0=1$ and $p_{m+1}=Xp_m+a_{m+1}$, the recurrence for $U$ gives $v_m=p_m(U)x=(-1)^m q^{\binom m2}s_m$ through $m=N$. Then $p_N=P$, so $P(U)x=0$, and $V$ is the $U$-cyclic space generated by $x$. Put $Q=q^n/q=q^{n-1}$. The recurrence for $U'$ reads $U'v_m=q^{-m}a_mU'x+Qv_{m-1}$ for $1\le m\le N$. The last case follows from $v_N=0$ and $U'x=q^nt_N^{-1}s_n$.

Set $D_{c,m}(X)=(p_m(X)-p_m(c))/(X-c)$. It is a polynomial with $D_{c,m+1}=cD_{c,m}+p_m$. Induct on $m$ with the recurrence for $U'$ on $v_m$ to obtain

$$
c U'D_{c,m}(U)x
=q^{-m}p_m(qc)\,U'x+QD_{c,m}(U)x-U'v_m.
$$

In the step from $m$ to $m+1$, the term $-U'v_{m+1}$ cancels the added terms $q^{-m-1}a_{m+1}U'x+Qv_m$. Set $m=N$, $u=D_{c,N}(U)x$, and $a=q^{-N}P(qc)$ to get

$$
(U-c)u=-P(c)x,\qquad cU'u=aU'x+Qu.
$$

[Lean source · Horner recursion and the two operator identities](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=137#L121)

**Upper endpoints of root strings.** If $P(c)=0$, then $Uu=cu$. Use $UU'x=q^{2n}x$ and pair the second identity against $U'x$ to get

$$
c(q^{2n}-Q)B(x,u)=a q^{2n}B(x,x).
$$

Next pair it against $u$ and use the conjugate of the first pairing to eliminate $B(u,x)$. This gives

$$
(|c|^2-Q)B(u,u)=\frac{|a|^2q^{2n}}{q^{2n}-Q}B(x,x).
$$

Since $q>1$, we have $q^{2n}-Q>0$. If $P(qc)\ne0$, then $a\ne0$ and the right side is strictly positive. Since $B(u,u)\ge0$, this implies $|c|^2\ge q^{N-2}$. [Lean source · Positivity gives the bound at the end of a string](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=142#L136)

**Removing an adjacent root and deriving orthogonality.** If $P(c)=P(qc)=0$ and $c\ne0$, the identities give $B(x,u)=0$ and $U'u=(Q/c)u$. By adjointness move each power of $U$ onto $u$, obtaining $B(G(U)x,u)=0$ for every $G$. Taking $G=D_{c,N}$ gives $B(u,u)=0$. Positive definiteness makes the divided difference vanish, giving $(P/(X-c))(U)x=0$. [Lean source · The two adjacent roots remove a linear factor](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=148#L143)

Now suppose $P(d^{-1}X)=\prod_{j=0}^{k}(X-q^j)W(X)$ with $W\mid R$, and let $c_j=q^j/d$. We show that $(X-c_k)W(dX)$ evaluated at $U$ kills $x$. If $k=0$, the polynomial is a scalar multiple of $P$. For $k>0$, apply induction to the first $k$ roots, including the last factor in the remaining polynomial. Thus $v=(U-c_k)W(dU)x$ satisfies $Uv=c_{k-1}v$. The removal result at the adjacent roots $c_{k-1},c_k$ gives $\prod_{j<k-1}(U-c_j)v=0$. On $v$ this product acts by a nonzero scalar since the roots are distinct. Hence $v=0$. Replacing $W(dX)$ by the multiple $R(dX)$ preserves vanishing. [Lean source · Cancel linear factors by induction along the string](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=159#L149)

Put $G(X)=(dX-q^k)R(dX)$. Since $G(U)x=0$ and $V$ is generated cyclically by $U$, the operator $G(U)$ vanishes on $V$. The vector $\overline G(U')x\in V$ is orthogonal to $V$ by adjointness, so positive definiteness makes $\overline G(U')x=0$. Thus $B(x,G(U)y)=0$ for every $I$-fixed $y$. [Lean source · Orthogonality for every pro-p Iwahori-fixed test vector](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=152#L131)

[Lean source](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=159#L79)

### L166 isRoot_string_of_norm

Suppose $P(c)=0$ and $|c|^2q^k=q^N$. First compare adjoints of the spherical Hecke operators. Local duality writes the adjoint of $T_j$ as $T_{N-j}$ followed by the action of $\varpi^{-1}I_N$. The operator $T_N$ is the action of $\varpi I_N$, so $t_N\ne0$ and $\bar t_j=t_{N-j}/t_N$ on $x$. Substitute into the coefficients of $P$, reverse the indices, and collect powers of $q$ to get, for $z\ne0$,

$$
\overline{P(z)}
=\frac{(-\bar z)^N}{t_Nq^{\binom N2}}\,
P\big(q^{N-1}/\bar z\big).
$$

Thus roots are paired by $z\mapsto q^{N-1}/\bar z$. For $z=cq^i$, the partner is $cq^{k-1-i}$. [Duality of spherical Hecke operators](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l190-heckegl_dual) · [Lean source · Reversal of the Hecke polynomial by adjointness](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=179#L166)

Use strong induction on $0\le i<k$. The case $i=0$ is the given root. If $i>0$ and $cq^i$ were absent, the previous root $cq^{i-1}$ would have no successor. The endpoint bound gives $|c|^2q^{2(i-1)}\ge q^{N-2}$. The equality $|c|^2q^k=q^N$ yields $2i\ge k$. Thus $j=k-1-i<i$ with $j\ge0$. By induction $cq^j$ is a root, and reciprocal pairing makes $cq^i$ a root as well, a contradiction. Hence the entire prescribed string occurs. [Endpoint bound and cancellation for adjacent roots](/proof/notes?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean#l79-chain_lemma) · [Lean source · The paired index is covered by induction](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=182#L180)

[Lean source](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=182#L166)
