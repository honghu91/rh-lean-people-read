# Tight frames of every sufficiently large length with a unit vector

### L12 Parameters.coe_trace_eq_sum

The selected infinite places index the Galois automorphisms of $E/K$. Write the field trace as the sum of the Galois conjugates and apply the fixed complex embedding of the base field. This gives $\operatorname{Tr}_{E/K}(z)=\sum_\tau\Phi_\tau(z)$ under that embedding. [Lean source · Reindexing the trace by the Galois automorphisms](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=13#L12)

### L15 Parameters.herm_mem_quadInt

If $\alpha^{-1}x,\alpha^{-1}y$ are integral at all finite places, then $x\bar y$ locally lies in $\alpha\bar\alpha$ times the integer ring. Let $D$ generate the relative different. Since $\alpha\bar\alpha D$ is a unit at each place, $D x\bar y$ is everywhere integral, so $x\bar y$ belongs to the relative inverse different. Its relative trace lies in $\mathcal O_K$. Expanding the trace gives the desired Hermitian sum. [The local unit identity for the different](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l211-parametersv_alpha_mul_reldifferentgen) · [Relative trace as a sum over embeddings](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l12-parameterscoe_trace_eq_sum) · [Lean source · The relative inverse different and the field trace](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=23#L15)

### L29 Parameters.adeleExtension_alpha

For an embedding $\varphi:E\to\mathbb C_p$, read the component of $\alpha$ at the induced place through that embedding. If the place divides $c_0=(1+\sqrt{-d})/2$, the value is $\varphi(\mathrm{relDifferentGen})^{-1}$. At the other places $\alpha$ has value $1$ by definition. [Lean source · Definition at the two types of places](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=31#L25)

### L36 Parameters.norm_iota_periodFactor

Write the period factor as $s_1=s_0/u_0$, with $f$ the number of infinite places. The Chowla–Selberg unit $u_0$ has $p$-adic norm one and $s_0^f=\chi_{\rm fin}(\alpha)^{-1}$. The norm of the finite multiplier gives $|\iota_p(s_1)|^f=\prod_\tau\|\alpha\|_{\iota_p\circ\overline{\Phi_\tau}}^{-1}$. The weight embeddings agree on the base field, so membership in the support of $c_0$ is independent of $\tau$. On the support, the relative different is Galois-invariant over the base field, so the conjugates of its generator differ by units and have the same local norm. Off the support these norms of the idèle are one. Thus every factor is the same. Taking the positive $f$th root gives $|\iota_p(s_1)|=\|\alpha\|_{\iota_p\circ\overline{\Phi_\tau}}^{-1}$. [Local norm formula for the finite multiplier](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l79-weildatanorm_map_chifin) · [Definition of the period factor](/proof/notes?file=src%2FNew%2FCurve%2FPeriodDefs.lean#l46-parametersperiodfactor) · [The local value of the idèle](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l29-parametersadeleextension_alpha) · [Lean source · Taking powers and comparing local norms under the embeddings](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=43#L33)

### L45 Parameters.norm_periodFactor_mul_conj_le_one

If $\alpha^{-1}y$ is integral, its norm under each weight embedding is at most one. By the norm formula for the period factor this equals $|\iota_p(s_1\overline{\Phi_\tau(y)})|$, giving the bound. [Lean source · Replacing the period factor by the local norm of $\alpha^{-1}$](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=48#L45)

### L52 Parameters.norm_iota_periodFactor_eq_one

If $p\nmid N_1$, the generator of the relative different is a unit above $p$, since it divides $N_1$. The local formula for $\alpha$ therefore gives norm one there. The period-factor norm formula then gives $p$-adic norm one for the period factor. [Lean source · The different generator divides the conductor](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=55#L52)

### L59 Parameters.isTightFrame_zeta_pow

Take the powers $\zeta^i$ of a primitive $N_1$th root, each with multiplicity $k$. Roots of unity are integral, and the inverse idèle is integral, so they satisfy the lattice condition of a tight frame. For any two embeddings the Hermitian sum is $k\sum_i(\Phi_\sigma(\zeta)/\Phi_\tau(\zeta))^i$. For equal embeddings it is $kN_1$. Distinct embeddings differ on the generator $\zeta$, so the ratio is a nontrivial root of unity and the sum is zero. This is a tight frame of length $kN_1$. [Lean source · Orthogonality of the powers of a root of unity](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=66#L57)

### L71 Parameters.exists_cyclotomic_different_factor

For the prime $\ell\mid N$ write $N=\ell^{a+1}M$ with $\ell\nmid M$, and put $r=N/\ell$. Thus $M$ has exactly the prime divisors of $N$ other than $\ell$. The cyclotomic factorization gives

$$
X^N-1=(X^r-1)\Phi_N(X)Q(X).
$$

Differentiate at the primitive root $\zeta$ to get $N=\zeta(\zeta^r-1)\Phi_N'(\zeta)Q(\zeta)$. Put $Y=\zeta^{\ell^a}$ and $Z=Y^\ell$. Differentiate the polynomial identities $\Phi_N(X)=\Phi_{\ell M}(X^{\ell^a})$ and $\Phi_M(Y^\ell)=\Phi_M(Y)\Phi_{\ell M}(Y)$ to obtain

$$
\zeta\,\Phi_M(Y)\Phi_N'(\zeta)=\ell^{a+1}Z\Phi_M'(Z).
$$

Combine the identities and use $Y^M-1=\Phi_M(Y)H(Y)$. Cancel the nonzero $\Phi_M(Y)$ to get $M=Q(\zeta)H(Y)Z\Phi_M'(Z)$. Put $V=\zeta^{-1}H(Y)Z\Phi_M'(Z)$. Since $\zeta$ is a unit, $V$ lies in the original ring. The relation $M=\zeta Q(\zeta)V$ gives $V\mid M$. Substitute it in the first identity to obtain $(\zeta^r-1)\Phi_N'(\zeta)M=NV$. [Lean source · Two cyclotomic derivative identities and divisibility](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=85#L68)

### L90 Parameters.exists_isTightFrame

Given $m\ge(dN_1)^6(R+1)$, we construct a tight frame of length $m$ whose multiplicities are at least $R$ and with some vector having unit coordinates after period normalization. Let $N=N_1$ and $n_0=(d+1)/4=c_0\bar c_0$. Every prime factor of $N$ divides $n_0$, so the latter is nilpotent in $\mathbb Z/N$. The difference of two values of $z\mapsto n_0z^2+z$ factors as $(z-z')(1+n_0(z+z'))$. The second factor is a unit, so the map is bijective on the finite ring. Take $0\le z<N$ with $n_0z^2+z+1=Ne_0$ and set $t=\bar c_0+n_0z$. Using $c_0+\bar c_0=1$ gives $t+\bar t=1+2n_0z$ and $t\bar t=n_0Ne_0$. [Lean source · Solving the quadratic congruence over the finite ring](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=105#L87)

**The second family of frame lengths.** For each prime factor $\ell\mid N$, take $r_\ell,M_\ell,V_\ell$ from the cyclotomic lemma and put $a_\ell=\zeta^{r_\ell}$. Use the following vectors for $0\le j<r_\ell$ and $0\le i,k<\ell$

$$
u_{\ell,j,k,i}
=\zeta^j\!\left(\mathbf1_{k=0}a_\ell^i
+\frac{tM_\ell}{N}(a_\ell^i-a_\ell^k)\right).
$$

If the images of $a_\ell$ at two embeddings differ, orthogonality of the $\ell$th roots makes the sum over $i,k$ vanish. If those images agree, the sum over $j$ is geometric with ratio an $r_\ell$th root, and vanishes unless the embeddings agree on $\zeta$ and hence coincide. Write $b_\ell=tM_\ell/N$. For equal embeddings the initial, cross, and square terms contribute $N$, $N(b_\ell+\bar b_\ell)$, and $2\ell N|b_\ell|^2$, respectively. Substituting the identities for $t$ gives the frame length

$$
c_\ell=N+M_\ell\bigl(1+2n_0(z+\ell M_\ell e_0)\bigr).
$$

Check integrality at each finite place. On the support of $c_0$, multiplication by the relative different generator clears the denominator of $(a_\ell-1)M_\ell/N$ by the cyclotomic lemma, and $a_\ell^i-a_\ell^k$ is divisible by $a_\ell-1$. Elsewhere $c_0$ is a unit. The relation $t(c_0+n_0z)=n_0Ne_0$ gives $N\mid t(c_0^N-(-n_0z)^N)$, and $N\mid n_0^N$ then gives $N\mid t c_0^N$. This clears the remaining denominators. Thus each family satisfies the lattice condition. [Cyclotomic different divisibility](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l71-parametersexists_cyclotomic_different_factor) · [Lean source · The vectors and their orthogonality](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=130#L113) · [Lean source · Clearing denominators at both types of places](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=148#L140)

**Adjusting the length.** Combine the families to obtain length $c=\sum_{\ell\mid N}c_\ell$, summing over prime divisors. For each $p\mid N$, the terms other than $c_p$ vanish modulo $p$, and $c_p\equiv M_p\ne0\bmod p$ since $p\mid n_0$. Thus $c,N$ are coprime. Since $z<N$, we have $e_0\le(n_0+1)N$. The numbers $\ell,M_\ell$ and the number of prime factors are at most $N$, giving $c+N\le(3+2n_0(n_0+2))N^5\le d^6N^5$. The hypothesis therefore gives $m'=m-R(c+N)\ge(c-1)(N-1)$. Choose $0\le A<N$ with $Ac\equiv m'\bmod N$. Then $m'-Ac\ge-(N-1)$ is divisible by $N$, so is nonnegative and equals $BN$. Combine $A+R$ copies of the frame of length $c$ and $B+R$ copies of the root-of-unity frame of length $N$ to get the desired length.

If $|\iota_p(s_1)|=1$, choose the vector $1$ from the root-of-unity frame. Otherwise $p\mid N$, and every weight embedding induces a place in the support of $c_0$ by the period-factor norm formula. Take the vector with $\ell=p,j=0,k=1,i=0$. On multiplying by the relative different generator it becomes $-tV_p$. Since $V_p\mid M_p$ and $p\nmid M_p$, the factor $V_p$ is a unit. The factor $t$ reduces to $1$ at these places, so it is a unit as well. The period-factor norm formula then gives norm one for each $\iota_p(s_1\overline{\Phi_\tau(u)})$. [Lean source · Combining two coprime lengths](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=117#L104) · [Lean source · Choosing a vector with every coordinate a unit](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=139#L131)

[Lean source](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=148#L90)
