# Real-analytic continuation and nonvanishing of Hecke L-functions at s = 1

### L23 CharUnramifiedAt.apply_locIdele_eq_zpow

Set $k=-\log v(x)$ and write $\pi_w$ for the uniformizer. Since $v(\pi_w)=\exp(-1)$, the valuation of $x\pi_w^{-k}$ is $1$. The unramifiedness hypothesis makes the character value of its local idele equal to $1$. Multiplicativity of the character and of `locIdele` then gives $\psi(\operatorname{locIdele}(w,x))=\psi(\operatorname{locIdele}(w,\pi_w))^k$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=26#L23)

### L36 IsHeckeOfType.norm_eq_one

Let $U$ be the kernel of $x\mapsto|\psi(x)|$. It is open because it contains the open kernel of $\psi$. In the principal-idele identity of `IsHeckeOfType` the archimedean factors have modulus $1$. Taking absolute values puts all principal ideles in $U$. By `finiteIndex_idele_subgroup_of_isOpen`, $U$ has finite positive index $d$. For any $x$ we have $x^d\in U$, so $|\psi(x)|^d=1$. Since $|\psi(x)|>0$, the modulus equals $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=39#L36)

### L41 IsHeckeOfType.norm_heckeCoeff_le

By `heckeCoeff`, a place $v\in S$ has coefficient zero. For $v\notin S$ the coefficient is the value of $\psi$ at the uniformizer idele. The modulus of that value is $1$ by `IsHeckeOfType.norm_eq_one`, so the coefficient has modulus at most $1$ in either case. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=42#L41)

### L44 IsHeckeOfType.pow

The kernel of $\psi^d$ contains the open kernel of $\psi$, so it is open. Raise the original principal-idele identity to the power $d$. Distributing the power over the finite product changes the phase exponents from $n_w$ to $dn_w$. This is the identity of the required type for $\psi^d$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=45#L44)

### L49 IsHeckeOfType.ne_one

Suppose $\psi=1$. The identity on principal ideles then makes the function
\[
(y_u)_u\longmapsto\prod_u (y_u/|y_u|)^{n_u}
\]
equal to $1$ on the archimedean image of $K^\times$. The function is continuous where all coordinates are nonzero. Since $K$ is CM, `denseRange_Φ` makes this image dense in that open region, so the function is identically $1$ there. As $n\ne0$, choose $w$ with $n_w\ne0$ and set $y_w=\exp(i\pi/n_w)$, taking $y_u=1$ for the other coordinates. The function then has value $-1$, a contradiction. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=53#L49)

### L59 IsHeckeOfType.tate_integral

Let $J$ be the finite idele group of integral units at every place and let $V$ be open and contain the identity. Put $W=J\cap V$ and $\kappa=\mu(W)$. Since $W$ is open and contains $1$, its Haar measure is positive. Compactness of $J$ gives finite $\mu(W)$, so $\kappa$ is nonzero as a real number. Let $d$ be the divisor homomorphism of finite ideles. Its kernel is $J$, and it sends the uniformizer idele $\varpi_v$ to the prime ideal $v$. A finite idele is integral exactly when all its divisor multiplicities are nonnegative. Extend the prime Hecke coefficients multiplicatively by prime factorization to an ideal function $\chi$ with $\chi(0)=0$. Each prime coefficient has modulus at most $1$, so each $\chi(I)$ has modulus at most $1$. [Divisor homomorphism of finite ideles](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l30-exists_idele_divisor_hom)

Fix $s>1$ and set $Z(x)=f(x)\psi(x)|x|_f^s$. If $f(x)\ne0$, then all components of $x$ are integral, so $d(x)$ corresponds to a nonzero integral ideal. Restrict $Z$ to the fiber $d(x)=I$ for each nonzero integral ideal $I$. If $I$ has a prime factor in $S$, then $f$ vanishes on that fiber and $\chi(I)=0$. Otherwise write $x=b_I u$, where $b_I$ is the product of uniformizer ideles with exponents from the prime factorization of $I$ and $u\in J$. Both $x,u$ are integral and their components at $S$ agree, so $f(x)=f(u)$. Now $f(u)\psi(u)=\mathbf 1_V(u)$, $\psi(b_I)=\chi(I)$, and $|b_I|_f=N(I)^{-1}$ give
\[
\mathbf 1_{\{d=I\}}(x)Z(x)
  =\chi(I)N(I)^{-s}\,\mathbf 1_W(b_I^{-1}x).
\]
Outside the fiber the right side is also zero because $d(b_I)=I$ and $W\subset J$. When $I$ has a factor in $S$ both sides are zero. The zero ideal cannot be an idele divisor, so its term is set to zero as well.

Thus $Z$ is the pointwise sum of these functions. The ideals are countable because the set of ideals of each absolute norm is finite. Haar left invariance gives term integral $\kappa\chi(I)N(I)^{-s}$ and integral of the modulus $\kappa|\chi(I)|N(I)^{-s}$. The latter is summable by `summable_absNorm_rpow`. Thus `hasSum_integral_of_summable_integral_norm` gives integrability of $Z$ and permits termwise integration. Finally `hasSum_eulerProd` sums this ideal series to the partial Euler product, proving the integral identity. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=97#L59)

### L107 IsHeckeOfType.exists_analyticAt_one_eulerProd

**Full idele character and finite integral.** For each archimedean place $w$, choose a continuous real algebra homomorphism $p_w$ from the mixed real algebra $K_\infty$ to $\mathbb C$ agreeing with $\Phi_w$ on diagonal $K$. Use the real coordinate embedding into $\mathbb C$ or a complex coordinate, conjugated when required by the choice of embedding. Then
\[
X(t,a)=\psi(a)\prod_w(p_w(t)/|p_w(t)|)^{n_w}
\]
is a complex-valued character of the full idele group, equal to $1$ on principal ideles and continuous in the archimedean component. Choose $a$ with $\psi(a)\ne1$, and select the positive archimedean scalar $|a|_f^{-1/[K:\mathbb Q]}$ so the resulting idele $c$ has module $1$. All phases of that scalar are $1$, hence $X(c)=\psi(a)\ne1$.

Write $\widehat{\mathcal O}_K$ for the finite integral adele ring. The set $J\setminus\ker\psi$ is compact in the integral-unit group $J$, so its image in the finite adeles is closed and avoids $1$. Its complement in $\widehat{\mathcal O}_K$ is a neighborhood of $1$ and contains $1+M\widehat{\mathcal O}_K$ for some nonzero natural number $M$, by `mem_nhds_zero_finAdele_iff`. Set $d=M^{-1}$, $V=\{a:d(a-1)\in\widehat{\mathcal O}_K\}$, and $T=\{v:v(d_v)>1\}$. The set $T$ is finite. Elements of $V$ are integral, and its integral units are in the kernel of $\psi$. At $T$, the inequality $v(d_v)>1$ forces $v(a_v-1)<1$, so $a_v$ is a unit. For an integral $a$, at places outside $T$ $v(d_v)v(a_v-1)\le1$ already holds, so membership in $V$ depends only on the components in $T$. Use $\mathbf 1_V$ as the finite test function. By `IsHeckeOfType.tate_integral`, its integral against $\psi(a)|a|_f^s$ for $s>1$ equals $\kappa L^T(s,\psi)$, where $\kappa=\mu_f(J\cap V)\ne0$.

**Unfolding the global integral.** Let $N(a)$ be the full idele module and $A_\rho(s)$ the archimedean integral of $\max(\rho-\operatorname{dist}(t,1),0)\,X(t,1)N(t,1)^s$. Choose $0<r<1$ so the closed ball about $1$ lies in the open unit locus and the real part of $X(t,1)$ is positive there. This follows because unit coordinates give an open embedding and $X(1,1)=1$. For $0<\rho\le r$ the integrand is continuous and compactly supported, hence integrable for every real $s$. At $s=1,\rho=r/3$ its real part is nonnegative and positive at $1$, so $A_{r/3}(1)\ne0$. By `mellin_analytic_on_strip` with endpoints $0,2$, the function $A_{r/3}$ is real analytic at $1$.

Write $\Theta_\rho(a)$ for the sum of `adelicTent` over principal ideles, using radius $\rho$ at infinity and test function $\mathbf 1_V$ at the finite places. By `exists_abs_sub_thetaSum_le` the principal idele group is discrete. Factoring the test function and module into their finite and archimedean parts makes the full-idele integral equal to $A_\rho(s)\kappa L^T(s,\psi)$. Unfold by `integral_quotMeasure_tsum` to get the integral of $X(a)\Theta_\rho(a)N(a)^s$ over the idele classes. Both $X$ and the module are $1$ on principal ideles, so they factor out of the sum. Left translation by $c$ of module $1$ gives the integrable function $X(c)X(a)\Theta_\rho(ca)N(a)^s$ with the same integral by Haar invariance. Thus for $s>1$ the function
\[
D_s(a)=X(c)X(a)\big(\Theta_{r/3}(a)-\Theta_{r/3}(ca)\big)N(a)^s
\]
has integral $F(s)$ equal to $(X(c)-1)\kappa A_{r/3}(s)L^T(s,\psi)$.

**Continuation across $1$ and restoration of the Euler factors.** The estimate `exists_abs_sub_thetaSum_le` also gives $\delta>0$ and $C$. The functions $\Theta_{r/3}$ at a fixed module share a main term, with error at most $C N(a)^\delta|\Theta_r(a)|$. As $N(ca)=N(a)$, comparing the values cancels the main term and gives
\[
|\Theta_{r/3}(a)-\Theta_{r/3}(ca)|
 \le C N(a)^\delta\big(|\Theta_r(a)|+|\Theta_r(ca)|\big).
\]
Set $\sigma=1-\delta/2$. Since $X$ has modulus one, $|D_\sigma(a)|$ is bounded by $C N(a)^{\sigma+\delta}(|\Theta_r(a)|+|\Theta_r(ca)|)$. Both terms are absolutely integrable by unfolding at radius $r$, because $\sigma+\delta>1$. The function $D_2$ is integrable as well, and the module is positive and measurable. Analyticity of the Mellin integral makes $F$ real analytic at $1$. The denominator $G(s)=(X(c)-1)\kappa A_{r/3}(s)$ constructed above is also real analytic at $1$ and satisfies $G(1)\ne0$. [Analyticity of the Mellin integral inside its convergence strip](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l111-mellin_analytic_on_strip) · [Main term depending only on the module and its error bound](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean#l62-exists_abs_sub_thetasum_le)

For a finite set $Q$ put $P_Q(s)=\prod_{v\in Q}(1-\psi(\varpi_v)q_v^{-s})$. By `eulerProd_erase`, the products $P_T,P_S$ are real analytic and nonzero at $1$, and $L^Q=L^\varnothing P_Q$ for $s>1$. Thus $F(s)P_S(s)/(G(s)P_T(s))$ is real analytic at $1$ and agrees with $L^S(s,\psi)$ on a sufficiently small right neighborhood of $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=162#L107)

### L167 IsHeckeOfType.exists_hasPrimeDensity

Use `IsHeckeOfType.exists_analyticAt_one_eulerProd` to take $F$ analytic at $1$ and agreeing on the right with the Euler product. By `eulerProd_eq_exp`, the product is continuous and nonzero for $s>1$. Its right limit at $1$ is $F(1)$, so the value assigned by `extendFrom` also equals $F(1)$, giving continuity on $[1,\infty)$. The analytic function $F$ has nonzero values arbitrarily close on the right. Its order of vanishing gives $m\in\mathbb N$ and $G$ analytic at $1$ with $G(1)\ne0$ such that $F(s)=(s-1)^mG(s)$ near $1$. If $m=0$, then $F(1)=G(1)\ne0$, giving nonvanishing for all $s\ge1$. For general order $m$, $(s-1)^{-m}L^S(s,\psi)\to G(1)$. By `hasPrimeDensity_of_tendsto` the coefficients have density $-m$ on primes of residue degree one. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=177#L167)

### L184 IsHeckeOfType.eulerProd_ne_zero

Since $\psi^2\ne1$, both $\psi,\psi^2$ are nontrivial. Apply `IsHeckeOfType.pow` and `IsHeckeOfType.exists_hasPrimeDensity` to get densities $-m_1,-m_2$ of their coefficients, with both $m_i$ natural numbers. For $v\notin S$, set $z=\psi(\varpi_v)$. By `IsHeckeOfType.norm_eq_one` we have $|z|=1$. Hence
\[
3+4\operatorname{Re}z+\operatorname{Re}(z^2)
  =2(1+\operatorname{Re}z)^2\ge0.
\]
Because $S$ is finite, `HasPrimeDensity.sum` and `HasPrimeDensity.re_le_re` compare the density of the constant $-3$ with that of the two coefficient families with weights $4,1$. We get $-3\le-4m_1-m_2$, so $m_1=0$. Its nonvanishing case gives $L^S(s,\psi)\ne0$ for every real $s\ge1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=190#L184)
