# Simultaneously keeping polynomial valuations small at roots of unity

### L21 exists_root_of_unity_eval_large

Fix $0<r<1$ with $|\ell|_\ell<r^{\ell-1}$. The radius-$r$ Gauss norm of each integral polynomial $F_k$ is at least $y_k>0$. Choose an integer $a$ such that $r^a<|\ell|_\ell$. For $j\ge0$ let $\rho_j=r^{1/\ell^j}$. Suppose that for every $\ell^N$-th root of unity $\zeta$, some $k$ satisfies $|F_k(\zeta-1)|_\ell<r y_k$. We show that this would force the Gauss norm of the product $F=\prod_k F_k$ to grow too fast as $j$ increases. [Lean source · Contradiction hypothesis and Gauss norms](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=41#L18)

Fix $j<N$. Put $m=\ell^{j+1}$ and $H=(1+X)^m-1$, with roots $t_i=\zeta_i-1$ where $\zeta_i^m=1$. Put $P_i=H/(X-t_i)$, so $\sum_iP_i=H'$. At each root choose an index making $F_{k_i}(t_i)$ small and write $Q_i=F/F_{k_i}$. The polynomial $F-F_{k_i}(t_i)Q_i$ vanishes at $t_i$, so multiplying the corresponding difference of powers by $P_i$ makes it divisible by $H$. Thus there is an integral polynomial $S$ such that

$$
HS=H'F^{a(j+1)}-\sum_iP_i\big(F_{k_i}(t_i)Q_i\big)^{a(j+1)} .
$$

[Lean source · Interpolation divisibility and the derivative of the product](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=49#L42)

For $t\ge j$, every root satisfies $|t_i|_\ell\le\rho_t$ by the valuation formula for a primitive root and $|\ell|_\ell<r^{\ell-1}$. Write $\|\cdot\|_{\rho_t}$ for the Gauss norm. Then $\|H\|_{\rho_t}=\rho_t^m$ and $\|P_i\|_{\rho_t}=\rho_t^{m-1}$. For $H'=m(1+X)^{m-1}$ the norm is $|\ell|_\ell^{j+1}$. Also $y_{k_i}\le\|F_{k_i}\|_{\rho_t}$. Thus each term in the sum has norm strictly less than $|\ell|_\ell^{j+1}\|F\|_{\rho_t}^{a(j+1)}$, since $r^a<|\ell|_\ell$. The nonarchimedean norm therefore gives

$$
\|S\|_{\rho_t}
=|\ell|_\ell^{j+1}\|F\|_{\rho_t}^{a(j+1)}\,\rho_t^{-m}.
$$

Compare the same $S$ at consecutive radii $\rho_j,\rho_{j+1}$. Its Gauss norm is nondecreasing, so

$$
a(j+1)\big(\log\|F\|_{\rho_{j+1}}-\log\|F\|_{\rho_j}\big)
\ge (1-\ell)\log r>0.
$$

Sum over $j$. The harmonic series diverges, so eventually the resulting lower bound exceeds the fixed upper bound given by $\|F\|_{\rho_0}\ge\prod_k y_k$ and $\|F\|_{\rho_N}\le1$. Thus for every sufficiently large $N$, once $O$ contains a primitive $\ell^N$-th root of unity, there is a $\zeta^{\ell^N}=1$ with $|F_k(\zeta-1)|_\ell\ge r y_k$ for all indices. The threshold depends only on $\ell,r$ and the lower bounds $y_k$. [Lean source · Gauss norm dominance and the harmonic series](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=64#L50)

[Lean source](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=64#L21)

### L72 exists_roots_of_unity_ellVal_le

Fix $\delta>0$, the variable bound $q$, and finitely many valuation bounds $B_k$. Each integral polynomial $F_{k,d}$, with $1\le d\le m$, has at most $q$ variables and valuation $\le B_k$ at a specified integral point $u_{k,d}$ with $\ell\mid(u_{k,d,j}-1)^a$ coordinatewise. Also take monic integral polynomials $D_n$ with total degree $\le L$. We want to retain these bounds with an extra $\delta$ at the powers of a common tuple $\zeta$ of $\ell^N$-th roots of unity. Choose $0<r<1$ sufficiently close to $1$ that $r^q,r^{L+1}>\ell^{-\delta}$. For every allowed $d$ require $r^{da}>|\ell|_\ell$ and $r^{\ell-1}>|\ell|_\ell$. [Lean source · Common radius and induction invariant](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=88#L66)

Replace coordinates one by one. Suppose the current coordinate is the $j$-th. For every $(k,d)$ choose $x$ with $x^d=u_{k,d,j}$ and $|x-1|_\ell\le r$. If all roots were farther from $1$, factoring the monic polynomial $(X^d-u_{k,d,j})^a$ at $1$ would give norm greater than $r^{da}>|\ell|_\ell$, contradicting the divisibility. Rewrite the current multivariate polynomial as a univariate $G_{k,d}(T)$ by taking $(1+T)^d$ at coordinate $j$ and keeping the other coordinates fixed. At $T=x-1$ it takes the previous value, so the radius-$r$ Gauss norm of $G_{k,d}$ is at least the previously established lower bound. [Lean source · Finding the $d$-th root within the radius](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=100#L89)

Add the polynomial $\prod_n D_n(1+T)$. It is monic of degree at most $L$ and has Gauss norm at least $r^L$. Apply the preceding proposition at each induction step to choose one $\zeta_j$ for which every $G_{k,d}(\zeta_j-1)$ retains at least $r$ times its prior lower bound, and $|\prod_n D_n(\zeta_j)|_\ell\ge r^{L+1}$. Every factor is integral, so each $|D_n(\zeta_j)|_\ell\ge r^{L+1}$. At most $q$ replacements cost a total factor of $r^q$ in the lower bound on the norm of $F_{k,d}$. The induction uses only finitely many lists of lower bounds. By the preceding proposition one can choose a sufficiently large common $N$ and sufficiently large $O$ such that every coordinate satisfies $\zeta_j^{\ell^N}=1$. Converting the bounds to valuations gives $v_\ell(F_{k,d}(\zeta^d))\le B_k+\delta$ and $v_\ell(D_n(\zeta_j))\le\delta$. [Retaining the norm bounds simultaneously at a root of unity](#l21-exists_root_of_unity_eval_large) · [Lean source · Simultaneous choice and cumulative loss](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=105#L92)

[Lean source](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=105#L72)
