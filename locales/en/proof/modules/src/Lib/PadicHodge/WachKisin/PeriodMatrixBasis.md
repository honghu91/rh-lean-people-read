# Bases and divisibility for period matrices

### L16 Lift.tau_ne_zero

Since $\theta(\tau)\ne0$ and a ring homomorphism sends zero to zero, $\tau\ne0$. [Nonvanishing of the theta image](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l115-theta_tau_ne_zero) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source#L16)

### L21 Lift.lifting_the_exponent

Write $n=mp^k$, where $k=v_p(n)$ and $p\nmid m$, and set $s=\sum_{i<m}x^i$. Since $f(v)\mid f(x-1)$ and $pf(x-1)f(v)\mid f(x-1)^p$, apply ZMod.exists_one_add_mul_pow_prime_pow_eq to obtain
\[
 (1+f(x-1)f(s))^{p^k}-1=p^kf(x-1)(f(s)+f(v)f(y)).
\]
Surjectivity of $f$ allows the correction term to be written as the image of some $y\in A_{\inf}$. Since $x\equiv1\bmod v$, we have $s+vy\equiv m\bmod v$. The constant Witt coordinate of $m$ is a nonzero element of the prime field, so $m$ is a unit. Since $v$ is a nonunit, adic completeness for its principal ideal and isUnit_of_dvd_sub imply that $s+vy$ is a unit. The geometric sum formula identifies the left side with $f(x^n-1)$. Cancel the image of the unit on the right to obtain the divisibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=30#L21)

### L34 Lift.Chart.associated_E_mul_tau_mu

Multiply the association between $E$ and $\xi$ by $\tau$ and use $\xi\tau=\mu$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=35#L34)

### L37 Lift.Chart.associated_smul_E

The map $\theta$ commutes with the Galois action and $\theta(E)=0$, so $\theta(gE)=0$. Since $\ker\theta=(\xi)$ and $E$ is associated to $\xi$, this gives $E\mid gE$. The lemma associated_smul_of_dvd then gives association. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=38#L37)

### L40 Lift.Chart.exists_tau_mul_E_eq_mul_epsTilt_pow_sub

Set $k=v_p(n)$ and $x=[\epsilon]$. Apply lifting_the_exponent in $A_{\inf}/(-z\mu)$ with $v=\tau$. The Witt residue of $\tau$ is zero, so it is a nonunit. The identity $\mu=\xi\tau=x-1$ gives the first divisibility. From $\xi=pu+zs$, the element $\mu^2=\mu\tau\xi$ equals the image of $p\mu\tau u$ in the quotient. Since $\mu^2\mid\mu^p$, the second divisibility holds too. Hence the image of $x^n-1$ divides the image of $p^k\mu$. Lifting the witness to $A_{\inf}$ gives
\[
 p^k\mu-a(x^n-1)=-z\mu q .
\]
Choose $v_0$ with $E\tau=\mu v_0$. The lifted equation yields $E\tau(p^k+zq)=av_0(x^n-1)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=46#L40)

### L51 Lift.Chart.IsPeriodMatrix

A period matrix has four properties. There is a matrix $W$ with $UW=(E\tau)^h I$. There are matrices $F,F'$ with the entries of $F$ in the bicommutant and with $F'F=I$ and $\varphi(U)=vUF$. For every $g$ fixing the chart constants and $\theta(z)$ there is a matrix $\rho$ over $A_{\inf}$ with $\rho\,gU=U$. Finally, whenever $Uy=E^hw$ is solvable, entrywise application to $y$ of the extension $\widehat f$ of any $S$-linear $f$ yields a vector for which $U\widehat f(y)$ is still a multiple of $E^h$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=55#L51)

### L57 Lift.Chart.E_ne_zero

In the chart, $E$ is associated to the prime element $\xi$, so $E$ is prime and in particular nonzero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source#L57)

### L63 Lift.Chart.exists_p_pow_mul_mem_amaxImage

The matrix has finitely many entries, so one power $p^k$ clears all their denominators in $B^+=A_{\max}[1/p]$. If each $y_j$ lies in the image of $A_{\max}$, then each $p^k(Uy)_i$ lies in that image as a sum of products. Now $Uy=e^h w$ and $e\mid\mu$. Apply amaxImage.p_pow_mul_mem_of_dvd_mu to remove the factor $e^h$ at the cost of an additional $p^{2h}$. The uniform exponent $k+2h$ therefore suffices. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=68#L63)

### L75 Lift.Chart.IsPeriodMatrix.mulVec_injective

Taking determinants in $UW=(E\tau)^h I$ gives $\det U\,\det W=(E\tau)^{h|d|}\ne0$, since $E,\tau$ are nonzero. Hence $\det U\ne0$ and mulVec_injective_of_det_ne_zero gives injectivity of the action on vectors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=76#L75)

### L81 Lift.Chart.IsPeriodMatrix.exists_basis

Write $S_B$ for the bicommutant and leave the embedding into $B^+$ implicit. Choose $W,F,F'$ from the period matrix conditions. By mulVec_injective, $UW=(E\tau)^h I$ implies $WUy=(E\tau)^hy$. Apply exists_p_pow_mul_mem_amaxImage to $W,E\tau$ and to $U,E$ to choose uniform exponents $n,k$ respectively. If $Uy=E^hx$ with $x$ over $A_{\inf}$, then $p^ny$ lies in the image of $A_{\max}$. Each extension $\widehat f$ preserves that image. If $U\widehat f(y)=E^hw$, the second exponent ensures that each coordinate of $p^{k+n}w$ also belongs to the image.

Let $V$ consist of all the elements $p^{k+n}w_i$ just constructed. To apply exists_Ainf_eq_of_contraction to $V$, write $\xi=E\varepsilon$ and seek for each $w$ another such vector $w'$ with $\varphi(w')=vE^hw$. Put $x'=\varphi^{-1}(vE^hx)$. To an identity $Ua=rx'$ apply Frobenius, use $\varphi(U)=vUF$, cancel the unit $v$ and use injectivity of $U$ to obtain $F\varphi(a)=\varphi(r)y$. Take $a=Wx'$ and $r=(E\tau)^h$. Multiplying by the left inverse $F'$ shows that $\varphi(Wx')$ is divisible coordinatewise by $\varphi(\tau)^h$. Pull this divisibility back using pow_dvd_of_map. For the first power, if $\mu=\varphi(\tau)$ divides $\varphi(b)$, then $\theta(\varphi^{j+1}(b))=0$ for each $j\ge0$, because $\theta(\varphi^j(\mu))=0$. The lemmas dvd_of_thetaBPlus_frobEnd_eq_zero and tau_dvd_of_theta_frobEnd then give the required divisibility before Frobenius. Thus $Wx'=\tau^hy'$. Applying the matrix and cancelling $\tau^h$ yields $Uy'=E^hx'$.

Set $f'=\varphi^{-1}f\varphi$. Since $\varphi(S)\subseteq S$, injectivity of $\varphi$ shows that $f'$ is $S$-linear. The extensions satisfy $\varphi\widehat f'=\widehat f\varphi$. Indeed they agree on $A_{\inf}$ and preserve integrality on the image of $A_{\max}$, so uniqueness of the extension gives equality. Stability yields $U\widehat f'(y')=E^hw'$. The map $\widehat f$ is linear over $S_B$, and the entries of $F$ and the scalar $\varphi(E)^h$ are in $S_B$. Apply $\widehat f$ to $F\varphi(y')=\varphi(E)^h y$ to get $F\varphi(\widehat f'(y'))=\varphi(E)^h\widehat f(y)$. Apply $\varphi$ to the equation for $w'$ and substitute this identity and $\varphi(U)=vUF$. Cancelling the nonzero $\varphi(E)^h$ gives the desired relation. Thus for $a=p^{k+n}w_i$ and $a'=p^{k+n}w'_i$ we have $\xi^h a=\varepsilon^h v^{-1}\varphi(a')$. Contraction gives a uniform $N=h+1+k+n$ for which every $p^Nw_i$ is in the image of $A_{\inf}$.

Let $P\subseteq A_{\inf}^d$ consist of those $x$ for which $Uy=E^hx$ has a solution $y$ over $S_B$. It is an $S$-submodule. The action of $U$ is injective, as are multiplication by $E^h$ and the embedding into $B^+$. Thus a finite family $x_j\in P$ and its corresponding $y_j$ satisfy the same $A_{\inf}$-linear relations. If the $x_j$ are linearly independent over $S$, take any $A_{\inf}$-linear relation among them and pass to the $y_j$. Apply each extended coordinate map. Since the components of $y_j$ belong to $S_B$, the resulting relation has coefficients given by the $S$-coordinates of the original coefficients. Transferring it back to the $x_j$ shows that each of these coordinates vanishes. The chart coordinates separate elements, so all original coefficients are zero. Hence $\operatorname{rank}_S P\le |d|$. The module $P$ is separated and has no $p$-torsion. If $zx=px'$ in $P$, then primality of $p$ and $p\nmid z$ give divisibility of $x$ by $p$ in every coordinate. As $p$ is invertible in $S_B$, the vector $y/p$ witnesses $x/p\in P$. Therefore $z$ acts injectively on $P/pP$. By free_finite_of_rank_le, $P$ has a basis. Embed its index set in $d$ and extend it to a spanning family $q_j$ indexed by $d$. Let column $j$ of $Q$ be $q_j$ and column $j$ of $Z$ be the corresponding $y_j$. This gives $UZ=E^hQ$ and the required spanning property.

Now take any $Uy=E^hx$ with $y$ over $B^+$, and suppose $lQ=\delta g$ with $p\nmid\delta$. For each extended coordinate $f_i$, stability gives $U\widehat f_i(y)=E^hw^{(i)}$. Contraction puts $x^{(i)}=p^Nw^{(i)}$ in $A_{\inf}$ coordinatewise. Since $\widehat f_i(y)$ has entries in $S_B$, the spanning property gives $x^{(i)}=Qs_i$ for some $s_i\in S^d$. At each precision $m$, choose a common finite set of coordinates $G$ such that $y-\sum_{i\in G}b_i\widehat f_i(y)$ belongs to $p^{m+k}\operatorname{im}(A_{\max})^d$, with $b_i$ the chart basis elements. Set $t=p^Nx-Q\sum_{i\in G}b_i s_i$. Applying $U$ to the error in approximating $y$ multiplied by $p^N$ gives $E^ht$. Divide the input by $p^{m+k}$ so it lies in the image of $A_{\max}$, and apply the integrality assertion with exponent $k$. This gives divisibility of each coordinate of $t$ by $p^m$ in $A_{\max}$. By mem_span_pow_of_p_pow_dvd the coordinates belong to $(p,\xi)^m$. Therefore
\[
 l\cdot(p^Nx)-\delta\,g\cdot\sum_{i\in G}b_i s_i=l\cdot t\in(p,\xi)^m.
\]
Since the congruence holds for each $m$, dvd_of_approx gives $\delta\mid l\cdot(p^Nx)$. Because $p$ is prime and $p\nmid\delta$, remove and cancel the $p$-factors from the witness one at a time to obtain $\delta\mid l\cdot x$.

Finally, if $lQ=0$, use $Wx$ to solve $Uy=E^h(\tau^h x)$ for arbitrary $x$. Take $\delta=z^m$ and $g=0$. Since $p\nmid z^m$, the divisibility just proved gives divisibility of $\tau^h(l\cdot x)$ by every $z^m$. Apply eq_zero_of_z_pow_dvd in $B^+$ to make the product vanish. The embedding is injective and $\tau\ne0$, so $l\cdot x=0$ for every $x$. Taking coordinate vectors gives $l=0$. The trivial left kernel gives $\det Q\ne0$. [Integrality by Frobenius contraction](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean#l115-exists_ainf_eq_of_contraction) · [Freeness of the finite-rank module](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean#l97-free_finite_of_rank_le) · [Divisibility from approximations at every order](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l214-dvd_of_approx) · [Vanishing from divisibility by all powers](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l228-liftcharteq_zero_of_z_pow_dvd) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=153#L81)
