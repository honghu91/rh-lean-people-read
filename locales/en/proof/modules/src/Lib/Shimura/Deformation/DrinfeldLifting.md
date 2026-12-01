# Local parameters of torsion groups, absolute Frobenius, and Drinfeld lifting

### L20 mem_powers_card_of_isLinearMap_pow

Let $q=|F|$. A linear map sends zero to zero, so $i>0$ and $qi\ge2$. The derivative of $X^{qi}-X$ is $-1$, and the polynomial splits over $k$, so it has $qi$ distinct roots. The root set is the fixed subspace of the $F$-linear map $a\mapsto(a^q)^i$. Its cardinality is $q^d$, where $d$ is its dimension over $F$. The equality $qi=q^d>1$ gives $d>0$. Cancelling $q$ yields $i=q^{d-1}$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=27#L20)

### L34 finrank_le_of_placeTorsion

Put $n=|D.\mathrm{Index}|$, $F=\mathcal O_E/\ker(x.\mathrm{baseHom})$, $q=|F|$, and $r=\dim_F A_x[w](k)$. Good reduction gives a nonzero prime ideal $w$ and a nonzero element $p$ in it. Take the tangent line $Z(a)$ at the zero section. It is additive, and $\mathcal O_E$ acts through the image of $F$ in $k$. Scaling $\varepsilon$ in the dual numbers takes $Z(1)$ to $Z(a)$, and $Z(1)\ne0$.

Use the two-generator property for Dedekind domains to write $w=(p,c)$. Take the common kernel of multiplication by $p$ and by $c$. Multiplication by $p$ is finite, so the common kernel is represented by a finite $k$-algebra $\Gamma$. Localizing at the zero point gives a local algebra $B$ and its universal point $u$. A map from $B$ to any $k$-algebra is determined by the image of $u$. Given a local $C$ and a $k$-algebra map $\pi:C\to k$, any point reducing to zero along $\pi$ comes from a map $B\to C$. Indeed an element of $\Gamma$ that is nonzero at the zero point has nonzero residue in $C$ and hence is a unit. In particular, $Z(1)$ comes from $s:B\to k[\varepsilon]$. Put $z=\operatorname{fst}\circ s$. [Ring representing a finite kernel](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l155-exists_finite_kernel_ring)

Apply the local parameter lemma. Write $\nu:T\to A_x[w](k)$ for the reduction map it gives. There is $\tau\in\ker z$ with $\tau^N=0$, where $N=|\ker\nu|$, and every base change killing $\tau$ sends $u$ to zero. Thus the quotient map $B\to B/(\tau)$ and the constant map through $z$ agree on $u$ and are equal. Hence $\ker z=(\tau)$. If the $\varepsilon$ coefficient of $s(\tau)$ vanished, then $s$ would be constant through this quotient and give $Z(1)=0$. The coefficient is therefore nonzero. Repeatedly write $b\in B$ as $z(b)+\tau b'$ and use nilpotence to get $B=k[\tau]$. The minimal polynomial of $\tau$ is a power of $X$. Therefore $\tau\mapsto a\tau$ extends to an algebra endomorphism for all $a\in k$, and the resulting image of the universal point maps along $s$ to $Z(a)$. When $\tau^i\ne0$, the annihilator of multiplication by $\tau^i$ is contained in $\ker z$, since a unit cannot kill $\tau^i$. Thus the coefficient functional on the image of this multiplication is well-defined and extends to $\gamma_i:B\to k$ with $\gamma_i(\tau^i b)=z(b)$. [Local parameter for reduction of the torsion group](/proof/notes?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean#l207-exists_param_pow_card_eq_zero)

Apply the parameter lemma with $C=k$ and $\pi=\mathrm{id}$. Every fibre of $\nu$ is nonempty, since otherwise the nilpotence exponent for that fibre would be zero. By card_torsionBySet_adelicTorsion, $q^n=Nq^r$. Thus $\tau^{q^j}\ne0$ implies $q^j<N$ and hence $j<n-r$. In particular $\tau\ne0$ implies $n-r>0$. Send $\ell\in W$ to the $F$-linear functional of its evaluations on all $k$-points and to all $\gamma_{q^j}(f_B(u)(\ell))$ for $0<j<n-r$. For those $\tau^{q^j}$ that vanish, take any corresponding functional. This is a $k$-linear map to a space of $k$-dimension $r+(n-r-1)=n-1$.

To prove injectivity, suppose all these evaluations are zero. If $f_B(u)(\ell)\ne0$, nilpotence of $(\tau)$ gives a factorization $\tau^i g$ with $z(g)\ne0$ and $\tau^i\ne0$ by taking the largest possible exponent. Take a $B$-point $y$ mapping to $Z(a)$ under $s$. Its reduction along $z$ is zero, so $y=\phi_*u$. By universality of $u$, the map $s\phi$ is the composite of $s$ with scaling of $\varepsilon$. Write $\phi(\tau)=\tau b$ and compare the $\varepsilon$ coefficients after applying $s$ to get $z(b)=a$. We also have $z(\phi(g))=z(g)$. Naturality of $f$ gives
$$
\gamma_i(f_B(y)(\ell))=a^i z(g).
$$
Every $Z(a)$ has a lift. Apply this equality to the sum of two lifts and to the $\mathcal O_E$-multiple of a lift. Additivity and the scalar laws for $Z$ and $f$ make $a\mapsto a^i$ linear over $F$. By mem_powers_card_of_isLinearMap_pow, $i=q^j$. If $i=1$, the $\varepsilon$ coefficient of $s(f_B(u)(\ell))$ is nonzero, contradicting vanishing of $f$ on tangent vectors at zero. Hence $0<j<n-r$. The corresponding evaluation was assumed zero but equals $\gamma_i(\tau^i g)=z(g)\ne0$, another contradiction.

For any finite local $k$-algebra $C$, the residue field is $k$ since $k$ is algebraically closed. Every $C$-point is the sum of the constant lift of its residue $k$-point and a point reducing to zero. Evaluation of the first summand vanishes by the kernel assumption and naturality. The second factors through $u$ and also has zero evaluation. The separation hypothesis gives $\ell=0$, so injectivity yields the dimension bound. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=110#L34)

### L115 natCast_eq_zero_of_over_charP

Send the characteristic identity $(l:k)=0$ of $k$ to $B$ along the ring homomorphism corresponding to $s:\operatorname{Spec}B\to\operatorname{Spec}k$. Ring homomorphisms preserve the natural-number cast. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=116#L115)

### L120 absFrobenius

For each affine test point $t:\operatorname{Spec}B\to X$, compose the spectrum map induced by $b\mapsto b^{l^f}$ with $t$. By L115 this power map is a ring homomorphism. Since ring homomorphisms commute with the power operation, these maps agree under restriction of affine test points. Use the trivial line bundle as cover data and apply exists_hom_of_cover to obtain the global morphism. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=122#L120)

### L124 comp_absFrobenius

Evaluate the choice property of absFrobenius at the affine test point $t$. The composite is the spectrum map induced by the $l^f$th power on $B$ followed by $t$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=126#L124)

### L128 absFrobenius_comm

Use hom_ext_of_cover to compare the composites on each affine test point $t$. By comp_absFrobenius each composite first applies the spectrum map of the $l^f$th power on the source ring of $t$ and then follows with $t$ and $g$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=129#L128)

### L131 absFrobenius_apply

Take the residue-field point $\operatorname{Spec}\kappa(x)\to X$ corresponding to $x$. It sends the unique point of the spectrum to $x$. By comp_absFrobenius, applying absolute Frobenius precomposes this point with the spectrum map of the power operation on the residue field. The source has a single point, so the image is still $x$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=132#L131)

### L134 picClass_pull_absFrobenius

Use picClass_pow to write the left side as the Picard class of $L^{\otimes l^f}$. By absFrobenius_apply the pullback has the original trivializing opens. On these opens the regularity in the linear system hypothesis lets us evaluate the transitions on affine test points. By comp_absFrobenius, pulling back raises the transition values to the $l^f$th power, precisely the transitions of the tensor power. By picClass_eq_of_le the two sets of data define the same Picard class. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=137#L134)

### L146 AgreeModEps

On each affine test scheme over $T$ whose structure map factors through $\operatorname{Spec}k\to\operatorname{Spec}k[\varepsilon]$, restrict both points and use their respective group-scheme base-change equivalences to map them to the common family. Require the resulting points to agree. The identity of the source scheme identifies the two base presentations. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=148#L146)

### L150 exists_isSqZeroExt_mod_eps

Let $e=s^\#(\varepsilon)$ and $B=C/(e)$, with quotient map $\psi:C\to B$. Define $b$ using $k\to k[\varepsilon]\to C\to B$. The two composites to $\operatorname{Spec}k[\varepsilon]$ agree since they coincide on $k$ and both kill $\varepsilon$. The map $\psi$ is surjective with kernel the multiples of $e$, and $e^2=0$, so this is a square-zero extension. If the structure map of an affine test point factors through the special fibre, its ring map kills $e$ and hence factors through $B$. This gives the required factorization. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=155#L150)

### L157 AgreeModEps.ringChar_smul_and_smul_eq_zero

By hom_ext_of_cover, check the equalities on each affine test point $\operatorname{Spec}C\to T$. Apply L150 to the structure map to get $\psi:C\to C/(e)$. The agreement hypothesis makes the restricted point $y_C$ infinitesimal for this square-zero extension. Its group law is described by the tangent space of the smooth group scheme. Every integer that is zero in $C$ thus kills $y_C$. By L115 the image of $\operatorname{char}k$ in $C$ is zero, giving the first assertion.

Suppose $x.\mathrm{baseHom}=\rho\circ x_0.\mathrm{baseHom}$. Then $\beta-b$ and $c$ also vanish in the base ring of $x$. Take the tangent logarithm $\omega$ of $y_C$ from exists_tangent_log. The point $c y_C$ is still infinitesimal, with $\omega(c y_C)=x.\mathrm{baseHom}(c)\omega(y_C)=0$, where the scalar is mapped on to $C$. Thus $(\bar\beta-b)(c y_C)=0$. Applying this calculation on all affine test points gives the second assertion. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=166#L157)

### L171 drinfeld_lift

Use AgreeModEps as the relation between target and source points. It is preserved under precomposition, since one may use the same affine tests, and under subtracting related pairs. By $h_c$, target points related to zero are annihilated by $c$.

Cover the source group scheme by affine opens $j:\operatorname{Spec}C\to A_x$ whose images in the common family lie in étale coordinate charts. Use L150 on each open to form the square-zero reduction $\operatorname{Spec}B\to\operatorname{Spec}C$. The reduced point lies on the common special fibre and therefore can be viewed as a point over the base of the target. Lift its coordinates arbitrarily to $C$. The square-zero lifting property of the étale chart supplies a point $y'$ in the target fibre. Any affine test point entering this open through the special fibre factors through $\operatorname{Spec}B$. Thus $y'$ and $j$ satisfy AgreeModEps.

This open cover is also an fpqc cover. By exists_hom_of_rel, multiplication by $c$ on the target descends along the relation to an additive map $F$. For every pair of related points it satisfies $y\mathbin{\gg}F=c\,y'$. The special-fibre inclusions have the same composite into the common family and therefore satisfy the relation. Substituting them gives the reduction formula for $F$ on the special fibre. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=183#L171)
