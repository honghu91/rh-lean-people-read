# Gauss sums and averages of the Poincaré kernel

### L18 IsHermitianAction.gauss_sum_pow_four_real

Let $A=\kappa^{-1}L/L$ and $N=|A|\ge 1$, and write $Q(x)=B(x,F(r)x)$. If $x$ lifts $z\in A$, then $Nx$ and $0$ both lift the zero class because $N$ annihilates the finite additive group $A$. From $Q(Nx)=N^2Q(x)$ and the formula for lifts, get $q(z)^{N^2}=1$. Thus $|q(z)|=1$ and $\overline{q(z)}=q(z)^{N^2-1}$.

Use `sum_four_squares` to write $N^2-1=a^2+b^2+c^2+d^2$ and take the integer matrix
$$
M=\begin{pmatrix}a&b&c&d\\-b&a&-d&c\\-c&d&a&-b\\-d&-c&b&a\end{pmatrix}.
$$
Inner products of rows and columns give $MM^{\mathsf T}=M^{\mathsf T}M=(N^2-1)I$. Since $NA=0$, the matrix $-M^{\mathsf T}$ is inverse to $M$ on $A^4$. Fix $z=(z_1,\ldots,z_4)$ and choose lifts $x_j$. In $\sum_i Q(\sum_jM_{ij}x_j)$ the coefficient of $B(x_j,F(r)x_k)$ is $(M^{\mathsf T}M)_{jk}$, so this sum equals $(N^2-1)\sum_jQ(x_j)$. Exponentiating gives $\prod_i q((Mz)_i)=\prod_i\overline{q(z_i)}$. Expand the two fourth powers as sums over $A^4$ and reindex by the bijection $z\mapsto Mz$ to conclude. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=31#L18)

### L35 IsHermitianAction.exp_eq_of_mem_lattice

Let $E$ be the Riemann form of $B$. By `sub_eq_riemannForm`, $s-t=B(x,y)-B(y,x)=2\pi iE(x,y)$. For $x,y\in L$ the number $E(x,y)$ is an integer, so $\exp(s-t)=1$ and $\exp s=\exp t$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=37#L35)

### L39 IsHermitianAction.poincareSeries_add

Write $\chi=h.\mathrm{multiplier}$ and reindex the lattice sum for $K(x+l,y)$ by $m\mapsto m+l$. The numerator exponent of its new term at $m$ exceeds that for the term at $m$ of $K(x,y)$ by
$$
-B(l,x)-B(l,l)/2+\bigl(B(l,m)-B(m,l)\bigr)/2 .
$$
The term $y-(x+l)+(m+l)=y-x+m$ is unchanged, and the rest follows by bilinear expansion. The Appell–Humbert semicharacter law gives $\chi(m+l)=\chi(m)\chi(l)\exp((B(l,m)-B(m,l))/2)$, so the denominator cancels the last exponent term. Factoring $\chi(l)^{-1}\exp(-B(l,x)-B(l,l)/2)$ out of the sum gives the equality. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=43#L39)

### L47 IsHermitianAction.isContPeriodic_poincareSeries

The lemma `poincareSeries_spec` gives continuity of the kernel $K$ and its theta transformation in the second variable. Composition with the two continuous actions and translation preserves continuity. Put $v=x+w$ and take $l\in L$. Let $A=F(a)$ and $A^\ast=F(a^\ast)$. Translating $x\mapsto x+l$ adds the lattice vectors $A^\ast l$ and $Al$ to the two kernel arguments. By `poincareSeries_add` the first argument contributes
$\chi(A^\ast l)^{-1}\exp(-B(A^\ast l,A^\ast v)-B(A^\ast l,A^\ast l)/2)$. The theta transformation in the second argument contributes
$\chi(Al)\exp(B(Al,Av)+B(Al,Al)/2)$.
The adjoint relation and $aa^\ast=a^\ast a$ give $B(Al,Av)=B(A^\ast l,A^\ast v)$, also with $v$ replaced by $l$. In `multiplier_eq_exp` commute $F(\beta^\ast)$ with $A,A^\ast$ and use the same identity to obtain $\chi(Al)=\chi(A^\ast l)$. The two factors multiply to $1$, proving periodicity under $L$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=51#L47)

### L56 IsHermitianAction.isSelfAdjoint_quotMean_pow

Let $\kappa=c-c^\ast\ne0$, write $K$ for the Poincaré kernel and $g_a(v)=\exp B(v,F(\kappa a)v)$, and set $\alpha=\beta^\ast\kappa-c$. Choose a complex basis with coordinate isomorphism $e:\mathbb C^d\to V$. Push Lebesgue measure divided by $\pi^d$ to $V$ and denote it by $\mu$. Let $M(a)$ be the matrix of $(u,v)\mapsto B(u,F(a)v)$, so $M(a)^\ast=M(a^\ast)$. Put $A=M(\kappa c^\ast)^\ast=-M(\kappa c)$. At nonzero coordinate vector $x$, the quadratic form of $A+A^\ast$ evaluated on $x$ equals $B(F(\kappa)ex,F(\kappa)ex)>0$. This uses $\kappa^\ast=-\kappa$ and injectivity `action_injective` for the action of a nonzero element. Hence $A$ is strictly accretive and $\det A\ne0$. The complex Gaussian formula `integral_gauss` and $M(\kappa c^\ast)=M(\kappa)[F(c^\ast)]$ give
$$
\int_V g_c\,d\mu=\frac1{\det A}
=\frac1{\overline{\det M(\kappa)}\,\overline{\det F(c^\ast)}} .
$$
The Hermitian part of $A$ is positive definite, so its quadratic form is bounded below by a positive multiple of the squared Euclidean norm. Thus the modulus of $g_c$ is bounded by an integrable real Gaussian. All translates and constant multiples of $g_c$ are integrable as well. [Complex Gaussian integral for a strictly accretive matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss)

First show that $g_\alpha$ on $\kappa^{-1}L$ depends only on the class modulo $L$. For $x\in\kappa^{-1}L$ and $y$ differing by $l=x-y\in L$, let $T=F(\kappa\alpha)$ and $t=Tx-TF(\beta)l$. Since $F(\kappa)x\in L$ and the actions preserve the lattice, $t\in L$. From $\beta+\beta^\ast=1$ and $c-c^\ast=\kappa$ we get $\alpha^\ast=\alpha$ and hence $T^\ast=-T$. Substituting $x=y+l$ and using $F(\beta)+F(\beta^\ast)=1$ gives
$$
B(x,Tx)-B(y,Ty)=B(l,t)-B(t,l).
$$
Then `exp_eq_of_mem_lattice` gives $g_\alpha(x)=g_\alpha(y)$.

Set $H=\kappa^{-1}L/L$ and choose a representative $z_0$ for every $z\in H$. The map $(m,z)\mapsto F(\kappa)(z_0+m)$ is a bijection $L\times H\to L$. The representatives and lattice translates exhaust $\kappa^{-1}L$, and $F(\kappa)$ is invertible on the finite-dimensional space. Use this bijection in the series for $K(F(c^\ast)x,F(c)x)$. With $w=z_0+m$, expand the term for $F(\kappa)w$ by `multiplier_eq_exp` to get $g_\alpha(w)g_c(x+w)$. The combined exponent of the numerator and multiplier is
$$
B(x,F(\kappa c)x)+B(x,F(\kappa c)w)+B(w,F(\kappa c)x)+B(w,F(\kappa^2\beta^\ast)w),
$$
It is the sum of the two proposed exponents. Independence of the representative and summability from `poincareSeries_spec` give
$$
K(F(c^\ast)x,F(c)x)
=\sum_{m\in L}\sum_{z\in H}g_\alpha(z_0)\,g_c(x+m+z_0).
$$

The function is continuous and periodic by `isContPeriodic_poincareSeries`. Apply `quotMean_tsum_eq_integral` to the integrable function $\sum_z g_\alpha(z_0)g_c(x+z_0)$ to unfold the quotient average and translate each term's integral. Multiplying the required average by $\overline{\det F(c^\ast)}$ gives
$$
\frac{\sum_{z\in H}g_\alpha(z_0)}
{\operatorname{covol}_{\mu}(L)\,\overline{\det M(\kappa)}} .
$$
The full lattice has positive real covolume. The fourth power of the numerator is real by `gauss_sum_pow_four_real`, since the exponential of the quadratic phase $v\mapsto B(v,F(\kappa\alpha)v)$ descends to $H$. Also $M(\kappa)^\ast=-M(\kappa)$. Their fourth powers agree, so taking determinants gives that the fourth power of $\det M(\kappa)$ equals its conjugate. Thus the fourth power of the full expression equals its conjugate. [Unfolding a periodic average to an integral over the space](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l111-quotmean_tsum_eq_integral) · [The fourth power of the Gauss sum is real](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean#l18-ishermitianactiongauss_sum_pow_four_real) · [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=91#L56)
