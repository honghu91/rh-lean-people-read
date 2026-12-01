# Valuation norms and orthogonality for theta functions

### L17 torsionPoints

Pull the torsion submodule of $V/L$ back along the quotient map. Since the map commutes with integer multiples, the resulting membership condition is that $nx\in L$ for some nonzero natural number $n$. This gives the underlying set of the submodule. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=18#L17)

### L22 IsAmpleType

IsAmpleType requires Appell–Humbert data, positivity of the Riemann form, and a nonzero natural number $n$ with $\chi(\ell)^n=1$ for every $\ell\in L$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=23#L22)

### L29 LatticeForm.sizeAt

At a torsion point $x$, apply the twisted theta translation $U_x$, evaluate at zero, and apply the valuation $v$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L29)

### L33 LatticeForm.thetaNorm

Define $\|f\|$ as the conditional supremum in the nonnegative reals of the sizes of $f$ at all points torsion modulo $L$. For a full-rank lattice, L128 proves boundedness of the range. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L33)

### L37 LatticeForm.sizes

For a size function of degree $B$, choose a multiplier $\chi$ satisfying IsAmpleType and an element $f$ of its theta space. Take the function $x\mapsto \operatorname{sizeAt}_B(f,x)$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=38#L37)

### L42 HasMultiplicativeNorm

HasMultiplicativeNorm requires, for any two degrees $B,C$ and corresponding size functions, that the supremum of the pointwise product equal the product of the suprema. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=43#L42)

### L47 HasGoodReduction

In addition to IsAmpleType, good reduction requires an $N$ with $v(N)=1$ and $NL^\vee\subseteq L$, a given $r$ with $r>1$ and $v(r)=1$, and multiplicativity of the norm. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=51#L47)

### L55 LatticeForm.HasShiftBound

A shift bound $C$ for $w$ means that every size function $\phi$ of degree $B$ and every torsion point $y$ satisfy $\phi(y)^2\le C\sup_x\phi(x)\phi(x+w)$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L55)

### L61 sizeAt_mul

Theta translation in the sum degree acts on a pointwise product by translating each factor in its own degree. Evaluation at zero and multiplicativity of the valuation give multiplication of the sizes at each point. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=62#L61)

### L64 sizeAt_pow

Translation in the degree multiplied by a natural number sends $f^n$ to the $n$-th power of the translate of $f$. Evaluation and preservation of powers by $v$ give the corresponding $n$-th power law for sizes. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L64)

### L66 valuation_eq_one_of_pow_eq_one

Applying the valuation gives $v(\zeta)^n=1$. For a nonnegative real number, the hypothesis $n\ne0$ then forces the base to equal $1$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=67#L66)

### L69 IsAppellHumbert.valuation_exp_riemannForm

Choose nonzero integer multiples of the two torsion points making them lattice points. The identity exp_riemannForm_pow_eq_one makes a nonzero power of the Riemann exponential factor equal to $1$. Apply L66. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=72#L69)

### L74 IsAppellHumbert.sizeAt_thetaShift

The composition of the two translations is the translation by $x+w$ times a Riemann exponential factor. Its valuation is $1$ by L69, so evaluation at zero followed by valuation gives the size at $x+w$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=76#L74)

### L78 factorsThrough_mkQ_of_mem_sizes

If $x,y$ have the same class modulo $L$, then $y-x\in L$. By L74 the size at $y$ is obtained by first translating by $y-x$ and then taking the size at $x$. A lattice translation acts on the theta space by a scalar from the multiplier or its inverse. The multiplier has finite order, so L66 gives scalar valuation $1$. The two sizes agree. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=81#L78)

### L83 mul_shift_mem_sizes

Represent $\phi,\psi$ by $f,g$. Translate $g$ by $w$ to get the size function $x\mapsto\psi(x+w)$. Multiplying by $f$ gives degree $B+B'$ and positivity follows by adding the two forms. If nonzero exponents $n,m$ kill the two multipliers and $rw\in L$ with $r\ne0$, then $nmr$ kills both original multipliers and the Riemann exponential twist from $w$, by exp_riemannForm_pow_eq_one. Thus the product still has IsAmpleType data, and L61 gives the claimed size function. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=88#L83)

### L92 finite_range_nsmul_torsion

The classes of torsion points with $nx\in L$ lie in the image of $n^{-1}L$ in $V/L$. This image is a quotient of the scaled finite-rank lattice $L$ and is killed by nonzero $n$, so finite_of_fg_torsion makes it finite. Since $p$ depends only on the class, the stated range is finite. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=96#L92)

### L99 isCocompact_of_isFullRankLattice

Choose a real lattice basis. For every $x$, subtract the lattice vector of integer parts of its basis coordinates. The remaining coordinates lie in a fundamental parallelepiped. The estimate norm_fract_le bounds the remainder uniformly by the sum of the basis-vector norms. Thus lattice translates of one compact closed ball cover $V$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=101#L99)

### L105 eq_zero_of_small_mesh

Take the compact set $K$ of L99 such that each point differs from some element of $K$ by a lattice vector. Suppose $f(z)\ne0$. By continuity and compactness of $K$, every linear map $d$ sufficiently close to zero has $f(z-d(k))\ne0$ for all $k\in K$. Choose such a $d$ satisfying the hypothesis and take its left inverse $c$. Choose $k\in K$ so that $c(z)-k\in L$. Then $c(z-d(k))=c(z)-k\in L$, so $f(z-d(k))=0$, a contradiction. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=108#L105)

### L112 eq_zero_of_torsionPoints

For $n>0$ set $d=n^{-1}\mathrm{id}$ with left inverse $c=n\,\mathrm{id}$. The maps $d$ tend to zero as $n$ tends to infinity. The condition $c(y)\in L$ makes $y$ one of the torsion points in the hypothesis, so $f(y)=0$. Use continuity from differentiability and apply L105 to these maps. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=115#L112)

### L118 LatticeForm.HasShiftBound.of_doubling

Let $m$ be the infimum of the nonempty set of common admissible constants $D$. For any fixed size function and input, multiplication by its nonnegative supremum factor commutes with this infimum. Thus $m$ itself is admissible. For every original size function $\phi$, L83 with zero shift makes $\phi^2$ a size in twice the degree. Applying the doubling hypothesis at $D=m$ gives $\phi(y)^4\le mC(\sup_x\phi(x)\phi(x+w))^2$. Taking square roots shows $\sqrt{mC}$ is admissible, hence $m\le\sqrt{mC}$. If $m=0$ then $m\le C$. In the positive case squaring and canceling $m$ gives the same inequality $m\le C$. Increasing the constant to $C$ proves the bound. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=124#L118)

### L128 bddAbove_of_mem_sizes

Let $\phi$ be the size of $g$. It is bounded immediately if $g=0$. Otherwise take nonzero $n$ killing the multiplier and put $F(z)=g(2z)^n$. This satisfies the same $4nB$ theta data as $g^{4n}$. Under translation of $z$ by $\ell$, the transformation of $g$ uses $2\ell$, giving four times the Riemann exponent before the power $n$ kills the multiplier. The function $F$ is nonzero. By thetaSpace_le_of_thetaShift_mem, expand $g^{4n}$ as a finite complex linear combination of $4nB$ dual-lattice translates $U_tF$, with coefficients $c_i$. Choose a nonzero integer $N$ with $Nt$ in $L$ for every translate used.
 
For any torsion point $x$ choose nonzero $m$ with $mx\in L$. On the classes killed by $Nm$ modulo $L$, the size $\phi$ takes finitely many values by L78 and L92. Write $M$ for their supremum. The map $z\mapsto 2(z+t)$ preserves the set of those classes. By the translation formula and the definition of $F$, the size of $U_tF$ at $z$ is $\phi(2(z+t))^n$. The ultrametric inequality for the finite expansion and L64 give $\phi(z)^{4n}\le(\sup_i v(c_i))M^n$. Taking the supremum gives $M^{4n}\le(\sup_i v(c_i))M^n$. If $M>1$, then $n+1\le4n$ allows cancellation of $M^n$ to give $M\le \sup_i v(c_i)$. If $M\le1$ the bound already holds. Thus $\max(1,\sup_i v(c_i))$ works for every $x$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=147#L128)

### L149 size_le_iSup

By L128 the range is bounded above, so each $\phi(x)$ is at most its supremum. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L149)

### L153 mul_le_iSup_of_hasShiftBound

Put $d=y-x-w$ and $S_k=\sup_z\phi(z)\psi(z+w+kd)$. Assume the shift bound with constant $1$ for $d$ in degree $B+B'$. If the desired inequality fails, evaluation at $x$ gives $S_0<\phi(x)\psi(y)\le S_1$. Write $F_k(z)=\phi(z)\psi(z+w+kd)$. By L83 the function $F_{k+1}$ is a size in degree $B+B'$, so the shift bound for $d$ applies. Its product on the right satisfies $F_{k+1}(z)F_{k+1}(z+d)=F_{k+2}(z)F_k(z+d)$. The bound L149 then gives $S_{k+1}^2\le S_kS_{k+2}$. If $S_k<S_{k+1}$ then $S_{k+1}>0$, and this inequality forces $S_k>0$. Now $S_kS_{k+1}<S_{k+1}^2\le S_kS_{k+2}$. Cancel $S_k$ to obtain $S_{k+1}<S_{k+2}$. Induction makes the sequence strictly increasing. But there is a nonzero $n$ with $nd\in L$, and L78 gives $S_n=S_0$, a contradiction. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=162#L153)

### L165 IsAmpleType.nsmul

Multiplication of the data by the natural number $n$ preserves the Appell–Humbert identity. A nonzero $n$ also preserves positivity. If a nonzero power of $\chi$ equals $1$, the same power kills $\chi^n$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=166#L165)

### L168 IsAmpleType.thetaNorm_pos

If $f$ vanishes at every torsion point, L112 gives $f=0$. Therefore a nonzero function has a nonzero value at some torsion point. Translation introduces only a nonzero exponential factor, so the size there is positive. Comparing with the supremum by L149 gives $\|f\|>0$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=170#L168)

### L175 LatticeForm.HasShiftBound.of_isPosRiemann_sub

Write $\phi=\operatorname{size}_{B'}(f)$ and put $D=B-B'$. Divide the given multiplier by the multiplier of $f$ to obtain positive Appell–Humbert data of degree $D$. The product of the two original exponents kills the quotient multiplier. Choose a nonzero theta function $g$ by exists_theta_ne_zero and write $\psi$ for its size. Then $\sup\psi>0$. Fix $x$. To bound $\phi(x)^2$, first multiply by $(\sup\psi)^2$, replacing it by $\psi(s)^2$ for each individual input and taking the supremum afterwards.
 
For each torsion point $s$, choose $u$ such that the Riemann pairing $B(u,-)$ of $B$ equals $B'(s-x,-)$. Nondegeneracy of $B$ gives a unique $u$. Take a nonzero integer sending $s-x$ into $L$. The same multiple of $u$ lies in the dual lattice for $B$. Multiplying by a further nonzero integer sends that dual lattice into $L$, so $u$ is torsion. The product $(U_{u-(s-x)}^{B'}f)(U_u^D g)$ has degree $B$. The sum of the Riemann twists in its two multipliers is $B(u,-)-B'(s-x,-)=0$, so its multiplier is the given $\chi$. By L61 and L74 its size at $s-u$ is $\phi(x)\psi(s)$. Apply the given shift bound. Each product on the right is at most $(\sup\psi)^2\sup_z\phi(z)\phi(z+w)$ before the factor $C$. Take the supremum over $s$ and cancel the positive factor $(\sup\psi)^2$ to get the shift bound in degree $B'$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=192#L175)

### L197 IsAmpleType.eventually_isPosRiemann_smul_sub

As $m\to\infty$, the form $(1/m)A$ tends to zero. By eventually_add_neg, the form $B-(1/m)A$ is eventually positive. Also $m$ is eventually nonzero. Multiplication by the positive $m$ proves positivity of $mB-A$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=200#L197)

### L209 IsAppellHumbert.sum_shift_mul_shift

Let $T$ be finite and $a_s$ dual-lattice points whose classes modulo $L$ are permuted by every dual-lattice translation. Define the operator $Q(x)=\sum_s(U_{-a_s}x)(z)\,U_{a_s}f$ on the theta space. To commute it past a dual-lattice translation $U_t$, reindex using the given permutation. By thetaShift_add_mem, translates differing by a lattice point differ by a scalar. The paired translations are inverses, so their scalar factors cancel. Thus $Q$ commutes with every $U_t$. Schur's lemma for the theta group gives $Q=c\,\mathrm{id}$. [Schur's lemma for the theta group](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l212-isappellhumbertschur_lemma)
 
Let $d$ be the dimension of the theta space. By finrank_sq_eq_relIndex, $d$ is the natural-number square root of the index. The trace of each rank-one summand is $(U_{-a_s}U_{a_s}f)(z)=f(z)$, giving $dc=|T|f(z)$. Apply $Q$ to $g$, evaluate at $w$, and multiply by $d$ to obtain the identity. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=221#L209)

### L226 IsAppellHumbert.exists_proportional_orbit_lattice

Put $T=L^\vee/L$ and choose representatives $a_s$. The dimension formula makes $T$ finite, and it is killed by $N$. Thus $|T|$ divides a power of $N$ and is a unit in $O$. Choose $z$ with $f_i(z)\ne0$ for the specified member. For the input family $h_j$, which can be the $f$ family or the $g$ family, define $u_{j,s}=c(-a_s)(U_{-a_s}h_j)(z)$ and choose one value $\alpha_h$ of maximal valuation among the finitely many $(j,s)$. Then $u_{j,s}=\lambda_{j,s}\alpha_h$ with $\lambda_{j,s}\in O$.
 
Suppose $M$ contains all translates of $\alpha_h x$ by $c(a_s)U_{a_s}$. Take their sum in $M$ with coefficients $\lambda_{j,s}/(c(a_s)c(-a_s))$ and multiply by the theta-space dimension. The denominators are units of $O$ by assumption. By L209, with the translation permutation of $T$, the result is $|T|\,x(z)h_j$. Cancel the unit $|T|$ to obtain $x(z)h_j\in M$. If $\alpha_h=0$, then $M=0$ and $x=f_i$ satisfy the translate condition. Since this input has nonzero value at the chosen point, the entire $h$ family would vanish, contradicting the hypothesis.
 
Put $\gamma=\alpha_g/\alpha_f$. If every $g_k$ belongs to the stable module $M$, take $x$ to be the weighted translate realizing $\alpha_g$ divided by $\alpha_f$. Then $\alpha_f x\in M$ and $x(z)=\gamma$. Apply the preceding argument to the $f$ family to get all $\gamma f_j\in M$. Conversely, take $x$ to be the weighted translate realizing $\alpha_f$ divided by $\alpha_f$, so $x(z)=1$. Stability puts $\alpha_g x$ in $M$, since it is a weighted translate of one of the $\gamma f_j$. Apply the same argument to the $g$ family to get all $g_k\in M$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=250#L226)
