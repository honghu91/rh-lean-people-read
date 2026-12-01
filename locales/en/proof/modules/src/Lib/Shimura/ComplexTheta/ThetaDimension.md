# Theta series, the Frobenius dimension formula, and twisted translations

### L28 exists_factor_of_automorphy

Assume the function vanishes nowhere. Put $g_l(z)=f(l+z)/f(z)$ and choose the complex-linear functional $a_l$ from the constant logarithmic derivative condition $Dg_l(z)=g_l(z)a_l$. Differentiate $g_{l+m}(z)=g_m(z)g_l(m+z)$ at zero. The chain and product rules, followed by division by the nonzero $g_{l+m}(0)$, give $a_{l+m}=a_l+a_m$. An integral basis of the full-rank lattice is a real basis of $V$. Extend $l\mapsto a_l$ real linearly along this basis to get the form $B$. The total derivative of $g_l(z)\exp(-B(l,z))$ vanishes everywhere. By is_const_of_fderiv_eq_zero it equals its value $f(l)/f(0)$ at $0$, giving the factor of automorphy. For $l,m\in L$, compute $f(l+m)$ in the two orders and cancel $f(l)f(m)/f(0)$. The result $\exp B(l,m)=\exp B(m,l)$ gives equality of real parts. As $L$ spans $V$ over the reals, this extends by bilinearity to all pairs of vectors. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=40#L28)

### L42 Typeclass instance L42

The quotient map is continuous and unchanged by translation along $L$. By isCompact_range_of_periodic its image is compact. The lemma range_mk says that this image is the whole quotient, so the quotient is compact. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=43#L42)

### L46 IsPosRiemann.nondegenerate

Let $E$ be the Riemann form. For nonzero $u$, take $iu$ as second argument. Then $E(u,iu)>0$. This separates every nonzero vector on the left, so Nondegenerate.ofSeparatingLeft gives nondegeneracy. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=47#L46)

### L52 IsPosRiemann.eventually_add_neg

On the unit sphere the map $u\mapsto E_B(u,iu)$ is strictly positive, while $(A,u)\mapsto E_{B-A}(u,iu)$ is jointly continuous. Compactness of the sphere, via eventually_forall_mem, gives a common neighborhood of $A=0$ on which positivity holds for every unit vector. For nonzero $u$, apply the resulting inequality to $u/\|u\|$ and use bilinearity to multiply by the positive factor $\|u\|^2$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=55#L52)

### L57 IsAppellHumbert.isFullRankLattice_dualLattice

Write $L$ as the integral span of its lattice basis and regard the same vectors as a real basis of $V$. Use nondegeneracy from L46 in dualSubmodule_span_of_basis. The dual lattice is then the integral span of the corresponding dual real basis, hence is full rank. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=59#L57)

### L61 IsPosRiemann.isDualFamily

For $a\in L^\vee$, the function $x\mapsto\mathbf e(E(x,a))$ is continuous and periodic under $L$, since $E(L,a)\subseteq\mathbb Z$. Bilinearity and $\mathbf e(t+t')=\mathbf e(t)\mathbf e(t')$ give the character laws in the two variables. The values lie on the unit circle, and negating an argument inverts the character. If the values are $1$ for every $a\in L^\vee$, then $E(x,a)\in\mathbb Z$. Skew symmetry and the double-dual formula dualSubmodule_flip_dualSubmodule_of_basis give $x\in L$. For the other variable, if an $a$ defines the trivial character on all $x\in V$, the real-linear functional $E(-,a)$ takes values in $\mathbb Z$. By eq_zero_of_exp_eq_one it vanishes. Nondegeneracy then gives $a=0$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=68#L61)

### L75 IsAppellHumbert.isCompact_range_norm_thetaShift

The function $a\mapsto\|\exp(-B(a,a)/2)f(a)\|$ is continuous. Translation along the lattice introduces only a factor of absolute value $1$ by thetaShift_add_mem, so the norm is periodic under $L$. Apply isCompact_range_of_periodic. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=77#L75)

### L81 IsAppellHumbert.apply_smul_of_nonpos

Set $G(t)=\exp(-t^2 B(u,u)/2)f(tu)$. The function $G$ is entire. Substitute $t=a+ib$. Real bilinearity of $B$, complex linearity in the second argument, and symmetry of the real part give
$$
\operatorname{Re}\bigl((B(tu,tu)-t^2B(u,u))/2\bigr)=\pi b^2 E(u,iu)\le 0.
$$
Thus $\|G(t)\|\le\|\exp(-B(tu,tu)/2)f(tu)\|$, and L75 bounds the right-hand side uniformly. The lemma liouville_theorem_aux gives $G(t)=G(0)=f(0)$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=87#L81)

### L91 IsAppellHumbert.eq_exp_of_ne_zero

Fix $z$. If $E(z,iz)\le0$, apply L81 to $f$. Otherwise apply L81 to the entire reciprocal $1/f$, whose factors of automorphy use $(-B,\chi^{-1})$ and whose Riemann value changes sign. Inverting that conclusion gives the same formula in either case, namely $f(tz)=\exp(t^2B(z,z)/2)f(0)$. Compare absolute values at $t=i$ with the formula at $t=1$ for the vector $iz$. Since $f(0)\ne0$ and the real exponential is injective, $\operatorname{Im} B(iz,z)=\operatorname{Re}B(z,z)$, or $E(z,iz)=0$. Symmetry of the real part of $B$ and complex linearity in the second argument give $E(iu,iv)=E(u,v)$. Bilinearity and skew symmetry then give $E(u+iv,i(u+iv))=-2E(u,v)$, so $E=0$. Finally evaluate the transformation law of $f$ under $l\in L$ at $z=0$ and compare with the formula for $f(l)$. Cancel the exponential and $f(0)$ to get $\chi(l)=1$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=98#L91)

### L105 IsAppellHumbert.summable_and_analyticAt_tsum

Assume $T_c x$ is analytic in the parameter near $b$ for every vector, and $\operatorname{Re}B(x,T_b x)>0$ for nonzero $x$. Write $q=(c,\xi,u,z)$ and let the exponent be $X(q,l)=\xi(u+T_c l)-B(l,z)-B(l,T_c l)/2$. Pointwise analyticity and continuousAt_clm_apply in finite dimension give continuity of $T_c$ at $b$. On the unit sphere of $\mathbb R\times V$, consider the inequality below.
$$
\operatorname{Re}X((c,(s\delta)(\xi,u,z)),x)+s\delta\|x\|<s^2.
$$
At $\delta=0$ and $c=b$, the left-hand side is $-\operatorname{Re}B(x,T_bx)/2$. It is strictly negative if $x\ne0$, and if $x=0$ then $s^2>0$. Continuity and compactness of the sphere allow one to fix $\delta>0$ so that the inequality holds on the entire sphere throughout a neighborhood of $(b,\xi,u,z)$. Normalize $(\delta^{-1},l)$ and multiply back by the square of its norm. The exponent is homogeneous of degree two under simultaneous scaling of the lattice argument and the last three parameters, as is the norm term. This gives $\operatorname{Re}X(q,l)+\|l\|\le\delta^{-2}$. Since $|\chi(l)|=1$, the terms are dominated by $\exp(\delta^{-2})\exp(-\|l\|)$. On the discrete lattice the norm tends to infinity along the cofinite filter. Exponential decay is faster than the summable lattice weights $\|l\|^{-\operatorname{rank}L-1}$, so the dominating sequence is summable. This proves convergence at the base point as well. In the neighborhood each term is complex differentiable by pointwise analyticity of $T_c$. Express the sum as a counting-measure integral and use eventually_differentiableAt_integral and analyticAt_of_eventually_differentiable to conclude analyticity. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=123#L105)

### L128 IsAppellHumbert.poincareSeries_spec

In L105 take $T=1$ and $(\xi,u,z)=(B(x,-),y-x,y)$. This gives pointwise summability, joint continuity, and holomorphicity in the second variable. For $m\in L$, expand the term indexed by $l$ at $z+m$. Using the semicharacter law for $\chi$ and $B(m,l)-B(l,m)=2\pi iE(m,l)$, this equals the term indexed by $m+l$ at $z$ times $\chi(m)\exp(B(m,z)+B(m,m)/2)$. Reindex by addition in the lattice to get the theta transformation law. On the diagonal, the term indexed by $l$ is $\mathbf e(E(x,l))\exp(-B(l,l)/2)/\chi(l)$. Positivity of the Riemann form follows from isPosRiemann_of_re_pos. The dual character family of L61 and tsum_coeff_eq_quotMean show that the quotient average retains only the coefficient at $l=0$, which is $\chi(0)^{-1}$. This is nonzero, so the diagonal value is nonzero at some point. [The constant Fourier coefficient and the quotient mean](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l50-isdualfamilytsum_coeff_eq_quotmean) · [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=139#L128)

### L148 IsAppellHumbert.finrank_sq_eq_relIndex

Let $\mathcal H$ be the theta space in question, put $Q=L^\vee/L$, and write $\tau_a$ for twisted translation. Define the following form.
$$
T(u,v)=\tfrac i2(B(iu,v)+iB(u,v)).
$$
Symmetry of the real part of $B$ and complex linearity in the second variable make $T$ symmetric and complex bilinear. The forms $B+T$ and $B$ have the same Riemann form and the same $\chi$, and $\operatorname{Re}(B+T)(u,u)=\pi E(u,iu)>0$ for $u\ne0$. By L128 there is a point with $K_{B+T}(w,w)\ne0$. Apply of_riemannForm_eq to multiply $K_{B+T}(w,z)$ by $\exp(-T(z,z)/2)$ and obtain a member of $\mathcal H$. The resulting $f$ still satisfies $f(w)\ne0$. [Transferring theta functions with the same Riemann form](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l183-isappellhumbertof_riemannform_eq)

For arbitrary linearly independent $s_1,\ldots,s_r\in\mathcal H$ and an $r$-tuple $t$, define the following functions.
$$
P(s,t;b,x)=\exp(T(b,b)/2)\sum_i\overline{(\tau_x s_i)(0)}(\tau_x t_i)(b),\qquad
m(s,t;b)=\int_{V/L}P(s,t;b,x)\,dx,
$$
The integral uses normalized quotient measure. Twisted translation is continuous jointly in $(x,b)$. When $x$ is translated along $L$, the two theta factors acquire the same unit-modulus factor. Conjugation on one of them cancels it, so the product is periodic. The integrand is jointly continuous on the quotient and pointwise holomorphic in $b$. The lemmas isAnalyticFamily_of_differentiable and analyticAt_integral make $m$ holomorphic in $b$. Translate the integration variable by $b$, expand the twisted translations, and use $\operatorname{Re}B(u,v)=\operatorname{Re}B(v,u)$ to obtain $P(t,s;-b,x+b)=\overline{P(s,t;b,x)}$. Consequently $m(t,s;-b)=\overline{m(s,t;b)}$. The function $\exp(-m(s,t;-b)m(t,s;b))$ is therefore entire with absolute value at most $1$. If $m(s,t;0)=0$, Liouville's theorem makes it identically $1$. Taking absolute values gives $m(t,s;b)=0$ for every $b$.

Choose a representative $\dot q$ for each $q\in Q$. The map $\Psi(t)(q)=m(\tau_{\dot q}s,t;0)$ is linear in $t$. To show injectivity, assume $\Psi(t)=0$. Given $a\in L^\vee$, its class has representative $a+l$ with $l\in L$. The preceding paragraph gives $m(t,\tau_{a+l}s;b-a)=0$. Replacing $\tau_{a+l}$ by $\tau_a$ changes it by a nonzero scalar from lattice translation. Now use thetaShift_comm to move $\tau_a$ past $\tau_x$. Evaluation at $b-a$ becomes evaluation at $b$. The integrand is then $\mathbf e(E(x,a))P(t,s;b,x)$ times a nonzero factor independent of $x$. Thus the corresponding Fourier coefficient of $P(t,s;b,-)$ vanishes for every $a$. The dual family of L61 and eq_zero_of_coeff make the function identically zero. Evaluating at $b=X-y$ and $x=y$ and canceling the exponential gives $\sum_i\overline{t_i(y)}s_i(X)=0$ for every $X$. Linear independence of the $s_i$ gives $t_i(y)=0$ for all $i,y$. [Commutation of twisted translations](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l170-isappellhumbertthetashift_comm) · [Vanishing from all Fourier coefficients](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l85-isdualfamilyeq_zero_of_coeff)

Both $L$ and $L^\vee$ are full-rank lattices, so $Q$ is finite. Taking the single nonzero $f$ as the independent family embeds $\mathcal H$ in $\mathbb C^Q$, making $\mathcal H$ finite-dimensional. If its dimension is $d$, now take a basis as $s$. The same injection gives $d^2\le |Q|$.

The reverse inequality comes from linear independence of $\{\tau_{\dot q}:q\in Q\}$. The multiplication and commutation identities for twisted translation show that these are joint eigenvectors of the conjugation operators $M\mapsto\tau_{-y}M\tau_y$, with eigenvalue $\mathbf e(E(\dot q,y))$. If two eigenvalue functions agree, the difference of the representatives gives value $1$ for all $y\in L^\vee$, and L61 puts the difference in $L$. Thus the classes coincide. Each operator is nonzero because $\tau_{\dot q}f$ at $w-\dot q$ is a nonzero multiple of $f(w)$. Theorems eigenspaces_iSupIndep and iSupIndep.iInf give independence of the joint eigenspaces for distinct eigenvalue functions. Hence $|Q|\le\dim\operatorname{End}_{\mathbb C}(\mathcal H)=d^2$. Equality makes the representative translations span all endomorphisms. The number $|Q|$ is the lattice index, and $f\ne0$ gives $d>0$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=197#L148)

### L204 IsAppellHumbert.thetaSpace_le_of_thetaShift_mem

By Projective.exists_dual_eq_one choose a linear functional $\ell$ with $\ell(f)=1$. For $g\in\mathcal H$, the rank-one endomorphism $u\mapsto\ell(u)g$ sends $f$ to $g$. Endomorphisms whose value at $f$ lies in $S$ form a subspace. The hypothesis puts every dual-lattice twisted translation in it. By L148 those translations span all endomorphisms, so it contains the rank-one map and $g\in S$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=207#L204)

### L212 IsAppellHumbert.schur_lemma

By Commute.span_left, commuting with every twisted translation implies commuting with their linear span. L148 makes that span the entire endomorphism algebra, so $Q$ belongs to its center. Algebra.IsCentral.mem_center_iff expresses it as $c\cdot1$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=214#L212)

### L216 IsAppellHumbert.exists_theta_ne_zero

If the theta space were zero, it would have dimension zero, contradicting the strict positivity from L148. Apply exists_mem_ne_zero_of_ne_bot to choose a nonzero element. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=217#L216)

### L219 IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice

Take $N=[L^\vee:L]$. By L148 this is the square of a positive dimension, so $N\ne0$. The lemma nsmul_relIndex_mem shows that multiplying any $a\in L^\vee$ by $N$ gives an element of $L$. [Lean source](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=220#L219)
