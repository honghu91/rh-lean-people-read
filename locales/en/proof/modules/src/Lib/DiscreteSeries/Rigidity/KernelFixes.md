# Projection, positivity, and coefficient rigidity of discrete series kernels

Let $G$ be the real unitary group for the given signature and $K$ its maximal compact subgroup. Write $l$ for twice the Harish–Chandra parameter, $\Lambda$ for the lowest $K$-type, and $\psi_l$ for the normalized coefficient. The discrete series kernel is $e_l=d_l\overline{\psi_l}$, where $d_l$ is the formal degree. For a representation $\pi$, write $\pi(f)$ for the integral of $\pi(g)$ over the group weighted by $f(g)$.

### L17 continuous_dsKernel

The coefficient $\psi_l$ is continuous. Complex conjugation and multiplication by the fixed formal degree give the kernel, which is therefore continuous. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=17#L17)

### L21 conj_dsKernel_neg

Under the gap hypothesis, $\psi_{-l}=\overline{\psi_l}$. Negating the parameter preserves the formal degree, since its normalization uses the integral of the squared modulus of the coefficient. Substitute both relations into the definition of $e_{-l}$ to get $\overline{e_{-l}}=e_l$. [Conjugation under negation of the parameter](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l45-dscoeff_neg) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=22#L19)

### L26 integratedRep

Use Haar measure to take the strong integral of the operators $g\mapsto f(g)\pi(g)$. On Banach spaces, if the vector-valued integrand is integrable for every vector, the strong integral acts by $\pi(f)x=\int_G f(g)\pi(g)x\,dg$. The operator growth estimate below gives this integrability. [Evaluation of the strong integral on a vector](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=26#L24)

### L35 re_integral_pos

Suppose $f$ is a complex integrable function on a space with nonzero measure, with $\operatorname{Re}f$ strictly positive everywhere. Taking the real part commutes with integration. Its nonzero support is the whole space, which has positive measure. The integral of this nonnegative function is therefore strictly positive. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=37#L35)

### L44 HCParam.IsKHighest.integral_conj_weightMinors_smul

Let $v$ be a compact highest-weight vector of weight $\nu$, compatible with the compact Borel ordering for $-l$. Assume $\pi$ has derived action $\rho$ along $\iota$. For a continuous linear functional $\varphi$, the derivatives of $k\mapsto\varphi(\pi(k)\iota v)$ are given by $\rho$. The diagonal weight and the vanishing along compact raising directions give the Borel weight conditions for $\nu$. Thus the compact weight-minor integration formula applies to the coefficient. Write $m_\nu$ for the weight minor and $c_\nu=\int_K|m_\nu(k)|^2\,dk$. We get

$$
\int_K\overline{m_\nu(k)}\,\varphi(\pi(k)\iota v)\,dk
=c_\nu\,\varphi(\iota v).
$$

[Averaging a holomorphic coefficient against its weight minor](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l191-isholofweightintegral_mul_conj_weightminors) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=48#L39)

### L51 integrable_smul_rep

Suppose $f(g)\|g\|^A$ is integrable, $g\mapsto\pi(g)x$ is continuous, and $\|\pi(g)\|\le C\|g\|^A$. Because the norm of each invertible group matrix is positive, the first condition gives measurability of the scalar weight. The vector-valued function $f(g)\pi(g)x$ is thus measurable, and its norm is bounded by $C\|x\|\cdot |f(g)|\|g\|^A$. This proves vector integrability. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=53#L50)

### L57 map_integratedRep

Under the hypotheses of L51, a bounded linear operator $T$ commutes with the vector integral. Linearity of $T$ lets us take $f(g)$ outside, giving $T(\pi(f)x)=\int_G f(g)T(\pi(g)x)\,dg$. [Integrability of the vector-valued function](#l51-integrable_smul_rep) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=58#L55)

### L64 HCParam.HasLargeGap.isIdempotentKernel_dsKernel

Assume the rank is positive and $l$ has gap $500n^3+A$. The order-zero integrability bound gives $e_l\in L^1$. From $\psi_l(g^{-1})=\overline{\psi_l(g)}$ we get $e_l(g^{-1})=\overline{e_l(g)}$. Also $\psi_l(1)=1$ and $d_l>0$, so $e_l(1)=d_l\ne0$. The Schur orthogonality identity is

$$
d_l\int_G\psi_l(xza)\overline{\psi_l(z)}\,dz
=\psi_l(x)\psi_l(a).
$$

Apply this identity with the appropriate inverse arguments and with $e_l=d_l\overline{\psi_l}$. It yields $\int e_l(z)e_l((zx)^{-1}y)\,dz=e_l(x^{-1})e_l(y)/e_l(1)$. For $x=1$ this is convolution idempotence. [Schur orthogonality for the coefficient](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l116-dscoeff_schur_orthogonality) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=67#L62)

### L71 HCParam.HasLargeGap.exists_bump_conv_dsKernel

The smoothing lemma supplies a smooth compactly supported function $\alpha$ with $\int_G\alpha(x^{-1})\psi_l(gx)\,dx=\psi_l(g)$. Replace the argument by $g^{-1}$ and multiply by the formal degree. Using $d_l\psi_l(g^{-1}x)=e_l(x^{-1}g)$ gives $\alpha(\cdot^{-1})*e_l=e_l$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=73#L69)

### L80 exists_integration_by_parts

For a coefficient $f$ in the discrete series module of parameter $-l$, define $P(f)=d_l\pi(f)$. The weighted integrability for the module and L51 make this a linear map. On the generator $\psi_{-l}$ it satisfies $P(\psi_{-l})=\pi(e_l)$.

Differentiate the product along a real unitary Lie algebra direction $Y$,

$$
f(g\exp(tY))\,\pi(g\exp(tY))\iota v
$$

The derivative consists of one term from the action of $Y$ on $f$ and one from the action of $\rho(Y)$ on $v$. Apply the fundamental theorem of calculus on $t\in[0,1]$, then integrate over $g$. The endpoint integrals agree by right invariance of Haar measure. Both derivative terms are integrable on the product by weighted integrability in the coefficient module, the representation growth bound, and the right change of variables at each $t$. Thus the two derivative integrals sum to zero. The complex Lie algebra is the complexification of the real unitary Lie algebra. By complex linearity we get

$$
P(f)\iota(\rho(Y)v)=-P(Yf)\iota(v)
$$

This holds in every complex Lie algebra direction. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=93#L77)

### L95 integratedRep_dsKernel_casimir

Apply L80 twice to each term $\rho(E_{ab})\rho(E_{ba})$. The two signs cancel, and the order on the kernel side reverses. Swapping the indices when summing over $(a,b)$ gives the full Casimir acting on the generating coefficient. Its eigenvalue for parameter $-l$ is $c(-l)=c(l)$, giving

$$
\pi(e_l)\iota(\Omega v)=c(l)\,\pi(e_l)\iota(v).
$$

[Casimir eigenvalue of the generating coefficient](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean#l21-casimir_dscoeffsmooth) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=99#L95)

### L101 integratedRep_eq_zero_of_notMem_rootCone

Let $v$ be a row-compact highest-weight vector of weight $\nu$ and suppose $\nu-\Lambda$ lies outside the root cone for $l$. Fix a group element $y$ and put $z=\iota v$. We may assume $z\ne0$. Under the invariant positive definite form $B$, the matrix units $E_{ab}$ and $E_{ba}$ for indices of the same sign are adjoint. The commutator of a compact raising and lowering pair acts on the highest-weight vector by the corresponding weight difference. Pairing with that vector gives the squared norm of the lowering action divided by $\|z\|_B^2$ as the weight difference. Hence $\nu$ is compact dominant for L44.

For any test vector $w$, integrate and change variables by inversion to express $B(w,\pi(e_l)\pi(y)z)$ as $d_l$ times $\int_G\psi_l(g)B(w,\pi(g^{-1}y)z)\,dg$. Multiply by $c_\nu>0$ and use L44 to incorporate $c_\nu$ as a $K$-average. The double integral becomes

$$
\int_G\int_K\psi_l(g)\overline{m_\nu(k)}
 B(w,\pi(g^{-1}yk)z)\,dk\,dg .
$$

Make the left change of variables $g=ykh$. Invariance of $B$ bounds the matrix coefficient, $\psi_l$ is integrable, and $K$ is compact, so the integrals can be interchanged. The inner integral now contains $\int_K\overline{m_\nu(k)}\psi_l(ykh)\,dk$, which vanishes by the weight projection formula outside the root cone. All pairings with $w$ therefore vanish, and positive definiteness gives $\pi(e_l)\pi(y)z=0$. [Vanishing of the coefficient projection outside the root cone](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean#l21-integral_conj_weightminors_mul_dscoeff) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=116#L101)

### L118 re_integratedRep_dsKernel_pos

Let $z_0=\iota v$ be a highest-weight vector of lowest $K$-type. Assume $B(z_0,\pi(z)z_0)>0$ for every positive definite unitary-group element $z$. Write $b(g)=B(z_0,\pi(g)z_0)$, $m=m_\Lambda$, and $c_\Lambda=\int_K|m|^2>0$. By L44 the right average for this vector satisfies

$$
\int_K\overline{m(u)}\,b(gu)\,du=c_\Lambda b(g).
$$

Invariance and conjugate symmetry of $B$ give the left average $\int_Km(k)b(k^{-1}g)\,dk=c_\Lambda b(g)$. To compute $\int_G e_l(g)b(g)\,dg$, insert the two-sided compact average using $k^{-1}gu$ in place of $g$. Haar invariance leaves the total integral unchanged, and integrability permits the exchanges.

Fix the polar decomposition $g=\kappa z$. Substitute the polar coefficient formula for $e_l(k^{-1}gu)$ in the two-sided average. Denote its third compact variable by $q$, so its denominator is $M(q,z)=m_{-\operatorname{paramAddRho}(l)}(q^*zq)$. Since $q^*zq$ is positive definite, its leading principal minors and their ratios are positive and the denominator is strictly positive. Put $k=\kappa q k'$ and $u=q u'$ and use $m(k'^{-1})=\overline{m(k')}$. The successive left and right averages of the numerator give $c_\Lambda^2 b(q^{-1}zq)$. Including the $1/c_\Lambda$ in the original formula gives

$$
d_l c_\Lambda\int_K
 \frac{b(q^{-1}zq)}{M(q,z)}\,dq .
$$

Every $q^{-1}zq$ is positive definite, so the numerator is strictly positive by hypothesis. Thus for each $g$ the two-sided average has strictly positive real part, and so does its integral over the group. [Polar decomposition formula for the discrete series coefficient](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l28-dscoeff_polar) · [Integrating a function of positive real part](#l35-re_integral_pos) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=137#L118)

### L150 coeff_eq_dsCoeff_of_isKHighest

Let $v$ be a compact highest-weight vector of lowest $K$-type $\Lambda$, and suppose $x=\iota v$ satisfies $\iota(\Omega v)=c\,x$ with $c\ge c(l)$. To identify $B(x,\pi(g)x)$, view the representation space as an inner product space using $B$. In the image of $\iota$ take the Lie algebra module generated by $x$. The Lie algebra action descends to that image because each matrix unit has a signed adjoint, which implies that the kernel of the map to the inner product space is invariant. The full Casimir is central. Its action by $c$ on the generator therefore gives the uniform lower bound $c(l)$ on this module. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=159#L144)

Take the orthogonal direct sum of this module and the discrete series coefficient module of parameter $l$. Write $p=\psi_l$ for the generator of norm $1$ of the latter. Put $b=(x,p)$ and $a=(x,-\|x\|_B^2p)$. Their components have compact highest weight $\Lambda$, so the compact Casimir acts on $a$ by the eigenvalue of the lowest compact type. The vectors $a$ and $b$ are orthogonal. Lowering operators preserve orthogonality to $a$ because each adjoint is a compact raising operator annihilating $a$. Thus $a$ is orthogonal to the degree-zero compact module of $b$. The compact Casimir orthogonality lemma propagates this to every Lie algebra degree of the filtration. [Propagation of orthogonality by the compact Casimir](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l94-mem_orthogonal_filtration_of_casimirk) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=176#L160)

Define the coefficient difference on the direct sum as follows.

$$
C_g(v_1,v_2)=B(x,\pi(g)v_1)-\|x\|_B^2\,v_2(g).
$$

The two components obey the Lie derivative formula. Since $\pi$ preserves $B$ and evaluations in the coefficient module have uniformly bounded norm, $C_g$ is uniformly bounded. At $g=1$ it is the pairing with $a$, hence vanishes on all the degrees generated by $b$. The analytic vector lemma gives $C_g(b)=0$ for every $g$. Thus $B(x,\pi(g)x)=B(x,x)\psi_l(g)$. [Vanishing of a coefficient on all generated degrees](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean#l17-hcparamiskhighestcoeffmap_eq_zero) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=176#L166)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=176#L150)

### L185 integratedRep_fix_of_isKHighest

Keep the lowest compact type and Casimir bound of L150. Suppose $f$ is integrable with the weight and $f*e_l=e_l$. Set $x=\iota v$. For any $y$, use the unitary invariance and L150 to get

$$
B\bigl(\pi(y)x,\pi(f)x\bigr)
=B(x,x)\int_G f(z)\psi_l(y^{-1}z)\,dz
=B(x,x)\psi_l(y^{-1}).
$$

For the last equality, substitute $e_l(z^{-1}y)=d_l\psi_l(y^{-1}z)$ in the convolution identity. The right side equals $B(\pi(y)x,x)$. Thus the difference $\pi(f)x-x$ is orthogonal to every $\pi(y)x$, to their weighted integral $\pi(f)x$, and to $x$ at $y=1$. Its squared norm is zero, and positive definiteness gives $\pi(f)x=x$. [Rigidity of the coefficient for the lowest compact type](#l150-coeff_eq_dscoeff_of_iskhighest) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=190#L179)

### L195 eq_casimirValue_of_ge

Suppose $x=\iota v\ne0$, $\iota(\Omega v)=c x$, and $c\ge c(l)$. Take $f=e_l$. Idempotence of the kernel and the preceding lemma give $\pi(e_l)x=x$. Apply L95 to the Casimir eigenvector to obtain $c x=c(l)x$. Since $x\ne0$, this implies $c=c(l)$. [Casimir action on the kernel projection](#l95-integratedrep_dskernel_casimir) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=198#L192)
