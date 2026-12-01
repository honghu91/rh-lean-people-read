# Analytic families on compact parameter spaces and complex differentiation under the integral

The first part regards a holomorphic family on a compact parameter space as an analytic map into $C(K,\mathbb C)$. The second part uses an integrable dominating function to exchange integration and complex differentiation when the integration domain need not be compact.

### L13 strongIntegral_eval

If $f$ is continuous on the compact space $K$, boundedness and $\mu(K)<\infty$ make $k\mapsto f(k)$ integrable. Apply the strong integral formula to the point evaluation operators $\mathrm{ev}_k$ to obtain $(\int\mathrm{ev}_k\,d\mu(k))(f)=\int f(k)\,d\mu(k)$. [Evaluating a strong integral on a vector](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean source · Strong integral of the evaluation operators](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=14#L13)

### L18 IsAnalyticFamily

Call $f(x,k)$ an analytic family at $a$ if there is a map $g$ into $C(K,\mathbb C)$ analytic at $a$ such that for $x$ near $a$ one has $g(x)(k)=f(x,k)$ for every $k$. The space of continuous functions carries the supremum norm. [Lean source · Defining an analytic family using the space of continuous functions](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=19#L16)

### L22 IsAnalyticFamily.analyticAt_integral

Let $g$ be the continuous-function-valued realization of the analytic family. For a fixed finite measure, $v\mapsto\int v(k)\,d\mu(k)$ is a bounded linear map of norm at most $\mu(K)$. Compose it with the analytic map $g$ and use $g(x)=f(x,\cdot)$ on a neighborhood. It follows that $x\mapsto\int f(x,k)\,d\mu(k)$ is analytic at $p$. [Lean source · Composing the analytic family with the bounded integral operator](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=24#L21)

### L32 isAnalyticFamily_of_differentiable

Let $E$ be a finite-dimensional complex normed space and $K$ a compact $R_1$ space. Suppose that on a neighborhood of $p$, for each $x$ there and each $k$, the function $f(x,k)$ is jointly continuous at $(x,k)$ and complex differentiable in $x$. Induct on $\dim_{\mathbb C}E$. In dimension zero there is a single value of $x$, so use the corresponding continuous slice as a constant analytic map. [Lean source · Induction on the dimension and the zero-dimensional case](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=36#L29)

In positive dimension write $E$ as $\mathbb C\times E'$ with $p=(p_1,p')$. Choose $r>0$ so that the product of closed balls in the two components lies in the original neighborhood. Fix the first coordinate on the circle $|\zeta-p_1|=r$ and regard $\zeta$ together with $k$ as a compact parameter. The induction hypothesis gives analyticity of $x'\mapsto[(k,\zeta)\mapsto f((\zeta,x'),k)]$ at $p'$ in the supremum norm. Multiplication by the continuous circle parameterization weight $(\zeta-p_1)/(2\pi)$ preserves analyticity.

When $w$ lies in the disk, $(k,\zeta)\mapsto\zeta-w$ is nowhere zero on the compact parameter space, so it is invertible in the continuous function algebra. Its inverse depends analytically on $w$, as follows from uniform convergence of the local geometric series. Multiply by this inverse and integrate in the circle parameter by a bounded linear operator. This gives an analytic map into $C(K,\mathbb C)$. For each $k$, Cauchy's integral formula identifies its value with $f((w,x'),k)$. [Lean source · Adding the circle to the compact parameter space and recovering the first coordinate by Cauchy's formula](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=52#L37)

[Lean source](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=52#L32)

### L56 IsAnalyticFamily.of_analyticAt

Let $\iota:K\to F$ be continuous and let $\Theta$ be analytic at each $(p,\iota(k))$. Each such point has a neighborhood where analyticity holds. Continuity and compactness give a single neighborhood of $p$ for which every $(x,\iota(k))$ belongs to the union of those neighborhoods. Consequently $\Theta(x,\iota(k))$ is jointly continuous and complex differentiable in $x$ there, giving an analytic family. [Construction of an analytic family from complex differentiability of the slices](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l32-isanalyticfamily_of_differentiable) · [A uniform neighborhood for compact parameters](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l50-iscompacteventually_forall_mem) · [Lean source · Passing from pointwise analyticity to an analytic family](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=59#L54)

### L63 analyticAt_of_eventually_differentiable

Choose a basis of the finite-dimensional complex codomain. Each coordinate function is complex differentiable near $p$ and can be regarded as a family with a one-point compact parameter space. Construct an analytic family from complex differentiability, then integrate against the Dirac measure of the point to see that each coordinate is analytic at $p$. The inverse coordinate map linearly recombines the finitely many analytic coordinates, so the original map is analytic. [From complex differentiability to an analytic family](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l32-isanalyticfamily_of_differentiable) · [Analyticity of the integral of an analytic family](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l22-isanalyticfamilyanalyticat_integral) · [Lean source · Applying the analytic family theorem to each coordinate](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=67#L61)

### L71 hasFDerivAt_mvPolynomial_eval

Induct on the operations generating the polynomial $P$. The derivative of a constant is zero, derivatives distribute over sums, and multiplication by a variable $X_j$ uses the product rule. The formal partial derivatives obey the same rules, so the Fréchet derivative of evaluation is

$$
dP_x(v)=\sum_i(\partial_iP)(x)v_i.
$$

[Lean source · Induction on polynomials and the formula using formal partial derivatives](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=73#L69)

### L80 eq_fderiv_of_double

The identity $P(2w)=2P(w)$ first gives $P(0)=0$, and iteration gives $P(2^{-n}w)=2^{-n}P(w)$. Thus the difference quotient in direction $w$ with step $2^{-n}$ is always $P(w)$. Complex differentiability of $P$ at zero makes the limit $dP_0(w)$, so $P(w)=dP_0(w)$ for every $w$. [Lean source · Taking the limit of the difference quotients at dyadic steps](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=83#L78)

### L87 norm_sub_le_of_holomorphic_bdd

Let $f$ be complex differentiable on $B(c,r)$ with $\|f(w)\|\le B$. Fix $z\in B(c,r)$. If $z=c$ both sides vanish. Otherwise use the complex line in the unit direction $v=(z-c)/\|z-c\|$ and put $g(\zeta)=f(c+\zeta v)-f(c)$. For $|\zeta|<r$ we have $g(0)=0$ and $\|g(\zeta)\|\le2B$. If $B=0$ the bound is immediate. For $B>0$, compose with any complex linear functional of norm at most one and apply the Schwarz lemma on the disk of radius $r$. Take the supremum over the absolute values of these functionals using Hahn–Banach to obtain

$$
\|f(z)-f(c)\|\le \frac{2B}{r}\|z-c\|.
$$

[Lean source · Schwarz distance bound for a bounded holomorphic map](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=90#L85)

### L95 eventually_differentiableAt_integral

Suppose that for every $w$ the slice $x\mapsto f(w,x)$ is almost everywhere strongly measurable. On a neighborhood of $z$, assume that for every $x$ the slice in $w$ is complex differentiable and $\|f(w,x)\|\le g(x)$ for an integrable $g$. For any $w_0$ in a smaller neighborhood, choose a ball centered at $w_0$ of radius $r>0$ lying within the region of the hypotheses. Apply the local Lipschitz estimate for holomorphic maps to each $x$ on this ball to get [Local Lipschitz estimate for a bounded holomorphic map](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l87-norm_sub_le_of_holomorphic_bdd)

$$
\|f(w,x)-f(w_0,x)\|\le \frac{2g(x)}{r}\|w-w_0\|.
$$

To obtain almost-everywhere strong measurability of the parameter derivative, evaluate it on a basis of the finite-dimensional parameter space. In each basis direction the derivative is a pointwise limit of a sequence of almost everywhere strongly measurable difference quotients. The differentiation theorem for integrals with an integrable local Lipschitz bound therefore permits interchanging integration and the Fréchet derivative at $w_0$. This holds at every such $w_0$, so the parameter integral is complex differentiable on a neighborhood of $z$. [Lean source · Constructing an integrable Lipschitz bound and verifying measurability of the derivative](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=107#L92)

### L111 mellin_analytic_on_strip

Let $N(x)>0$ be measurable. Assume $T N^t$ is integrable and $\int|T|N^s$ is finite. With complex parameter the integrand is $F(z,x)=T(x)\exp(z\log N(x))$. Almost-everywhere strong measurability at the endpoint $t$ carries over to each $z$ by multiplication by $\exp((z-t)\log N(x))$. When $s\le\Re z\le t$, divide into the cases $N(x)\ge1$ and $N(x)\le1$ to obtain

$$
|F(z,x)|=|T(x)|N(x)^{\Re z}\le |T(x)|N(x)^s+|T(x)|N(x)^t.
$$

The sum of the two endpoint bounds is integrable. Thus for real parameters in $[s,t]$ the integrand is integrable and the parameter integral is continuous by dominated convergence. For $s<z<t$, choose a complex neighborhood of $z$ inside the open strip. The same dominating function and pointwise complex differentiability of $F$ permit complex differentiation under the integral, so the integral is complex differentiable on that neighborhood. Holomorphicity gives complex analyticity, and restriction to the real axis gives real analyticity. [Complex differentiation under the integral](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l95-eventually_differentiableat_integral) · [Analyticity from complex differentiability on a neighborhood](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l63-analyticat_of_eventually_differentiable) · [Lean source · Domination by endpoint data, continuity, and analyticity inside the strip](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=123#L109)
