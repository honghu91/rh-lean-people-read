# Uniform decay, finite dimensionality, and Poincaré series for cusp forms

Write $h(g)=\operatorname{ht}_V(g)=1/\lambda_1(V.\mathrm{move}(g))$ for the height, and write $R(\alpha)F(g)=\int_{G_\infty}\alpha(x)F(g(x,1))\,dx$ for right convolution at the archimedean places.

### L23 Space.exists_norm_mul_height_pow_le

The cusp-kernel hypothesis supplies a continuous compactly supported function $\alpha$ with $\alpha*e=e$. A form satisfies $R(e)F=F$, so the convolution composition law gives $R(\alpha)F=R(\alpha)R(e)F=R(\alpha*e)F=F$. Since $K$ is open, choose a positive integer $M$ with principal level $K(M)\subseteq K$. Also choose a positive integer $N$ in the different ideal, for example its absolute norm. [Composition of right convolutions](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l124-realconv_realconv)

For the compact set $((\overline B(1,1)\operatorname{supp}\alpha)^{-1})\times K_f$, the height comparison gives a constant $D\ge1$. Fix the decay exponent $A$ and put $\varepsilon=D^{-A}/2$. The convolution translation estimate gives $0<\delta\le1$ with the following property. If $\operatorname{dist}(u,1)\le\delta$ and $\|F(g(x,1))\|\le B_0$ at every $x$ with $\alpha(u^{-1}x)\ne\alpha(x)$, then
$$
\|F(g(u,1))-F(g)\|\le \varepsilon B_0.
$$
If $x$ is such a point, then $x$ belongs to $\operatorname{supp}\alpha$ or $u\operatorname{supp}\alpha$, so $(x^{-1},1)$ belongs to the compact set above. Apply height comparison to $g(x,1)$ and $g$ to get $h(g)\le D h(g(x,1))$. [Height comparison on compact sets](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l32-spaceexists_height_le_mul) · [Uniform convolution translation estimate for bounded functions](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l103-eventually_norm_realconv_sub_le)

Set $\kappa=\mathrm{cuspConst}(E,n,N)$ and $L=(M\kappa^2/\delta)^n$. For arbitrary $t$, let $H_t(g)=\min(h(g),h(t))$ and $Q_t(g)=\|F(g)\|H_t(g)^A$. The latter has global bound $c h(t)^A$. If $B\ge0$ is any upper bound for $Q_t$, then the points $x$ where the translated kernel differs from the original satisfy
$$
H_t(g)\le D H_t(g(x,1)),\qquad
\|F(g(x,1))\|\le \frac{B D^A}{H_t(g)^A}.
$$
The convolution translation estimate bounds oscillation by $B/(2H_t(g)^A)$. If $h(g)>L$, the first minimum is strictly below the threshold of the cusp estimate. Insert this oscillation bound there and multiply back by the power of the truncated height to get $Q_t(g)\le B/2$. If $h(g)\le L$, the original bound gives $Q_t(g)\le cL^A$. The upper-bound halving lemma yields $Q_t(g)\le cL^A$ everywhere. At $g=t$ the truncated height equals the original height. Since $t$ was arbitrary, the desired constant is $R=L^A$. [Pointwise bound from oscillation deep in a cusp](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean#l78-spaceisformnorm_le_of_firstminimum_lt) · [Upper-bound halving lemma](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l169-le_of_halving) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=39#L23)

### L48 Space.IsForm.mem_rapidFunctions

The form is automorphic and has some open right level $K$ and global norm bound $c$. Applying L23 for each natural number $A$ gives $\|F(g)\|h(g)^A\le cR_A$, the required rapid decay bound. Hence $F$ belongs to the space of rapidly decreasing automorphic functions. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=50#L48)

### L54 Space.finite_levelSpace

Take $A=1$ in L23 to get a constant $R$ depending only on the kernel and the level. By Mahler's criterion, there is a compact set $C$. Each point of height $h(g)\le 2R$ can be moved into $C$ by left multiplication by a rational point. Apply the convolution translation estimate to $e$ with $\varepsilon=1/2$. Since $R(e)F=F$, this gives an identity neighborhood $U$ such that every form $F$ of this level with global norm bound $B\ge0$ satisfies $\|F(pu)-F(p)\|\le B/2$ for $u\in U$. Compactness gives a finite cover of $C$ by translates $p_iU$. [Mahler's compactness criterion](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l147-spacemahler_criterion) · [Convolution translation estimate](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l103-eventually_norm_realconv_sub_le)

Evaluation at the finitely many $p_i$ is a linear map to a finite-dimensional complex vector space. If these values are all zero, every $g$ of height at most $2R$ can be moved by rational left multiplication to $C$ and written there as $p_i u$. Left invariance and the oscillation bound give $\|F(g)\|\le B/2$. For height above $2R$, the bound $\|F(g)\|h(g)\le BR$ from L23 also gives $\|F(g)\|\le B/2$. Thus any nonnegative global bound can be halved. Repeating this from a finite initial bound gives $F=0$. Evaluation is injective, so the space of forms is finite-dimensional. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=64#L54)

### L68 Space.isForm_realConv

Choose an open right level $K$ for $F$ and put $F_m=1_{\{\|F\|\le m\}}F$ for natural numbers $m$. Each $F_m$ is measurable and bounded, and retains rational left invariance and right invariance under $K$. The convolution lemma for bounded functions puts $R(e)F_m$ in the space of forms of type $e$ fixed by $K$. At each $g$, the integrand $e(x)F_m(g(x,1))$ converges pointwise to $e(x)F(g(x,1))$ and has absolute value bounded by that of the limit. The assumed integrability and dominated convergence give $R(e)F_m(g)\to R(e)F(g)$. By L54, the space of forms of this level is a finite-dimensional linear subspace of the space of all functions with the pointwise topology, so it is closed. The pointwise limit belongs to this space and in particular is a form of type $e$. [Convolution projection for bounded functions](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l148-spaceexists_form_eq_realconv) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=76#L68)

### L83 Space.exists_form_eq_tsum

Let $H(g)=\sum_i W_i(g)$. The sum of absolute values is uniformly bounded by the finite $M$, so $H$ is measurable and bounded. By hypothesis, $H(g)=\sum_{\gamma\in\Gamma}c(\gamma g)$. Rational left multiplication reindexes $\gamma$, giving left invariance. Right multiplication by a level element leaves each $c(\gamma g)$ unchanged, giving right invariance under $K$. The convolution lemma for bounded functions now makes $R(e)H$ a form of type $e$ fixed by $K$. [Convolution projection for bounded functions](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l148-spaceexists_form_eq_realconv)

For each $g$, the functions $x\mapsto e(x)W_i(g(x,1))$ are measurable. Their summed absolute values are bounded by $M|e(x)|$, which is integrable because $e$ is integrable. Interchanging sum and integral gives
$$
R(e)H(g)=\sum_i R(e)W_i(g).
$$
This gives the asserted form and its pointwise formula. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=93#L83)

### L98 Space.exists_kernel_form

Take a continuous compactly supported $\alpha$ with $\alpha*e=e$. Given $x$, define
$$
c(y)=\overline{\alpha(x_\infty y_\infty)}\,1_K(x_fy_f),\qquad
W_\gamma(g)=c(\gamma g).
$$
The function $c$ is measurable and right invariant under $K$, and its support lies in the compact set $C=x^{-1}(\operatorname{supp}\alpha\times K)$. If some $\gamma_0 g\in C$, then every $\gamma$ with $\gamma g\in C$ satisfies $\gamma\gamma_0^{-1}\in CC^{-1}\cap\Gamma$. The intersection is finite because the rational group is closed and discrete. Thus $\sum_\gamma |W_\gamma(g)|$ is uniformly bounded by $\|\alpha\|_\infty$ times the cardinality of this intersection. If there is no $\gamma_0$, the sum is zero. The rational group $\Gamma$ is countable, so L83 gives a form $k$ with underlying function $\sum_\gamma R(e)W_\gamma$.

Fix $\gamma,g$ and put $z=x\gamma g$. The kernel symmetry gives $\overline{e(y)}=e(y^{-1})$. In the integral for $\overline{R(e)W_\gamma(g)}$, make the left-Haar substitution $v=z_\infty y$. The finite indicator is unchanged, so
$$
\overline{R(e)W_\gamma(g)}
=1_K(z_f)\int \alpha(v)e(v^{-1}z_\infty)\,dv
=1_K(z_f)e(z_\infty).
$$
Take conjugates term by term and sum to obtain $\overline{k(g)}=\sum_{\gamma\in\Gamma}e((x\gamma g)_\infty)1_K((x\gamma g)_f)$. [Compactly supported convolution property of the cusp kernel](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l74-iscuspkernel) · [Properties of idempotent kernels](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l84-isidempotentkernel) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=114#L98)
