# Siegel's formula for one vector

When passing from a theta integral to a finite double coset sum, each class has weight equal to the reciprocal of the order of its rational stabilizer. [Proof · Quotient integration and class sums](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l29-spaceintegral_quotmeasure_eq_classsum)

The character filter uses the quadratic phase of the unipotent action. Summing over slopes uses the integral identity for the opposite zero term. [Proof · Mixed coefficient of the unipotent action](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l332-spacesplittingsourceterm_radicalelt) · [Proof · Integral for the opposite zero term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l221-spacesplittingsymm_homsource_zeroterm_eq_integral)

### L26 integral_fourierChar_mul_inv_pow

Let $k\ge1$ be an integer. Put $p(t)=t^ke^{-t}/k!$ on $t\ge0$, and set it to zero for $t<0$. This function is continuous and integrable. With kernel $e^{-2\pi itz}$, the Laplace integral gives

$$
\widehat p(z)=\frac1{k!}\int_0^\infty t^k e^{-(1+2\pi iz)t}\,dt
=(1+2\pi iz)^{-(k+1)}.
$$

Since $k+1\ge2$, its modulus is bounded by $(1+4\pi^2z^2)^{-1}$. The Fourier transform is therefore integrable as well. Pointwise Fourier inversion gives, for $x\ge0$,

$$
\int_{\mathbb R}e^{2\pi ixz}(1+2\pi iz)^{-(k+1)}\,dz
=x^k e^{-x}/k! .
$$

[Lean source · Laplace integral and integrability for Fourier inversion](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=35#L24)

### L41 classSum_norm_eq

Let $E$ be a CM field equipped with the required Weil data. Put $N=|\kappa|\ge3$ and let $K$ be an open level subgroup of the finite adelic unitary group. Let $\Phi_0$ be a nonnegative, locally constant, compactly supported function on the finite adelic vector space, invariant under $K$. Take $\alpha=\bar\alpha\in E$ with $a_v=\Re\Phi_v(\alpha)$ positive at every archimedean place. Put $q(x)=\bar x\cdot x$ and define

$$
\sigma(h)=\sum_{\substack{x\in E^N\\q(x)=\alpha}}\Phi_0(h^{-1}x),
\qquad F(z)=\int_{\mathbb A_{E,f}^N}
\Phi_0(x)\,\psi_f\!\left(\tfrac12 z(q(x)-\alpha)\right)\,dx
\quad(z=\bar z).
$$

The series defining each $\sigma(h)$ converges. Summing with reciprocal stabilizer weights gives

$$
\operatorname{classSum}_K(\sigma)
=\operatorname{classSum}_K(1)\,|D_E|^{1/4}
\prod_{v\mid\infty}\frac{\pi^N a_v^{N-1}}{(N-1)!}
\int_{(\mathbb A_{E,f})^{\bar z=z}}F(z)\,dz .
$$

[Lean source · Hypotheses, measures, and formula](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=49#L37)

**Constructing the Weil vector.** Choose the standard splitting $D$ of a hyperbolic plane. In its mixed model construct a vector $f$ whose coefficient is $\gamma(x)\Phi_0(x_f)$, with $\gamma(x)=\exp(-\sum_v q(x)_v)$. The decomposition of Schwartz–Bruhat functions into coset indicators reduces the construction to $\Phi_0$ the indicator of a translated, scaled finite integral lattice. For scale parameter $u$, take the adelic unit with archimedean components $(2\pi\Im\Phi_v(j))^{-1/2}$ and finite component $\alpha_{\mathrm{Weil}}u^{-1}$. The vacuum coefficient formula for an adapted frame gives a nonzero constant times the desired Gaussian and integral-lattice indicator. A Heisenberg shift moves the lattice to the required coset. Divide by the constant and take the finite linear combination to get $f$. [Lean source · Reduction to coset indicators](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=54#L50) · [Lemma · The vacuum coefficient in an adapted frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean source · Adjusting the scale and translation](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=161#L151)

**A fundamental domain for the self-conjugate parameter.** Write $R=E^+$ and $\mathcal P=\prod_{v\mid\infty}\mathbb R\times(\mathbb A_{E,f})^{\bar z=z}$. Let $p:\mathcal P\to\mathbb A_E$ be the natural inclusion and $\iota:R\to\mathcal P$ the diagonal inclusion. Take the self-conjugate finite codifferent $C_1$, with its Haar measure normalized to $1$. By trace duality and triviality of the relative different, the preimage of $C_1$ in $R$ is $\mathfrak d_R^{-1}$. For a self-conjugate finite parameter $z$, first take a trace-one element $\tau$. By finite adelic approximation, choose $e\in E$ with integral difference from $\tau z$. Taking the trace gives $z-(e+\bar e)$ integral, hence in $C_1$. Thus the image of $R$ and $C_1$ together cover the finite parameter space. The product fundamental-domain lemma gives a fundamental domain $\mathcal D=\Omega\times C_1$ for $\iota(R)$, with $\Omega$ bounded at infinity. Its volume is

$$
\operatorname{vol}(\mathcal D)
=\sqrt{|D_R|}\operatorname{Nm}(\mathfrak d_R^{-1})
=|D_R|^{-1/2}=|D_E|^{-1/4}.
$$

[Proof · Product fundamental domain](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l119-exists_funddomain_prod) · [Proof · Discriminant square formula](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l152-abs_discr_eq_discr_sq) · [Proof · Measure of the finite codifferent](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l40-volume_codifferent) · [Lean source · The finite preimage and trace approximation](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=70#L55)

**Filtering to norm $\alpha$.** For $z\in\mathcal P$, apply the unipotent Weil operator and multiply by the phase $\psi(p(z)\alpha/2)^{-1}$. This gives a vector $o(z)$ with mixed coefficient

$$
o(z)[x]=\gamma(x)\Phi_0(x_f)\,
\psi\!\left(\tfrac12 p(z)(q(x)-\alpha)\right).
$$

The map $o$ is continuous and therefore integrable over the relatively compact $\mathcal D$. For rational $x$, the value $y=q(x)-\alpha$ lies in $R$, so the phase defines a character on $\mathcal P/\iota(R)$. When $y\ne0$, it is nontrivial. Indeed, if it were identically $1$, substituting $p(z)=t+\bar t$ for arbitrary adele $t$ and using the half-trace formula would give $\psi(ty)=1$, contradicting nondegeneracy of the additive character pairing. Translation invariance makes a nontrivial character integrate to zero. The trivial character integrates to $\operatorname{vol}(\mathcal D)$. Define

$$
g=e^{\sum_v a_v}|D_E|^{1/4}\int_{\mathcal D}o(z)\,dz .
$$

For a rational vector with $q(x)=\alpha$, the exponential factor cancels $\gamma(x)$, and the discriminant factor cancels the volume of the fundamental domain. The unitary action replaces $x$ in the mixed coefficient by $h^{-1}x$, preserving the norm. Summing over rational vectors gives $\theta(\omega(1,h)g)=\sigma(h_f)$. The theta summation lemma also proves convergence of the series on the right. [Lean source · Character factor of the unipotent action](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=80#L76) · [Proof · Half-trace formula](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [Proof · Nondegeneracy of the additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one) · [Lean source · Integrability](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=104#L102) · [Lean source · Character averaging and the theta sum](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=131#L112)

**Passing from the class sum to zero terms.** The subgroup $K$ fixes $\Phi_0$, and rational unitary elements preserve rational vectors and their norms, so $\sigma$ descends to double cosets. The quotient integration formula gives the same level index factor for $\sigma$ and the constant function $1$. Dividing the formulas gives $\operatorname{classSum}_K(\sigma)$ as $\operatorname{classSum}_K(1)$ times the quotient mean of the theta function. Because $N>2$, the Siegel–Weil formula expresses the mean as $\sum_L\operatorname{ev}_L(g)$ and supplies summability of the operator norms of these zero-term functionals. [Lemma · Integration weights of double cosets](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l29-spaceintegral_quotmeasure_eq_classsum) · [Proof · The Siegel–Weil formula in the convergent range](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean#l20-siegel_weil) · [Lean source · Quotient integration at a fixed level](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=138#L132)

**Unfolding the zero terms by slope.** The maximal totally isotropic subspaces of a hyperbolic plane are lines. If such a line contains a vector $(y_1,y_2)$ with nonzero first coordinate, isotropy gives $\beta=j y_2/y_1$ in $R$, and the line is spanned by $D.l+j^{-1}\beta D.k$. The line whose first coordinate always vanishes is $D.k$. Its zero term evaluates the mixed coefficient at $x=0$, and it vanishes on $g$ because $q(0)=0\ne\alpha$. For slope $\beta$, express the zero term as the integral of the mixed coefficient in the opposite splitting. The phase introduced by the slope translates $z$ to $z+\iota(\beta)$. The extra rational constant phase is $1$. Thus the zero term on $o(z)$ for this line equals $P(z+\iota(\beta))$, where

$$
P(t,z_f)=F(z_f)\prod_v G_v(t_v),
\qquad
G_v(t)=e^{2\pi i a_vt}
\left(\int_{\mathbb C}e^{-(1+2\pi it)|w|^2}\,dw\right)^N .
$$

The factors arise from the independent finite and archimedean coordinates in the mixed coefficient. Since $\sum_L\|\operatorname{ev}_L\|<\infty$ and $\int_{\mathcal D}\|o(z)\|\,dz<\infty$, the sum over slopes of the absolute integrals on the domain is finite. The rational translates of $\mathcal D$ tile $\mathcal P$, so $P\in L^1$ and $\sum_L\operatorname{ev}_L(g)=e^{\sum_v a_v}|D_E|^{1/4}\int_{\mathcal P}P$. [Lean source · Slopes and the remaining line](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=75#L71) · [Lemma · Integral for the opposite zero term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l221-spacesplittingsymm_homsource_zeroterm_eq_integral) · [Lean source · The shifted product of finite and archimedean factors](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=101#L81) · [Lean source · Absolute summability and unfolding](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=111#L105) · [Lean source · Exhaustion by slopes and the remaining line](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=150#L143)

**Evaluating the archimedean factors.** The inner complex Gaussian integral is $\pi/(1+2\pi it)$. Thus $G_v\in L^1$, with positive integral of its absolute value. Since $P\in L^1$, Tonelli's theorem applied to the absolute value yields $F\in L^1$, so the factors can be integrated separately. Apply the Fourier inversion formula above with $k=N-1$ and $x=a_v$ to obtain

$$
\int_{\mathbb R}G_v(t)\,dt
=\pi^N\frac{a_v^{N-1}e^{-a_v}}{(N-1)!}.
$$

The product of these exponentials cancels the normalization factor $e^{\sum_v a_v}$ in $g$. Substitute into the class-sum identity to get the result. [Proof · Fourier inversion of the Laplace kernel](#l26-integral_fourierchar_mul_inv_pow) · [Lean source · Separating the integrals and simplifying the normalization](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=142#L138)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=161#L41)
