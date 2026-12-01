# Fock polynomial vectors, infinitesimal translations, and tensor products

Let $\varepsilon$ be the signature of a finite complex coordinate space, and let $e(x)=e^{-|x|^2/2}$ be the real vacuum. In a positive coordinate $\zeta(x)$ takes $\bar x_i$, and in a negative coordinate it takes $x_i$. Write $U(x)$ for the Heisenberg translation in this model, $|x|$ for the Euclidean norm, and $\|x\|_\infty$ for the maximum norm. [Reproducing identity for the Gaussian vacuum](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l54-isvacuum_realvac)

### L19 fockSpace

The space $\mathcal F_\varepsilon$ consists of integrable functions for $\mu_\iota$ with the pointwise reproduction identity $c(x)=\int c(y)\beta(y,x)e(x-y)\,d\mu_\iota(y)$. It carries the $L^1$ norm. [General vacuum reproducing model](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l29-heisenbergisvacuummodelsubmodule) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=19#L17)

### L23 realWeil

Substituting the real unitary action and the multiplier $\Delta_0(u)=\overline{\det u_{--}}$ in the general Weil construction gives

$$
\omega_0(u)c=\Delta_0(u)\int c(y)U(uy)e\,d\mu_\iota(y).
$$

The real cocycle is identically $1$, so this defines a representation of the signed unitary group. [Cocycle for the real multiplier](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean#l29-realaction) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=23#L21)

### L26 realHeisOp

In the general vacuum model, $U(x)c$ has value $(U(x)c)(z)=\beta(x,z)c(z-x)$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=26#L25)

### L29 vacVector

Regard the Gaussian $e(x)$ as the vacuum vector in $\mathcal F_\varepsilon$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=29#L28)

### L33 realInner

The inner product is $\langle c,c'\rangle_\infty=\int\overline{c(x)}c'(x)\,d\mu_\iota(x)$. It is conjugate-linear in the first variable and linear in the second. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=33#L31)

### L35 differentiableAt_superposition

Suppose $F(z,(s,x))=(F_1,F_2)$ is jointly continuous and holomorphic in the finite-dimensional complex parameter $z$ for every $(s,x)$. Suppose its value at $z=a$ is $(F_1,F_2)=(\zeta(x),-|x|^2/2)$. Under real scaling of $(s,x)$ its components are homogeneous of degrees one and two, respectively. Consider the following superposition integral.

$$
z\longmapsto\int P(F_1(z,(1,x)))\,e^{F_2(z,(1,x))}\,U(x)e\,d\mu_\iota(x)
$$

We differentiate at $a$. Choose a polynomial bound $|P(w)|\le C e^{k\|w\|_\infty}$. On the closed unit ball of $(s,x)$, consider the expression

$$
k|s|\big(\|F_1(z,(s,x))\|_\infty-\|x\|_\infty\big)
+\Re\big(F_2(z,(s,x))-F_2(a,(s,x))\big)
$$

At $z=a$ it is identically zero. Joint continuity and compactness give a single neighborhood of $a$ on which it is at most $1/4$ throughout the closed unit ball.

For general $x$, set $R=\max(1,\|x\|_\infty)$ and use $(s,w)=(1,x)/R$ on the closed unit ball. Homogeneity lets us multiply the bound back by $R^2$, giving

$$
k\|F_1(z,(1,x))\|_\infty+\Re F_2(z,(1,x))
\le k\|x\|_\infty-\tfrac12|x|^2+\tfrac14R^2
\le k\|x\|_\infty-\tfrac14|x|^2+\tfrac14.
$$

Since $\|U(x)e\|_1=\|e\|_1$, a constant times $\exp(k\|x\|_\infty-|x|^2/4)$ is an integrable majorant uniform in the parameter. The integrand is a complex differentiable vector-valued function of $z$, so the theorem on differentiating holomorphic integrals applies. [Gaussian domination of a linear exponent](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l49-integrable_exp_mul_realvac) · [Differentiation of a dominated holomorphic integral](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l95-eventually_differentiableat_integral) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=49#L35)

### L54 exists_hasDerivAt_realHeisOp

Assume $v_P(x)=P(\zeta(x))e(x)$ belongs to the Fock space. For fixed $v$ and real parameter $t$, the Gaussian translation identity gives

$$
(U(tv)v_P)(x)=P(\zeta(x)-t\zeta(v))\,
\exp\!\left(-|x|^2/2+t\,\zeta(v)^*\zeta(x)-t^2|v|^2/2\right).
$$

Take the parameter components on the right to be $\zeta(x)-ts\zeta(v)$ and $-|x|^2/2+ts\zeta(v)^*\zeta(x)-(ts)^2|v|^2/2$. They are holomorphic in complex $t$, homogeneous of degrees one and two under real scaling of $(s,x)$, and satisfy the initial condition of L35 at $t=0$. Set $s=1$ and use them in the vacuum translation integral of L35. For real $t$, the coefficient is the reproducing function of $U(tv)v_P$, so this integral gives back that vector. By L35, restricting the holomorphic parameter to the real axis gives a Fock-space derivative of $t\mapsto U(tv)v_P$ at $0$. [Reconstructing a vector by the vacuum translation integral](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l198-heisenbergisvacuumintegrated_vacelem) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=64#L51)

Continuous point evaluation commutes with the derivative, so differentiate the displayed formula at each point. The polynomial factor contributes $-\sum_i\zeta(v)_i(\partial_iP)(\zeta(x))$. The exponential derivative contributes $\sum_i\overline{\zeta(v)_i}\zeta(x)_i$ times the original function. The coefficient function of the derivative is thus $v_Q$, with

$$
Q=\sum_i\left(\overline{\zeta(v)_i}X_i-\zeta(v)_i\partial_i\right)P.
$$

Therefore $v_Q$ belongs to the model and is the required derivative. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=73#L65)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=73#L54)

### L77 polyVector

To define $P\mapsto v_P$, first show that every $v_P$ belongs to the model. Constants give multiples of the vacuum, and the model is closed under addition. Suppose $v_P$ already belongs. In the $j$th coordinate choose $v$ so that $\zeta(v)$ is the standard basis vector $e_j$ and then $i e_j$. L54 gives model vectors for $(X_j-\partial_j)P$ and $-i(X_j+\partial_j)P$. Multiply them by $1/2$ and $i/2$, respectively, and add to obtain the vector for $X_jP$. Repeated variable multiplication gives every monomial and linearity gives all polynomials.

Pointwise evaluation and multiplication by the fixed vacuum are linear. Restrict the codomain to the model subspace to obtain the complex-linear map $\operatorname{polyVector}(P)=v_P$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=85#L75)

### L88 Coercion from polynomials to Fock vectors

A polynomial $P$ is viewed as a Fock vector through the linear map $P\mapsto v_P$ of L77. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=88#L87)

### L90 polyVector_apply

Evaluating the underlying function of L77 at $x$ gives $v_P(x)=P(\zeta(x))e(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=91#L90)

### L94 polyVector_one

Take the constant $P=1$. Its value at each $\zeta(x)$ is $1$, so $v_1(x)=e(x)$. Pointwise equality proves $v_1=e$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=94#L93)

### L96 hasDerivAt_realHeisOp

By L77, $v_P$ belongs to the model for each polynomial $P$. Apply L54 with that membership to get that the translation path $t\mapsto U(tv)v_P$ for every $P$ has derivative $v_{\operatorname{heisDeriv}(v)P}$ at $0$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=97#L96)

### L101 polyVector_injective

If $v_P=v_Q$, cancel the nonzero Gaussian pointwise to get $P(\zeta(x))=Q(\zeta(x))$. The map $\zeta$ is a bijection because each coordinate is either conjugated or fixed. Thus the polynomials agree as functions on $\mathbb C^\iota$. Evaluation on an infinite field determines a polynomial uniquely, giving $P=Q$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=102#L101)

### L119 Heisenberg.IsVacuum.measurePreserving_equiv

Let $\phi:W'\to W$ be a topological additive group isomorphism with $e\circ\phi=e'$. Pushing $\mu'$ along $\phi$ gives Haar measure on $W$, with $\int|e|^2\,d(\phi_*\mu')=\int|e'|^2\,d\mu'=1$. The squared norm of the same vacuum also integrates to $1$ for $\mu$. Uniqueness up to a constant of Haar measure yields $\phi_*\mu'=\mu$. [Comparing Haar measures by a normalizing integral](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l113-addhaar_eq_of_integral_eq_one) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=121#L117)

### L126 Heisenberg.IsVacuum.map_integral_and_map_vacuum

The isometric complex ring homomorphism $\sigma$ is continuous, so it is the identity or complex conjugation. Both commute with integration, since conjugation is continuous and real-linear. The substitution of L119 gives

$$
\sigma\!\left(\int f\,d\mu\right)=\int\sigma(f(\phi x))\,d\mu'(x).
$$

Also $e(\phi x)=e'(x)$ is real, so $\sigma(e(\phi x))=e'(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=129#L125)

### L133 Heisenberg.IsVacuum.transport

Assume in addition $\sigma(\beta(\phi x,\phi y))=\beta'(x,y)$ and define $Tc(x)=\sigma(c(\phi x))$. Since $\phi$ is measure preserving and $\sigma$ is isometric, $Tc$ is integrable and $\|Tc\|_1=\|c\|_1$. In the reproducing equation for $c(\phi x)$ make the substitution $\phi y$ and apply $\sigma$. By L126 move $\sigma$ inside the integral. The bicharacter transforms by hypothesis and the vacuum becomes $e'(x-y)$. This is the reproducing identity for $Tc$. Hence $T$ takes values in the new model, the defining formula is $\sigma$-semilinear, and the norm identity gives continuity. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=138#L131)

### L140 Heisenberg.IsVacuum.transport_apply

Expanding the transport map gives $(Tc)(x)=\sigma(c(\phi x))$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=140#L140)

### L155 realBoxProd

Join the two coordinate sets by a sign-preserving bijection. In the orthogonal-sum construction of the vacuum model, the exterior product of $(c_1,c_2)$ has value $c_1(x_1)c_2(x_2)$ on the corresponding coordinates. This is a bounded bilinear map. [External product of reproducing models](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l73-heisenbergorthogonalsumtmul) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=155#L153)

### L157 pi_realMeasure

Group the coordinates indexed by $T\times\iota$ according to $T$. This rearrangement preserves product Lebesgue measure. The normalization $\pi^{-|T||\iota|}$ is the product of the group normalizations $\pi^{-|\iota|}$, so the normalized measure has the same product decomposition. [Regrouping coordinates in product measure](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l105-measurepreserving_curry) · [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=160#L157)

### L164 piTensor

Let $v=(v_\tau)_{\tau\in T}$ and put $c(x)=\prod_\tau v_\tau(x_\tau)$. Product measure and Tonelli give $\|c\|_1=\prod_\tau\|v_\tau\|_1$. The bicharacter and vacuum of the product split over $\tau$. By Fubini the reproducing integral for $c$ is the product of the reproducing integrals for $v_\tau$, which equals $c(x)$. Thus $c$ belongs to the product Fock space. Linearity in each $v_\tau$ and the norm formula give a continuous multilinear map. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=168#L162)

### L170 piTensor_apply

On grouped coordinates $x=(x_\tau)_\tau$, the tensor vector has value $\prod_\tau v_\tau(x_\tau)$ by definition. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=170#L170)

### L172 piTensor_polyVector

Each $v_{P_\tau}(x_\tau)$ equals $P_\tau(\zeta(x_\tau))e(x_\tau)$. Rename the variables of $P_\tau$ by $(\tau,i)$ to evaluate on the full coordinate space. The Gaussian factors multiply to the Gaussian there. Thus the tensor vector is the model vector of the product of the renamed polynomials. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=173#L172)

### L175 realInner_piTensor

The inner product integrand for two tensors is $\prod_\tau \overline{v_\tau(x_\tau)}w_\tau(x_\tau)$. Each factor is integrable because model vectors are bounded and integrable. With product measure, Fubini then evaluates the inner product as $\prod_\tau\langle v_\tau,w_\tau\rangle_\infty$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=176#L175)

### L180 blockMatrix

Send the family $(u_\tau)_\tau$ to its block diagonal matrix indexed by $T\times\iota$, with $u_\tau$ in block $\tau$. Addition, multiplication, and identity are preserved blockwise, giving a ring homomorphism. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=181#L178)

### L185 blockU

If each $u_\tau$ preserves $\varepsilon$, the block diagonal matrix preserves the same signature on each block and hence the entire signed form. Multiplicativity of L180 gives a group homomorphism from $U(\varepsilon)^T$ to the unitary group of that form. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=188#L183)

### L190 realMultiplier_blockU

The full negative principal block is block diagonal in $\tau$, with each block the negative principal block of $u_\tau$. Take the product of the block determinants and conjugate to obtain $\Delta_0(\operatorname{blockU}(u))=\prod_\tau\Delta_0(u_\tau)$. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=190#L190)

### L192 realWeil_piTensor

In the real Weil integral, $\operatorname{blockU}(u)$ acts in each block by $y_\tau\mapsto u_\tau y_\tau$. Pointwise the integrand factors into the functions $v_\tau(y_\tau)$ times the values of the translated vacua. The measure and the real multiplier also factor by block. The translated vacuum values have modulus at most $1$. Thus the product $L^1$ bound justifies Fubini and gives

$$
\omega_0(\operatorname{blockU}(u))\left(\bigotimes_\tau v_\tau\right)
=\bigotimes_\tau \omega_0(u_\tau)v_\tau.
$$

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=193#L192)

### L195 realBoxProd_polyVector

Embed the two coordinate sets by $e\circ\mathrm{inl}$ and $e\circ\mathrm{inr}$. Because the embeddings preserve the coordinate signs, they commute with the corresponding $\zeta$. Expanding the pointwise values renames the two polynomials under these two embeddings, and the Gaussian factors multiply to the full vacuum. Pointwise equality gives the desired external-product identity. [Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=197#L195)
