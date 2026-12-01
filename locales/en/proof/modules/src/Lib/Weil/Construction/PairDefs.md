# Weil data spaces and theta kernels of dual pairs

Write $X_V$ for the adelic frame of the Hermitian space $V$. Its rational lattice in standard coordinates is $\Lambda_V=X_V^{-1}E^n$. A model vector has two evaluations. Write $c_f(x)$ for the value of its vacuum reproducing function and $\widetilde f(x)=\theta_V(\varrho(x)f)$ for its theta evaluation. Their translation formulas appear below. [Adelic bicharacter and vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean) · [Construction of rationally invariant functionals](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l253-spaceexists_isthetafunctional)

### L23 𝒮

The space $\mathcal S(V)$ is the $L^1$ reproducing space of the adelic Heisenberg vacuum $e$. Its vectors $c$ satisfy $c(x)=\int c(y)\beta(y,x)e(x-y)\,dy$. The adelic bicharacter uses only the signs of the coordinates, so the model itself depends only on those signs. The general vacuum model gives a closed and complete space. [Completeness of the vacuum model](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l162-模型完备性) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=24#L21)

### L28 realVec

Put $\kappa_v=(2\pi\Im\Phi_v(j))^{-1/2}$. To embed the real coordinates $y_{v,i}$ into the adelic vectors, use $\kappa_vy_{v,i}$ at the infinite place and zero in the finite component. Distributivity makes this map additive. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=29#L26)

### L33 realCoord

For the input $x$, take its infinite component $x_{i,v}$ at $(v,i)$ and divide by the nonzero scale $\kappa_v$ to get the real Fock coordinate. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=33#L31)

### L37 finCoord

The finite coordinate is $\alpha^{-1}x_f$, where $\alpha$ is the finite idèle from the Weil data. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=37#L35)

### L40 finVec

The embedding of finite coordinates $z$ is $(0,\alpha z)$. Multiplication by $\alpha$ restores the original scale at the finite places. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=40#L39)

### L45 realVec_realCoord_add

The scale $\kappa_v$ is nonzero. Dividing by $\kappa_v$ and then multiplying by it recovers $x_{i,v}$. The real embedding has finite component zero. Adding $(0,x_f)$ restores the finite coordinates as well, recovering $x$. [Normalization of the archimedean scale](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l239-weildataconj_scaleidele_mul) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=46#L44)

### L48 adelicSum_real_eq_realVec

The adelic orthogonal sum isomorphism multiplies the coordinates of a pair by the normalizing scale. Setting the finite coordinates to zero gives exactly the infinite and finite components of $\operatorname{realVec}(y)$. [The adelic orthogonal sum isomorphism](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l254-adelicsum) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=49#L48)

### L51 adelicHeis_beta_eq_prod

In the standard diagonal form, the entry $\varepsilon_{s,i}$ at index $i$ is $s_i$ at the infinite places and $1$ at the finite places. The parameter $(j/2)y^*\varepsilon_s x$ is thus the sum of the coordinate contributions $(j/2)\bar y_i\varepsilon_{s,i}x_i$. The additive character converts the sum into a product, giving $\beta_s(x,y)=\prod_i\beta_{s_i}(x_i,y_i)$. [Adelic bicharacters and the standard form](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean#l20-adelicheis) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=53#L51)

### L55 vacuumFn_eq_prod

The Gaussian exponent and the finite phase argument of the full vacuum both add over coordinates. The standard lattice condition holds coordinatewise, so its indicator is a product as well. The exponential and the additive character convert their sums to products, giving $e(x)=\prod_i e_i(x_i)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=57#L55)

### L61 lineTheta

On the standard Hermitian line of sign $c$, choose a normalized theta functional $\theta_c$. Define $\operatorname{lineTheta}(c,a)=\theta_c(\varrho(a)e_c)$, where $e_c$ is the vacuum of that line. [Existence of a theta functional](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l253-spaceexists_isthetafunctional) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=62#L59)

### L66 exists_isThetaFunctional_signedSpace

On the standard space of given signs choose a normalized $\theta$. Write $A(x)=\theta(\varrho(x)e)$ and $B(x)=\prod_i\theta_{s_i}(\varrho(x_i)e_i)$. The rational lattice is $E^n$. The summation formula for the normalized theta functional gives

$$
A(x)\overline{A(y)}
=\sum_{\gamma\in E^n}\left\langle\varrho(y)e,\varrho(\gamma)\varrho(x)e\right\rangle .
$$

The Heisenberg law and the reproducing formula write the summand as $\beta(\gamma,x)\beta(\gamma+x,y)e(y-\gamma-x)$. Each factor splits by coordinates. Sum first over a finite product $\prod_i F_i\subset E^n$ to get the product of the one-dimensional sums. Such products contain every prescribed finite subset, and all sums converge absolutely. Passing to the limit preserves the product formula. Applying the theta summation formula to each one-dimensional sum gives $A(x)\overline{A(y)}=B(x)\overline{B(y)}$. [Rational coefficient summation for a normalized theta functional](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l240-spaceisratinvarianthassum_modelinner) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=76#L66)

Since the quotient mean of $|A|^2$ is $1$, choose $y$ with $A(y)\ne0$. Setting $x=y$ gives $|B(y)/A(y)|=1$. The identity for arbitrary $x$ then gives $B(x)=(B(y)/A(y))A(x)$. Multiply $\theta$ by this unit-modulus scalar. Rational invariance and normalization are preserved, and the values on vacuum translates are exactly $B(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=79#L77)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=79#L66)

### L83 Space.IsThetaFunctional.comp

Let $\theta$ be normalized on $V$ and let $T$ be a continuous $\sigma$-semilinear map from the model of $V_1$ to the model of $V$. Here $\sigma$ is an isometric ring homomorphism with $\sigma^2=1$. Suppose the additive homeomorphism $\phi$ maps $\Lambda_{V_1}$ into $\Lambda_V$ and we have $T\varrho_1(x)=\varrho(\phi x)T$. The two scalar changes cancel in $\theta_1=\sigma\circ\theta\circ T$, making it linear. The intertwining identity gives its invariance under $\Lambda_{V_1}$.

Isometry gives $|\theta_1(\varrho_1(x)e_1)|^2=|\theta(\varrho(\phi x)Te_1)|^2$. The map $\phi$ induces a surjection of the compact quotients and pushes Haar probability measure to Haar probability measure. The mean on the right is therefore $\langle Te_1,Te_1\rangle$, using the normalized quotient-mean identity for $\theta$. By hypothesis this inner product is $1$, proving normalization of $\theta_1$. [Changing variables in the quotient mean along a surjection](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l70-quotmean_comp) · [Quotient mean of theta matrix coefficients](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l235-spaceisratinvariantquotmean_eq) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=89#L83)

### L92 Space.heisRep

Use the adelic bicharacter and its vacuum in the general Heisenberg action on a reproducing model. This gives the representation on $\mathcal S(V)$. [Isometric action on the reproducing model](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l82-heisenbergisvacuumheisrep) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=92#L91)

### L96 Space.ϱ

For the translation parameter $y$, the operator $\varrho(y)$ sends the reproducing-model coefficient $c_f(x)$ to $\beta(y,x)c_f(x-y)$. [Lean source · Heisenberg operator at translation parameter $y$](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=96#L94)

### L100 Space.ω

Substituting the adelic unitary group action and multiplier $\Delta$ into the Weil construction gives

$$
\omega(g)f=\Delta(g)\int c_f(y)\varrho(gy)e\,dy.
$$

The adelic multiplier has cocycle $1$, so these operators form a group representation. [Adelic multiplier and action](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l158-adelicaction) · [Construction of the Weil representation](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l68-heisenbergisvacuumweilrep) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=100#L98)

### L104 Space.dataInner

The model inner product is $\langle f,f'\rangle=\int\overline{c_f(x)}c_{f'}(x)\,dx$. It is conjugate-linear in the first argument and linear in the second. Its boundedness follows from the pointwise bound in the reproducing model. [Boundedness of the model sesquilinear form](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l120-heisenbergisvacuummodelinner) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=104#L102)

### L107 Space.vacElem

The vacuum vector is the product of the archimedean Gaussian and the finite integral-lattice indicator with its phase, viewed as an element of the reproducing space. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=107#L106)

### L111 Space.rawTheta

If an adelic unitary element $g$ carries $\Lambda_V$ into the rational lattice of the standard space, choose one such $g$ and set $\theta_{\rm raw}=\theta_s\circ\omega(g)$. Here $\theta_s$ is the normalized functional from L66 whose values on vacuum translates are the products of the line values. Otherwise choose a normalized functional on $V$ by the general existence theorem. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=113#L109)

### L117 Space.θ

Define $\theta_V$ to be $\theta_{\rm raw}\circ\varrho(0)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=117#L115)

### L121 Space.theta_eq_rawTheta

Since $\varrho(0)$ is the identity, every $f$ satisfies $\theta_{\rm raw}(\varrho(0)f)=\theta_{\rm raw}(f)$. Thus the two functionals agree. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=121#L119)

### L126 Space.isThetaFunctional_rawTheta

In the first case of L111 apply L83 with $T=\omega(g)$, $\phi(x)=gx$, and $\sigma=1$. Weil covariance gives the Heisenberg intertwining, and $g$ maps the rational lattice into the standard rational lattice. The Weil operator preserves the inner product, so $\langle Te,Te\rangle=\langle e,e\rangle=1$. In the second case the chosen functional already has the required properties. Thus $\theta_{\rm raw}$ is rationally invariant and satisfies the vacuum mean normalization. [Weil covariance](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l75-heisenbergisvacuumweilrep_heisop) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=129#L123)

### L131 Theta evaluation on the data space

View $f$ as the function $x\mapsto\widetilde f(x)=\theta_{\rm raw}(\varrho(x)f)$. If two such functions agree, their difference has self-inner product zero by the normalized theta quotient-mean identity. The difference is zero by positive definiteness. Thus the function evaluation represents the data space injectively. [Injectivity of theta evaluation](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l280-spaceisthetafunctionalinjective_apply_heisop) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=132#L131)

### L136 Space.integrated

Embed the real Fock translation $y$ using $\operatorname{realVec}$ and use the integrated Heisenberg operator. For a real model vector $v$ and datum $f$ the value is $\int c_v(y)\varrho(\operatorname{realVec}y)f\,dy$. It is bounded bilinear. [Integration of the Heisenberg representation](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l176-heisenbergrepintegrated) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=137#L134)

### L140 Space.finHeisOp

For the normalized finite coordinate $z$ use the operator $R_f(z)=\operatorname{semichar}(z)\varrho(\operatorname{finVec}z)$. Its factor is $\operatorname{semichar}(z)=\psi_0((c_0/2)z^*z)$, with $\psi_0$ incorporating $j\alpha\bar\alpha$. This phase makes the finite translations on the integral lattice satisfy the ordinary additive group law. [Multiplication of finite operators on the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l115-spacefinheisop_add) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=140#L139)

### L144 Space.projOn

For a set $S$ of finite places, let $e_{S\cup\bar S}$ be the corresponding coordinate idempotent. Average $R_f(e_{S\cup\bar S}y)$ over the standard integral lattice $K=\widehat{\mathcal O}_E^n$ with Haar probability measure. This gives $P^S$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=145#L142)

### L149 Space.projReal

In the integrated action of L136, take $v$ to be the Gaussian vacuum of the real model. This gives $P^\infty f=\int e^{-\|y\|^2/2}\varrho(\operatorname{realVec}y)f\,dy$, where the measure is the normalized measure of the real model. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=149#L147)

### L152 Space.ratMap

The rational matrix $i$ represents a linear map from $V'$ to $V$. In the adelic standard coordinates, multiply by $X_{V'}$ to recover the original coordinates, apply diagonally embedded $i$, and then multiply by $X_V^{-1}$. The resulting matrix is $X_V^{-1}i X_{V'}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=152#L151)

### L159 Space.ϱ_apply

By theta evaluation we have

$$
\widetilde{\varrho(y)f}(x)
=\theta_{\rm raw}(\varrho(x)\varrho(y)f)
=\beta(x,y)\widetilde f(x+y),
$$

where the second equality uses the Heisenberg multiplication law and linearity of the functional. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=159#L159)

### L161 Space.θ_apply

Evaluate $\widetilde f$ at $0$. By definition this gives $\theta_{\rm raw}(\varrho(0)f)=\theta_V(f)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=161#L161)

### L163 Space.add_apply

Evaluation $f\mapsto\theta_{\rm raw}(\varrho(x)f)$ is a composition of two linear maps, so $\widetilde{f+f'}(x)=\widetilde f(x)+\widetilde{f'}(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=163#L163)

### L165 Space.smul_apply

The same linear evaluation pulls out the scalar $c$, giving $\widetilde{cf}(x)=c\widetilde f(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=165#L165)

### L167 Space.zero_apply

Linear evaluation sends the zero vector to zero, so $\widetilde 0(x)=0$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=167#L167)

### L169 Space.data_ext

If $\widetilde f(x)=\widetilde{f'}(x)$ for every $x$, the two functions agree. Injectivity from L131 gives $f=f'$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=169#L169)

### L171 Joint continuity of theta evaluation

The Heisenberg action $(f,x)\mapsto\varrho(x)f$ is jointly continuous. Composing it with the continuous functional $\theta_{\rm raw}$ makes $(f,x)\mapsto\widetilde f(x)$ jointly continuous. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=171#L171)

### L175 Space.apply_vecAtPoint_add

Put $\gamma'=X_V^{-1}\gamma\in\Lambda_V$. Rational invariance removes the left operator $\varrho(\gamma')$ in $\theta_{\rm raw}(\varrho(\gamma')\varrho(x)f)$, leaving $\widetilde f(x)$. Expanding the product of the two Heisenberg operators gives

$$
\beta(\gamma',x)\widetilde f(\gamma'+x)=\widetilde f(x).
$$

This is the quasiperiodicity relation for theta evaluation. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=176#L173)

### L180 Space.continuous_ω

The adelic unitary action on vectors and its multiplier are continuous. The joint continuity theorem for Weil operators therefore makes $(g,f)\mapsto\omega(g)f$ continuous. [Joint continuity of Weil operators](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l84-heisenbergisvacuumcontinuous_weilrep) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=180#L178)

### L184 Space.ω_ϱ

An adelic unitary element $g$ preserves the Heisenberg bicharacter and the Haar measure of the model. The general Weil covariance formula gives $\omega(g)\varrho(x)f=\varrho(gx)\omega(g)f$. [Commutation of Weil operators with Heisenberg translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l75-heisenbergisvacuumweilrep_heisop) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=184#L182)

### L188 Space.dataInner_eq_quotMean

By L175 the phases from a rational translation cancel in $\overline{\widetilde f(x)}\widetilde{f'}(x)$, so the product can be averaged on the compact quotient. The theta quotient-mean theorem makes this average $\langle f,f'\rangle$ times the vacuum square mean. L126 gives mean $1$. Thus

$$
\langle f,f'\rangle
=\int_{\mathbb A_E^n/\Lambda_V}\overline{\widetilde f(x)}\,\widetilde{f'}(x)\,d\bar x.
$$

[Recovering the inner product by a quotient mean](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l235-spaceisratinvariantquotmean_eq) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=189#L186)

### L191 Space.dataInner_rho

Apply $\varrho(x)$ to both reproducing coefficients. Their common unit phase cancels in the conjugate product. The change of variables $\xi\mapsto\xi-x$ preserves Haar measure and hence the inner product. [Heisenberg translations preserve the inner product](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l144-heisenbergisvacuummodelinner_heisop) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=191#L191)

### L195 Space.dataInner_omega

The cocycle of the adelic Weil action is identically $1$. Preservation of the inner product by the Weil representation gives $\langle\omega(g)f,\omega(g)f'\rangle=\langle f,f'\rangle$. [Preservation of the inner product by the Weil representation](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l70-heisenbergisvacuummodelinner_weilrep) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=195#L193)

### L197 Space.eq_zero_of_dataInner_self

The self-inner product is $\int|c_f(x)|^2\,dx$. If it vanishes, then $c_f=0$ almost everywhere. Continuity and positivity of Haar measure on nonempty open sets make it identically zero. Hence $f=0$. [Positive definiteness of the reproducing inner product](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l156-heisenbergisvacuumeq_zero_of_modelinner_self) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=197#L197)

### L199 Space.dataInner_vacElem_vacElem

Reproduction at $0$ gives $\langle e,e\rangle=e(0)$. Both the Gaussian and the character take value $1$ there, and the zero vector belongs to the standard lattice. Thus this inner product is $1$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=200#L199)

### L203 Space.dataInner_rho_of_vacElem

The reproducing formula gives $\langle\varrho(y)e,e\rangle=e(y)$. Swap the two arguments by taking the complex conjugate. The vacuum value is real, so $\langle e,\varrho(y)e\rangle=e(y)$. [Reproducing formula for vacuum translates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l149-heisenbergisvacuummodelinner_heisop_vacelem) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=204#L202)

### L208 Space.dataInner_omega_of_vacElem

The coefficient $\langle e,\omega(g)e\rangle$ is the value of $\omega(g)e$ at zero in the reproducing model. The multiplier identity makes the product of $\overline{\Delta(g)}$ with that value equal to $1$. Hence the coefficient is $\overline{\Delta(g)}^{-1}$. [Vacuum normalization of the multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=210#L206)

### L218 Space.θ_ϱ

Since $\theta_V=\theta_{\rm raw}$, we have $\theta_V(\varrho(y)f)=\widetilde f(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=218#L216)

### L220 Space.norm_apply_le

The operator norm of the functional gives $|\widetilde f(x)|\le\|\theta_V\|\,\|\varrho(x)f\|_1$. The Heisenberg action is an $L^1$ isometry, so the right side is $\|\theta_V\|\,\|f\|_1$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=220#L220)

### L224 Space.hasSum_dataInner

Use $\theta_V$ for both functionals in the rational summation formula. The squared vacuum coefficient has mean $1$, so no additional factor occurs. For all $f,f'$, the rational-translation matrix coefficients are absolutely summable, with

$$
\sum_{\gamma\in E^n}\langle f',\varrho(X_V^{-1}\gamma)f\rangle
=\theta_V(f)\overline{\theta_V(f')}.
$$

[Fourier summation of rational matrix coefficients](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l240-spaceisratinvarianthassum_modelinner) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=225#L222)

### L227 Space.ext_of_vacElem

Fix a group element $g$. Suppose $T,T'$ agree at every $\omega(g)\varrho(y)e$. Then $T\circ\omega(g)$ and $T'\circ\omega(g)$ agree on all vacuum translates. Vacuum translates determine continuous linear operators, so the compositions are equal. Compose on the right with the inverse $\omega(g^{-1})$ to get $T=T'$. [Vacuum translates determine operators](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l208-heisenbergisvacuumhom_ext) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=229#L227)

### L238 homSigns

Let $s$ be the signs of the source and $s'$ the signs of the target. The sign of matrix coordinate $(i,j)$ is $s'_i s_j$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=238#L236)

### L241 matToVec

Regard the matrix $Y$ as the function $(i,j)\mapsto Y_{ij}$, with row index first. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=241#L240)

### L244 vecToMat

If $v$ is indexed by pairs $(i,j)$, place $v(i,j)$ in row $i$ and column $j$ of the matrix. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=244#L243)

### L247 stdForm_homSigns

The Kronecker product $\varepsilon_{s'}\otimes\varepsilon_s^{\mathsf T}$ has nonzero entries only where each index agrees with its corresponding index. Its diagonal entry at $(i,j)$ is $s'_i s_j$ at the infinite places and $1$ at the finite places. This is the adelic standard form of the Hom signs. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=248#L246)

### L257 G.onHom

The source and target unitary elements $g,h$ act on the Hom space by $Y\mapsto hYg^{-1}$. On pairs of indices this is $h\otimes (g^{-1})^{\mathsf T}$. The second factor preserves the inverse transpose of the source form, and the standard source form $\varepsilon_s$ is its own inverse. Hence the Kronecker product preserves $\varepsilon_{s'}\otimes\varepsilon_s^{\mathsf T}$. Left and right multiplication commute, and $(g_1g_2)^{-1}=g_2^{-1}g_1^{-1}$, so the resulting action is a group homomorphism. [Matrix form of the dual-pair action](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l100-gmat_onhom) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=258#L255)

### L262 G.det

Take determinants of $g^*\varepsilon_s g=\varepsilon_s$. The determinant $\det\varepsilon_s$ is a unit, so cancellation gives $\overline{\det g}\det g=1$. Multiplicativity gives a homomorphism to the norm-one idèle group. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=262#L260)

### L266 detFin

For a finite unitary element $g$, embed it into the adelic group as $(1,g)$ and take its norm-one determinant. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=266#L264)

### L272 Space.hom

Write $J_S,J_T$ for the rational Gram matrices of the source and target and $X_S,X_T$ for their frames. For the Hom space put

$$
J_{\rm Hom}=J_T\otimes(J_S^{-1})^{\mathsf T},
\qquad X_{\rm Hom}=X_T\otimes(X_S^{-1})^{\mathsf T}.
$$

The frame inverse is $X_T^{-1}\otimes X_S^{\mathsf T}$, as follows from Kronecker multiplication. The target frame satisfies $X_T^*J_TX_T=\varepsilon_{s'}$. Inverting and transposing $X_S^*J_SX_S=\varepsilon_s$ makes the dual frame for $(J_S^{-1})^{\mathsf T}$ have standard form $(\varepsilon_s^{-1})^{\mathsf T}=\varepsilon_s^{\mathsf T}$. Taking the Kronecker product of these identities gives the standard form of L247. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=274#L270)

### L278 WeilData.upsilonU1

Restrict the Weil splitting character $\upsilon$ to $U(1)(\mathbb A)$ by the inclusion of norm-one idèles. The composition is continuous and takes value $1$ at rational norm-one points. [Lean source · Restricting $\upsilon$ to the norm-one group](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=279#L276)

### L283 AutChar.spaceChar

For an automorphic character $a$ of $U(1)$ and a nonnegative integer $k$, send $t$ to $t/\bar t$, apply $a$, and multiply by $\upsilon(t)^{-k}$. This gives the Hecke character $t\mapsto a(t/\bar t)\upsilon(t)^{-k}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=283#L281)

### L287 rankTwist

Let the coordinate set have cardinality $n$. On the norm-one group multiply $a$ by the $\lfloor n/2\rfloor$ power of the restriction $\upsilon|_{U(1)}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=287#L285)

### L291 pairChar

Take determinants in the source and target groups. Apply $b^{-1}$ to the source determinant and $a$ to the target determinant, giving the product $(g,h)\mapsto a(\det h)b(\det g)^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=292#L289)

### L296 pairWeil

Pull the Weil action of the Hom space back along the homomorphism of L257 and multiply by the scalar character of L291. Scalars commute with linear operators. Both the character and the Weil action respect group multiplication, so the twist is again a representation. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=297#L294)

### L301 pairTheta

For $f\in\mathcal S(\operatorname{Hom}(S,T))$ and a dual-pair element $(g,h)$, apply the twisted Weil representation and then the theta functional of the Hom space. The resulting function

$$
\theta_{a,b}^{S,T}(f)(g,h)=\theta_{\operatorname{Hom}(S,T)}\!\left(\omega_{a,b}(g,h)f\right)
$$

is the theta kernel used in the later period integrals. [Continuity and group action of theta kernels](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l184-continuous_pairtheta) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=301#L299)
