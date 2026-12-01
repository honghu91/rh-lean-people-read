# The vacuum reproducing space and its Heisenberg representation

Let $W$ be the additive group and $\beta$ its Heisenberg bicharacter. Let $e$ be a vacuum function for Haar measure $\mu$. It satisfies $e(0)=1$, is real and even, and obeys the twisted-convolution reproducing identity. [Vacuum function axioms](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l322-heisenbergisvacuum)

### L24 Heisenberg.IsVacuum.integrable_mul_kernel

Fix $x$. The kernel $y\mapsto\beta(y,x)e(x-y)$ is continuous and has modulus at most $1$, since the character has unit modulus and the vacuum is bounded by $1$ in modulus. After multiplication by the integrable function $f(y)$ the integrand is bounded by $|f|$, so it is integrable. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=25#L23)

### L29 Heisenberg.IsVacuum.modelSubmodule

Consider the integrable functions satisfying, at every point,

$$
v(x)=\int_W v(y)\beta(y,x)e(x-y)\,d\mu(y)
$$

The zero function satisfies the identity. The preceding integrability result permits linearity in each kernel integral. Thus the condition is closed under addition and complex scalar multiplication, giving a complex vector subspace. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=31#L27)

### L35 Heisenberg.IsVacuum.Model

Use the reproducing subspace as the underlying type of the model. An element consists of an integrable function with the pointwise reproducing property. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L35)

### L37 Heisenberg group and module instances

The reproducing space is already a complex linear subspace. Its elements inherit pointwise addition, additive inverse, zero, and complex scalar multiplication. The group and module axioms follow from the pointwise laws in the function space. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L37)

### L39 Evaluation of a model vector

The underlying object of a model vector is a function. Evaluating the vector at a point is evaluation of that function at the point. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L39)

### L42 Heisenberg.IsVacuum.toL1

Send a model function to its almost-everywhere equivalence class in $L^1(W,\mu)$. Integrability makes the map well defined, and taking the class commutes with the linear operations. [Lean source · The linear map to $L^1$ from integrability](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=42#L41)

### L44 The normed additive group of the model

If two model vectors agree in $L^1$, their functions agree almost everywhere. For any fixed $x$, their reproducing integrals are then equal, so the functions agree at $x$. Thus the map into $L^1$ is injective. Pull back the norm to make the model a normed additive group. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=45#L44)

### L47 The complex normed model space

The map to $L^1$ is linear and the model norm is its pullback. The complex scalar norm axiom of $L^1$ therefore holds on the model, making it a complex normed space. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L47)

### L57 Heisenberg.IsVacuum.add_apply

The addition of model vectors comes from addition of functions, so $(v+w)(x)=v(x)+w(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L57)

### L59 Heisenberg.IsVacuum.smul_apply

Scalar multiplication is defined pointwise, so $(c v)(x)=c\,v(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L59)

### L61 Heisenberg.IsVacuum.zero_apply

Zero in the model is the zero function, with value zero at every point. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L61)

### L63 Heisenberg.IsVacuum.ext

A model element is determined by its underlying function. If two vectors have equal values at every point, their functions coincide and hence so do the vectors. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L63)

### L65 Heisenberg.IsVacuum.norm_eq

The model norm is that of the underlying $L^1$ class, so $\|v\|=\int|v(x)|\,d\mu(x)$. [Lean source · Integral expression for the $L^1$ norm](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L65)

### L70 Heisenberg.IsVacuum.norm_apply_le

Write $v(x)$ as a reproducing integral. Since the kernel has modulus at most $1$, $|v(x)|\le\int|v(y)|\,d\mu(y)=\|v\|$. This bound is uniform in $x$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=71#L69)

### L77 Heisenberg.IsVacuum.continuous

The reproducing integrand is continuous in $x$ and bounded in modulus by the same integrable function $|v(y)|$. Dominated convergence makes the reproducing integral continuous in $x$. Hence the model function is continuous. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=78#L77)

### L82 Heisenberg.IsVacuum.heisRep

Set $(\varrho(y)v)(x)=\beta(y,x)v(x-y)$. Translation invariance of Haar measure and the unit modulus of the character preserve the $L^1$ norm. In the reproducing integral of the translated function shift the integration variable to $z+y$. Bilinearity of the character makes the result $\beta(y,x)$ times the reproducing integral for $v$ at $x-y$. Thus the translated function remains in the model. Composing the actions twice uses $\beta(y,x)\beta(y',x-y)=\beta(y,y')\beta(y+y',x)$, giving the Heisenberg multiplication law.

For strong continuity in $y$, fix $a$ and $v$. At each $x$, the value $\varrho(y)v(x)$ is continuous in $y$. The integrand

$$
|\varrho(y)v(x)|-|\varrho(y)v(x)-\varrho(a)v(x)|
$$

has absolute value at most the integrable function $|\varrho(a)v(x)|$ by the reverse triangle inequality. As $y\to a$, dominated convergence gives an integral tending to $\|v\|$. The integral of the first term is always $\|v\|$, so $\|\varrho(y)v-\varrho(a)v\|\to0$. Each operator is an isometry, so the triangle inequality gives joint continuity in $(y,v)$. This establishes the Heisenberg representation on the model. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=96#L80)

### L100 Heisenberg.IsVacuum.heisOp

For a parameter $x$, take the bounded linear operator of this representation at $x$ and denote it by $\varrho(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=100#L98)

### L103 Heisenberg.IsVacuum.vacElem

The vacuum $e$ is integrable by assumption. Putting $y$ equal to zero in the twisted-convolution vacuum identity gives the reproducing identity for $e$, since $e(0)=1$. Thus $e$ itself is a model vector. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=103#L102)

### L105 Heisenberg.IsVacuum.modelEval

Evaluation at a fixed point $x$ is linear on model vectors. The bound $|v(x)|\le\|v\|$ makes the operator norm at most $1$. Thus point evaluation is a continuous linear functional. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L105)

### L110 Heisenberg.IsVacuum.kernelIntegral

Let $\sigma:\mathbb C\to\mathbb C$ be an isometric ring endomorphism and let $K(y)$ act continuously on each fixed input, with $\|K(y)x\|\le\|x\|$. For each $v,x$, the vector-valued integrand $\sigma(v(y))K(y)x$ is strongly measurable, and its norm is bounded by $|v(y)|\|x\|$. Hence the integral exists. It is $\sigma$-semilinear in $v$ and linear in $x$. Its norm is at most $\|v\|\|x\|$, giving the bounded semilinear operator-valued map. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=116#L107)

### L120 Heisenberg.IsVacuum.modelInner

In the kernel integral take $\sigma$ to be complex conjugation and $K(y)$ to be point evaluation. Point evaluation is continuous and has norm at most $1$. This yields a bounded form conjugate-linear in its first variable and linear in its second, given by

$$
\langle v,w\rangle=\int_W\overline{v(y)}\,w(y)\,d\mu(y).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=121#L118)

### L123 Heisenberg.IsVacuum.valueAt_apply

Applying the model evaluation operator to $v$ takes the value $v(x)$ of the underlying function at the chosen point. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L123)

### L125 Heisenberg.IsVacuum.vacElem_apply

The function underlying the vacuum model vector is $e$, so its value at $x$ is $e(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L125)

### L129 Heisenberg.IsVacuum.heisOp_apply

By definition of the representation, $\varrho(y)v$ has value $\beta(y,x)v(x-y)$ at $x$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L129)

### L134 Heisenberg.IsVacuum.integrable_norm_sq

The bound $|v(x)|\le\|v\|$ gives $|v(x)|^2\le\|v\||v(x)|$. The right side is integrable and the left side is measurable by continuity, so the square is integrable. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=135#L133)

### L138 Heisenberg.IsVacuum.modelInner_apply

Expanding the defining kernel integral gives $\int \overline{v(x)}w(x)\,d\mu(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=138#L137)

### L141 Heisenberg.IsVacuum.conj_modelInner

Move complex conjugation under the integral. It sends $\overline v w$ to $\overline w v$, giving $\overline{\langle v,w\rangle}=\langle w,v\rangle$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=142#L140)

### L144 Heisenberg.IsVacuum.modelInner_heisOp

Apply $\varrho(x)$ to both inputs. The character and its conjugate cancel in the product. The remaining integrand is a translate by $x$ of the original one, giving the same Haar integral. Hence the action preserves the inner product. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=145#L144)

### L149 Heisenberg.IsVacuum.modelInner_heisOp_vacElem

At $y$ the vector $\varrho(x)e$ has value $\beta(x,y)e(y-x)$. Conjugate it and use that $e$ is real and even and that $\overline{\beta(x,y)}=\beta(y,x)$. This yields $\beta(y,x)e(x-y)$, the reproducing kernel at $x$. It follows that $\langle\varrho(x)e,v\rangle=v(x)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=150#L147)

### L153 Heisenberg.IsVacuum.modelInner_self

Put $v$ in the second argument as well. Since $\overline v v=|v|^2$, the self-inner product is the integral of the squared modulus. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=153#L152)

### L156 Heisenberg.IsVacuum.eq_zero_of_modelInner_self

If the self-inner product is zero, the integral of the nonnegative function $|v|^2$ is zero. Thus $v$ is almost everywhere zero. Its $L^1$ norm vanishes, so the model vector satisfies $v=0$. [Lean source · Vanishing of the square integral gives zero $L^1$ norm](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=158#L155)

### L162 Completeness of the model

Take a sequence of model vectors $u_j$ with summable norms. The bound on point values gives an absolutely and uniformly convergent function series $v(x)=\sum_j u_j(x)$. Summability of the $L^1$ norms implies integrability of the sum and convergence of its partial sums to $v$ in $L^1$ norm. For each $x$, the uniform bound on the vacuum kernel gives summability of the norms of the kernel integrands. Integrate the series termwise and apply the reproducing identity to each $u_j$. The result is $v(x)$, so the limit lies in the model. Norm convergence of every absolutely summable series proves completeness. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=169#L162)

### L176 Heisenberg.Rep.integrated

Let $R$ be a Heisenberg representation on a Banach space $X$. For $v$ and $f$, define $v\otimes_R f=\int v(y)R(y)f\,d\mu(y)$. The kernel is a strongly continuous family of isometries, satisfying the kernel-integral hypotheses. Thus the map is bounded bilinear. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=176#L174)

### L179 Heisenberg.Rep.integrated_apply

Evaluating $v\otimes_R f$ by the kernel integral gives the vector-valued integral $\int v(y)R(y)f\,d\mu(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=179#L178)

### L182 Heisenberg.Rep.map_integrated_eq_integral

The norm of the integrand is $|v(y)|\|f\|$, so it is integrable. A continuous linear map $T$ commutes with the Bochner integral and can pass through the scalar $v(y)$. Hence $T(v\otimes_R f)=\int v(y)T(R(y)f)\,d\mu(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=183#L181)

### L185 Heisenberg.Rep.integrated_heisOp

Substitute the pointwise formula for $\varrho(x)v$ and use the change of variables $y=x+z$. The integrand becomes $v(z)\beta(x,z)R(x+z)f$, which the representation law makes equal to $v(z)R(x)R(z)f$. Moving $R(x)$ outside the integral gives $\varrho(x)v\otimes_R f=R(x)(v\otimes_R f)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=186#L185)

### L189 Heisenberg.Rep.map_integrated

If $T R(y)=R'(y)T$, move $T$ under the integral and apply equivariance to each term. The resulting integral is $v\otimes_{R'}(Tf)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=190#L188)

### L195 Heisenberg.IsVacuum.integrated_apply_eq_integral

In the formula for moving a bounded operator inside the integral, take $T$ to be evaluation at $x$. This gives $(v\otimes_R w)(x)=\int v(y)(R(y)w)(x)\,d\mu(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=196#L194)

### L198 Heisenberg.IsVacuum.integrated_vacElem

Use the model's own Heisenberg representation and take the second vector to be the vacuum $e$. Evaluating at $x$ gives the integrand $v(y)\beta(y,x)e(x-y)$. The reproducing identity makes this integral equal to $v(x)$, so $v\otimes e=v$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=199#L198)

### L203 Heisenberg.IsVacuum.map_eq_integral

Write $v$ as $v\otimes e$. Move the bounded linear operator $T$ inside this integral to get $Tv=\int v(y)T(\varrho(y)e)\,d\mu(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=204#L201)

### L208 Heisenberg.IsVacuum.hom_ext

Suppose two bounded linear maps agree on every $\varrho(y)e$. For an arbitrary model vector, the preceding integral formulas give the same integrands and equal values. Hence the operators are equal. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=209#L206)

### L213 Heisenberg.IsVacuum.integrated_eq_smul

We prove $v\otimes w=w(0)v$ in the model. Both sides are continuous bilinear maps in $v,w$. Vacuum translates determine bounded operators, so it is enough to take $v=\varrho(a)e$ and $w=\varrho(b)e$. Equivariance of the integral moves $\varrho(a)$ outside it. Evaluating the remaining $e\otimes\varrho(b)e$ at $x$ gives

$$
\int e(y)\beta(y,b)\beta(y+b,x)e(x-y-b)\,d\mu(y)
=e(b)e(x),
$$

where the equality is the twisted-convolution vacuum identity. Since $(\varrho(b)e)(0)=e(-b)=e(b)$, this gives the required factor $w(0)$. The identity extends to all model vectors by bilinearity, continuity, and determination on the vacuum translates. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=215#L211)

### L220 Heisenberg.IsVacuum.exists_lift

Suppose $K:W\to X$ is continuous and bounded, with Banach target. Define $Lv=\int v(y)K(y)\,d\mu(y)$. Since $v$ is integrable, the integral exists and is bounded in norm by $\sup\|K\|\|v\|$. Thus $L$ is a bounded linear map. If $M,N$ satisfy $M K(y)=N\varrho(y)e$, move $M$ into the integral, use this equality pointwise, and apply vacuum reconstruction. This gives $M L v=Nv$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=224#L217)

### L229 Heisenberg.IsVacuum.integral_form_eq_mul_modelInner

Suppose each $B_z$ is bounded sesquilinear and conjugate-linear in its first variable. Let $B(v,w)=\int B_z(v,w)\,d\nu(z)$, assume the integrand is integrable for every pair of vectors, and assume $B$ is invariant under simultaneous Heisenberg translation of its two arguments. Fix either argument and apply the strong integral lemma for operators on Banach spaces to the other. When fixing the second argument, first conjugate the scalar values and apply the lemma to obtain continuity of the conjugate-linear functional. Thus the integrated form is separately continuous, allowing it to commute with the vacuum integrals. By $e\otimes w=w(0)e$ we obtain

$$
w(0)B(e,e)=\int e(x) B(e,\varrho(x)w)\,d\mu(x).
$$

Invariance turns the form in the integrand into $B(\varrho(-x)e,w)$. Change variables by $x\mapsto -x$ and use that $e$ is real and even. The right side becomes $B(e\otimes e,w)=B(e,w)$. Thus $B(e,w)=B(e,e)w(0)$. Applying invariance again gives

$$
B(\varrho(y)e,w)=B(e,\varrho(-y)w)
=B(e,e)w(y)
=B(e,e)\langle\varrho(y)e,w\rangle .
$$

Vacuum translates determine continuous functionals. Consequently $B(v,w)=B(e,e)\langle v,w\rangle$ for every $v,w$. [Strong integral of a family of bounded operators](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=239#L226)
