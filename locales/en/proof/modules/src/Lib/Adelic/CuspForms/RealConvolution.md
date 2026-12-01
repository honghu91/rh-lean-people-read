# Class sums for definite unitary groups and right convolution at infinity

### L20 Right Haar invariance for the finite adelic unitary group

Take the standard definite space. Its rational subgroup has discrete image in the finite part, and a compact set covers the rational quotient, so the quotient measure is finite. Apply the finite-covolume criterion for unimodularity to the finite adelic group. Thus the given left Haar measure is also right invariant. [Mathematical proof · A compact cover for the finite part in the definite case](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l159-spaceexists_iscompact_finitepart) · [Mathematical proof · Unimodularity from finite covolume](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l179-ismulrightinvariant_of_finite_covolume) · [Lean source · Applying the unimodularity criterion to the finite part](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=21#L20)

### L23 Right Haar invariance for the full adelic unitary group

The measure on each archimedean unitary group is right invariant, so the finite product over the infinite places is right invariant. Its product with the right-invariant measure on the finite part gives right invariance on the full adelic group. [Lean source · Taking the product of right-invariant measures at the infinite places and on the finite part](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=24#L23)

### L29 Space.integral_quotMeasure_eq_classSum

Let $V$ be definite, let $F$ be continuous and left $\Gamma$-invariant, and put $f(h)=\int_{G_\infty}F(x,h)\,dx$. The open level $K\subseteq K_0$ fixes $f$ on the right. For each double coset $c\in\Gamma_f\backslash G_f/K$ choose a representative $h_c$ and put $m_c=|\Gamma_f\cap h_cKh_c^{-1}|$. We show

$$
\int_{\Gamma\backslash G}F=\frac1{[K_0:K]}\sum_c\frac{f(h_c)}{m_c}.
$$

[Lean source · The hypotheses and conclusion of the class-sum formula](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=31#L26)

Let $B_c=G_\infty\times h_cK$. It is compact because $G_\infty$ is compact in the definite case and the level subgroup is compact. For a point with finite part $h$, count the $\gamma\in\Gamma$ sending it into $B_c$. The count is zero if $h$ is outside class $c$. If one transporter exists, the set of all transporters is in bijection with the class stabilizer. Since $\Gamma$ injects into $\Gamma_f$, the count is $m_c$. Therefore $F$ is the sum over $c$ of the orbit sums $m_c^{-1}\sum_{\gamma\in\Gamma}(1_{B_c}F)(\gamma\,\cdot)$. Each $1_{B_c}F$ is integrable. Unfolding the orbit integral makes the quotient integral of the $c$th term equal to $m_c^{-1}\int_{B_c}F$. [Lemma · Cardinality of a transporter set](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter) · [Mathematical proof · The pushforward identity for unfolding an orbit integral](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [Lean source · Unfolding the quotient integral over the finite double-coset set](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=43#L32)

Integrate the infinite part on $B_c$ first to obtain $\int_{h_cK}f(h)\,dh$. Translate on the left to $K$. Right $K$-invariance makes the integrand constant with value $f(h_c)$, so the integral is $\operatorname{vol}(K)f(h_c)$. Since $\operatorname{vol}(K_0)=1$, partition $K_0$ into $[K_0:K]$ equal-volume left cosets. This gives $\operatorname{vol}(K)=[K_0:K]^{-1}$. Substituting yields the formula. [Lean source · Integrating the infinite part and substituting the volume of the level subgroup](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=49#L44)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=49#L29)

### L51 Commutativity of the one-dimensional finite adelic unitary group

Multiplication of one-by-one matrices is multiplication of finite adelic scalars. The scalar ring is commutative, so the one-dimensional finite unitary group is commutative. [Lean source · Applying commutativity in the single matrix entry](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source#L51)

### L53 measureReal_pos_of_isLevel

The level $K$ is nonempty and open, so its Haar measure is positive. It is compact and thus has finite measure. Conversion from the extended nonnegative reals to the reals preserves positivity for this measure. [Lean source · Using positivity on open sets and finiteness on compact sets](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=54#L53)

### L65 bumpProduct

Given compactly supported functions $\alpha_v$ at the infinite places, take $x\mapsto\prod_v\alpha_v(x_v^{-1})$. The finite product of continuous factors is continuous. Wherever it is nonzero, each $x_v$ lies in the inverse of the corresponding support. Their product is compact and closed, hence contains the support of the product function. [Lean source · Taking the inverses of the compact supports and forming their product](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=67#L63)

### L69 le_prod_opNorm

For each $g_v$ in positive dimension, $g_v^{-1}=Jg_v^*J$ and the signature matrix $J$ is an isometry. Hence $\|g_v^{-1}\|=\|g_v\|$, and submultiplicativity gives $1\le\|g_v\|^2$. Thus every factor has operator norm at least $1$. A product of factors at least $1$ is at least $1$ and at least each factor. [Lean source · Comparing the product with each term using the lower bounds on operator norms](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=70#L69)

### L74 IsCuspKernel

Write $\|x\|_*=\prod_v\|x_v\|_{\mathrm{op}}$. A cusp kernel of order $B$ is a continuous integrable minimal idempotent kernel. In addition, $|e(x)|\|x\|_*^{B+1}$ is integrable, $|e(x)|\|x\|_*^B$ is bounded, and there is a compactly supported continuous function $\alpha$ with $\alpha*e=e$. [Lean source · The moment, decay, and compactly supported convolution conditions for a cusp kernel](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=77#L72)

### L84 isCuspKernel_typeKernel

Assume positive rank. At each infinite place the Harish-Chandra parameter has distinct entries in $(|n|-1)/2+\mathbb Z$, with separation at least $500|n|^3+B$ between entries of opposite signs. The single-group results give minimal idempotence for $e_v$, moments of order $B+1$, pointwise decay of order $B$, and a compactly supported function for left convolution, expressed using the inverse of $x_v$. Set $e=\prod_v e_v$. Continuity, the inverse-conjugation relation, and nonvanishing at the identity hold componentwise. Separate the minimal idempotence identity into its local convolutions using the product measure. The absolute moment integral also separates into a finite product of finite integrals. Multiplying the local pointwise bounds gives the order-$B$ bound for the product. Finally form the compactly supported product function of the preceding result and separate its convolution integral to get $\alpha*e=e$. [Lemma · The idempotent kernel for one unitary group and its compactly supported left convolution](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l64-hcparamhaslargegapisidempotentkernel_dskernel "Starts at the first subsection for these definitions or lemmas") · [Lemma · Integrability with a power weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l110-hcparamhaslargegapintegrable_norm_pow_smul_dskernel) · [Lemma · Pointwise decay of the coefficient](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l52-norm_dscoeff_le_pow) · [Lean source · Assembling the local kernel properties into the product kernel](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=92#L81)

### L94 Space.formRep_apply

The form representation is induced by right translation by the finite adelic group, so its value at $g$ is the original form evaluated at $g(1,k)$. [Lean source · Expanding evaluation of the form representation](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source#L94)

### L96 Space.mem_levelSpace_formRep_iff

Two forms are equal exactly when their underlying functions agree pointwise. By the preceding evaluation formula, $y$ is fixed by every element of $J$ exactly when $y(g(1,k))=y(g)$ for every $g$ and $k\in J$. That is the condition of level $J$. [Lean source · Expanding invariance under the representation as pointwise equalities](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=97#L96)

### L103 eventually_norm_realConv_sub_le

Fix an integrable kernel $\alpha$, an open level $K$, and $\varepsilon>0$. Continuity of translation on $L^1$ gives $\|\alpha(u^{-1}\cdot)-\alpha\|_1<\varepsilon$ for $u$ sufficiently close to the identity. Restrict the finite component $a$ to $K$. Write $z=(u,a)$. For a bounded measurable function $F$ of level $K$, use left Haar change of variables and remove the finite component on the right to obtain

$$
(R(\alpha)F)(gz)-(R(\alpha)F)(g)
=\int\bigl[\alpha(u^{-1}x)-\alpha(x)\bigr]F(g(x,1))\,dx .
$$

It suffices to know $\|F(g(x,1))\|\le C$ where the bracket is nonzero, because its product with the bracket is zero elsewhere. The integral has absolute value at most $\varepsilon |C|$. The neighborhood depends only on $\alpha,K,\varepsilon$, so it works for every $F,g$ satisfying the pointwise bound. [Lean source · Using continuity of translation in $L^1$ to bound the convolution difference](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=113#L103)

### L119 integral_mul_realConv

Expand $R(\alpha)F(j(z))$. Since $j$ is measurable, the product integrand $c(z)\alpha(x)F(j(z)(x,1))$ is measurable. Its modulus is at most $\sup\|F\|\,|c(z)||\alpha(x)|$. Integrability of $c,\alpha$ and the product integration theorem give integrability of this majorant. By Fubini, interchange the integrals and take $\alpha(x)$ outside the inner integral to obtain

$$
\int c(z)(R(\alpha)F)(j(z))\,d\nu(z)
=\int\alpha(x)\left[\int c(z)F(j(z)(x,1))\,d\nu(z)\right]dx .
$$

[Lean source · Using the bounded factor to justify Fubini](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=122#L117)

### L124 realConv_realConv

Write the two convolutions as integration in $x,z$, where the argument of $F$ is $g(xaz,1)$. The integrand is bounded in modulus by the bound on $F$ times $|\alpha(x)p(z)|$. For fixed $x$, change variables by left Haar invariance using $y=xaz$, then interchange the integration order. This gives a single right convolution with kernel $y\mapsto\int\alpha(x)p((xa)^{-1}y)\,dx$. [Mathematical proof · Change of variables and Fubini for convolution](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l73-integral_conv) · [Lean source · Applying the convolution formula with $x\mapsto xa$](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=126#L124)

### L128 Space.petersson_realConv_right

In the Fubini identity for convolution, take $\nu$ to be the quotient measure, $c=\overline{F'}$, and $j$ the identity map. Boundedness of $F'$ and finiteness of the quotient measure give integrability of $c$. The inner integral is the Petersson pairing of $F'$ with $F(\cdot(x,1))$, giving the required equality. [Lean source · Applying Fubini to the Petersson integral](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=130#L128)

### L137 Space.isAutomorphic_realConv

Let $F$ be bounded, measurable, left $\Gamma$-invariant, and of open level $K$, with $\alpha$ integrable. In the convolution difference estimate from $L^1$ translation, take $C=\sup\|F\|$. As $z\to1$, the convolution at $gz$ approaches its value at $g$. Left $\Gamma$-invariance holds in the integrand. The level $K$ is preserved because the finite and archimedean groups commute. The convolution is bounded by $C\|\alpha\|_1$. It is therefore a bounded measurable automorphic function. [Lean source · Using the convolution difference estimate for continuity and checking the level $K$ and boundedness](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=142#L134)

### L148 Space.exists_form_eq_realConv

Take an integrable idempotent kernel $e$. By the previous result, $R(e)F$ is bounded and automorphic and retains the level $K$. Composition of convolutions and $e*e=e$ give $R(e)R(e)F=R(e)F$. This is a form of type $e$. The level condition is equivalent to invariance under $K$ in the form representation, so the function gives the required element of the level space. [Lean source · Using kernel idempotence and the characterization of level to construct the form](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=151#L146)
