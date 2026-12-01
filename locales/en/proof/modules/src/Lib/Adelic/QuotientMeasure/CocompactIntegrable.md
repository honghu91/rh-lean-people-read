# Integration in stages, orbit unfolding, and character cancellation on quotients

For a discrete subgroup $\Gamma\subset G$, express integration on $\Gamma\backslash G$ as integration on $G$ against a cutoff whose sum on each $\Gamma$-orbit is one. For an integrand invariant under left translation by $\Gamma$, the answer is independent of the choice of cutoff. These identities transfer quotient measures, unfold orbit sums, and establish vanishing of integrals twisted by nontrivial phases. [Mathematical proof · Weil unfolding and integration modulo a discrete subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean)

[Mathematical proof · Normalization of cutoffs and the definition of quotient measure](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l46-subgroupqms)

## Pushforwards and integration in stages

### L28 exists_integral_quotMeasure_push

Let $\pi:H\to G$ be a continuous surjective homomorphism, with bi-invariant Haar measures $\nu,\mu$ on the two groups. Let the discrete subgroups $\Lambda\subset H$ and $\Gamma\subset G$ satisfy $\pi(\Lambda)\subseteq\Gamma$. Push the product of quotient measure on $\Lambda\backslash H$ and counting measure on $\Gamma$ forward by $(h,\gamma)\mapsto\gamma\pi(h)$, into $G$, using the cutoff realization of the quotient measure on representatives. Call the resulting measure $M$. For nonnegative measurable $f$, the integral of $f$ against this measure is

$$
\int_{\Lambda\backslash H}\sum_{\gamma\in\Gamma} f(\gamma\pi(h))\,dh .
$$

The sum is left $\Lambda$-invariant since $\pi(\Lambda)\subseteq\Gamma$. To right-translate the argument of $f$ by $a\in G$, choose $b\in H$ with $\pi(b)=a$. The sum then has argument $hb$. Right invariance of the quotient integral gives right invariance of $M$. The product measure is a countable sum of finite measures. Pushforward carries each finite summand to a finite measure and commutes with the sum, so $M$ is also s-finite in this sense. The proportionality theorem for right-invariant s-finite measures gives $M=d\mu$ for an extended nonnegative scalar $d$. [Mathematical proof · Right translation in quotient integrals](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l168-identdistrib_orbitmeasure_mul_right) · [Mathematical proof · Proportionality to Haar measure for right-invariant s-finite measures](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l205-exists_eq_smul_haar) · [Lean source · Combining orbit counting over $\Gamma$ and pushforward to get a right-invariant measure](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=34#L28)

For a measurable left $\Gamma$-invariant $F$, unfolding with respect to $\Gamma$ shows that $F\circ\pi$ on $\Lambda\backslash H$ has the same distribution as $F$ under the quotient measure induced by $M$. The quotient measure by $\Gamma$ is formed from the same cutoff as before, so it equals the original quotient measure on $\Gamma\backslash G$ multiplied by $d$. For Lean's total Bochner integral, multiplying the measure by an extended nonnegative scalar multiplies the integral by $d.\mathrm{toReal}$. Taking $c=d.\mathrm{toReal}$ gives $\int_{\Lambda\backslash H}F\circ\pi=c\int_{\Gamma\backslash G}F$. [Lemma · Transferring the distribution of invariant functions under measure-preserving unfolding](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l21-identdistrib_orbitmeasure_of_unfold) · [Lean source · Passing to the quotient by $\Gamma$ and integrating functions with equal distributions](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=36#L35)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=36#L28)

### L41 integral_quotMeasure_stages

Assume that $i:H\to G$ is injective with $i(\Lambda)=\Gamma$, and that $(z,h)\mapsto i(h)T(z)$ pushes $m\times\nu$ to $\mu$. First unfold $\nu$ along $\Lambda$, writing $h$ as $\lambda h_0$ with $h_0$ integrated against the quotient measure on $\Lambda\backslash H$. The measure-preserving multiplication is now $(z,h_0,\lambda)\mapsto i(\lambda)i(h_0)T(z)$. The bijection $\lambda\mapsto i(\lambda)$ sends counting measure on $\Lambda$ to counting measure on $\Gamma$. Unfolding the quotient by $\Gamma$ shows that the distribution of $F$ on $\Gamma\backslash G$ is the distribution of $(z,h_0)\mapsto F(i(h_0)T(z))$ under the product of the outer and inner measures. Integrability of $F$ on the quotient thus gives integrability under the product measure. Fubini gives [Proof that a bijection preserves counting measure](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l30-measurepreserving_count)

$$
\int_{\Gamma\backslash G}F
=\int_Z\left(\int_{\Lambda\backslash H}F(i(h_0)T(z))\,dh_0\right)dm(z),
$$

The function in parentheses is integrable with respect to $m$. [Lean source · Unfolding in stages and applying equality in distribution and Fubini](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=49#L38)

### L54 exists_integral_stages_eq_mul

Let $i:L\times H\to G$ be a closed embedding with bi-invariant Haar measures on $L,H$. Put $\Gamma=i(\{1\}\times\Lambda)$ and let $m$ be the orbit measure for unfolding $G$ along $i(L\times H)$. The closed subgroup acts properly on $G$ by left translation and has a normalized cutoff. Use integration in stages, unfolding over $L\times H$ and then taking the quotient of $H$ by $\Lambda$. This gives

$$
\int_{\Gamma\backslash G}F=\int A(g)\,dm(g),\qquad
A(g)=\int_L\int_{\Lambda\backslash H}F(i(l,h)g)\,dh\,dl .
$$

The function $A$ is integrable with respect to $m$. It is invariant under replacing $g$ by its left translate by $i(k)$. This uses right invariance of Haar measure on $L$ and of the quotient integral on $H$ under right translation. [Lean source · Taking the orbit measure for the closed product subgroup and unfolding in stages](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=72#L54)

Suppose each $g$ admits $k$ with $A(i(k)g)=\rho(g)c$. Invariance gives $A(g)=\rho(g)c$. If $c=0$, the assertion is immediate. If $c\ne0$, then $\rho=A/c$ is integrable with respect to $m$. The function $\rho$ is invariant on each $i(L\times H)$-orbit. The integral $\int\rho\,dm$ is nonzero. Indeed, if it were zero, nonnegativity $\operatorname{Re}\rho\ge0$ would give $\operatorname{Re}\rho=0$ almost everywhere for $m$. This condition is stable on orbits, so the unfolding formula and positivity of Haar measure on open sets imply that it holds on a dense subset of $G$. This contradicts the assumption that $\operatorname{Re}\rho$ is nonzero on a whole neighborhood of a point. Thus choose $R$ to be $\int\rho\,dm$ when that integral is nonzero and $R=1$ otherwise. This choice is independent of the functions and constants satisfying the hypotheses, and $\int_{\Gamma\backslash G}F=Rc$ for each such $F,c$. [Lemma · An orbit-invariant almost-everywhere property holds on a dense subset of the group](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l82-dense_of_ae_orbitmeasure) · [Lean source · Ruling out a zero factor using nonnegativity of the real part and density](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=76#L73)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=76#L54)

## Unfolding over blocks and orbits

### L91 hasSum_integral_of_lintegral

Let the countable family $k_y$ consist of almost everywhere strongly measurable functions with $\int\sum_y|k_y|\,d\nu<\infty$. Tonelli gives $\sum_y\int|k_y|<\infty$. Each $k_y$ is therefore integrable and their integrals form an absolutely summable family. Integrating the absolutely integrable series termwise gives $\sum_y\int k_y=\int\sum_yk_y$, with the right-hand side as the sum of the integrals. [Lean source · Using Tonelli to get absolute summability and interchange the sum and the integral](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=95#L89)

### L106 integral_tsum_block

Identify the discrete group $\Lambda$ with $\Gamma$ via the injection $i$, and let it act on the countable set $Y$. Take a block $C$ such that for $y\in C$, we have $\lambda y\in C$ exactly when $i(\lambda)\in S$, with $S\subseteq\Gamma$ a subgroup. Let $D$ be the union of all translates of $C$, and assume $k_{\lambda y}(i(\lambda)x)=k_y(x)$. Choose left coset representatives $\mathcal R$ for $\Gamma/S$ and act on $Y$ through $i$. Each $y\in D$ has a unique expression $\gamma y_0$ with $\gamma\in\mathcal R$ and $y_0\in C$. Indeed, the quotient of the two representatives in any two expressions sends a point of $C$ back to $C$, so it lies in $S$. The representatives must agree, after which the points of the block agree as well. [Lean source · Using the block condition to identify the relevant group elements as a coset](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=122#L109)

Choose a counting cutoff $\beta_\Gamma$ for $\Gamma$, and put $\beta_S(x)=\sum_{\gamma\in\mathcal R}\beta_\Gamma(\gamma x)$. Its sum along $S$ is one because $\gamma s$ ranges once over $\Gamma$. Take a nonnegative measurable scalar test function $f$ and expand the sum on the left by the unique expression above. Equivariance gives $f(k_{\gamma y_0}(x))=f(k_{y_0}(\gamma^{-1}x))$. With $x=\gamma x'$ and left invariance of Haar measure, we obtain

$$
\int_G\beta_\Gamma(x)\sum_{y\in D} f(k_y(x))\,d\mu(x)
=\int_G\beta_S(x')\sum_{y_0\in C} f(k_{y_0}(x'))\,d\mu(x').
$$

The sums are invariant under left translation by $\Gamma$ and $S$, respectively. The equality therefore identifies the distributions of the kernel values on the two quotient spaces with counting measure on their index sets. Taking $f=|\cdot|$ shows that either side having finite absolute integral implies the same for the other. Integrating the kernel itself permits the exchange of sum and integral, giving $\int_{\Gamma\backslash G}\sum_D k_y=\int_{S\backslash G}\sum_C k_y$ and the corresponding identity with the left side integrated termwise. [Lemma · Independence of quotient integration from the cutoff](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l55-identdistrib_orbitmeasure) · [Lean source · Using the kernel distributions for absolute integrability and termwise integration](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=126#L111)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=126#L106)

### L132 integral_tsum_orbit

Take $C=\{y\}$, let $D$ be the orbit of $y$, and let $S$ be the image of its stabilizer in $\Gamma$. Equivariance makes $k_y$ left $S$-invariant, and the block condition is the definition of the stabilizer. If the absolute integral summed over all $Y$ is finite, it is still finite upon restriction to $D$. If $k_y$ is integrable on the quotient by $S$, the absolute-integrability hypothesis holds on the singleton side. In both cases the preceding block formula makes the quotient integral of the orbit sum under $\Gamma$ equal to the quotient integral of $k_y$ under $S$. The orbit sum can also be integrated termwise. [Lean source · Taking a singleton block and identifying its stabilizer](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=136#L128)

## Vanishing and compactness for quotient integrals

### L148 integral_quotMeasure_eq_zero_of_mean

Let $\Gamma\subset H\subset G$ with $H$ closed and $\Gamma$ discrete. Suppose $F$ is continuous and left $\Gamma$-invariant. Let $\kappa$ be a probability measure and at each $x$ let $j(x,b)\in H$ be a measurable family of right translates. Assume they push Haar measure on $H$ to its finite nonnegative multiple by $d$ and that

$$
\int F(s j(x,b)x)\,d\kappa(b)=a F(sx)
$$

holds for every $s\in H,x\in G$ with $a\ne d$. Suppose $\int_{\Gamma\backslash G}F\ne0$. Then $F$ is integrable under the quotient measure. First unfold using a cutoff for the closed subgroup $H$, then use the counting cutoff for $\Gamma$ in $H$. The first cutoff is normalized with respect to the inverse Haar measure so multiplication pushes the product of the cutoff measure and left Haar measure to Haar measure on $G$. By integration in stages there is an $x$ with

$$
M_x=\int_{\Gamma\backslash H}F(sx)\,ds\ne0.
$$

[Lemma · The cutoff product measure for a left group action](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l39-measurepreserving_smul_prod) · [Lean source · Unfolding in stages to choose a nonzero inner integral](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=158#L148)

Fix this $x$. Right translation commutes with the left $\Gamma$-action, so the factor $d$ for Haar measure on $H$ also scales the quotient integral of left-invariant functions. For each $b$, the quotient absolute integral of $F(s j(x,b)x)$ is $d$ times the finite original absolute integral. Since $\kappa$ is a probability measure, the product absolute integral is finite, and Fubini applies. Integrating first in $s$, then in $b$, gives $dM_x$. Reversing the order and applying the mean identity gives $aM_x$. Since $M_x\ne0$, this forces $a=d$, a contradiction. Thus the original quotient integral is zero. [Mathematical proof · Transferring quotient distributions under measure preservation or scaling](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l153-identdistrib_orbitmeasure_comp) · [Lean source · Establishing absolute integrability and comparing the two factors by Fubini](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=165#L159)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=165#L148)

### L169 integral_quotMeasure_eq_zero_of_twist

Suppose that $F(uy)=cF(y)$ for every $y$, with $|c|=1$ and $c\ne1$. Define

$$
\psi(s,y)=\operatorname{dist}\bigl(F(suy),cF(sy)\bigr).
$$

Let $H$ be the stabilizer of $\psi$ under left multiplication in the $s$ variable. Continuity makes $H$ closed. Left $\Gamma$-invariance of $F$ gives $\Gamma\subseteq H$. Also $\psi(us,y)=|c|\psi(s,y)=\psi(s,y)$, so $u\in H$. For every $s\in H$, we have $\psi(s,y)=\psi(1,y)=0$, giving $F(suy)=cF(sy)$. Use the point mass at $u$ for probability averaging in $H$. Right multiplication by $u$ scales Haar measure by a nonnegative real $d$. Since $c$ is on the unit circle and differs from one, $c\ne d$. Apply the preceding result with $a=c$ to obtain $\int_{\Gamma\backslash G}F=0$. [Lean source · Building a closed stabilizer of the distance function and using the phase as the averaging eigenvalue](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=177#L167)

### L181 integrable_of_cocompact

If $\Gamma$ is cocompact, take a compact set $K$ meeting every left $\Gamma$-orbit. A continuous function $F$ is bounded on $K$ and constant on each orbit, so is bounded everywhere. It is measurable by continuity and therefore integrable against any finite measure. [Lean source · Extending the bound from the compact set along the orbits](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=184#L181)

### L186 cocompact_prod

If the compact sets $K,L$ meet every left orbit of $\Gamma$ and $\Delta$ respectively, the compact product $K\times L$ meets every orbit of $\Gamma\times\Delta$. Thus the product of the two cocompact subgroups is cocompact. [Lean source · Taking the product of two compact sets of orbit representatives](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=187#L186)
