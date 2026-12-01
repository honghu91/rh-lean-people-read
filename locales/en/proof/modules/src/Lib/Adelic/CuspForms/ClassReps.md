# Integral representatives and Weyl norms for the standard signature unitary group

Let $E$ be a number field with a CM type, $G_f$ the finite adelic points of the standard signature unitary group, and $\Gamma$ the image of its rational points in $G_f$. Fix a weight $(\kappa,e)$ with weight representation $\rho$ of the rational points. Let $K_0$ be the subgroup of matrices integral and invertible over the integers at every finite place. Let $K_p$ impose this condition only above $p$. Write $\iota:\mathbb C\to\mathbb C_p$ for the chosen embedding and $M_p(g)$ for the $p$-adic weight matrix induced by the corresponding local components. Put $N_g(\xi)=\|M_p(g^{-1})\iota(\xi)\|_\infty$. [Definitions of the Weyl valuation norm and $K_p$](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l81-weylgauge)

### L15 adeleExtension_mem_intGL

Let $\sigma:E\to\mathbb C_p$ be an embedding. Its induced finite place $w$ lies over $p$, and its continuous extension to $E_w$ preserves comparison of the valuation with $1$. If $k\in K_p$, the matrix $k_w$ and its inverse both have entries in $\mathcal O_w$. The extensions of these matrices still have entries in the valuation ring of $\mathbb C_p$ and are inverse to one another. This gives integral invertibility. [The place induced by an embedding and its local extension](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l53-natcast_mem_placeofemb "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=17#L15)

### L21 exists_mul_mem_integralAbove

Let $g,d\in G_f$. In the full adelic group, consider the points whose finite part $a$ satisfies $ag\in K_0$ and $d(ag)d^{-1}\in K_0$. They form an open set containing the point with finite part $g^{-1}$ and identity infinite part. By weak approximation at the finite places above $p$, this open set contains a point with finite part $\gamma_f u$ for some rational unitary element $\gamma$ and with $u_w=1$ at every $w\mid p$. Replacing $a$ by $\gamma_f$ preserves both conditions on the components at $w\mid p$. Thus $\gamma_fg$ and $d(\gamma_fg)d^{-1}$ both belong to $K_p$. [Weak approximation for the unitary group](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean#l47-spaceweak_approximation)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=25#L21)

### L29 weylGauge_embFin

On diagonally embedded rational elements, the local extensions agree with the corresponding weight embeddings. Multiplicativity of the weight representation gives

$$
M_p((\gamma_f g)^{-1})\iota(\rho(\gamma)\xi)
=M_p(g^{-1})M_p(\gamma_f^{-1})M_p(\gamma_f)\iota(\xi)
=M_p(g^{-1})\iota(\xi).
$$

Taking the maximum coordinate norm gives $N_{\gamma_fg}(\rho(\gamma)\xi)=N_g(\xi)$. [Change of coefficients in the rational weight representation](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l117-map_weightrep)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=31#L29)

### L35 weylGauge_mul

Suppose $k\in K_p$. Under each weight embedding, both $k$ and $k^{-1}$ give integral invertible matrices. By integrality of the Weyl representation, all entries of $M_p(k)$ and $M_p(k^{-1})$ have norm at most $1$. The non-Archimedean triangle inequality shows that neither operator increases the maximum coordinate norm. Since they are inverses, both preserve the norm. Together with $M_p((gk)^{-1})=M_p(k^{-1})M_p(g^{-1})$, this gives $N_{gk}(\xi)=N_g(\xi)$. [Integrality of the Weyl representation on integral matrices](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l99-weylrep_entry_mem)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=39#L35)

### L41 weylGauge_smul

The coefficient embedding sends $c\xi$ to $\iota(c)\iota(\xi)$. The weight matrix acts linearly and the maximum coordinate norm is homogeneous under scalars. Thus $N_g(c\xi)=|\iota(c)|_pN_g(\xi)$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=42#L41)

### L44 weylGauge_le_one_iff

If $k\in K_p$, right invariance gives $N_k(\xi)=N_1(\xi)$. The weight matrix at $1$ is the identity, so $N_k(\xi)\le1$ exactly when $|\iota(\xi_i)|_p\le1$ in every coordinate. [Right invariance under the subgroup integral above the chosen prime](#l35-weylgauge_mul)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=46#L44)

### L48 weylGauge_sum_le

Suppose $C\ge0$ and every summand satisfies $N_g(\xi_a)\le C$. The coefficient embedding and weight matrix send the sum to the sum of the images. The non-Archimedean triangle inequality bounds each coordinate by $C$, giving $N_g(\sum_a\xi_a)\le C$. The empty sum also satisfies the bound since $C\ge0$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=50#L48)

### L54 GaugeLe

For a translate $d$ and bound $C$, the condition on $\phi$ is that $N_{gd}(\phi(g))\le C$ for every $g\in G_f$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L54)

### L58 embValRing

Pull the valuation ring of $\mathbb C_p$ back along $\iota$ to obtain $\mathcal O_\iota=\{c\in\mathbb C:|\iota(c)|_p\le1\}$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L58)

### L62 integralFormsAt

Restrict scalars of the complex space of forms $S$ to $\mathcal O_\iota$. Take the forms satisfying $N_{gd}(\phi(g))\le1$ at every $g$. The zero form satisfies the bound. Apply the non-Archimedean triangle inequality pointwise to get closure under addition, and apply homogeneity with $|\iota(c)|_p\le1$ to get closure under scalar multiplication. Thus these forms constitute an $\mathcal O_\iota$-submodule. [Scalar homogeneity](#l41-weylgauge_smul) · [The finite-sum estimate](#l48-weylgauge_sum_le)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=64#L62)

### L66 Kf_le_localLevel

The components of $K_0$ at every finite place belong to the local integral invertible groups. Restricting this requirement to any set of places $S$ shows that $K_0$ is contained in the local level specified by that set. [The componentwise criterion for the standard level](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l57-mem_kf_iff)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L66)

### L68 weylGauge_le_one_of_integralAbove

Suppose $\phi(g')$ has every coordinate integral under $\iota$ whenever $g'\in K_p$. For any $g$, choose $\gamma$ by weak approximation such that $g'=\gamma_fg\in K_p$. The left transformation law is $\phi(g')=\rho(\gamma)\phi(g)$. Thus

$$
N_g(\phi(g))=N_{g'}(\phi(g'))\le1,
$$

The equality uses invariance under rational left translation, and the inequality is the criterion at an integral point. [Obtaining an integral representative](#l21-exists_mul_mem_integralabove) · [Invariance under rational left translation](#l29-weylgauge_embfin) · [The criterion at an integral point](#l44-weylgauge_le_one_iff)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=71#L68)

### L77 sqrt_weylNormSq_le_of_dual

Let $H$ be the positive definite Weyl Gram matrix and write $\|v\|_H=\sqrt{v^*Hv}$. Fix $\sigma\in\operatorname{Aut}(\mathbb C)$. Assume that every row $c$ satisfying $|\sigma(c\cdot w)|\le\|\sigma w\|_H$ for all $w$ also satisfies $|\sigma(c\cdot v)|\le C$. If $v=0$, take $c=0$ to see that $C\ge0$. Otherwise use surjectivity of $\sigma$ to choose $c$ with $\sigma(c)=(\sigma v)^*H/\|\sigma v\|_H$. Cauchy–Schwarz for the Gram inner product shows that this $c$ satisfies the stated bound on all vectors, with $|\sigma(c\cdot v)|=\|\sigma v\|_H$ at $w=v$. Thus $\|\sigma v\|_H\le C$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=82#L77)

### L84 sqrt_weylNormSq_sum_le

For any row vector $c$ satisfying the unit bound in the preceding lemma,

$$
\left|\sigma\!\left(c\cdot\sum_{a\in S}v_a\right)\right|
\le\sum_{a\in S}|\sigma(c\cdot v_a)|
\le\sum_{a\in S}\|\sigma v_a\|_H .
$$

Apply the dual bound to obtain $\|\sigma(\sum_{a\in S}v_a)\|_H\le\sum_{a\in S}\|\sigma v_a\|_H$. [The dual criterion](#l77-sqrt_weylnormsq_le_of_dual)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=86#L84)

### L93 StdClasses

For a subgroup $K\le G_f$, the classes of the standard unitary group at level $K$ form the double coset set $\Gamma\backslash G_f/K$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L93)

### L95 exists_reps_integralAbove

For each double coset $c$, choose a representative $g_c$ and a rational element $\gamma_c$ with $\gamma_{c,f}g_c\in K_p$. Left multiplication by an element of $\Gamma$ preserves the double coset, so $r_c=\gamma_{c,f}g_c$ satisfies both $[r_c]=c$ and $r_c\in K_p$. [Obtaining an integral representative by rational left translation](#l21-exists_mul_mem_integralabove)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=98#L95)

### L102 Typeclass instance L102

The finite-type hypothesis makes $\Gamma\backslash G_f/K$ finite, so choose a finite enumeration.

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L102)

### L107 weylGauge_deltaForm_le

Let $K$ be an open subgroup of the standard level and suppose each $\chi(k)$ for $k\in K$ has finite order. Fix $x,v$. At $g$, each nonzero summand in $\delta_x(v)$ is $\chi(k)\rho(\gamma^{-1})v$, with $k=x^{-1}\gamma_fg\in K$. Hence $g=\gamma_f^{-1}xk$. Since $K\subseteq K_0\subseteq K_p$, right invariance removes $k$ from the norm calculation at $g$. Rational left invariance and the fact that the root of unity $\iota(\chi(k))$ has norm $1$ then give $N_x(v)$ as the norm of this term at $g$. Zero terms satisfy the same upper bound. The non-Archimedean finite-sum estimate gives $N_g(\delta_x(v)(g))\le N_x(v)$. [Definition of the form supported on one class](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l99-deltaform) · [Right invariance](#l35-weylgauge_mul) · [Invariance under rational left translation](#l29-weylgauge_embfin)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=114#L107)

### L119 weylNormSq_deltaForm_le

Fix $\sigma\in\operatorname{Aut}(\mathbb C)$. Applying $\sigma$ to a term $\chi(k)\rho(\gamma^{-1})v$ gives the root of unity $\sigma(\chi(k))$ times the transformed rational-group action on the conjugated vector. The resulting action preserves the Gram pairing. Thus each nonzero term has Gram norm $\|\sigma v\|_H$. If $g$ and $x$ represent the same double coset, the rational elements $\gamma$ with $x^{-1}\gamma_fg\in K$ form a torsor for the class stabilizer, so there are $|\operatorname{Aut}(x)|$ of them. Otherwise the transporter set is empty. The triangle inequality gives $\|\sigma\delta_x(v)(g)\|_H\le|\operatorname{Aut}(x)|\|\sigma v\|_H$. Both sides are nonnegative, so squaring gives the claimed bound. [Counting the transporters](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter) · [Preservation of the Gram pairing by the conjugated weight representation](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l121-gramform_map_weightrep) · [Triangle inequality for the Gram norm](#l84-sqrt_weylnormsq_sum_le)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=126#L119)
