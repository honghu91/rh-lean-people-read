# The Gaussian vacuum and real multiplier in the Fock model

Let $x\in\mathbb C^\iota$ and $\varepsilon_i\in\{1,-1\}$, with $D=\operatorname{diag}(\varepsilon_i)$. Use $|x|^2=\sum_i|x_i|^2$ for the squared Euclidean norm and $\|x\|_\infty=\max_i|x_i|$ for the maximum norm. The normalized Lebesgue measure is $\pi^{-|\iota|}$ times ordinary Lebesgue measure. The vacuum is $e(x)=\exp(-|x|^2/2)$ and the Heisenberg bicharacter is $\beta(x,y)=\exp((y^*Dx-x^*Dy)/2)$. [Definitions of the real bicharacter and the vacuum](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l24-realheis "Starts at the first subsection for these definitions or lemmas")

### L17 posProj_mul_self

Each diagonal entry of $P=\operatorname{diag}(1_{\varepsilon_i=1})$ is real and equals its square, so $P^2=P$ and $P^*=P$. The diagonal entries of $D$ are real as well, so $D^*=D$. [Lean source · Check idempotence and self-adjointness entrywise](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=18#L17)

### L21 signMatrix_eq_posProj_sub

Put $Q=I-P$. The diagonal entries of $P-Q$ are $1$ on positive coordinates and $-1$ on negative coordinates. Thus $D=P-Q$. [Lean source · Express the sign matrix as a difference of projections](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=21#L20)

### L23 principalMinor_sign_eq_det

Put $T(u)=P+Qu$. In positive and negative blocks, if $u=\begin{pmatrix}a&b\\ c&d\end{pmatrix}$, then $T(u)=\begin{pmatrix}I&0\\ c&d\end{pmatrix}$. Its block triangular determinant is $\det d$, the negative principal minor. [Lean source · Express the negative principal minor as a determinant](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=24#L23)

### L30 realMultiplier

For $u$ in the unitary group of the sign form $D$, define the real multiplier by $\Delta_0(u)=\overline{\det d}$, where $d$ is the negative-to-negative block of $u$. [Lean source · Conjugate the negative principal minor](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=30#L28)

### L32 norm_realMultiplier_le

With $k$ negative coordinates, compression bounds the Euclidean operator norm of the principal block by that of the original matrix. Its determinant then has modulus at most $\|u\|_{\rm op}^{k}$. In positive dimension, unitarity gives $|\det u|=1$, so $\|u\|_{\rm op}\ge1$. Using $k\le|\iota|$ gives $|\Delta_0(u)|\le\|u\|_{\rm op}^{|\iota|}$. In dimension zero both the minor and the zeroth power equal $1$. [Operator norm bound for a principal minor](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l114-norm_principalminor_le_pow) · [Lean source · Enlarge the exponent from the negative block to the full dimension](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=34#L32)

### L44 beta_mul_realVac

Let $\zeta(x)$ take $\bar x_i$ at positive coordinates and $x_i$ at negative coordinates. Expand the exponent of $e(x-y)$ and add the exponent of $\beta(y,x)$. The cross term is $x^*P y+y^*Qx=\zeta(y)^*\zeta(x)$. The remaining term is $-(|x|^2+|y|^2)/2$. Hence

$$
\beta(y,x)e(x-y)=e(x)e(y)\exp\!\big(\zeta(y)^*\zeta(x)\big).
$$

[Lean source · Expand the Gaussian and bicharacter cross terms](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=45#L44)

### L49 integrable_exp_mul_realVac

For $C\in\mathbb R$, let $r=\|x\|_\infty$. Since $r^2\le |x|^2$, completing the square gives

$$
Cr-\tfrac12|x|^2
\le -\tfrac14|x|^2+C^2-\tfrac14(r-2C)^2
\le C^2-\tfrac14|x|^2.
$$

Thus $\exp(Cr)|e(x)|$ is dominated by $\exp(C^2)$ times a positive-definite Gaussian, so it is integrable. [Positive-definite complex Gaussian integral](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean source · Dominate the linear exponential by a rescaled Gaussian](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=52#L47)

### L54 isVacuum_realVac

The Gaussian is continuous, integrable, real-valued, and even, with $e(0)=1$. For the twisted convolution identity, consider the integrand

$$
e(z)\beta(z,y)\beta(z+y,x)e(x-y-z).
$$

Write $a=x+y$, $b=Qx-Py$, and $c=Px-Qy$. Expanding the exponent gives $-|z|^2+z^*b+c^*z$ as a function of $z$ and the constant term $-|x-y|^2/2+(x^*Dy-y^*Dx)/2$. By Haar invariance substitute $z=w+c$. The remaining linear term is $w^*(b-c)=-w^*Da$. The new constant $c^*b=-x^*Py-y^*Qx$ cancels the cross terms in the old constant, leaving $-(|x|^2+|y|^2)/2$.

The normalized complex Gaussian integral with matrix $I$ and linear parameter $-Da$ equals $1$. The convolution integral therefore equals $e(y)e(x)$, the reproducing identity of the vacuum. [Complex Gaussian integral with a linear term](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean source · Translate the twisted convolution and integrate the identity Gaussian](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=59#L54)

### L61 norm_holCoord

A coordinate is either unchanged or complex conjugated, with the same modulus in either case. This gives $|\zeta(y)_i|=|y_i|$. Taking the maximum over coordinates gives $\|\zeta(y)\|_\infty=\|y\|_\infty$. [Lean source · Verify that the coordinate moduli are preserved](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=62#L61)

### L64 exists_norm_eval_le_exp

Write $P=\sum_\nu a_\nu X^\nu$. Let $k$ be the sum of the coordinatewise degree bounds and $C=\sum_\nu|a_\nu|$. Since $|x_i|\le r=\|x\|_\infty\le e^r$, each monomial has modulus at most $e^{|\nu|r}\le e^{kr}$. Summing the absolute values of the terms gives $|P(x)|\le C e^{kr}$. [Lean source · Apply the coordinate exponential bound to every monomial](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=68#L64)
