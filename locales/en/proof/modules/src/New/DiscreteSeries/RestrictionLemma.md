# Deep-level Poincaré periods and a lower bound for a two-coefficient integral

### L25 norm_poincare_period_sub_le

Let $F$ be a bounded automorphic function on $V$, with $|F|\le S$, invariant at the principal congruence level $K(a)$. Embed $V$ into $Z=V\oplus\langle1\rangle$ with extra basis vector $e_*$. Use the conjugate discrete-series coefficients at parameter $l$ for the archimedean test function $\varphi$, with the two translates given by $\alpha,\omega$. At the finite places use the indicator of the principal level of the larger group. Put $\psi_g(r)=\varphi(g\,\iota(r))$ with $\iota$ the smaller group embedding. We express the Poincaré series period against $F$ as $v\,\operatorname{realConv}(\psi_1,F)(x)$ plus error, where $v=\operatorname{vol}K(a)$ and the error is at most $10vLS/d$ in modulus. The scale satisfies $d\ge10$. [Lean source · Period, level, and ranks](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=40#L21)

**Integral on each archimedean orbit.** Use the large-gap coefficient decay and the operator norms of the two fixed translates at each archimedean place to obtain absolute integrability of $\psi_g$. More precisely, if $t\le\prod_w\|(g\iota(r))_w\|_{\rm op}$ for all $r$, then

$$
\int|\psi_g(r)|\,dr\le L\,t^{-A}.
$$

Here $L$ is the explicit product in the statement. Use half the decay for the uniform lower bound $t$ and bound the integral of the other half by the integrable operator-norm decay estimate. Taking $g=1,t=1$ gives the integrability needed for the main convolution. [Lean source · Uniform decay and integrable decay](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=57#L41) · [Integral of an operator-norm decay bound](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le)

**Separation of the contributing rational cosets.** Choose representatives $\gamma$ of the larger rational group modulo the smaller rational group, parametrized by $y_\gamma=\gamma e_*$. The stabilizer of $e_*$ is the embedded smaller group, so the vector determines the coset. Keep the representatives for which some smaller-group translate meets the finite principal level condition. In the lattice moved by $x$, write $f_\gamma$ for the archimedean coordinates of $y_\gamma$. The finite level condition puts differences of contributing vectors in the moved lattice multiplied by $a$. The added positive line has first minimum $1$, and the original minimum $\lambda(x)$ is truncated at $1$. Thus the direct-sum minimum is at least $\lambda(x)$. Using $|a|\ge R$ under every archimedean embedding gives

$$
\|f_\gamma-f_{\gamma'}\|\ge R\lambda(x)\ge d^2
\quad(\gamma\ne\gamma').
$$

The identity representative $o$ has coordinates only in the extra line, with $\|f_o\|\le d$. The separation inequality then gives $\|f_\gamma\|\ge d^2/2$ for the other representatives. [Lean source · Lattice separation from the finite level condition](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=91#L58)

**Unfolding and bounding the nonidentity contribution.** For each contributing $\gamma$, translate to a point satisfying the finite principal level condition before integrating. The finite indicator on the smaller group gives the same volume $v$. The archimedean product of operator norms is at least $\|f_\gamma\|/d$ because the action on the last coordinate direction produces the corresponding archimedean vector. As $|F|\le S$, the absolute integral for a nonidentity coset is at most $vLS(d/\|f_\gamma\|)^A$. The real dimension is $2f(\#n+1)$, and $A$ exceeds or equals it plus $2$. The estimate for separated points gives $\sum_{\gamma\ne o}\|f_\gamma\|^{-A}\le(10/d^2)^A$. Absolute convergence justifies unfolding the period and interchanging the sum and the integral. The error from the nonidentity terms is at most $vLS(10/d)^A\le10vLS/d$. [Lean source · Coset integrals and absolute convergence](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=113#L92) · [Power sums over separated points](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l141-tsum_inv_pow_le_of_separated)

For the identity coset the finite variables are restricted to $K(a)$. Since $F$ is invariant there, they contribute the volume factor $v$. The remaining archimedean integral is the convolution with kernel $\psi_1$ at $x$. Together with the error bound this proves the claim. [Lean source · The identity-coset convolution](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=124#L114)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=124#L25)

### L134 IsTwoFactor.laplace_method

Let the two ranks be $n,m>0$, set $N=(n+m)^2$, and take $\nu$ to be a right-invariant Borel measure finite on compact sets. Write $\theta$ for the phase-corrected product of the two coefficients, $g_L,g_R$ for the components of $j(s)$, and $G(s)=2/\|g_L\|_{\rm op}$. The large gap and purely imaginary phase give $|\theta(s)|\le G(s)^c$ for $c\le18N$. Since $j_L$ is proper and $8N>8n^2$, the integrated operator-norm decay estimate gives integrability with $c=8N$. The local matrix expansions use Frobenius norms, and the covering and integrated decay use operator norms. [Lean source · The decay and integrability hypotheses](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=153#L128) · [Integrated operator-norm decay](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le)

**Pointwise control of the real part.** Put $T=N\log\beta$, $r=10^{-13}/T$, and $d=\exp(-100T)$. If $G(s)\le\beta^{-5}$, then $|\theta|\le G^{18N}\le\beta^{-50N}G^{8N}$. Otherwise $d\le\beta^{-50N}G^{8N}$, and there are two local cases. If the squared norms of the opposite-sign parts sum to more than $r^2$, the fourth-power decay gives $|\theta|^4\le(1+r^2)^{-h}$. From $\log(1+r^2)\ge r^2/2$ and $h\ge10^{30}T^3$ we get $|\theta|\le d$. [Lean source · Controlling the negative real part by decay away from the block diagonal](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=178#L154) · [Fourth-power estimate for opposite-sign blocks](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l102-norm_dscoeff_pow_four_le)

If the sum of the squared opposite-sign norms is at most $r^2$, the common zero-weight action gives a representative preserving $\theta(s)$ and putting both matrices within $10r$ of the identity. Apply the Gaussian shape lemma on both sides. The conjugate coefficient on the right is the coefficient of parameter $-k$. The combined exponential phase is the difference of the weighted traces of the matrix logarithms, canceled by $\exp(-\phi)$. The remaining value is $(\kappa_1+\epsilon_1)(\kappa_2+\epsilon_2)$ with $0\le\kappa_i\le1$ and $|\epsilon_i|\le\kappa_i/10+d$. Expanding shows that the distance from $K=\kappa_1\kappa_2$ is at most $K/4+4d$. Hence $|\theta|\le 2\operatorname{Re}\theta+32d$. Together with the two other cases this gives

$$
4|\theta|\le8\left(\operatorname{Re}\theta+16\beta^{-50N}G^{8N}\right).
$$

[Lean source · Gaussian shapes and cancellation of phases near the identity](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=172#L160) · [The zero-weight change preserving the integrand](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l119-istwofactorexists_near_one) · [Proof of the Gaussian shape](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean#l48-dscoeff_gaussian_shape)

**Contribution of a small neighborhood.** Write $M_1=\nu\{\|g_L-I\|_{\rm op}\le1\}$. On that set $\|g_L\|_{\rm op}\le2$ and $\|g_R\|_{\rm op}\le\beta+1$. Apply the covering lemma to the direct sum of the two matrices, with radius parameter $R=\beta+1$, scale $D=200\beta^5$, and covering constant $\beta^8$. This bounds $M_1\le\beta^{16N}$ times the measure of the common small ball in which both increments have norm at most $(200\beta^5)^{-1}$. Both coefficients have modulus at least $1/2$ on it, giving $4|\theta|\ge1$. Integrating the pointwise real-part estimate yields

$$
M_1\le8\beta^{16N}\left|\int\theta\,d\nu\right|
   +128\beta^{-34N}\int G^{8N}\,d\nu .
$$

The tail integral is at most $16^{8N}M_1$. Since $\beta\ge10^{12}$ the error coefficient is below $1/2$. Move the error to the left and use $16\beta^{16N}\le\beta^{20N}$ to obtain the claimed lower bound. [Lean source · Covering by the small ball, integration, and absorption of the tail](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=192#L179) · [The covering lemma](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=192#L134)

### L200 IsSteep.exists_isTwoFactor_restriction

Let the left parameter have an even number $M$ of nonzero weights $\lambda_i\in[-3B,-B]$. Negate the right parameter and read its nonzero weights in reverse order, yielding $M+1$ positive weights $\alpha_a\in[B,3B]$. List the $\alpha_a$ followed by the $\lambda_i$ as $2M+1$ strictly decreasing integer nodes $x_y$, with pairwise differences of modulus at most $6B$. We construct a signature unitary matrix $\omega$ such that the conjugated embedding compresses the right weight to the left weight on the original space. [Lean source · The two sets of weights as interpolation nodes](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=212#L196)

Set $c_y^2=|\prod_{z\ne y}(x_y-x_z)|$, with $c_y\ge1$. Write $P_-(t)=\prod_i(t-\lambda_i)$ and $P_{+,a}(t)=\prod_{b\ne a}(t-\alpha_b)$ and define

$$
d_a=(-1)^aP_-(\alpha_a)/c_a,\qquad
R_{ya}=d_aP_{+,a}(x_y)/c_y.
$$

On the positive node rows $R_{ba}=\delta_{ba}$. At $a$ the product is $c_a^2$ with the corresponding sign, and the other positive nodes are roots of the polynomial. Apply the Lagrange leading coefficient formula to $P_{+,a}P_{+,b}$, monic of degree $2M$, to obtain

$$
\sum_y(-1)^yR_{ya}R_{yb}=d_a d_b.
$$

Remove the positive node rows and use that $M$ is even. This gives $\sum_i(-1)^i R_{M+1+i,a}R_{M+1+i,b}+d_a d_b=(-1)^a\delta_{ab}$. Thus the matrix formed by the negative node rows and the final row $(d_a)$ preserves the signature forms. Adjoin the identity on the common $X$ block and reverse the right weights to their original order to get the unitary matrix $\omega$. Reversal preserves the alternating signs because $M$ is even. Each entry is bounded by a product of at most $2M$ factors of size at most $6B$, with denominators at least $1$. This gives the operator norm bound $(n+1)^2(6B)^{2M+1}$. [Lean source · Interpolation orthogonality and the unitary matrix](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=234#L209) · [Lagrange leading coefficient identity](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l106-exists_lagrange_weights)

**Vanishing of the phase.** At the negative node row $\lambda_i$ one has

$$
(\alpha_a-\lambda_i)R_{M+1+i,a}
=-\frac{\prod_b(\lambda_i-\alpha_b)}{c_{M+1+i}}\,d_a.
$$

The right side is a fixed column times the last row. Thus $\omega$ takes the right diagonal action to the left diagonal action plus a rank-one term through the added line. Compressing to the original space removes that term. For $j(s)=(s,\omega^{-1}(s\oplus I)\omega)$, cyclic invariance of trace gives zero weighted trace difference and equal ordinary traces. The right weights are zero or in $[B,3B]$, as required. Since $\omega$ is the identity on the common $X$ block, each element of $U(X)$ acts on both blocks by the same zero-weight transformation. The right increment is $\omega^{-1}((s-I)\oplus0)\omega$ by definition. These are the required two-factor conditions. [Lean source · Compressing the diagonal action and verifying the remaining conditions](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=243#L226)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=243#L200)
