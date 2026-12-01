# Weighted Fock moments, density, and decay in mixed models

Let $\mu$ be normalized Lebesgue measure and $\|y\|_\infty$ the maximum norm. Write $e(y)=e^{-|y|^2/2}$ for the Gaussian vacuum and $U(y)$ for real Heisenberg translation. Put $v_P(y)=P(\zeta(y))e(y)$. [Proof · Construct the polynomial vectors](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l77-polyvector)

### L23 weightedNorm

For a nonnegative integer $N$, define the weighted moment of order $N$ by

$$
M_N(v)=\int(1+\|y\|_\infty)^N|v(y)|\,d\mu(y)\in[0,\infty].
$$

The zeroth moment is finite for every model vector. [Lean source · Define the weighted nonnegative integral](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=23#L21)

### L25 weightedNorm_zero

At $N=0$ the weight is constantly $1$, so $M_0(v)=\|v\|_{L^1}$ as an extended nonnegative real number. [Lean source · Identify the zeroth moment with the model norm](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=26#L25)

### L28 weightedNorm_smul

Since $|cv(y)|=|c|\,|v(y)|$, taking the constant nonnegative factor out of the integral gives $M_N(cv)=|c|M_N(v)$. This includes $c=0$, when both sides vanish. [Lean source · Take the scalar modulus out of the weighted integral](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=29#L28)

### L31 weightedNorm_eq

Since $1+\|y\|_\infty$ and $|v(y)|$ are finite and nonnegative, first form $(1+\|y\|_\infty)^N |v(y)|$ in the reals, then include it in $[0,\infty]$ for the nonnegative integral. [Lean source · Compute the pointwise product in the reals](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=32#L31)

### L34 weightedNorm_realHeisOp_le

The Heisenberg factor has modulus $1$, giving $|U(y)v(x)|=|v(x-y)|$. Substitute $w=x-y$. Translation invariance and $1+\|w+y\|_\infty\le(1+\|w\|_\infty)(1+\|y\|_\infty)$ give $M_N(U(y)v)\le(1+\|y\|_\infty)^N M_N(v)$. [Lean source · Translate the weight and use the triangle inequality](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=37#L34)

### L40 IsRapidDatum

Call $v$ a rapidly decaying datum if its moment $M_N(v)$ is finite for every nonnegative integer $N$. [Lean source · Define rapid decay by finiteness of all weighted moments](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=40#L39)

### L44 norm_le_weightedNorm

Suppose a continuous linear functional $\ell$ satisfies $|\ell(U(z)e)|\le S(1+\|z\|_\infty)^N$. Vacuum reconstruction gives $\ell(v)=\int v(z)\ell(U(z)e)\,d\mu(z)$. The integral triangle inequality and growth bound give $|\ell(v)|\le S M_N(v)$. [Proof · Continuous linear maps and vacuum reconstruction](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l203-heisenbergisvacuummap_eq_integral) · [Lean source · Control a vector using the growth bound on vacuum translates](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=47#L44)

### L49 weightedNorm_polyVector_ne_top

The polynomial bound gives $|P(\zeta(y))|\le C e^{k\|y\|_\infty}$, since the real Fock coordinate change preserves the maximum norm. By $1+r\le e^r$ the weighted integrand is bounded by the integrable function $C e^{(N+k)\|y\|_\infty}e(y)$. Consequently every moment of $v_P$ is finite. [Proof · Exponential growth bound for a polynomial](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l64-exists_norm_eval_le_exp) · [Lean source · Use the Gaussian to absorb the polynomial growth and weight](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=53#L49)

### L55 isRapidDatum_vacVector

The vacuum corresponds to the constant polynomial $1$. Applying L49 to $1$ gives finiteness of $M_N(e)$ for each $N$. [Lean source · Use the polynomial moment estimate for the vacuum](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=56#L55)

### L60 weightedNorm_integral_le

Let $F(t)$ take values in the Fock space and let $\nu$ be sigma-finite. If $F$ is Bochner integrable, continuity of point evaluation gives $(\int F\,d\nu)(y)=\int F(t)(y)\,d\nu(t)$. Apply the integral triangle inequality, multiply by $(1+\|y\|_\infty)^N$, and use Tonelli to exchange the nonnegative integrals. This gives

$$
M_N\!\left(\int F\,d\nu\right)\le\int M_N(F(t))\,d\nu(t).
$$

Joint almost-everywhere measurability follows from continuity of evaluation and almost-everywhere strong measurability of $F$. If $F$ is nonintegrable, the Lean integral convention gives zero, so the bound still holds. [Lean source · Interchange the weighted moment estimate and the Bochner integral](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=65#L58)

### L67 isRapidDatum_integral

Suppose $F$ is almost everywhere strongly measurable and $\int M_N(F(t))\,d\nu(t)$ is finite for every $N$. The case $N=0$ gives integrability of the norm, so $F$ is Bochner integrable. Apply L60 for every $N$ to get finiteness of all moments of the integral vector. [Lean source · First obtain Bochner integrability and then bound every moment](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=69#L67)

### L74 lintegral_weightedNorm_smul_le

If $M_{N'}(F(y))\le C(1+\|y\|_\infty)^N$, L28 gives $M_{N'}(v(y)F(y))=|v(y)|M_{N'}(F(y))$. Integrate and take $C$ outside to obtain $\int M_{N'}(v(y)F(y))\,d\mu(y)\le C M_N(v)$. [Lean source · Extract the pointwise scalar and use the moment growth bound](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=78#L71)

### L82 pow_mul_realVac_le

Suppose $s,t\ge0$ and $s\le(1+\|u\|_\infty)t$. Put $r=\|u\|_\infty$. Then

$$
s^N e^{-|u|^2/2}
\le t^N e^{Nr-r^2/2}
\le t^N e^{N^2}.
$$

The first inequality uses $1+r\le e^r$ and $r^2\le |u|^2$. The second follows by completing the square in $Nr-r^2/2$. [Lean source · Bound the power by an exponential and absorb it in the Gaussian](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=85#L80)

### L89 exists_tendsto_weightedNorm

Suppose $M_N(v)$ is finite for every $N$. In the vacuum reconstruction kernel

$$
K(y,w)=e(y)e(w)\exp(\zeta(y)^*\zeta(w))
$$

replace the exponential by the first $n$ terms of its Taylor series. Integrating with coefficient $v(y)$ gives $v_{P_n}(w)$. Explicitly, expand the $k$th power of the pairing as a sum over words $p=(p_1,\ldots,p_k)$. With $X_p=\prod_j X_{p_j}$, the corresponding $y$ integral is $\langle v_{X_p},v\rangle$, the $w$ factor is $v_{X_p}(w)$, and the coefficient is $1/k!$. This defines the sequence of polynomials. [Proof · Write the reproducing kernel as a product of Gaussians and an exponential](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l44-beta_mul_realvac) · [Lean source · Expand the truncated exponential as a finite polynomial sum](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=113#L101)

The truncated kernels converge pointwise to the original kernel. The modulus of their difference is at most

$$
2\exp\!\left(-\tfrac12\sum_i(|y_i|-|w_i|)^2\right).
$$

The exponential factor is bounded using $\sum_i|y_i||w_i|$. Fix $N$ and choose an integer $m>2|\iota|$ so that $(1+\|w\|_\infty)^{-m}$ is integrable. Write $u_i=|w_i|-|y_i|$. Then $1+\|w\|_\infty\le(1+\|u\|_\infty)(1+\|y\|_\infty)$. By L82, $(1+\|w\|_\infty)^{N+m}e^{-|u|^2/2}\le C(1+\|y\|_\infty)^{N+m}$. Thus after multiplication by $|v(y)|(1+\|w\|_\infty)^N$, the kernel difference has integrable majorant

$$
2C\,|v(y)|(1+\|y\|_\infty)^{N+m}(1+\|w\|_\infty)^{-m}.
$$

By the integral triangle inequality, $M_N(v-v_{P_n})$ is at most the double integral of the weighted kernel difference. Dominated convergence makes that integral tend to zero. The truncation $P_n$ is independent of $N$, so one sequence converges in every weighted moment. [Lean source · Dominate the kernel difference by Gaussian bounds and apply dominated convergence](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=110#L87)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=113#L89)

### L117 one_add_enorm_mulVec_le

Let $\|A\|$ denote the operator norm for the maximum norm. By $\|Ay\|_\infty\le\|A\|\|y\|_\infty$ we have $1+\|Ay\|_\infty\le(1+\|A\|)(1+\|y\|_\infty)$. [Lean source · Separate the matrix and vector factors of the weight](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=118#L117)

### L120 weightedNorm_realWeil_le

In the Weil integral the $N$th moment of the vacuum translate $U(uy)e$ is at most $(1+\|u\|)^N(1+\|y\|_\infty)^N M_N(e)$ by L34 and L117. Use L74 and L60 to bound the moment of the integrated vector, then multiply by the modulus of the Weil multiplier to get

$$
M_N(\omega_0(u)v)\le|\Delta_0(u)|(1+\|u\|)^N M_N(e)M_N(v).
$$

[Lean source · Apply the translation bound inside the Weil integral](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=124#L120)

### L133 MixedModel

The mixed model has matrices $L,I,K$ giving a linear decomposition of each vector of the large space as $La'+Iw+Kb$. For each parameter $a$, a bounded linear slice map $v\mapsto v[a]$ takes values in the smaller Fock space. The full translation on a slice must act by $U(w)v[a+a']$ times the phase $\beta_+(2a+a',b)$ from the all-positive bicharacter. The vacuum slice must be $e^{-|a|^2}e_{\rm small}$. [Lean source · Define the linear decomposition, slice covariance and vacuum normalization](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=139#L130)

### L143 MixedModel.exists_weightedNorm_slice_le

Use the linear decomposition $y=LAy+IW y+KB y$. Covariance under translation and the vacuum slice formula give

$$
(U'(y)e')[a]=\beta_+(2a+Ay,By)e^{-|a+Ay|^2}U(Wy)e.
$$

The phase has modulus one. By L34 the $N$th moment of the right-hand side is at most $e^{-|a+Ay|^2}(1+\|Wy\|_\infty)^N M_N(e)$. Also

$$
1+\|a\|_\infty\le(1+\|a+Ay\|_\infty)(1+\|Ay\|_\infty).
$$

After multiplying by $(1+\|a\|_\infty)^M$, L82 lets the Gaussian absorb the first factor to the power $M$. By L117 the remaining factors are bounded by a constant times $(1+\|y\|_\infty)^{N+M}$. The constant depends only on the fixed decomposition, the orders and the vacuum moment.

Reconstruct by $v=\int v(y)U'(y)e'\,d\mu(y)$. The slice is a continuous linear map and commutes with this integral. By L60 and L74 there is a finite constant $C$ with

$$
(1+\|a\|_\infty)^M M_N(v[a])\le C M_{N+M}(v)
$$

for all $a,v$. [Lean source · Bound translated vacuum slices and integrate to recover any model vector](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=156#L141)

### L160 MixedModel.isRapidDatum_slice

Take $M=0$ in L143. If the moment of $v$ of order $N$ is finite, the moment of the slice of order $N$ is bounded by a finite constant times that moment. This applies for every $N$, so $v[a]$ remains rapidly decaying. [Lean source · Set the slice weight to zero to preserve finiteness of all moments](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=162#L158)
