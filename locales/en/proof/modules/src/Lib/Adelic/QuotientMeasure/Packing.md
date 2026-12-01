# Orbit integrals, layer estimates, and counts of separated points

First unfold the orbit measure using the group action. Then use disjoint balls to count separated points, and use sublevel-set growth to bound integrals and sums of inverse powers. [Normalization of an orbit cutoff](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l28-iscutoff)

### L21 identDistrib_orbitMeasure_of_unfold

Let $\beta$ be the chosen orbit cutoff, so $\int_H\beta(hx)\,d\nu(h)=1$. Suppose $m,\rho$ are s-finite, $T$ is measurable, $\sigma_\ast\rho=\nu$, and $(z,l)\mapsto\sigma(l)T(z)$ pushes $m\times\rho$ forward to $\mu$. If $F$ is measurable and invariant on $H$-orbits, then every nonnegative measurable test function $\varphi$ satisfies

$$
\begin{aligned}
\int_X \varphi(F(x))\beta(x)\,d\mu(x)
&=\int\!\int \varphi(F(\sigma(l)T(z)))\beta(\sigma(l)T(z))\,d\rho(l)\,dm(z)\\
&=\int \varphi(F(T(z)))\,dm(z).
\end{aligned}
$$

The last equality uses invariance of $F$ and the normalized cutoff integral. Taking indicator test functions gives equality of the pushforward measures of the two measurable functions. [Lean source · Unfolding both pushforwards and integrating out the orbit variable](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=29#L18)

### L34 Joint measurability of the subgroup action

Restrict the jointly measurable action on $H\times X$ along the inclusion $S\times X\to H\times X$. This gives a jointly measurable action of the subgroup $S$. [Lean source · Composing the inclusion with the original action](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source#L34)

### L39 measurePreserving_smul_prod

Assume the action and inversion are measurable, $\mu,\nu$ are s-finite, $\mu$ is invariant under $H$, and $\beta$ is nonnegative and measurable. For nonnegative measurable $a$, the integral against the pushforward of $(\beta\mu)\times\nu$ by $(x,h)\mapsto hx$ is

$$
\int_H\int_X a(hx)\beta(x)\,d\mu(x)\,d\nu(h)
=\int_X a(y)\left(\int_H\beta(h^{-1}y)\,d\nu(h)\right)d\mu(y).
$$

First change variables by $y=hx$ for fixed $h$, using invariance. Then apply Tonelli. The function in parentheses is therefore the pushforward density with respect to $\mu$. [Lean source · Changing variables at each group element and applying Tonelli](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=46#L36)

### L48 IsCutoff.measurePreserving

If $\nu$ is invariant under inversion and $\beta$ is a cutoff, the preceding density becomes $\int_H\beta(hy)\,d\nu(h)=1$. Thus the orbit map pushes $(\beta\mu)\times\nu$ forward to $\mu$. [Lean source · Normalizing the density by the cutoff integral](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=50#L48)

### L55 identDistrib_orbitMeasure

Apply L21 with $T=\operatorname{id}_X$ and $\sigma=\operatorname{id}_H$, using any cutoff $\beta$ to form the input measure $\beta\mu$. The unfolding formula in L48 applies, so an orbit-invariant $F$ has the same distribution under $\beta\mu$ and the chosen orbit measure. [Lean source · Unfolding the measure weighted by any cutoff](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=57#L52)

### L59 IsCutoff.ae_lt_top

For each $x$ the cutoff condition gives $\int_H\beta(hx)\,d\nu(h)=1$, which implies $\beta(hx)<\infty$ for $\nu$-almost every $h$. The product-measure almost-everywhere theorem gives this for $(\beta\mu)\times\nu$-almost every $(x,h)$. Push forward by L48 to get $\beta(y)<\infty$ for $\mu$-almost every $y$. [Lean source · Pushing almost-everywhere finiteness forward from the orbit variable](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=60#L59)

### L62 IsCutoff.integral_orbitMeasure

A measurable $H$-invariant function $f$ has the same distribution under the orbit measure and under $\beta\mu$, hence the same integral. Since $\beta$ is finite almost everywhere, the weighted-measure integral equals $\int_X\beta(x)f(x)\,d\mu(x)$ with the weight interpreted as a finite real scalar almost everywhere. [Lean source · Equality of distributions and expansion of the weighted integral](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=65#L62)

### L75 measurePreserving_orbitMeasure

The orbit measure is $\beta\mu$ for a chosen normalized cutoff. Apply L48 to this cutoff. The map $(x,h)\mapsto hx$ pushes $\operatorname{orbitMeasure}(\nu,\mu)\times\nu$ forward to $\mu$. [Lean source · Applying the pushforward formula to the chosen cutoff](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=77#L70)

### L82 dense_of_ae_orbitMeasure

Let $P$ be preserved by the action and hold almost everywhere in the orbit measure. For almost every orbit starting point $x$, every $hx$ satisfies $P$, hence belongs to the closure of the set of points satisfying $P$. By the pushforward in L75, the complement of this closure is $\mu$-null. A nonempty complement would be a nonempty open set and have positive measure, a contradiction. Thus the points satisfying $P$ are dense. [Lean source · Pushing the orbit property into the closure and using positivity on open sets](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=86#L79)

### L91 lintegral_orbitMeasure_lintegral

For nonnegative measurable $f$, combine the two nonnegative integrals using the product measure, then use the pushforward formula from L75

$$
\int_X^-\int_H^- f(hx)\,d\nu(h)\,d\operatorname{orbitMeasure}(\nu,\mu)(x)
=\int_X^- f\,d\mu .
$$

[Lean source · Applying the orbit pushforward to a nonnegative function](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=93#L88)

### L97 integral_rpow_neg_le_of_layers

Let $u\ge1$ be measurable, let $K\ge0$, and suppose $\nu\{u\le t\}\le K^d t^{ed}V$ for $t\ge1$, with $V<\infty$. Also assume $A>ed$ and $A\le c(A-ed)$, where $d,e$ are natural numbers. The sublevel sets at integer thresholds are a countable cover by sets of finite measure. The identity $u^{-A}=A\int_u^\infty t^{-A-1}\,dt$ and Tonelli give

$$
\begin{aligned}
\int u^{-A}\,d\nu
&=A\int_1^\infty t^{-A-1}\nu\{u\le t\}\,dt\\
&\le A K^dV\int_1^\infty t^{ed-A-1}\,dt
=K^dV\frac{A}{A-ed}
\le K^dcV.
\end{aligned}
$$

The bound is finite, which also proves integrability. [Lean source · Integrating the inverse power through its sublevel sets](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=113#L95)

### L118 encard_le_of_separated

In a real normed space of dimension $d$, suppose the points have norm at most $R\ge0$ and points with distinct indices have distance at least $m>0$. The open balls of radius $m/2$ centered at the points are pairwise disjoint and lie in the open ball of radius $R+m/2$ about zero. For each finite subset, compare the sum of the small-ball volumes with the large-ball volume. Haar volume scales by the radius to the power $d$, so the size is at most

$$
\left(\frac{R+m/2}{m/2}\right)^d=(1+2R/m)^d.
$$

All finite subsets satisfy the same finite upper bound, so it also holds for the entire set. [Lean source · Comparing the volumes of disjoint small balls and one large ball](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=125#L115)

### L130 tsum_le_of_separated

Suppose the points $f_i$ have mutual distances at least $m$, with $\|f_i\|\le Ru_i$ and $u_i\ge1$. For $t\ge1$, the indices with $u_i\le t$ give distinct points in the ball of norm at most $Rt$. By L118 their number is at most

$$
(1+2Rt/m)^d\le \bigl((1+2R/m)t\bigr)^d .
$$

Apply L97 to counting measure with $e=1$, $V=1$, and $K=1+2R/m$. For $A>d$ and $A\le c(A-d)$ the values $u_i^{-A}$ are summable, and their sum is at most $(1+2R/m)^dc$. [Lean source · Counting the sublevel sets and applying the layer estimate](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=136#L127)

### L141 tsum_inv_pow_le_of_separated

Assume additionally that $\|f_i\|\ge m$ for each index. Set $u_i=\|f_i\|/m$ and use $R=m$ in L130. For an integer $N\ge d+2$, we may take $c=1+N/2$ since $N-d\ge2$. Thus

$$
\sum_i \|f_i\|^{-N}
\le m^{-N}3^d(1+N/2)
\le m^{-N}3^N(1+1/2)^N
\le (5/m)^N .
$$

The second inequality uses Bernoulli's inequality. Summability of the inverse powers also follows from L130. [Lean source · Normalizing the norms by $m$ and comparing powers](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=146#L138)
