# Iwasawa coordinates and quotient integration

Let $G,M$ be locally compact unimodular Polish groups with their Borel measurable structures. Suppose $G=N\,i(M)\,K$, where $N$ is a closed subgroup, $K$ a compact subgroup, and $i:M\to G$ a continuous group homomorphism. Write $\mu,\nu,\lambda,\kappa$ for Haar measure on $G,M,N,K$ respectively. Assume conjugation by $i(m)$ pushes $\lambda$ forward to its multiple by the finite positive scalar $w(m)>0$. The measure $\lambda$ has full support on the closed subgroup $N$. Comparing supports in the measure identity shows that $i(m)$ normalizes $N$.

### L24 lintegral_iwasawa

Assume $G,M,N$ are unimodular. For every nonnegative measurable $f$ the identity holds with a constant $d\in[0,\infty]$ independent of $f$

$$
\int_K\int_M\int_N f(i(m)n k)\,d\lambda(n)\,d\nu(m)\,d\kappa(k)
=d\int_G f(x)\,d\mu(x).
$$

Define the auxiliary integral by

$$
J_f(y)=\int_{K\times M\times N}
 f(i(m)n y k^{-1})\,d(\kappa\times\nu\times\lambda).
$$

Write $y=n_y i(m_y)k_y$. In $J_f(y)$, first use right Haar translations in $N,K$ to absorb $n_y,k_y$. In the remaining integral conjugate the variable in $N$ by $i(m_y)$. The pushforward identity multiplies the original integral by $w(m_y)$, and in the integrand $i(m_y)$ moves to the right of $i(m)$. A final right Haar translation in $M$ absorbs $m_y$ and gives $w(m_y)J_f(y)=J_f(1)$. This is an identity of nonnegative integrals and allows infinite values. [Lean source · Removing the Iwasawa components of $y$ and obtaining the conjugation weight](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=32#L24)

Choose a nonnegative measurable $\beta$ normalized by $\int_G\beta\,d\mu=1$. Construct a measurable weight $g$ with $g(y)J_f(y)=\beta(y)J_f(1)$ for all $y,f$. If all $J_f$ are independent of $y$, take $g=\beta$. Otherwise choose $f_0$ and a point at which the two values differ. Since the conjugation weight is positive and finite, $J_{f_0}(1)$ and every $J_{f_0}(y)$ must be positive and finite. Set $g(y)=\beta(y)J_{f_0}(1)/J_{f_0}(y)$. The ratio is the required weight, and measurability of $J_{f_0}$ makes the construction independent of any measurable choice of components. [Lean source · Measurable weight from a ratio of integrals](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=36#L33)

Integrate $g(y)J_f(y)$ over $y$. Tonelli's theorem and the translation change of variable $x=i(m)n y k^{-1}$ give

$$
J_f(1)=\int_G f(x)D(x)\,d\mu(x),\qquad
D(x)=\int g(n^{-1}i(m)^{-1}x k)\,d(\kappa\times\nu\times\lambda).
$$

Write $x=n_xi(m_x)k_x$. First absorb $k_x$ by left translation in $K$. For fixed $m$, the element $i(m)^{-1}n_xi(m)$ belongs to $N$ and can be absorbed by left translation of $n$. The remaining middle parameter is $m^{-1}m_x$. The Haar translation $m\mapsto m_x^{-1}m$ therefore gives $D(x)=D(1)$. Thus the right-hand side is a fixed multiple of $\int_G f$. Haar measure on the compact group is invariant under inversion, so $J_f(1)$ is the nonnegative integral in the required order. [Lean source · Exchanging the nonnegative integrals and proving constancy of the density](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=48#L37)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=48#L24)

### L53 integral_orbitMeasure_iwasawa

Let $\Gamma\subseteq G$ be a discrete subgroup with $S=\Gamma\cap N$ cocompact in $N$, and let $w$ be continuous. Take a countable family $\delta_d\in M$ with $\delta$ injective and $i(\delta_d)\in\Gamma$. Assume each $\gamma\in\Gamma$ can be moved into $N$ by right multiplication by some $i(\delta_d)$, and that $i(m)\in N$ implies $m=1$. Let $\alpha$ be an s-finite measure unfolding Haar measure on $M$ along this family $\delta_d$, so that

$$
\int_M u\,d\nu=\int_M\sum_d u(\delta_dm)\,d\alpha(m)
$$

for every nonnegative measurable $u$. Let $F$ be measurable, left $N$-invariant and left $\Gamma$-invariant. Assume $\Theta(m,k)=w(m)F(i(m)k)$ is integrable for $\alpha\times\kappa$. Then $F$ is integrable on $\Gamma\backslash G$ and its integral equals $\int\Theta$ times a fixed nonzero real constant. [Lean source · Quotient-integral hypotheses and conclusion](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=58#L50)

**Build the unfolding measure.** The quotient Haar measure $\bar\lambda$ on $S\backslash N$ is finite and nonzero. Finite covolume makes $N$ unimodular, so L24 applies. Let $d$ be the resulting measure factor. To unfold $d\mu$ in coordinates $n i(m)k$, weight the coordinate measure $\bar\lambda(dn)\,\alpha(dm)\,\kappa(dk)$ by the density $w(m)$.

For a nonnegative test function $f$ on $d\mu$, use L24 to express its integral as the iterated integral of $f(i(m)n k)$. First unfold $\nu$ along $\delta$, then write $i(m)n$ as $n'i(m)$ in each term. The pushforward for $n'$ contributes the weight $w(m)$. Unfold $\lambda$ on $N$ using counting measure on $S$. The resulting integrand contains

$$
w(m)\sum_{d\in D}\sum_{s\in S}f\bigl(i(\delta_d)s\,n i(m)k\bigr),
$$

where the sum runs over both $d$ and $s$. The map $(d,s)\mapsto i(\delta_d)s$ is a bijection onto $\Gamma$. Surjectivity follows by applying the coset assumption to $\gamma^{-1}$. If two pairs map to the same element, the quotient of the two Levi factors belongs to $N$. The condition $i^{-1}(N)=\{1\}$ and injectivity of $\delta$ give equality of indices. Cancel the Levi factor to see that the two $s$ are equal. [Finite covolume implies unimodularity](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l179-ismulrightinvariant_of_finite_covolume) · [Lean source · Unfolding the two measures and obtaining the count on $\Gamma$](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=82#L74)

**Transfer integrability and the integral.** For a left $\Gamma$-invariant function $F$, the unfolding lemma identifies the distribution of $F$ under the quotient of $d\mu$ with its distribution under the coordinate measure above. Since $F$ is also left $N$-invariant, $F(n i(m)k)=F(i(m)k)$. Integration over $n$ now leaves the finite nonzero factor $\bar\lambda(S\backslash N)$ times $\int\Theta$. Apply the same identity to the absolute value to obtain integrability on the weighted quotient.

The constant $d$ is nonzero because the coordinate integral of the constant function $1$ in L24 is nonzero. If $d$ is finite, divide by $d$ to get integrability on the original quotient and the factor $\bar\lambda(S\backslash N)/d$. If $d=\infty$, finiteness of the absolute integral on the weighted quotient forces $F$ to vanish almost everywhere on the original quotient, and the coordinate absolute integral to vanish as well. Both integrals are zero, so take the factor $1$. Either case gives the claimed nonzero proportionality factor. [Equality of pushforward distributions by unfolding](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l21-identdistrib_orbitmeasure_of_unfold) · [Lean source · Integrability and the measure factor](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=73#L59)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=82#L53)
