# Fourier inversion on compact quotients and a product fundamental domain for the adeles

Let $B_0$ be a subgroup of a topological abelian group $B$ written additively, and suppose that $B/B_0$ is compact. Write $\langle F\rangle$ for the mean of a continuous periodic function with respect to Haar probability measure on the quotient. [Haar averages and translations on a compact quotient](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean)

## Characters and Fourier coefficients

### L19 IsDualFamily

Given an additive group $I$, a family $\chi_i$ is a dual family if each member is continuous and $B_0$-periodic, each $\chi_i$ is an additive character with values in the unit circle, and $i\mapsto\chi_i$ also carries addition to pointwise multiplication. There are two separation conditions. If every $\chi_i(x)$ is one, then $x\in B_0$. If $\chi_i$ is identically one on the whole group, then $i=0$. [Lean source · Multiplicativity, periodicity, and the two separation conditions](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=25#L17)

### L29 stone_weierstrass_span

Let $M\subset C(K,\mathbb C)$ be a multiplicative submonoid containing the unit function and closed under conjugation. Its complex linear span contains the constants and is closed under multiplication and conjugation, so it is a self-adjoint subalgebra. If $M$ separates the points of the compact space $K$, then so does this algebra. The complex Stone–Weierstrass theorem makes it dense in the supremum norm. [Lean source · Generating a self-adjoint subalgebra and applying the density theorem](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=34#L27)

### L36 IsDualFamily.zero_apply

Multiplicativity in the index gives $\chi_0(x)=\chi_0(x)^2$. The absolute value is one, so cancellation gives $\chi_0(x)=1$. [Lean source · Cancelling the nonzero factor in the idempotence identity](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=37#L36)

### L39 IsDualFamily.conj_apply

From $\chi_i(x)\chi_{-i}(x)=\chi_0(x)=1$ we get $\chi_{-i}(x)=\chi_i(x)^{-1}$. Inversion on the unit circle is conjugation, so $\overline{\chi_i(x)}=\chi_{-i}(x)$. [Lean source · The negative index gives the inverse and thus the conjugate character](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=40#L39)

### L44 IsDualFamily.quotMean_eq_ite

For $i=0$, the character is identically one, with mean one. If $i\ne0$, choose $a$ with $\chi_i(a)\ne1$. Translation invariance of Haar measure and character multiplicativity give $\langle\chi_i\rangle=\chi_i(a)\langle\chi_i\rangle$, so $\langle\chi_i\rangle=0$. [Translation invariance of the mean of a periodic function](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l54-quotmean_translate) · [Lean source · Cancelling a nontrivial factor to obtain zero mean](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=46#L44)

### L50 IsDualFamily.tsum_coeff_eq_quotMean

Let the $c_i$ be absolutely summable and let $\xi(i)$ be the frequencies of the countable index family. Since $|\chi_{\xi(i)}|=1$, the series $\sum_i c_i\chi_{\xi(i)}$ converges absolutely and uniformly, and the sum of the integrals of the absolute values is finite. Take the mean term by term. The mean of each term with $\xi(i)\ne0$ vanishes by character orthogonality, leaving $\sum_{\xi(i)=0} c_i$. [Lean source · Exchanging summation and integration and using character orthogonality](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=53#L48)

### L56 IsDualFamily.isContPeriodic_mul

The character and $F$ are continuous and $B_0$-periodic. Their product is continuous, and translation by any $\gamma\in B_0$ preserves both factors. [Lean source · Continuity and periodicity of the product](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=57#L55)

### L59 IsDualFamily.mul_quotMean_translate

Apply translation by $a$ to the mean of $x\mapsto\chi_i(x)F(x)$. Expanding $\chi_i(x+a)=\chi_i(a)\chi_i(x)$ and pulling the constant factor out of the integral gives

$$
\chi_i(a)\big\langle\chi_i(x)F(x+a)\big\rangle
=\langle\chi_i F\rangle.
$$

[Lean source · Translating the product and pulling out the character value](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=61#L59)

### L66 IsDualFamily.fourier_inversion

Let $F$ be continuous and periodic with absolutely summable coefficients $a_i=\langle\chi_i F\rangle$. Put $e_i=\chi_{-i}$, viewed as functions on the quotient. By character orthogonality, $\int\overline{e_i}e_j$ is one for $i=j$ and zero otherwise. The characters include the constant one and are closed under multiplication and conjugation. For distinct cosets, the difference $x$ of representatives lies outside $B_0$. Some character therefore differs from one at the difference, so its values on the two cosets differ. The characters separate points of the quotient. By Stone–Weierstrass their linear span is uniformly dense in the continuous functions and hence dense in Haar $L^2$. Thus $e_i$ form a complete orthonormal family. [Uniform density by Stone–Weierstrass for a multiplicative family](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l29-stone_weierstrass_span) · [Lean source · Constructing a Hilbert basis using separation and uniform density](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=80#L72)

By definition $\int\overline{e_i}F=a_i$, so the Hilbert basis expansion gives $F$ in $L^2$. Since $|e_i|=1$ and $\sum_i |a_i|<\infty$, the series also converges absolutely and uniformly to a continuous function. The measure is finite, so uniform convergence implies convergence in the Hilbert space norm, and the two limits agree in $L^2$. Haar measure is positive on every nonempty open set. Two continuous functions representing the same $L^2$ element therefore agree pointwise. This yields

$$
F(x)=\sum_i a_i\chi_{-i}(x)
$$

for every $x$. [Lean source · Passing from the Hilbert expansion to pointwise summation using absolute summability](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=72#L63)

[Lean source](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=80#L66)

### L85 IsDualFamily.eq_zero_of_coeff

Suppose $m_i=\langle\chi_iF\rangle\ne0$. If a pair $(a,c)$ satisfies $c F(x+a)=F(x)$ for every $x$, then $c\langle\chi_i(x)F(x+a)\rangle=m_i$. The translation formula gives the same integral times $\chi_i(a)$ equal to $m_i$. The integral is nonzero, so $\chi_i(a)=c$. Thus a potentially nonzero coefficient must come from a character satisfying all the translation compatibility conditions in the hypothesis, which forces such coefficients to vanish. This contradiction gives $m_i=0$ for all indices. The family of zero coefficients is absolutely summable, and Fourier inversion gives $F=0$. [Translation formula for quotient averages with a character](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l59-isdualfamilymul_quotmean_translate) · [Fourier inversion on the compact quotient](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion) · [Lean source · Cancelling a nonzero coefficient and inverting the zero coefficients](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=90#L82)

## Quotient averages and a lattice fundamental domain

### L98 average_quotMeasure_eq_quotMean

Let $B$ be a locally compact Polish additive group with a discrete cocompact subgroup $B_0$. Let $\mu$ be additive Haar measure, and suppose the quotient measure $B_0.\mathrm{qms}(\mu)$ is finite. Push this measure forward along the quotient map to $B/B_0$. The translation formula for orbit measures makes the pushforward translation invariant. Unfolding along the subgroup recovers the nonzero measure $\mu$, so the quotient measure is nonzero and its pushforward has nonzero mass. By uniqueness of Haar measure, dividing by this mass gives Haar probability measure. A periodic function descends to the quotient and both averages then compute the same normalized integral. [Translation formula for orbit measures](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l153-identdistrib_orbitmeasure_comp) · [Lean source · Pushing forward to the quotient and normalizing by Haar uniqueness](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=106#L95)

### L111 quotMean_tsum_eq_integral

In the preceding quotient-measure setting, let $F$ be integrable on $B$, and assume that $G(x)=\sum_{\gamma\in B_0}F(\gamma+x)$ converges everywhere and is continuous and periodic. Weil unfolding expresses $\int_B F$ as a counting integral along $B_0$ followed by integration against the quotient measure. The measure-preserving unfolding and integrability of the original function give Fubini's theorem. Almost everywhere the inner counting integral equals the sum $G$. Divide the resulting quotient integral by the total quotient mass and apply the equality of averages to obtain [The orbit unfolding is measure preserving](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [Normalization of the quotient average](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l98-average_quotmeasure_eq_quotmean)

$$
\langle G\rangle=\frac{1}{\operatorname{vol}(B_0\backslash B)}
\int_B F\,d\mu .
$$

[Lean source · Unfolding the integral and normalizing the quotient measure to Haar probability](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=114#L108)

### L119 exists_fundDomain_prod

Let $j=(j_1,j_2):E\to V\times W$ be additive, where $j_1$ is the Minkowski embedding in measure-preserving real-linear coordinates. Let $O\subset W$ be a subgroup with $j_2^{-1}(O)=J$ an invertible fractional ideal, and assume $W=j_2(E)+O$. Form the half-open parallelotope of a Minkowski lattice basis for $J$. Carry it to $V$ by the measure-preserving map and denote the result by $F$. It is bounded and measurable, with volume $\operatorname{Nm}(J)2^{-r_2}\sqrt{|\operatorname{disc}E|}$. [Lean source · The Minkowski lattice basis of the fractional ideal gives the fundamental domain and volume](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=128#L116)

For $(v,w)$, first choose $a$ with $w-j_2(a)\in O$. Then choose the unique $b\in J$ for which $v-j_1(a)+j_1(b)\in F$, using uniqueness of representatives in the half-open parallelotope. Adding $j(b-a)$ therefore puts both coordinates in $F\times O$. If another field element gives such a translate, the difference of the two parameters lies in $J$, and both infinite coordinates lie in $F$. Uniqueness of the lattice representatives gives equality of the parameters. [Lean source · Choosing a finite-coordinate representative and then the unique infinite lattice translate](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=132#L129)

[Lean source](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=132#L119)
