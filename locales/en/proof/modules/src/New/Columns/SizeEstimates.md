# Row lengths, class numbers, and the error budget for a chain of lifts

### L20 Data.heightPerRow

The logarithmic height contribution of a row is

$$
H=m\left[\sum_{\tau\in\mathcal T}\bigl(\operatorname{st}(a)-\operatorname{Ask}(a,\tau)\bigr)+kU\right]
  -|\mathcal T|a\log N.
$$

Here $\mathcal T$ is the set of top places, $\operatorname{st}$ is the logarithmic size term for the derivative factorial, $\operatorname{Ask}$ records the divisibility required at the finite primes, and $U$ is the cost of one direction. The last term accounts for the level prime $N$. [Lean source · Terms in the row height](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=21#L18) · [Derivative sizes and the cost of one direction](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l134-datanominalweight "Starts at the first subsection for these definitions or lemmas")

### L25 Data.nonsplitPrimes

This finite set consists of the rational primes with $p<x_1$ and $\chi_K(p)\ne1$, that is, the inert or ramified primes in $K$ below the cutoff. For a natural number $p$, the inequality $p<x_1$ is equivalent to $p<\lceil x_1\rceil$, so one can filter a finite interval of natural numbers. [Lean source · Finite filter for nonsplit primes](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=25#L23)

### L29 Data.primeSum_eq_sum_localAsk

Fix $y\le a$ and an infinite place $\tau$. The summand of $\operatorname{Ask}(y,\tau)$ is

$$
\Lambda(\nu)(1-\chi_K(\nu))
\bigl(y/\nu-w(\operatorname{place}(-\nu)\tau)\bigr)_+.
$$

The nominal weight $w$ is everywhere at least $a/x_1$, so the positive part vanishes for $\nu\ge x_1$. Since $\lceil x_1\rceil\le a$, the original sum includes every potentially nonzero term. The von Mangoldt function $\Lambda$ is supported on positive powers of primes, so reindex by $\nu=p^e$, with $\Lambda(\nu)=\log p$. [Lean source · Cut off the sum and reindex by prime powers](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=35#L27)

If $p$ splits, $1-\chi_K(p)^e=0$. For inert $p$, the factor is $2$ for odd $e$ and $0$ for even $e$. For ramified $p$ it is always $1$. By the definition of the local ask, the contribution for each prime is exactly $2\operatorname{ask}_p(y,\tau)\log p$. All contributions with $p\ge\lceil x_1\rceil$ vanish, so the formula holds for the sum over $p<U$ for any $U\ge\lceil x_1\rceil$. [Lean source · The three splitting cases](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=39#L36) · [Definition of the local ask](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l19-datalocalask)

[Lean source](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=39#L29)

### L43 Data.diagramWeight_le_by_index

Row $i$ has length $\sum_{i<h<n_{j+1}}\kappa_\tau(h)$ since a column of height $h$ occupies the first $h$ rows. Height $1$ occurs only in the first row and contributes $\kappa_\tau(1)$. Height $k$ occurs only for $i<k$, with contribution at most $w_1(\tau)=w_0(\tau)+h_{\rm gap}$. If $i=0$, use $w_0(\tau)\le b_1+b_2+h_2$ and the fact that the half-gap is at most the full gap. This contribution is at most $b_1+b_2+2h_{\rm gap}$. Every other height contributes at most $h_{\rm gap}$. Because $j<m$, there are at most $n_m$ heights. Absorb the total excess using $(n_m+2)h_{\rm gap}\le h_2^2$. The first row has length at most $\kappa_\tau(1)+b_1+b_2+h_2^2$, rows with $0<i<k$ have length at most $w_0(\tau)+h_2^2$, and the remaining rows have length at most $h_2^2$. [Lean source · Bound the contributions by height and absorb the excess](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=48#L41) · [Distribution of column heights in the weight](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l77-data%CE%BA "Starts at the first subsection for these definitions or lemmas")

### L50 Data.norm_map_star_piG_sq

The imaginary quadratic field $K$ is normal over $\mathbb Q$, and each automorphism $\sigma$ of the complex field restricts to the identity or to quadratic conjugation on $K$. Thus $\overline{\sigma(\bar\pi_G)}=\sigma(\pi_G)$. Multiply the conjugate factors and apply $\pi_G\bar\pi_G=g_0g_1$, using that the right-hand side is fixed by the automorphism. This gives $|\sigma(\bar\pi_G)|^2=g_0g_1$. [Lean source · Apply the embedding to the quadratic norm identity](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=51#L50)

### L55 Data.jetSize_le_add

Put $q=\Omega/g_{\rm Prod}>0$. The data give $q\le1$, so the function $\operatorname{st}(l)=\log(l!)-l\log q$ is nondecreasing for natural numbers $l$. If $l\le r+e$, replace it by $r+e$ and use

$$
\log((r+e)!)-\log(r!)=\sum_{i=1}^e\log(r+i)
\le e\log(r+e+1).
$$

The increase of the linear term is $-e\log q$. Adding the two contributions gives the required inequality. [Lean source · Factorial decomposition and the logarithmic increment](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=60#L53)

### L64 Data.card_stdClasses_le_exp_mul_log

Let the rank satisfy $n\le 2n_m$ and let the level subgroup $K$ contain the principal level modulo the positive integer $G$. Choose a representative of each double coset at the maximal compact level $K_0$, then multiply it on the right by representatives for cosets of $K_0\cap K$ in the maximal compact subgroup. This covers all double cosets at level $K$. Their number is at most the number at level $K_0$ times $[K_0:K_0\cap K]$. The principal level is the kernel of reduction. Hence $[K_0:K_0\cap K]\le[K_0:K(G)]$, which is bounded by the number $G^{2fn^2}$ of all size-$n$ matrices modulo $G$. [Lean source · Surjection on double cosets, relative index, and residue matrix count](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=71#L62)

Let $N_{\rm cyc}$ be the cyclotomic conductor. It belongs to the different, so the short-basis class number bound gives at most $(1+2(6N_{\rm cyc}(fn)^2)^3)^{4fn^2}$ classes at maximal compact level. Taking logarithms of the product of the two bounds gives

$$
4fn^2\log\bigl(1+2(6N_{\rm cyc}(fn)^2)^3\bigr)+2fn^2\log G.
$$

After substituting $n\le2n_m$, the size bounds on the data give $x^{29}$ as an upper bound for each of the constant term and the coefficient of $\log G$. Exponentiating gives $\#\mathrm{StdClasses}(K)\le e^{x^{29}(1+\log G)}$. [Proof · Class number bound from short bases](/proof/notes?file=src%2FNew%2FCore%2FClassCountBound.lean#l14-spacecard_classes_le) · [Lean source · Substitute the rank and apply the bounds on the scales](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=73#L69)

[Lean source](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=73#L64)

### L75 Data.card_stdClasses_le_exp

Since $g_{\rm Prod}N=(\bar\pi_G\pi)(\pi_G\bar\pi)$, the principal level modulo $g_{\rm Prod}N$ is contained in the principal level modulo $\bar\pi_G\pi$, and hence in the given $K$. Apply the preceding estimate with $G=g_{\rm Prod}N$ and $n\le n_m$. The scale inequality $x^{29}(1+\log(g_{\rm Prod}N))\le x^{30}$ gives the class number bound $e^{x^{30}}$. [Lean source · Compare principal levels by divisibility and apply the class number bound](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=79#L75)

### L83 Data.allowedLoss

If $p<x_1$ and the prime is nonsplit, the allowed loss is $3\operatorname{loss}(p)$, with an extra factor $m$ in the loss at a short prime. Among the remaining cases the allowed loss is $4mfb$ if $p=N$ and zero otherwise. [Lean source · Definition of the allowed loss at each prime](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=84#L81) · [Definition of the loss at a short prime](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l39-dataloss)

### L88 Data.sum_allowedLoss_mul_log_le

Take any finite set of natural numbers as the summation set. Let $L_1=\log x_1$. For a nonsplit prime $p$ with $p<x_1$, $\log p\le L_1$. For a prime that is not short take $c=p$, giving a factor $1/c$ in the loss. For a short prime $p$ write $p=mc\pm1$. Primality gives $p\ge2$, hence $1\le c\le p$ and $m/p\le2/c$. Each such $p$ is therefore assigned one of the forms $p=c,mc-1,mc+1$, with a bound of $6fa(\log b)^2L_1/c$. For the level prime $N$ use a fourth form. A comparison of the scales bounds $4mfb\log N$ by that expression with $c=1$. [Lean source · Four cases and termwise estimates](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=103#L95)

Sum these bounds over the four forms and $1\le c\le\lfloor x_1\rfloor$. A pair consisting of a form and a parameter $c$ indexes just one integer $p$. Every positive term of the original finite sum has a pair contributing at least its value, and every bound being summed is nonnegative. Using $\sum_{c\le\lfloor x_1\rfloor}1/c\le1+L_1$, the sum is at most $24fa(\log b)^2L_1(1+L_1)$. The scale conditions give $24L_1(1+L_1)\le\log b$, yielding the budget $fa(\log b)^3$. [Lean source · Sum over the fibers and bound the harmonic sum](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=94#L86) · [Logarithmic scale conditions](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

[Lean source](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=103#L88)
