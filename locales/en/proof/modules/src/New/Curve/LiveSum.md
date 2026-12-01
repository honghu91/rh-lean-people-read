# Local divisibility, Frobenius pairings, and column counts in a weight

## Quantities for local divisibility

### L19 Data.localAsk

Write $\omega_p=(1-\chi_K(p))/2$ and denote the Frobenius partner at exponent $e$ by $(-p^e)\sigma$. At initial order $y$ set

$$
\operatorname{ask}_p(y,\sigma)
=\omega_p\sum_{\substack{e\ge1\\ e\ \mathrm{odd}\ \text{or}\ p=d}}
\left(\frac{y}{p^e}-w((-p^e)\sigma)\right)^+ .
$$

Each positive part measures how far the order rescaled by $p^e$ exceeds the partner's nominal weight. At a split prime, $\omega_p=0$. [Lean source · Local divisibility requirement at each place](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=20#L17)

### L24 Data.forcedPart

Apply L19 to the nominal weight $w(\sigma)$ at each infinite place and sum over the infinite places to obtain $F(p)$. [Lean source · Forced divisibility](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=24#L22)

### L28 Data.gain

Sum the requirements at the top places for initial order $a$, add $k$ times $F(p)$, and multiply by the chain length $m$. This is the target valuation gain for the entire chain of lifts at $p$. [Lean source · Formula for the gain](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=28#L26)

### L32 Data.IsSmallNonsplit

The condition is $p<x_1$ and $\chi_K(p)\ne1$. For a prime this says that it is below the cutoff and is inert or ramified in the base imaginary quadratic field. [Lean source · Definition](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=32#L30)

### L35 Data.IsShortPrime

In the valuation estimates, primes with $p\equiv1$ or $-1\bmod m$ are allowed extra loss. The definition expresses the condition as $m\mid p-1$ or $m\mid p+1$. [Lean source · Congruence criterion](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=35#L34)

### L39 Data.loss

The basic unit of local loss is $fa(\log b)^2/p$. Multiply this unit by $m$ if L35 holds. [Lean source · The two cases for the loss](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=39#L37)

### L42 Data.ceilLogM

For $p>1$, take the smallest natural number $r_p$ with $p^{r_p}\ge m$. [Lean source · Ceiling logarithm](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=42#L41)

### L46 Data.deltaP

Using the exponent $r_p$ from L42, set $\delta_p=r_p f(n_m+r_p)$, where $n_m$ is the rank at the final stage. [Lean source · Definition](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=46#L44)

### L49 Data.jetCeil

Set the total order threshold to $j_p=\lceil 2mfa/p\rceil$. [Lean source · Ceiling in the natural numbers](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=49#L48)

### L53 Data.o₀

In the group of place classes modulo the base modulus $N_0$, take the order of the class named by $-p$. When $p$ is coprime to $N_1$, this is the multiplicative order of $-p$ in $(\mathbb Z/N_0)^\times$. [Lean source · Definition of the order](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=53#L51)

### L57 Data.IsServed

The condition requires $p$ to be inert, to avoid both congruences of L35, and to have the order in L53 odd and at most $r_p$. For an inert prime the order is computed by the multiplicative description, since the prime factors of the larger modulus are split. Taking the order as the exponent gives an odd $e$ in the allowed range with $-p^e\equiv1\bmod N_0$. [Lean source · Four conditions](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=57#L55)

### L61 Data.IsCollision

Let $V$ be the exceptional set of places. A collision outside it requires $e>0$, either $e$ odd or $p=d$, and both $\tau$ and $(-p^e)\tau$ to be top places outside $V$. [Lean source · Conditions on both places](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=62#L59)

### L65 Data.collisionSum

Sum $a/p^e$ over all $(\tau,e)$ satisfying L61, using the sum over the infinite places and the series over exponents. [Lean source · Total contribution of collisions](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=65#L64)

### L69 couplingCount

At the place $\sigma$, let $t_\sigma$ count columns of height one below the target rank, with value zero at exceptional places. Let $r_\sigma$ and $B_\sigma$ count the other columns below the target rank and their boxes, respectively. For the Frobenius pairing of $\sigma$ with $\sigma'$ at exponent $e$, count

$$
\min(t_\sigma/p^e,r_{\sigma'}+t_{\sigma'})
+r_\sigma/p^e+\min(B_\sigma/p^e,B_{\sigma'}).
$$

Each minimum bounds a contribution by the constraints at either end. [Lean source · The three terms of the count](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=73#L67)

## Column counts by height

### L77 Data.κ

A top place has $a$ columns of height one, and other places have zero. At height $k$ there are $w_1(\tau)-\lfloor(k+t+1)/2\rfloor$ columns, with subtraction in the natural numbers. A height above $k$ congruent to $k\bmod(t+1)$ contributes the gap parameter minus $t+1$, again with natural-number subtraction. The remaining heights contribute zero. [Lean source · Definition by cases](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=78#L75)

### L80 Data.κ_le

Replace the value for height one by $a$. If $h=1$, the left side is $a$, and the right side contains $a$, and the other terms are nonnegative. If $h\ne1$ and $h=k$, the count is $w_1(\tau)$ minus a nonnegative integer in the natural numbers, so it is at most $w_1(\tau)$. If $h>k$ and $h-k$ is divisible by $t+1$, the count is $h_{\rm gap}-(t+1)$, at most the gap $h_{\rm gap}$. For all other heights the count is zero. In all cases, the modified count is at most

$$
\mathbf 1_{h=1}a+\mathbf 1_{h=k}w_1(\tau)+h_{\rm gap}.
$$

[Lean source · Expand the column count and bound each case](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=81#L75)

### L85 Data.lastEntry

The initial determinant exponent is zero. At stage $j>0$ and place $\tau$, it is $\lfloor n_{j-1}/2\rfloor-w_j(\tau)$, with the subtraction in the integers. [Lean source · Determinant exponent by stage](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=85#L83)

### L89 Data.keptColumns

In branching to $Y_m$, if $h\ge k$ and $h\equiv k\bmod(t+1)$, keep $\mathrm{reducedHalfGap}$ columns at that height. For all other heights the count of retained columns is zero. [Lean source · Columns that retain their height](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=89#L87)

### L92 Data.columnsY

At height $h$ in $Y_m$, add the columns retained at height $h$ to those from height $h+1$ that were not retained. Their sum is the number of columns after branching. [Lean source · Column count after branching](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=92#L91)

## The geometric series at inert or ramified primes

### L96 hasSum_live_inv_pow

Let $d,p$ be primes, and put $\chi=\chi_K(p)\ne1$. If $p$ is inert then $\chi=-1$ and the selected exponents are the odd $e\ge1$. If $p=d$ then $\chi=0$ and all $e\ge1$ are selected. Thus for $e\ge1$ the selection indicator is

$$
\frac{1-\chi^e}{1-\chi}
$$

Since $p\ge2$, the two ratios $1/p$ and $\chi/p$ both have absolute value less than $1$. Summing the two geometric series gives

$$
\sum_{\substack{e\ge1\\ e\ \mathrm{odd}\ \mathrm{or}\ p=d}}\frac{c}{p^e}
=\frac{c}{1-\chi}\left(\frac1{p-1}-\frac{\chi}{p-\chi}\right).
$$

[Proof · The three values of the quadratic character](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l69-chik_cases) · [Lean source · Use two convergent geometric series to select the exponents](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=102#L94)

It remains to substitute the local weight $\rho_p$. When $\chi=-1$, we have $\rho_p=1/(p^2-1)$ and

$$
\frac1{p-1}-\rho_p
=\frac12\left(\frac1{p-1}+\frac1{p+1}\right).
$$

When $\chi=0$, we have $\rho_p=1/(2(p-1))$, and the left-hand side is $1/(2(p-1))$. In both cases the series equals $\frac{2c}{1-\chi}\bigl(\frac1{p-1}-\rho_p\bigr)$. [The value of $\rho_p$ in the two cases](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l63-primenorm "Starts at the first subsection for these definitions or lemmas") · [Lean source · Rewrite the geometric series in terms of the local weight](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=102#L96)
