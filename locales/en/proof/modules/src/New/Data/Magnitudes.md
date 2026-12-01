# Logarithmic bounds for the arithmetic data

Write $X=\log x$, $B=\log b$, and $W=\log x_1$. A logarithmic upper bound means $|F|\le e^\ell$, and a logarithmic lower bound means $e^\ell\le F$. The scale conditions of the data give

$$
10^{12}P.c\le\log B,\qquad
100\log B\le X,\qquad
10^6X\le W,\qquad
10^6W\le B,\qquad
6\log W\le\log B.
$$

These conditions determine the constants in the bounds below. [Definitions of logarithmic upper and lower bounds](#l18-datahaslogbound) · [Scale relations for the data](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

## Parameters, parity, and intervals

### L18 Data.HasLogBound

The Boolean parameter $u$ selects the direction of the bound. If $u$ is true, the condition is $|F|\le e^\ell$. If $u$ is false, it is $e^\ell\le F$. [Lean source · One definition for the two directions](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=19#L16)

### L21 Data.c_ge

The constant $P.c$ is a sum of nonnegative terms including $N_0$ and $2d+6$, so $N_0,d\le P.c$. Use $\varphi(N_0)\le N_0$ and $d>64$ to get the remaining bounds. [Lean source · Nonnegative terms and parameter bounds](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=22#L21) · [Definition of the parameter constant](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l15-parametersc)

### L27 Data.r_odd

The number $r$ is a positive integer power of $3$, so it is odd. [Lean source · Use the power representation of $r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L27)

### L30 Data.m_even

The number $m$ is a positive integer power of $2$, so it is even. [Lean source · Use the power representation of $m$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=30#L29)

### L34 Data.placeClass_of_thick

The congruence condition at a thick place applies to every common divisor of $N_1$ and $N_0\,3^{c_s}$. Take the common divisor $N_0$ to obtain class $-1$ in the unit group modulo $N_0$. [Lean source · Specialize the congruence to $N_0$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=35#L34)

### L38 Data.HasLogUpper

Set the direction parameter to true to obtain the logarithmic upper bound for $F$, namely $|F|\le\exp(\ell)$. [Lean source · Upper bound](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=38#L37)

### L41 Data.HasLogLower

Set the direction parameter to false to obtain the logarithmic lower bound $\exp(\ell)\le F$. [Lean source · Lower bound](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=41#L40)

### L43 Data.HasLogBound.pos

The lower bound gives $F\ge e^\ell>0$. [Lean source · Strict positivity of the exponential](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L43)

### L49 Data.HasLogBound.of_mem_Icc

Assume $G\le F\le H$, $e^\ell\le G$, and $|H|\le e^{\ell'}$. Then $F>0$ and $e^\ell\le F\le e^{\ell'}$. Monotonicity of the exponential allows any exponent at most $\ell$ in the lower bound and any exponent at least $\ell'$ in the upper bound. [Lean source · Transfer bounds from the endpoints](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=51#L49)

## Operations on logarithmic bounds

### L53 Bounds for a positive natural number

If $A\ge1$, then $e^0\le A$. The inequality $e^A\ge1+A>A$ gives upper exponent $A$. [Lean source · Bound a positive integer by exponentials](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=54#L53)

### L56 Bounds for a natural number at least two

The assumption $A\ge2$ gives $A\ne0$, so the positive natural number bounds apply. [Lean source · Use the positive natural number instance](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=57#L56)

### L59 Bounds for one

Since $1=e^0$, both exponents are $0$. [Lean source · Evaluate the exponential at zero](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L59)

### L61 Exact bound for an exponential

Since $e^c>0$, its absolute value is $e^c$. Both bounds hold with exponent $c$. [Lean source · Positivity and equality for an exponential](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L61)

### L63 Data.hasLogBound_mul

For the upper bound, $|FG|=|F||G|\le e^\ell e^{\ell'}$. The lower bounds make both factors positive, so multiplying gives $FG\ge e^\ell e^{\ell'}$. The resulting exponent is $\ell+\ell'$ in either case. [Lean source · Add logarithmic exponents under multiplication](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L63)

### L65 Data.hasLogBound_add

Put $M=\max(\ell,\ell')$. The upper bound is $|F+G|\le |F|+|G|\le2e^M\le e^{M+1}$. For the lower bound both summands are nonnegative, so their sum is at least the larger lower bound $e^M$. [Lean source · Triangle inequality and the larger exponent](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=66#L65)

### L68 Invert a lower bound

From $F\ge e^\ell>0$ we get $F^{-1}\le e^{-\ell}$, so the reciprocal has upper exponent $-\ell$. [Lean source · Inversion reverses order for positive reals](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L68)

### L70 Invert an upper bound

A separate lower bound ensures $F>0$. Inverting $F=|F|\le e^\ell$ therefore gives $F^{-1}\ge e^{-\ell}$. [Lean source · Establish positivity before inversion](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L70)

### L72 Bounds for a quotient

Write $F/G$ as the product of $F$ and $G^{-1}$. The two supplied bounds have the same direction, so the product bound adds their exponents. [Lean source · Reduce division to multiplication](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L72)

### L74 Bounds for a natural power

Use $|F^A|=|F|^A$ for the upper bound. For the lower bound, raising positive numbers to the $A$th power preserves the inequality. Since $(e^\ell)^A=e^{A\ell}$, the resulting exponent is $A\ell$. [Lean source · Monotonicity of natural powers on nonnegative reals](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L74)

### L76 Bounds for a square root

The real square root is increasing on nonnegative inputs and is defined here to be zero on negative inputs. Thus $|F|\le e^\ell$ gives $\sqrt F\le e^{\ell/2}$. The lower bound $F\ge e^\ell>0$ gives $\sqrt F\ge e^{\ell/2}$. [Lean source · Halve the exponent using monotonicity of the square root](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L76)

### L78 Coercion of a natural product

The inclusion of the natural numbers into the reals preserves multiplication. Thus both forms of the product satisfy the same logarithmic bound. [Lean source · The inclusion preserves multiplication](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L78)

### L80 Coercion of a natural sum

The inclusion into the reals preserves addition. Thus adding in the natural numbers and then coercing gives the same logarithmic bound. [Lean source · The inclusion preserves addition](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L80)

### L82 Coercion of a natural power

The inclusion into the reals preserves natural powers, so the bound transfers directly. [Lean source · The inclusion preserves powers](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L82)

### L84 Bounds for rounding up

The natural-number ceiling satisfies $F\le\lceil F\rceil_+\le|F|+1$. Any logarithmic lower bound for $F$ and upper bound for $|F|+1$ therefore transfer to the ceiling. [Lean source · Bound the ceiling by the input and its absolute value plus one](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L84)

### L86 Exact logarithmic bounds for B

The scales give $\log B\ge10^{12}P.c>0$. The inequalities $X\ge100\log B$, $W\ge10^6X$, and $B\ge10^6W$ imply $B>0$. Hence $B=e^{\log B}$, and both exponents are $\log B$. [Lean source · Establish positivity and exponentiate the logarithm](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L86)

### L88 Exact logarithmic bounds for W

From $W\ge10^6X$ and $X\ge100\log B>0$, we have $W>0$. Hence $W=e^{\log W}$ and both exponents are $\log W$. [Lean source · The scale conditions give $W>0$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L88)

### L90 Upper bound for s

We have $s\le32X$ and $W\ge10^6X$, so $s\le W=e^{\log W}$. [Lean source · Compare $s$ and $W$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L90)

### L94 Data.hasLogUpper_of_abs_le

If $|G|\le F$ and $|F|\le e^\ell$, then $|G|\le F\le |F|\le e^\ell$. [Lean source · Transfer the absolute-value bound](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L94)

### L96 Data.hasLogUpper_of_le_of_nonneg

Since $G\ge0$, we have $|G|=G$. Apply the preceding result to $G\le F$. [Lean source · The absolute value of a nonnegative quantity is itself](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=97#L96)

### L99 Upper bound for an absolute value

Since $\bigl|\,|F|\,\bigr|=|F|$, an upper bound for $F$ is also an upper bound for $|F|$. [Lean source · Absolute value is idempotent](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L99)

### L101 Upper bound for a difference

The triangle inequality gives $|F-G|\le |F|+|G|$. The two absolute-value bounds sum to at most $2e^{\max(\ell,\ell')}\le e^{\max(\ell,\ell')+1}$, giving the required exponent. [Lean source · Apply the triangle inequality and the bound for a sum](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=102#L101)

### L104 Upper bound for the absolute logarithm

Assume $e^{\ell'}\le F\le e^\ell$ and put $M=\max(\ell,-\ell')$. Then $|\log F|\le M$. The inequality $e^y\ge y$ bounds $M$ by $99B+e^{M-99B}$. Since $99B\le e^{99+\log B}$, this sum is at most

$$
e^{\max(99+\log B,M-99B)+1}.
$$

This is the exponential bound for $\log F$. [Lean source · Bound the absolute logarithm by the interval endpoints](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=106#L104)

### L111 Data.hasLogUpper_of_le

The inequality $B\le A$ between natural numbers holds after coercion to the reals. Both are nonnegative, so the absolute-value bound for $A$ transfers to $B$. [Lean source · The inclusion of natural numbers preserves order](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L111)

### L113 Data.hasLogLower_of_le

If $e^{\ell'}\le G$ and $G\le F$, then $e^{\ell'}\le F$. [Lean source · Transfer a logarithmic lower bound](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L113)

### L117 Data.lt_of_hasLogBound

From $F\le |F|\le e^\ell$, $\ell<\ell'$, and $e^{\ell'}\le G$, we get $F\le e^\ell<e^{\ell'}\le G$, hence $F<G$. [Lean source · Strict monotonicity of the exponential compares the bounds](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=117#L115)

### L121 Data.le_of_hasLogBound

The preceding result gives $F<G$, which implies $F\le G$. [Lean source · Weaken the strict comparison](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=121#L119)

### L123 Data.nat_lt_of_hasLogBound

First obtain $(A:\mathbb R)<(B:\mathbb R)$ by comparing exponential bounds. The order embedding of the naturals in the reals gives $A<B$. [Lean source · Transfer the strict comparison back to the naturals](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L123)

### L125 Data.nat_le_of_hasLogBound

The natural number inequality $A<B$ implies $A\le B$. [Lean source · Weaken the strict natural number comparison](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L125)

## Ranks, places, and primes

### L129 Bounds for pi

We have $2\le\pi\le4$, $e^0\le2$, and $4\le e^4$. Thus the lower exponent $0$ and upper exponent $4$ both work. [Lean source · Elementary numerical bounds for pi](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L129)

### L131 Bounds for m

The data give $e^{X/2}\le m\le2e^{X/2}$. Since $2\le e^2$, the lower and upper exponents can be taken as $X/2$ and $X/2+2$. [Lean source · Use the defining interval for $m$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L131)

### L133 Bounds for r

The data give $e^{5X}\le r\le3e^{5X}$. Since $3\le e^3$, the lower and upper exponents can be taken as $5X$ and $5X+3$. [Lean source · Use the defining interval for $r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L133)

### L135 Upper bound for the parameter constant

The scale conditions give $P.c\le(\log B)/10^{12}\le B=e^{\log B}$, so an upper exponent for $P.c$ is $\log B$. [Lean source · Compare the parameter constant with $B$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L135)

### L137 Data.le_m

We have $P.c\ge64$, so $X\ge100\log B\ge100\cdot10^{12}P.c$. Thus $e^{X/2}\ge10000$, and the lower bound for $m$ completes the proof. [Lean source · Compare $10000$ with the lower exponential bound for $m$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L137)

### L139 Data.r_add

The inequalities $r\ge e^{5X}$ and $m\le2e^{X/2}$ and the lower bound for $X$ give $m\le r+1$. Thus the natural subtraction in $k=r+1-m$ can be reversed by adding $m$, giving $r+1=k+m$. [Lean source · Verify the order condition for natural subtraction](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L139)

### L141 Data.k_le_r

Since $m\ge1$ and $k+m=r+1$, we get $k\le r$. [Lean source · Use $m\ge1$ in the sum identity](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L141)

### L143 Bounds for k

Since $2e^{X/2}\le e^{5X}/2$, we have $m\le r/2$. Thus $k=r+1-m\ge r/2\ge e^{5X-2}$ and $k\le r\le e^{5X+3}$. [Lean source · Bound $k$ between $r/2$ and $r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=144#L143)

### L146 Bounds for t

We have $t=5r$ and $e^{5X}\le r\le3e^{5X}$. Thus $t\ge e^{5X}$ and $t\le15e^{5X}\le e^{5X+8}$. [Lean source · Substitute $t=5r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L146)

### L148 Relation between the power of two and m

The data give $m=2^{a+1}$ and $s=22(a+1)$, so $2^s=m^{22}$. A bound for the right side is the same bound for the left side. [Lean source · Expand the powers and identify their exponents](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=149#L148)

### L151 Bounds for the tower degree multiplier

The multiplier is $3^{c_s}2^s$. Since $2^s=m^{22}$, the inequality $m\ge e^{X/2}$ gives lower bound $e^{11X}$. For the upper bound, use $m\le2e^{X/2}$ and $3^{c_s}\le3^5(s+1)$. The conditions $s\le32X$ and $W\ge10^6X$ imply $s+1\le W$, so

$$
\log(3^{c_s}2^s)
\le 11X+22\log 2+5\log 3+\log W
\le 11X+28+\tfrac16\log B
\le 11X+\tfrac15\log B .
$$

The last step uses $\log B\ge10^{12}P.c$. This gives the two claimed exponents. [Lean source · Combine the powers, the bound for the power of $3$, and the scale conditions](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=152#L151)

### L155 Data.hasLogBound_f

The number of infinite places is $f=3^{c_s}2^s\varphi(N_0)$. The totient is at least $1$ and satisfies $\varphi(N_0)\le P.c\le e^{P.c}$. Multiply by the bounds for the tower multiplier to obtain

$$
e^{11X}\le f\le e^{11X+(\log B)/5+P.c}.
$$

[Proof of the number of infinite places in the cyclotomic extension](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l168-parameterscard_infiniteplace_e) · [Lean source · Apply the totient bounds to the tower multiplier](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=156#L154)

### L158 Upper bound for the size of a subset of places

For any finite subset $S\subseteq\Phi$ of the infinite places, $|S|\le|\Phi|=f$. Thus an upper bound for $f$ also bounds $|S|$. [Lean source · The cardinality of a subset is at most that of the whole set](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=159#L158)

### L161 Bounds for the final rank

Use $k+m=r+1$ and $t=5r$ to write $n_m=k+m(t+1)=r+1+5mr$. This is at least $mr\ge e^{5.5X}$. Since $r,m\ge1$, we also have $n_m\le7mr\le42e^{5.5X}\le e^{5.5X+12}$. [Lean source · Bound the final rank from both sides](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L161)

### L163 Bounds for the two auxiliary primes

The data require each $g_i$ to lie in $[b^{10},b^{11}]$. With $B=\log b$ this is $e^{10B}\le g_i\le e^{11B}$. [Lean source · Express the interval of allowed primes on the exponential scale](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L163)

### L165 Bounds for the product of the auxiliary primes

We have $g=g_0g_1$. Multiply the two lower bounds and the two upper bounds to obtain $e^{20B}\le g\le e^{22B}$. [Lean source · Apply the product bound to the two primes](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L165)

## Rounded scales and further comparisons

### L169 Data.roundUp_mem_Icc

Let $F>0$ and $N_1>0$. The natural-number ceiling gives $F/N_1\le\lceil F/N_1\rceil<F/N_1+1$. Multiplying by $N_1$ gives $F\le\operatorname{roundUp}(F)\le F+N_1$. [Lean source · Multiply the ceiling inequalities by $N_1$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=171#L167)

### L173 Bounds for the half-gap

We have $h_2=r^8$. Taking the eighth power of $e^{5X}\le r\le e^{5X+3}$ gives $e^{40X}\le h_2\le e^{40X+24}\le e^{40X+25}$. [Lean source · Take eighth powers of the bounds for $r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L173)

### L175 Bounds for the gap

Since $h=2h_2$, the lower bound $e^{40X}$ still holds and the upper bound is $2e^{40X+25}\le e^{40X+27}$. [Lean source · Double the bounds for the half-gap](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L175)

### L177 Bounds for the rounded scale a

The previous bound for the tower multiplier and $N_0\le P.c\le(\log B)/10^{12}$ give

$$
N_1=N_0\,3^{c_s}2^s
\le \exp\!\bigl(11X+(\log B)/5+\log N_0\bigr)\le e^{12X}.
$$

The last inequality uses $\log N_0\le N_0$ and $X\ge100\log B$. Also $B\ge10^{12}X$, so $N_1\le e^B=b$. For $a=\operatorname{roundUp}(xb)$, the fact that $x\ge1$ gives $xb\le a\le xb+N_1\le2xb\le e^{X+B+1}$. [Lean source · Apply the rounding interval to $xb$ and bound the modulus](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L177)

### L179 Rounding bounds for the thick-place weight

We have $b_1=\operatorname{roundUp}(a/x)$. From $xb\le a\le2xb$, we get $b\le a/x\le2b$. Since $N_1\le b$, the rounding estimate gives $e^{B-2}\le b\le b_1\le3b\le e^{B+2}$. [Lean source · Apply the rounding interval to $a/x$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L179)

### L181 Rounding bounds for the weight at other places

We have $b_2=\operatorname{roundUp}(a/x_1)$. The bounds $xb\le a\le2xb$ give $e^{B+X-W}\le a/x_1\le2e^{B+X-W}$. Since $W\le B/10^6$ and $12X\le B/2$, we have $N_1\le e^{12X}\le e^{B+X-W}$. Thus $b_2\le3e^{B+X-W}\le e^{B+X-W+2}$, with lower bound $e^{B+X-W}$. [Lean source · Apply the rounding interval to $a/x_1$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=182#L181)

### L184 Upper bound for a finite sum

If $|S|\le e^\ell$ and every $y\in S$ satisfies $|v_y|\le e^{\ell'}$, the triangle inequality gives $|\sum_{y\in S}v_y|\le |S|e^{\ell'}\le e^{\ell+\ell'}$. [Lean source · Multiply the number of terms by the uniform bound](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=186#L184)

### L188 Upper bound for the logarithm of a product

For nonzero $F,G$, the real logarithm used here is the logarithm of the absolute value. It satisfies $\log(FG)=\log F+\log G$, so $|\log(FG)|\le|\log F|+|\log G|$. When either factor is zero, the convention $\log0=0$ gives the same bound. [Lean source · Apply the logarithm product rule and handle zero](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L188)

### L190 Upper bound for the logarithm of a power

For natural powers, $\log(F^A)=A\log F$ with the conventions of the real logarithm used here. This also covers exponent zero and base zero. Thus an upper bound for $A\log F$ transfers directly. [Lean source · Use the logarithm of a power](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L190)

### L192 Upper bound for the logarithm of a factorial

For $A\ge1$, each factorial factor is at most $A$. Hence $1\le A!\le A^A$, giving $0\le\log(A!)\le A\log A$. When $A=0$, the two endpoints are zero. Thus an upper bound for $A\log A$ also bounds $\log(A!)$. [Lean source · Bound the factorial by the corresponding natural power](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=193#L192)

### L195 Data.hundred_mul_m_le_k

We have $100m\le200e^{X/2}$ and $k\ge r/2\ge e^{5X}/2$. The lower scale bound for $X$ gives $e^{4.5X}\ge400$, so $100m\le k$. [Lean source · Compare the bounds for $100m$ and $k$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L195)

### L197 Data.k_pos

The inequality $k\ge r/2>0$ shows that the natural number $k$ is positive. [Lean source · Use the positive exponential lower bound for $k$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L197)

### L199 Data.n_mono

The rank function is $n_j=k+j(t+1)$. The coefficient $t+1$ is positive, so the rank is increasing in $j$. [Lean source · Positive multiplication and constant addition preserve order](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L199)

### L201 Data.k_even

The number $r$ is odd and $m$ is even. In $k+m=r+1$, the right side is even, so $k$ is even. [Lean source · Compare parity in the sum identity](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L201)

### L205 Data.t_odd

We have $t=5r$, a product of two odd factors, so $t$ is odd. [Lean source · A product of odd numbers is odd](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L205)

### L207 Data.r_add_six_le_t

The number $r$ is a positive power of $3$, so $r\ge3$. It follows that $r+6\le5r=t$. [Lean source · Use $r\ge3$ and $t=5r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L207)

### L210 Data.k_add_t_add_one_le_h₂

Since $k\le r$ and $t=5r$, we have $k+t+1\le6r+1\le7r$. From $r\ge3$ we get $r^7\ge7$, hence $7r\le r^8=h_2$. [Lean source · Compare the linear rank expression with the eighth power of $r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=210#L209)
