# Nominal weights, integral weights, and logarithmic error

Write $X=\log x$, $W=\log x_1$, and $B=\log b$. For an infinite place $v$, set $q_v=x$ if $v$ is thick and $q_v=x_1$ otherwise. The prime sum uses the real weight $w(v)=a/q_v$, where $a=N_1\lceil xb/N_1\rceil$. The lifts use the integral weights

$$
w_j(v)=N_1\left\lceil\frac{w(v)}{N_1}\right\rceil+jh+h_2,\qquad
h_2=r^8,\quad h=2h_2 .
$$

The following bounds quantify the effect of rounding and the spacing of the weights on the logarithmic scale used for row heights. [Definitions of rounding and the weights](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l88-dataroundup "Starts at the first subsection for these definitions or lemmas") · [Proof · Bounds on the scales $N_1$ and $a$](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l177-取整尺度-a-的界)

## Bounds for the nominal weights

### L14 Data.nominalWeight_mem_Icc

Since $x_1\ge x>0$ and $a>0$, we have $a/x_1\le a/x$. The nominal weight is one of these two endpoints according to the type of place, so $w(v)\in[a/x_1,a/x]$. [Lean source · Compare the two denominators and split by place type](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=16#L14)

### L18 Exponential bounds for the nominal weight

From $xb\le a\le2xb$ we get $w(v)\ge a/x_1\ge e^{X+B-W}\ge e^{B-W}$ and $w(v)\le a/x\le 2b\le e^{B+1}$. These are the required exponential lower and upper bounds. [Proof · Rounding bound on $a$](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l177-取整尺度-a-的界) · [Lean source · Instance for the two-sided bound](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=19#L18)

### L21 Data.nominalWeight_nonneg

The nominal weight is at least $e^{B-W}>0$. In particular $w(v)\ge0$. [Lean source · Nonnegativity from the exponential lower bound](/?file=src%2FNew%2FData%2FWeights.lean&view=source#L21)

### L25 Data.nominalWeight_add_le

Since $a\le xb+N_1$, we have $w(v)\le b+N_1/x$. From $N_1\le x^{12}$ and $X\ge1$ we get $N_1/x+x^{42}\le x^{11}+x^{42}\le2x^{42}$. The scale bound $B\ge10^{12}X$ gives $2x^{42}\le b$, so $w(v)+x^{42}\le2b$. [Proof · Additive rounding error](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l169-dataroundup_mem_icc) · [Lean source · Bound the two remaining error terms](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=27#L23)

## Difference between lift weights and nominal weights

### L29 Data.nominalWeight_le_w_sub

Write $R(y)=N_1\lceil y/N_1\rceil$. Since $R(w(v))\ge w(v)$ and $jh\ge0$, we have $w_j(v)-h_2=R(w(v))+jh\ge w(v)$. [Lean source · The same rounding lower bound applies to both place types](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=30#L29)

### L36 Data.w_le_nominalWeight_add

When $j\le2m$, the upper bound for rounding gives

$$
w_j(v)-w(v)\le N_1+jh+h_2\le N_1+2mh+h_2 .
$$

Using $m\le2e^{X/2}$, $h\le e^{40X+27}$, $h_2\le e^{40X+25}$, and $N_1\le e^{12X}$ bounds the right side by $6e^{40.5X+27}$. The scale assumptions give $X\ge100$, so $6e^{40.5X+27}\le e^{42X}=x^{42}$. [Proof · Bound for the weight spacing](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l175-间隙的界) · [Lean source · Combine rounding and spacing bounds](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=37#L34)

### L40 Data.w_le_two_mul_b

For $j\le2m$ first use the bound for the difference between the lift and nominal weights, then the nominal weight bound, to get $w_j(v)\le w(v)+x^{42}\le2b$. [Additive error of the lift weight](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l36-dataw_le_nominalweight_add) · [Upper bound on the nominal weight plus the error](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l25-datanominalweight_add_le) · [Lean source · Compose the two inequalities](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=41#L39)

### L43 Upper bound for the zeroth lift weight

Since $0\le2m$, apply the preceding bound at $j=0$. The weight $w_0(v)$ is nonnegative and $2b\le e^{B+2}$, so $|w_0(v)|\le e^{B+2}$. [Lean source · Register the bound for the zeroth weight](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=44#L43)

### L46 Transfer of a nominal lower bound to a lift weight

Suppose $w(v)\ge e^\ell$. The inequality $w_j(v)\ge w(v)+h_2\ge w(v)$ gives $w_j(v)\ge e^\ell$. This argument uses the rounding lower bound and holds for every natural number $j$. [Lean source · Inherit the exponential lower bound](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=47#L46)

### L51 Data.log_w_le

Continue to assume $j\le2m$. From $B-W\ge43X$ we have $w(v)\ge e^{B-W}\ge x^{43}$. Hence

$$
\frac{w_j(v)}{w(v)}
\le 1+\frac{x^{42}}{w(v)}
\le 1+x^{-1}
\le e^{x^{-1}} .
$$

The last step is $1+t\le e^t$. Both weights are positive, so taking logarithms gives $\log w_j(v)\le\log w(v)+x^{-1}$. [Proof · Exponential lower bound on the nominal weight](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l18-名义权的指数界) · [Lean source · Compare logarithms using the bound by an exponential](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=54#L49)
