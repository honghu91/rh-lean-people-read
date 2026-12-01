# 名义权、整数权与对数误差

记 $X=\log x$、$W=\log x_1$、$B=\log b$。对无穷位点 $v$，若 $v$ 为厚位则取 $q_v=x$，其余取 $q_v=x_1$。素数和使用实数权 $w(v)=a/q_v$，其中 $a=N_1\lceil xb/N_1\rceil$。提升使用整数权

$$
w_j(v)=N_1\left\lceil\frac{w(v)}{N_1}\right\rceil+jh+h_2,\qquad
h_2=r^8,\quad h=2h_2 .
$$

以下估计说明取整与权间隙在行高所用的对数尺度下产生多大的误差。 [取整和权的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l88-dataroundup "从这组定义或引理的第一条中文小节开始") · [数学证明 · $N_1$ 与 $a$ 的尺度界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l177-取整尺度-a-的界)

## 名义权的界

### L14 Data.nominalWeight_mem_Icc

$x_1\ge x>0$，且 $a>0$，所以 $a/x_1\le a/x$。名义权按位点类型恰取这两个端点之一，故 $w(v)\in[a/x_1,a/x]$。 [Lean 源码 · 比较两个分母后分情况](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=16#L14)

### L18 名义权的指数界

由 $xb\le a\le2xb$，得到 $w(v)\ge a/x_1\ge e^{X+B-W}\ge e^{B-W}$，以及 $w(v)\le a/x\le 2b\le e^{B+1}$。所以具有所需的两侧指数界。 [数学证明 · $a$ 的取整界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l177-取整尺度-a-的界) · [Lean 源码 · 取得名义权的上下界实例](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=19#L18)

### L21 Data.nominalWeight_nonneg

名义权的下界为 $e^{B-W}>0$，特别地 $w(v)\ge0$。 [Lean 源码 · 由指数下界推出非负](/?file=src%2FNew%2FData%2FWeights.lean&view=source#L21)

### L25 Data.nominalWeight_add_le

因为 $a\le xb+N_1$，有 $w(v)\le b+N_1/x$。用 $N_1\le x^{12}$、$X\ge1$，得到 $N_1/x+x^{42}\le x^{11}+x^{42}\le2x^{42}$。由 $B\ge10^{12}X$ 得 $2x^{42}\le b$，所以 $w(v)+x^{42}\le2b$。 [数学证明 · 取整的加性误差](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l169-dataroundup_mem_icc) · [Lean 源码 · 控制余下的两个误差项](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=27#L23)

## 提升权与名义权的误差

### L29 Data.nominalWeight_le_w_sub

写 $R(y)=N_1\lceil y/N_1\rceil$。因 $R(w(v))\ge w(v)$，又 $jh\ge0$，有 $w_j(v)-h_2=R(w(v))+jh\ge w(v)$。 [Lean 源码 · 在两种位点上使用同一个取整下界](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=30#L29)

### L36 Data.w_le_nominalWeight_add

若 $j\le2m$，取整上界给出

$$
w_j(v)-w(v)\le N_1+jh+h_2\le N_1+2mh+h_2 .
$$

利用 $m\le2e^{X/2}$、$h\le e^{40X+27}$、$h_2\le e^{40X+25}$ 和 $N_1\le e^{12X}$，右侧不超过 $6e^{40.5X+27}$。尺度条件给出 $X\ge100$，所以 $6e^{40.5X+27}\le e^{42X}=x^{42}$。 [数学证明 · 间隙的界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l175-间隙的界) · [Lean 源码 · 合并取整误差与权间隙](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=37#L34)

### L40 Data.w_le_two_mul_b

对 $j\le2m$，先用提升权与名义权的差值上界，再用名义权的上界，得到 $w_j(v)\le w(v)+x^{42}\le2b$。 [提升权的加性误差](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l36-dataw_le_nominalweight_add) · [加上误差后的名义权上界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l25-datanominalweight_add_le) · [Lean 源码 · 串接两条上界](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=41#L39)

### L43 零号提升权的上界

$0\le2m$，故上一条用于 $j=0$。$w_0(v)$ 非负，且 $2b\le e^{B+2}$，所以 $|w_0(v)|\le e^{B+2}$。 [Lean 源码 · 将零号权的界登记为实例](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=44#L43)

### L46 将名义权的下界传给提升权

设 $w(v)\ge e^\ell$。由 $w_j(v)\ge w(v)+h_2\ge w(v)$，得到 $w_j(v)\ge e^\ell$。这个推导只用取整下界，对任意自然数 $j$ 成立。 [Lean 源码 · 复用名义权的下界指数](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=47#L46)

### L51 Data.log_w_le

仍设 $j\le2m$。由 $B-W\ge43X$ 可知 $w(v)\ge e^{B-W}\ge x^{43}$。因此

$$
\frac{w_j(v)}{w(v)}
\le 1+\frac{x^{42}}{w(v)}
\le 1+x^{-1}
\le e^{x^{-1}} .
$$

最后一步是 $1+t\le e^t$。两种权均为正，取对数后得到 $\log w_j(v)\le\log w(v)+x^{-1}$。 [数学证明 · 名义权的指数下界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l18-名义权的指数界) · [Lean 源码 · 用指数界比较两种权的对数](/?file=src%2FNew%2FData%2FWeights.lean&view=source&end=54#L49)
