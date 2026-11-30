# 嵌入所标记的高度与乘积公式

### L17 PrimePadicIso

嵌入指标为一对 $\iota=(p,\jmath)$，其中 $p$ 是素数，$\jmath:\mathbb C\simeq\overline{\mathbb Q}_p$ 是域同构。同一个 $p$ 的全部这样的同构都在指标中。 [Lean 源码 · 嵌入指标](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=17#L15)

### L21 HeightLe

族 $y$ 有高度上界 $c$，是指可选非零辅助数 $H$、实数 $\alpha$ 及局部上界 $e_p$，满足

$$
|\sigma H|\le e^\alpha,\qquad
|\jmath(H y_\iota)|_p\le e^{e_p},\qquad
\alpha+\sum_{p<M}e_p\le c .
$$

第一式对每个复数域自同构 $\sigma$ 成立，第二式对每个 $\iota$ 成立，第三式对所有充分大的整数 $M$ 成立且只对素数求和。 [Lean 源码 · 高度定义](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=23#L19)

## 乘积公式与高度的运算

### L28 log_product_formula

设 $q=a/b$ 为既约有理数，$b>0$ 且 $M>\max(|a|,b)$。当 $q\ne0$，将 $|a|$ 和 $b$ 作素因数分解，得 $|q|=\prod_{p<M}p^{v_p(q)}$；因为 $|q|_p=p^{-v_p(q)}$，取对数后有

$$
\log|q|+\sum_{p<M}\log|q|_p=0.
$$

Lean 的实对数满足 $\log q=\log|q|$。当 $q=0$，源码采用 $\log0=0$ 和 $|0|_p=0$，等式中每项为零。 [Lean 源码 · 对分子分母分别展开](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=30#L25)

### L36 HeightLe.mono

设 $y$ 的高度上界是 $c$，且 $c'\ge c$、$|\jmath(y'_\iota)|_p\le|\jmath(y_\iota)|_p$。沿用见证 $H,\alpha,e_p$。乘以 $|\jmath(H)|_p$ 保持局部不等式，复端条件相同，最后将 $c$ 放宽到 $c'$。因此 $y'$ 有高度上界 $c'$。 [Lean 源码 · 沿用同一见证](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=37#L34)

### L42 HeightLe.of_le

若 $|\jmath(y_\iota)|_p\le e^{e_p}$ 且对每个有限素数集 $T$ 有 $\sum_{p\in T}e_p\le c$，取 $H=1$ 与 $\alpha=0$。局部条件由假设得到，最后的截断和是这条有限集假设的特例。 [Lean 源码 · 选取辅助数 1](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=43#L39)

### L47 HeightLe.mul

设 $H,\alpha,e_p$ 及 $K,\beta,f_p$ 分别见证族 $y,y'$ 的高度上界 $c,c'$。对 $yy'$ 选 $HK\ne0$、$\alpha+\beta$ 和 $e_p+f_p$。乘法性使复端和局部界逐个相乘。取超过两个原有阈值的 $M$，两条截断和界同时成立，相加便得到高度上界 $c+c'$。 [Lean 源码 · 相乘并取共同阈值](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=50#L45)

### L54 HeightLe.prod

设 $S$ 有限，每个 $y_i$ 有高度上界 $c_i$。对有限集归纳。空积为 $1$，用 $H=1$、所有界为 $0$。添加一个元素时，对已有乘积和新因子应用乘法引理，恰得到 $\prod_{i\in S}y_i$ 的高度上界 $\sum_{i\in S}c_i$。 [Lean 源码 · 有限集归纳](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=55#L52)

### L59 HeightLe.pow

若 $y$ 有高度上界 $c$，在含 $n$ 个元素的有限指标集上对同一个 $y$ 应用有限乘积公式，便得到 $y^n$ 的上界 $nc$。$n=0$ 时就是空积。 [Lean 源码 · 有限乘积的特例](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=60#L57)

## 常量族的高度

### L65 HeightLe.nonneg

**命题。** 若常量族 $1$ 有高度上界 $c$，则 $c\ge0$。

**证明。** 取高度见证 $H\ne0,\alpha,e_p$。把第二条应用于 $p=2$，得到 $H$ 在所有到 $\overline{\mathbb Q}_2$ 的域同构下的绝对值有共同上界，故 $H$ 是代数数。这里引用已有的代数性判据。令 $K=\mathbb Q(H)$、$d=[K:\mathbb Q]$、$q=N_{K/\mathbb Q}(H)\ne0$。 [Lean 源码 · 固定一个素数得代数性](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=68#L65) · [引用引理 · 一致局部有界性](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l17-isalgebraic_of_padic)

将 $q$ 在 $\mathbb C$ 或 $\overline{\mathbb Q}_p$ 里写成 $H$ 的 $d$ 个嵌入值的乘积。每个 $K$ 的嵌入可扩张为相应的复自同构或域同构，从而

$$
\frac{\log|q|}{d}\le\alpha,\qquad
\frac{\log|q|_p}{d}\le e_p .
$$

先取 $M$ 足够大以包含 $q$ 的所有有限位贡献，并超过高度见证的阈值。对有理数 $q$ 用乘积公式并除以 $d$，便有 $0\le\alpha+\sum_{p<M}e_p\le c$。 [Lean 源码 · 用域范数汇总各嵌入](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=77#L69) · [引用引理 · 扩张嵌入](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l38-exists_ringequiv_extend)

[Lean 源码](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=77#L65)
