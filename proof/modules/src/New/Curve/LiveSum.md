# 局部整除、Frobenius 配对与权的列数

## 局部整除所用的量

### L19 Data.localAsk

记 $\omega_p=(1-\chi_K(p))/2$，以 $(-p^e)\sigma$ 表示第 $e$ 个 Frobenius 伙伴。对起始次数 $y$ 取

$$
\operatorname{ask}_p(y,\sigma)
=\omega_p\sum_{\substack{e\ge1\\ e\ \mathrm{odd}\ \text{或}\ p=d}}
\left(\frac{y}{p^e}-w((-p^e)\sigma)\right)^+ .
$$

每个正部计算按 $p^e$ 折算的次数超过伙伴名义权的部分。分裂时 $\omega_p=0$。[Lean 源码 · 逐位点的局部要求](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=20#L17)

### L24 Data.forcedPart

在每个无穷位以其名义权 $w(\sigma)$ 作 L19 的输入，再对所有无穷位求和，得到 $F(p)$。[Lean 源码 · 强制整除量](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=24#L22)

### L28 Data.gain

将顶部位点从次数 $a$ 得到的要求，与 $k$ 倍的 $F(p)$ 相加，再乘链长 $m$。这是整条提升链在 $p$ 的目标估值增量。[Lean 源码 · 公式](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=28#L26)

### L32 Data.IsSmallNonsplit

记录 $p<x_1$ 且 $\chi_K(p)\ne1$。对素数，这意味着它低于阈值并且在基虚二次域中惰性或分歧。[Lean 源码 · 定义](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=32#L30)

### L35 Data.IsShortPrime

在后续估值中，把满足 $p\equiv1$ 或 $-1\bmod m$ 的素数作为需要额外预算的情形。定义以 $m\mid p-1$ 或 $m\mid p+1$ 表示。[Lean 源码 · 同余判据](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=35#L34)

### L39 Data.loss

局部误差的基本单位为 $fa(\log b)^2/p$。当 L35 成立时，将此单位乘 $m$。[Lean 源码 · 两种损失单位](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=39#L37)

### L42 Data.ceilLogM

对 $p>1$，取最小自然数 $r_p$ 使 $p^{r_p}\ge m$。[Lean 源码 · 上取整对数](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=42#L41)

### L46 Data.deltaP

以 $r_p$ 为 L42 的指数，记录 $\delta_p=r_p f(n_m+r_p)$，其中 $n_m$ 为最后一层的秩。[Lean 源码 · 定义](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=46#L44)

### L49 Data.jetCeil

取总次数阈值 $j_p=\lceil 2mfa/p\rceil$。[Lean 源码 · 自然数上取整](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=49#L48)

### L53 Data.o₀

在基础模 $N_0$ 的位点类群中，取由 $-p$ 给出的类的阶。若 $p$ 与 $N_1$ 互素，这就是 $-p$ 在 $(\mathbb Z/N_0)^\times$ 中的乘法阶。[Lean 源码 · 阶的定义](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=53#L51)

### L57 Data.IsServed

要求 $p$ 惰性、避开 L35 的两种同余，并且 L53 的乘法阶是奇数且至多 $r_p$。此时在允许的指数范围内存在奇数 $e$ 使 $-p^e\equiv1\bmod N_0$。[Lean 源码 · 四项条件](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=57#L55)

### L61 Data.IsCollision

给定例外位点集合 $V$，若 $e>0$、$e$ 为奇数或 $p=d$，并且 $\tau$ 与 $(-p^e)\tau$ 都是 $V$ 之外的顶部位点，则这一对仍发生配对碰撞。[Lean 源码 · 两端位点条件](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=62#L59)

### L65 Data.collisionSum

对每个符合 L61 的 $(\tau,e)$ 加上 $a/p^e$，对无穷位和指数求和。[Lean 源码 · 碰撞总量](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=65#L64)

### L69 couplingCount

在位点 $\sigma$ 记 $t_\sigma$ 为高度一的列数，在例外位点改取零。记 $r_\sigma$、$B_\sigma$ 分别为低于目标秩的其他列数和其所含盒数。对 $\sigma$ 与 $\sigma'$ 的第 $e$ 个 Frobenius 配对，计入

$$
\min(t_\sigma/p^e,r_{\sigma'}+t_{\sigma'})
+r_\sigma/p^e+\min(B_\sigma/p^e,B_{\sigma'}).
$$

两个最小值对应可在任一端施加的线性约束。[Lean 源码 · 三项计数](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=73#L67)

## 每个高度的列数

### L77 Data.κ

顶部位点有 $a$ 个高度一列，其他位点的高度一列数为零。高度 $k$ 取 $w_1(\tau)-\lfloor(k+t+1)/2\rfloor$ 个。高于 $k$ 且同余 $k\bmod(t+1)$ 的高度取间隙参数减 $t+1$ 个，其他高度取零。[Lean 源码 · 分段定义](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=78#L75)

### L80 Data.κ_le

要证明将高度一的值替换为 $a$ 后，各高度的列数都有统一上界。若 $h=1$，左侧恰为 $a$，而右侧包含 $a$，其余项非负。若 $h\ne1$ 且 $h=k$，列数是 $w_1(\tau)$ 减去一个非负整数后的自然数差，因此不超过 $w_1(\tau)$。若 $h>k$ 且 $h-k$ 可被 $t+1$ 整除，列数为 $h_{\rm gap}-(t+1)$，不超过间隙 $h_{\rm gap}$。其余高度的列数为零。因此在所有分支，所取的列数至多为

$$
\mathbf 1_{h=1}a+\mathbf 1_{h=k}w_1(\tau)+h_{\rm gap}.
$$

[Lean 源码 · 展开列数的分段定义并比较每个分支](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=81#L75)

### L85 Data.lastEntry

初始行列式指数为零。第 $j>0$ 层、位点 $\tau$ 的行列式指数是 $\lfloor n_{j-1}/2\rfloor-w_j(\tau)$。[Lean 源码 · 分段指数](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=85#L83)

### L89 Data.keptColumns

在通向 $Y_m$ 的分支中，若高度 $h\ge k$ 且 $h\equiv k\bmod(t+1)$，保留该高度的 $\mathrm{reducedHalfGap}$ 列；其余高度无保留列。[Lean 源码 · 保持高度的列数](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=89#L87)

### L92 Data.columnsY

在 $Y_m$ 的高度 $h$，有原来高度 $h$ 的保留列，再加原高度 $h+1$ 中没有保留的列。将这两部分相加，得到分支后的列数。[Lean 源码 · 分支列数](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=92#L91)

## 惰性或分歧素数处的几何级数

### L96 hasSum_live_inv_pow

设 $d,p$ 是素数，令 $\chi=\chi_K(p)\ne1$。若 $p$ 惰性则 $\chi=-1$，选取奇数指数 $e\ge1$；若 $p=d$ 则 $\chi=0$，选取全部 $e\ge1$。所以对 $e\ge1$，用

$$
\frac{1-\chi^e}{1-\chi}
$$

表示该指数是否被选。由于 $p\ge2$，两个公比 $1/p$、$\chi/p$ 的绝对值都小于 $1$，逐项求和即得

$$
\sum_{\substack{e\ge1\\ e\ \mathrm{odd}\ \mathrm{or}\ p=d}}\frac{c}{p^e}
=\frac{c}{1-\chi}\left(\frac1{p-1}-\frac{\chi}{p-\chi}\right).
$$

[数学证明 · 二次特征标的三种取值](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l69-chik_cases) · [Lean 源码 · 由两个收敛的几何级数筛出需要的指数](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=102#L94)

最后代入局部权 $\rho_p$。在 $\chi=-1$ 时，$\rho_p=1/(p^2-1)$，并且

$$
\frac1{p-1}-\rho_p
=\frac12\left(\frac1{p-1}+\frac1{p+1}\right).
$$

在 $\chi=0$ 时，$\rho_p=1/(2(p-1))$，于是左侧为 $1/(2(p-1))$。两种情况下，几何级数之和都可写为 $\frac{2c}{1-\chi}\bigl(\frac1{p-1}-\rho_p\bigr)$。 [两种素数处的 $\rho_p$](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l63-primenorm "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 将几何级数改写为局部权的公式](/?file=src%2FNew%2FCurve%2FLiveSum.lean&view=source&end=102#L96)
