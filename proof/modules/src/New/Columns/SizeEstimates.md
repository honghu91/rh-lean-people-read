# 提升链的行长、类数与误差预算

### L20 Data.heightPerRow

每一行的对数高度账目记作

$$
H=m\left[\sum_{\tau\in\mathcal T}\bigl(\operatorname{st}(a)-\operatorname{Ask}(a,\tau)\bigr)+kU\right]
  -|\mathcal T|a\log N.
$$

其中 $\mathcal T$ 是顶位点集，$\operatorname{st}$ 是导数阶乘的对数尺度，$\operatorname{Ask}$ 记录有限素数处要求的整除，$U$ 是每个方向的费用。最后一项单独计入层素数 $N$。 [Lean 源码 · 高度的各项定义](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=21#L18) · [导数尺度与方向费用](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l134-datanominalweight "从这组定义或引理的第一条中文小节开始")

### L25 Data.nonsplitPrimes

这个有限集只含满足 $p<x_1$ 及 $\chi_K(p)\ne1$ 的有理素数，即 $K$ 中的惰性或分歧素数。对于自然数 $p$，$p<x_1$ 等价于 $p<\lceil x_1\rceil$，故可以用自然数有限区间来筛选。 [Lean 源码 · 有限筛选条件](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=25#L23)

### L29 Data.primeSum_eq_sum_localAsk

固定 $y\le a$ 和位点 $\tau$。$\operatorname{Ask}(y,\tau)$ 的被加数是

$$
\Lambda(\nu)(1-\chi_K(\nu))
\bigl(y/\nu-w(\operatorname{place}(-\nu)\tau)\bigr)_+.
$$

由于名义权 $w$ 处处至少为 $a/x_1$，当 $\nu\ge x_1$ 时正部为零。由 $\lceil x_1\rceil\le a$，原和包含所有可能非零的项。$\Lambda$ 只在正指数的素数幂上非零，所以改按 $\nu=p^e$ 求和，此时 $\Lambda(\nu)=\log p$。 [Lean 源码 · 截断被加数并按素数幂重排](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=35#L27)

若 $p$ 分裂，$1-\chi_K(p)^e=0$。若 $p$ 惰性，该因子在奇数 $e$ 为 $2$、偶数 $e$ 为 $0$。若 $p$ 分歧，该因子恒为 $1$。所以每个素数的贡献恰为 $2\operatorname{ask}_p(y,\tau)\log p$，$p\ge\lceil x_1\rceil$ 的贡献全为零。由此对任意 $U\ge\lceil x_1\rceil$ 都可在 $p<U$ 上求和。 [Lean 源码 · 代入三种分裂情形](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=39#L36) · [局部要求的定义](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l19-datalocalask)

[Lean 源码](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=39#L29)

### L43 Data.diagramWeight_le_by_index

第 $i$ 行的长度是 $\sum_{i<h<n_{j+1}}\kappa_\tau(h)$，因为高度为 $h$ 的列恰经过前 $h$ 行。高度 $1$ 只在首行出现，贡献 $\kappa_\tau(1)$。高度 $k$ 只在 $i<k$ 时出现，贡献至多 $w_1(\tau)=w_0(\tau)+h_{\rm gap}$。若 $i=0$，可用 $w_0(\tau)\le b_1+b_2+h_2$，故这项至多 $b_1+b_2+2h_{\rm gap}$。其余高度各贡献至多 $h_{\rm gap}$。由 $j<m$，高度数不超过 $n_m$；最后用 $(n_m+2)h_{\rm gap}\le h_2^2$ 吸收统一余项。于是首行至多 $\kappa_\tau(1)+b_1+b_2+h_2^2$，$0<i<k$ 时至多 $w_0(\tau)+h_2^2$，其余行至多 $h_2^2$。 [Lean 源码 · 对各高度拆项并吸收误差](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=48#L41) · [权的高度分布](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l77-data%CE%BA "从这组定义或引理的第一条中文小节开始")

### L50 Data.norm_map_star_piG_sq

因为虚二次域 $K$ 在 $\mathbb Q$ 上正规，任一复域自同构 $\sigma$ 在 $K$ 上是恒等或二次共轭，故 $\overline{\sigma(\bar\pi_G)}=\sigma(\pi_G)$。将二者相乘，并用 $\pi_G\bar\pi_G=g_0g_1$，得 $|\sigma(\bar\pi_G)|^2=g_0g_1$。 [Lean 源码 · 对二次域中的范数恒等式施加嵌入](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=51#L50)

### L55 Data.jetSize_le_add

令 $q=\Omega/g_{\rm Prod}>0$。数据给出 $q\le1$，所以 $\operatorname{st}(l)=\log(l!)-l\log q$ 随自然数 $l$ 单调。若 $l\le r+e$，先放宽到 $r+e$，再用

$$
\log((r+e)!)-\log(r!)=\sum_{i=1}^e\log(r+i)
\le e\log(r+e+1).
$$

线性项的增量为 $-e\log q$，相加得到所需的不等式。 [Lean 源码 · 阶乘分解及对数增量](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=60#L53)

### L64 Data.card_stdClasses_le_exp_mul_log

设秩 $n\le 2n_m$，给定的层子群 $K$ 包含模正整数 $G$ 的主层。每个最大紧层 $K_0$ 的双陪集先取一个代表，再乘 $K_0$ 中模 $K_0\cap K$ 的陪集代表，就会覆盖所有 $K$ 层双陪集。因此类数至多是最大紧层类数乘 $[K_0:K_0\cap K]$。主层是约化映射的核，于是 $[K_0:K_0\cap K]\le[K_0:K(G)]$，后者至多为模 $G$ 的 $n$ 阶矩阵总数 $G^{2fn^2}$。 [Lean 源码 · 双陪集满射、相对指数及剩余矩阵计数](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=71#L62)

记圆分导子为 $N_{\rm cyc}$。它在微分理想中，故短基类数估计给出最大紧层类数至多 $(1+2(6N_{\rm cyc}(fn)^2)^3)^{4fn^2}$。对两因子的乘积取对数，得到

$$
4fn^2\log\bigl(1+2(6N_{\rm cyc}(fn)^2)^3\bigr)+2fn^2\log G.
$$

代入 $n\le2n_m$ 后，数据的尺度界分别控制常数项及 $\log G$ 的系数，使二者各不超过 $x^{29}$。取指数得到 $\#\mathrm{StdClasses}(K)\le e^{x^{29}(1+\log G)}$。 [数学证明 · 短基类数估计](/proof/notes?file=src%2FNew%2FCore%2FClassCountBound.lean#l14-spacecard_classes_le) · [Lean 源码 · 代入等级和尺度界](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=73#L69)

[Lean 源码](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=73#L64)

### L75 Data.card_stdClasses_le_exp

由于 $g_{\rm Prod}N=(\bar\pi_G\pi)(\pi_G\bar\pi)$，模 $g_{\rm Prod}N$ 的主层包含于模 $\bar\pi_G\pi$ 的主层，从而包含于给定 $K$。前一估计适用于 $G=g_{\rm Prod}N$ 和 $n\le n_m$。再由尺度比较 $x^{29}(1+\log(g_{\rm Prod}N))\le x^{30}$ 得类数上界 $e^{x^{30}}$。 [Lean 源码 · 通过整除比较两层并代入类数界](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=79#L75)

### L83 Data.allowedLoss

若 $p<x_1$ 且为非分裂素数，容许损失为 $3\operatorname{loss}(p)$，其中短素数的损失多一个 $m$ 因子。否则若 $p=N$，容许损失为 $4mfb$。其余值的损失为零。 [Lean 源码 · 逐素数的误差定义](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=84#L81) · [短素数损失的定义](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l39-dataloss)

### L88 Data.sum_allowedLoss_mul_log_le

令 $L_1=\log x_1$。对于 $p<x_1$ 的非分裂素数，$\log p\le L_1$。若 $p$ 非短，取 $c=p$，损失中的分母因子是 $1/c$。若 $p$ 短，写成 $p=mc\pm1$；$p\ge2$ 给出 $1\le c\le p$ 及 $m/p\le2/c$。每个有贡献的 $p$ 因而可用 $p=c,mc-1,mc+1$ 三种形式之一对应的上界 $6fa(\log b)^2L_1/c$ 来控制。层素数 $N$ 使用第四种形式，并用尺度比较将 $4mfb\log N$ 控制在该上界取 $c=1$ 的值。 [Lean 源码 · 分四种情形并给出逐项界](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=103#L95)

按形式及 $1\le c\le\lfloor x_1\rfloor$ 对这些界求和。每一对形式和 $c$ 只对应一个数 $p$，所以覆盖全部有限和而不低估。调和和满足 $\sum_{c\le\lfloor x_1\rfloor}1/c\le1+L_1$，故总和至多为 $24fa(\log b)^2L_1(1+L_1)$；尺度条件使 $24L_1(1+L_1)\le\log b$。所得即预算 $fa(\log b)^3$。 [Lean 源码 · 按纤维重排、调和和与尺度比较](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=94#L86) · [对数尺度条件](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

[Lean 源码](/?file=src%2FNew%2FColumns%2FSizeEstimates.lean&view=source&end=103#L88)
