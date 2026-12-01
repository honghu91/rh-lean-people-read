# 循环 Frobenius 扭转的多项式模型

## 字母、矩阵与单项式权

### L21 twoBlock

给定 $r$，将坐标 $b\in\{0,\ldots,k-1\}$ 分成两个块。$b<r$ 标记为 $0$，其余标记为 $1$。这是定义相应抛物旗标及 parahoric 子群的分块。 [Lean 源码 · 两个坐标块](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=21#L20)

### L25 TwistingData

给定两环 $W,R$ 及循环字母集 $\mathbb Z/L$，扭转数据含素数 $p$、正幂尺度 $P_0=p^{o_0}\ge5$、各字母上的环映射 $\iota_s:W\to R$ 和平方根 $\varpi^2=p$。另给定交替的布尔标记 $\epsilon_s$，使 $\epsilon_{s+1}=\neg\epsilon_s$，要求相邻映射满足 $\iota_{s+1}(x)\equiv\iota_s(x)^{P_0}\bmod p$，且 $W$ 的剩余域有 $P_0^L$ 个元素。 [Lean 源码 · 扭转数据的各个公理](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=34#L23)

### L42 TwistingData.P

记 $P_0=p^{o_0}$，即一次字母移动对应的 Frobenius 幂。 [Lean 源码 · 一次移动的素数幂](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=42#L41)

### L45 TwistingData.q

记 $q=P_0^L$。这是剩余域的基数，也对应走完一整圈所用的 Frobenius 幂。 [Lean 源码 · 循环长度与剩余域基数](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=45#L44)

### L49 TwistingData.map

给定环同态 $\phi:R\to R'$，将所有 $\iota_s$ 后复合 $\phi$，并把 $\varpi$ 换成 $\phi(\varpi)$。环同态保持平方、幂与整数系数，因此保留平方根条件和模 $p$ 的 Frobenius 同余。剩余域及字母标记仍由同一个 $W$ 与字母集给出。 [Lean 源码 · 把扭转数据沿环同态送出](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=51#L47)

### L55 TwistingData.letterMatrix

对 $g\in\mathrm{GL}_k(W)$，在偶字母 $s$ 上取 $g_s=\iota_s(g)$，在奇字母上取 $g_s=\iota_s((g^{-1})^{\mathsf T})$。映射均逐矩阵元施加。逆与转置各自反转乘法次序，两者合成后仍保持乘积，所以每个 $s$ 上得到矩阵表示。 [Lean 源码 · 正向矩阵及逆转置](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=56#L53)

### L60 TwistingData.polyAction

对变量 $x_{bs}$ 作线性替换 $x_{bs}\mapsto\sum_c(g_s)_{cb}x_{cs}$，并延拓为多项式环的代数自同态。每个字母只与同字母的变量混合，把全部矩阵按字母放成块对角矩阵即可同时实现这些替换。 [Lean 源码 · 按字母取块对角的线性代入](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=61#L58)

### L65 TwistingData.letterRep

限制到每个字母都为 $n$ 次的多齐次多项式。按字母张量分解后，第 $s$ 个分量作用为 $\operatorname{Sym}^n(g_s)$；全矩阵是这些矩阵的 Kronecker 积。 [Lean 源码 · 各字母对称幂的张量表示](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=66#L63)

### L70 TwistingData.deepIndicator

在偶字母上把第二块 $b\ge r$ 的变量标记为深变量，在奇字母上把第一块 $b<r$ 的变量标记为深变量。深变量的指标为 $1$，其他指标为 $0$。 [Lean 源码 · 由字母奇偶和坐标块确定指标](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=70#L68)

### L74 TwistingData.depth

单项式的深度是它在全部深变量上的指数之和，即指数向量与上一条指标向量的点积。 [Lean 源码 · 用深变量指标对指数加权](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=74#L72)

### L77 TwistingData.rootVar

对坐标对 $(a,a')$，在偶字母 $s$ 上取 $(a',s)$，在奇字母 $s$ 上取 $(a,s)$。交换 $a,a'$ 得到另一个根变量。 [Lean 源码 · 按字母奇偶选坐标](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=77#L76)

### L81 TwistingData.excessWeight

固定字母 $i$。令 $u_s$、$\bar u_s$ 分别是 $(a,a')$ 与 $(a',a)$ 选出的变量，并以 $[s-i]_L$ 表示循环差的最小非负代表。对变量 $x$ 属于字母 $s$，超额权定义为

$$
\frac{P_0^{1+[s-1-i]_L}\mathbf 1_{x=u_s}
-P_0^{[s-i]_L}\mathbf 1_{x=\bar u_s}}{q}.
$$

当 $s=i$ 时，正项指数绕回 $L$，因而正项的权为 $1$。 [Lean 源码 · 两个根变量上的循环加权](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=82#L79)

### L86 TwistingData.translatesIn

给定 Levi 子群、理想 $I$ 和指定的单项式集 $B$，取所有这样的系数向量 $F$。对 Levi 中任一 $g$，$\rho(g)F$ 的每个 $B$ 坐标都属于 $I$。条件由一族线性映射到商环 $R/I$ 的坐标为零给出，故这些向量组成子模。 [Lean 源码 · 对全部 Levi 平移施加坐标整除](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=87#L84)

### L91 TwistingData.excessCond

取分块点为 $a'$ 的 Levi 子群。凡单项式相对于某字母 $i$ 的超额权大于 $h$，要求其系数在每次 Levi 平移后均属于 $I$。按上一条的构造取满足这些限制的子模。 [Lean 源码 · 在超过阈值的超额权上筛选](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=92#L89)

### L96 TwistingData.deepForms

深度至少为 $d$ 的形式空间要求对每个 $g\in\mathrm{GL}_k(W)$，$\rho(g)F$ 中深度小于 $d$ 的全部系数为零。取零理想及包含全部坐标的单块 Levi，即是上一构造的特例。 [Lean 源码 · 全群平移后的低深度系数消失](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=96#L94)

## Frobenius 同余与坐标公式

### L103 TwistingData.one_lt_P

数据给出 $P_0\ge5$，因此把 $P_0$ 读成实数后仍有 $P_0>1$。 [Lean 源码 · 由下界得到严格正性](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L103)

### L105 TwistingData.one_lt_q

循环长度 $L$ 非零，而 $P_0>1$，所以 $q=P_0^L>1$。 [Lean 源码 · 比较正整数幂](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L105)

### L108 TwistingData.frobenius_pow_congr

对步数 $n$ 归纳。$n=0$ 时两项相同。已经有 $\iota_{s+n}(x)\equiv\iota_s(x)^{P_0^n}\bmod p$。对两边取 $P_0$ 次幂保持同余，再用相邻字母的基本同余，所以 $\iota_{s+n+1}(x)\equiv\iota_s(x)^{P_0^{n+1}}\bmod p$。 [Lean 源码 · 迭代相邻字母的 Frobenius 同余](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=109#L107)

### L114 TwistingData.w_ne_zero

在特征零环中素数 $p$ 的像非零。若 $\varpi=0$，则 $\varpi^2=p$ 会推出 $p=0$，故 $\varpi\ne0$。 [Lean 源码 · 通过平方根等式推出非零](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L114)

### L117 TwistingData.finite_residueField

剩余域的自然数基数等于正整数 $P_0^L$。Lean 的自然数基数对无限类型取零，所以该等式给出剩余域有限。 [Lean 源码 · 用正的自然数基数得到有限性](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L117)

### L119 TwistingData.p_dvd_letterMatrix_of_mem_parahoric

设 $g$ 属于指定旗标的 parahoric。对偶字母，跨相应块的矩阵元 $x=g_{ij}$ 在 $W$ 的剩余域为零；对奇字母，用 $g^{-1}$ 仍在 parahoric，再转置取 $x=(g^{-1})_{ji}$，此时块比较方向反转。走完整个字母循环，由迭代同余得

$$
\iota_s(x)\bigl(1-\iota_s(x^{q-1})\bigr)\equiv0\bmod p .
$$

$x$ 在极大理想中且 $q>1$，故 $1-x^{q-1}$ 为单位。其像 $1-\iota_s(x^{q-1})$ 仍为单位，消去这一因子得到 $p\mid\iota_s(x)$，恰是所需的扭转矩阵元。 [迭代 Frobenius 同余](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l108-twistingdatafrobenius_pow_congr) · [Lean 源码 · 由旗标约束和循环 Frobenius 同余消去单位](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=124#L119)

### L128 TwistingData.polyAction_X

将块对角代入作用于一个变量 $x_{cs}$。只有同一个字母块内的矩阵元可能非零，所以结果是 $\sum_b(g_s)_{bc}x_{bs}$。 [Lean 源码 · 展开一个变量上的矩阵作用](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=129#L126)

### L131 TwistingData.diagonal_pow_depth

给每个深变量乘 $x$，其余变量乘 $1$。一个单项式的总乘数等于各深变量贡献的乘积，也就是 $x^{\mathrm{depth}}$。按字母拆开，这同时是各字母对角阵的 $n$ 次对称幂的 Kronecker 积。比较每个单项式坐标即得矩阵等式。 [Lean 源码 · 比较单项式上的对角因子](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=133#L131)

### L137 TwistingData.polyAction_polyOfCoeffs

把每个单项式写成各字母单项式的乘积。代入保持各字母的次数，因此在每个字母的 $n$ 次单项式基中展开，其系数矩阵为 $\operatorname{Sym}^n(g_s)$。相乘得到 Kronecker 积，再用线性性在原系数向量上求和，所以多项式代入对应矩阵乘法 $F\mapsto\rho(g)F$。 [Lean 源码 · 按字母分解并用齐次多项式展开](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=140#L135)

### L142 TwistingData.letterRep_map

换标量后，$\iota_s(g)$ 或 $\iota_s((g^{-1})^{\mathsf T})$ 的系数都逐项经 $\phi$ 映射。对称幂和 Kronecker 积的各矩阵元由加法和乘法构成，所以这等于在原表示矩阵上逐项作用 $\phi$。 [Lean 源码 · 表示矩阵与换标量相容](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source#L142)

### L144 TwistingData.one_add_val_sub_one_sub

令 $d=[s-i]_L$。若 $d>0$，则 $[s-1-i]_L=d-1$；若 $d=0$，减一后代表为 $L-1$。所以 $1+[s-1-i]_L$ 分别为 $d$ 或 $L$。 [Lean 源码 · 分零差与非零差计算最小非负代表](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=145#L144)

### L147 TwistingData.five_mul_P_pow_le_q

由 $5\le P_0$ 和 $[s]_L+1\le L$，有 $5P_0^{[s]_L}\le P_0^{[s]_L+1}\le P_0^L=q$。 [Lean 源码 · 比较指数及底数](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=148#L147)

### L150 TwistingData.excessWeight_mem_Icc

超额权的正项介于 $0$ 和 $1$，因为幂指数至多为 $L$。被减的项介于 $0$ 和 $1/5$，因为 $5P_0^{[s-i]_L}\le q$。两项相减，故超额权在 $[-1/5,1]$ 内。 [五倍 Frobenius 幂的上界](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l147-twistingdatafive_mul_p_pow_le_q) · [Lean 源码 · 分别限制两项并比较端点](/?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean&view=source&end=152#L150)
