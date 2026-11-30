# 算术几何主不等式的参数与预算

### L15 Parameters.c

令 $P_0=\Phi_{N_0}$ 为分圆多项式，$C$ 为共轭喷射生成元存在定理里的常数。固定早期尺度需要的常数为

$$
C+2d+6+N_0+|\ell_d|
+\sum_{\xi\text{ 为本原 }N_0\text{ 次单位根}}\bigl|\log|P_0'(\xi)|\bigr|,
$$

其中 $\ell_d$ 是 Chowla–Selberg 常数。 [Lean 源码 · 只依赖初始参数的常数](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=17#L12)

### L22 Data

一组可用数据记录实数尺度 $L_X=\log x,L_B=\log b,L_{X_1}=\log x_1$ 及自然数 $s,m,r$。尺度须满足

$$
10^{12}P.c\le\log L_B,\quad
100\log L_B\le L_X,\quad
10^6L_X\le L_{X_1},\quad
10^6L_{X_1}\le L_B,\quad
6\log L_{X_1}\le\log L_B .
$$

$s\le32L_X$，$m$ 介于 $\sqrt{x}$ 和 $2\sqrt{x}$，$r$ 介于 $x^5$ 和 $3x^5$，这些区间都包含端点。存在自然数 $e$，使 $m=2^{e+1}$ 且 $s=22(e+1)$。此外，$r$ 是一个正指数的 $3$ 的幂。 [Lean 源码 · 对数尺度与两个整数秩](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=34#L22)

对导子 $N_1$ 的每个同时整除 $N_0\,3^{\lfloor\log_3s\rfloor+5}$ 的因子，厚位点的位点类都是 $-1$。厚位点还满足一个三项条件。记 $\phi$ 为取模 $2^s$ 的位点类映射。若 $0<i<j\le324s$，三个厚位点 $\sigma,\tau,\rho$ 满足 $\phi(\tau/\sigma)^j=\phi(\rho/\sigma)^i$，则 $\phi(\tau/\sigma)=1$。 [Lean 源码 · 厚位点的剩余类和三项条件](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=37#L35)

另给两个不同的素数 $g_0,g_1$，都在 $[b^{10},b^{11}]$ 内，模 $N_1d$ 为 $1$，且 $M_\omega^2\mid g_i-1$。二次域的整数 $\pi_G$ 满足 $\pi_G\overline{\pi_G}=g_0g_1$。最后，任取 $100L_B\le U\le2^s$，都要有一个素数 $p\equiv1\pmod{M_\omega^2}$，其对数在 $[U,U+\sqrt{L_B}]$ 中。这使后续可以按高度需求选择层素数。 [Lean 源码 · 指定素数与短区间素数条件](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=45#L38)

[Lean 源码](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=45#L22)

### L52 Data.x

第一个解析截断尺度为 $x=\exp(L_X)$。 [Lean 源码 · 从对数读出 $x$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=52#L51)

### L55 Data.x₁

第二个解析截断尺度为 $x_1=\exp(L_{X_1})$，稍后用来给非厚位点设权。 [Lean 源码 · 从对数读出 $x_1$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=55#L54)

### L58 Data.b

构造用的尺度为 $b=\exp(L_B)$。 [Lean 源码 · 从对数读出 $b$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=58#L57)

### L62 Data.E

按数据中的指数 $s$，取 $E=K(\zeta)$，其中 $K=\mathbb Q(\sqrt{-d})$，$\zeta$ 是本原 $N_1$ 次单位根。$E$ 从参数域取得数域、特征零和 CM 域结构。 [Lean 源码 · 由指数选数域](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=62#L60)

### L66 Data.Φ

$\Phi$ 是 $E$ 的无穷位点集。在本构造中，它通过 $E/K$ 的 Galois 群识别为 $(\mathbb Z/N_1\mathbb Z)^\times$，因此可以对位点使用乘法和位点类。 [Lean 源码 · 无穷位点所用类型](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=66#L64) · [位点与剩余类的识别](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l127-parametersgalofplace "从这组定义或引理的第一条中文小节开始")

### L69 Data.N₁

按指数 $s$ 取导子 $N_1=3^{\lfloor\log_3 s\rfloor+5}2^s N_0$。 [Lean 源码 · 数据的导子](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=69#L68) · [塔的导子公式](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l41-towerdeg "从这组定义或引理的第一条中文小节开始")

### L72 Data.f

$f$ 是 $E$ 的无穷位点数。 [Lean 源码 · 无穷位点数](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=72#L71)

### L75 Data.cycloConductor

将 $N_1d$ 作为容纳 $E$ 的分圆域的导子。它同时包含 $K$ 的导子和所添单位根的阶。 [Lean 源码 · 分圆导子](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=75#L74) · [嵌入分圆域的证明](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l20-dataalgebramap_mem_cyclofield)

### L78 Data.rootDisc

取 $E$ 的根判别式 $|\Delta_E|^{1/[E:\mathbb Q]}$。 [Lean 源码 · 根判别式](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=78#L77)

### L82 Data.k

最初的秩参数为 $k=(r+1)-m$，差在自然数中计算。 [Lean 源码 · 秩 $k$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=82#L80)

### L85 Data.t

提升所用的秩差尺度为 $t=5r$。 [Lean 源码 · 秩差 $t$](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=85#L84)

### L88 Data.roundUp

定义 $\operatorname{roundUp}(y)=N_1\max(0,\lceil y/N_1\rceil)$，即不小于 $y$ 的最小自然数倍数 $N_1k$。 [Lean 源码 · 按导子向上取整](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=88#L87)

### L92 Data.h₂

相邻整数权的半间隔取 $h_2=r^8$。 [Lean 源码 · 权的半间隔](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=92#L90)

### L95 Data.h

完整权间隔为 $h=2h_2$。 [Lean 源码 · 权间隔](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=95#L94)

### L98 Data.reducedHalfGap

从 $h_2$ 扣去 $\lfloor(t+1)/2\rfloor$，其中差按自然数截为零。 [Lean 源码 · 扣除后的半间隔](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=98#L97)

### L101 Data.a

阶数截断 $a=\operatorname{roundUp}(xb)$。因此 $a$ 是不小于 $xb$ 的最小 $N_1$ 的倍数。 [Lean 源码 · 阶数截断](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=101#L100)

### L105 Data.b₁

厚位点的基准整数权为 $b_1=\operatorname{roundUp}(a/x)$。 [Lean 源码 · 厚位点基准权](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=105#L103)

### L109 Data.b₂

其余位点的基准整数权为 $b_2=\operatorname{roundUp}(a/x_1)$。 [Lean 源码 · 非厚位点基准权](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=109#L107)

### L113 Data.placeOfInt

整数 $j$ 与 $N_1$ 互素时，取对应于其模 $N_1$ 单位类的无穷位点。否则取位点群的单位元，使此映射对全体整数都有定义。 [Lean 源码 · 从整数到位点](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=113#L111)

### L116 Data.n

第 $j$ 层的秩为 $n_j=k+j(t+1)$。 [Lean 源码 · 各层秩的公式](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=116#L115)

### L119 Data.posRank

$W_j$ 的正号基向量数取 $k+j-1$，差在自然数中计算。 [Lean 源码 · 正号方向数](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=119#L118)

### L121 指定素数的素性实例

数据本身包含 $(D.g_j)$ 的素性证明。将这个字段作为类型类实例，使局部域和群阶引理可以直接使用它。 [Lean 源码 · 从数据取素性见证](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=121#L121)

### L124 Data.gProd

记 $g=g_0g_1$。两个因子都是素数，均非零，故 $g$ 非零。 [Lean 源码 · 两个指定素数的乘积](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=124#L123)

### L127 Data.tops

顶位点是模 $N_0$ 位点类为 $1$ 的无穷位点，全体组成有限集合。 [Lean 源码 · 顶位点的定义](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=127#L126)

### L131 Data.w

在无穷位点 $\sigma$ 先按是否厚位点取 $b_1$ 或 $b_2$，再加 $jh+h_2$，得到第 $j$ 层整数权 $w_j(\sigma)$。 [Lean 源码 · 各层整数权](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=131#L129)

### L134 Data.nominalWeight

名义权为实数，厚位点用 $a/x$，其余位点用 $a/x_1$。它与各自向上取整之前的基准权一致。 [Lean 源码 · 名义权](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=134#L133)

### L138 Data.primeSum

对实数 $y$ 和位点 $\sigma$，记 $w$ 为名义权。素数幂和为

$$
\operatorname{Ask}(y,\sigma)=
\sum_{1\le\nu\le a}
\lambda_{d,1}(\nu)
\max\left(\frac y\nu-w\bigl(\operatorname{placeOfInt}(-\nu)\sigma\bigr),0\right).
$$

正部来自按各位点权切去低阶喷射，$\lambda_{d,1}$ 在 $\nu$ 处使用 von Mangoldt 权与二次特征标。 [Lean 源码 · 按位点权截断的素数幂和](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=139#L136) · [素数幂权重的定义](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l25-lambdaclass)

### L143 Data.budget

总误差预算取 $\mathcal B=fa(\log b)^3$。 [Lean 源码 · 总预算](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=143#L141)

### L147 Data.jetSize

令 $\Omega=P.\mathrm{bigOmega}(s)$。第 $j$ 阶喷射的对数尺度量是 $\log(j!)-j\log(\Omega/g)$。 [Lean 源码 · 阶乘和体积归一化](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=147#L145)

### L151 Data.dirCost

对每个无穷位点 $\sigma$，用第零层整数权 $w_0(\sigma)$ 计算喷射尺度，再扣除名义权 $w(\sigma)$ 处的素数幂和。对位点求和，得到一个方向的代价

$$
\mathsf U=\sum_\sigma\bigl(\operatorname{jetSize}(w_0(\sigma))-\operatorname{Ask}(w(\sigma),\sigma)\bigr).
$$

[Lean 源码 · 单方向代价](/?file=src%2FNew%2FData%2FAdmissibleData.lean&view=source&end=151#L149)
