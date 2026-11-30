# 填充证明所用的实位 Bessel 系统

记 $o=\varrho$、$n=o+1$、$k=\dim X_0$、$r=k+2o+1$。$I$ 是 Bessel 向量的坐标集，$\deg$ 是形式次数，$b$ 是尺度，$f$ 是控制误差的正整数参数。这里给出截断、均方界和带宽条件的具体公式。 [数学证明 · 截断与各阶 Schur 界的构造](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean)

### L18 Shape.openCellConst

令 $V_j=\prod_{i=0}^{j-1}2\pi^{i+1}/i!$ 为紧酉群体积常数。定义开胞腔的归一化常数

$$
c_G=\frac{V_k}{V_r}\frac{2\pi^k}{(k-1)!}.
$$

末因子是 $\mathbb C^k$ 单位球面的面积。它与 $V_k/V_{k-1}$ 一致。 [紧酉群体积常数和球面密度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l39-spheredensity "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 开胞腔的归一化常数](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=18#L16)

### L20 Shape.openCellConst_pos

由 $k\ge1$ 及 $\pi>0$，球面面积严格为正。体积常数 $V_k,V_r$ 都是正数的有限积，因此 $c_G>0$。 [Lean 源码 · 正性由体积常数与球面密度的正性给出](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source#L20)

### L24 Shape.bandConst

带宽估计使用另一归一化常数 $\Theta=\pi^{(2o+1)k}V_k/V_r$。 [Lean 源码 · 带宽常数的定义](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=24#L22)

### L29 besselSize

设 $\mathcal S$ 为 Bessel 子群。定义 $s(y)=\inf_{h\in\mathcal S}(\|hy\|+1)$，范数是矩阵的算子范数。这样只根据整条左轨道测量 $y$ 的大小。 [Lean 源码 · 取左轨道上的范数下确界](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=29#L28) · [数学证明 · 大小函数在左轨道上不变](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l44-besselsize_bessels_mul)

### L33 InCut

称 $y$ 落在截断区内，若 $s(y)\le b^{6n+2}$。截断后的向量在该区域外为零。 [Lean 源码 · 截断区的半径](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=33#L31)

### L36 frameBox

对给定 $\rho$，框架盒要求每个框架向量 $f_a$ 经 $y^{-1}$ 后满足 $\|y^{-1}f_a\|\le\rho$。每个条件只测一根向量的 Euclidean 范数。 [Lean 源码 · 逐列控制移动框架的范数](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=36#L35)

### L40 gramDiscReal

设 $Z$ 是 $n$ 阶框架 Gram 矩阵，$D_o(Z)$ 是首 $o$ 阶主子式。实判别量为 $\mathfrak g(Z)=|\det Z|^2-|D_o(Z)|^2$。它在开胞腔中严格为正。 [Lean 源码 · 分裂参数取一的框架判别量](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=40#L38) · [数学证明 · 正判别量刻画开胞腔](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l60-mem_opencell_iff)

### L44 cellMass

对具有正判别量 $\mathfrak g$ 的胞腔，令 $d_0$ 表示传入的尺度因子。其质量上界使用

$$
\left(\frac{\rho^{9n}}{\mathfrak g}\right)^{10^5 n^4}
\frac{d_0^2}{\deg\,c_G\,(\mathfrak g/2)^{k-1}}.
$$

第一因子记录截面控制在判别量趋近零时的损失，第二因子由形式次数、胞腔测度常数和平方尺度组成。 [Lean 源码 · 单胞腔质量的完整公式](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=45#L42) · [数学证明 · 从截面和支撑得到开胞腔均方估计](/proof/notes?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean)

### L49 besselCorrelation

对群上的向量值函数 $W$ 和测度 $\mu$，相关张量在坐标 $(i,j)$ 的值为

$$
\mathcal J_W(\gamma)_{ij}
=\int W_i(y)\overline{W_j(\gamma^{-1}y)}\,d\mu(y).
$$

这是两个 Bessel 向量外积的积分。 [Lean 源码 · 按对坐标定义相关张量](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=50#L47)

### L54 SchurLe

Schur 常数为 $D$ 表示，对每个可积标量权 $\phi$，

$$
\int^-\left\|\int_{G_1}\phi(y)W(\gamma y)\,dy\right\|^2
\,d\nu(\gamma)\le D\int_{G_1}^-|\phi(y)|^2\,dy ,
$$

其中 $\nu$ 是沿幺幂子群的轨道测度。 [Lean 源码 · 加权积分的 Schur 界](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=55#L52)

### L59 HasSchurBound

要求存在连续的 Bessel 向量 $W_w$，由矩阵指标字 $w$ 编号，且 $W_\varnothing=W$。若 $\gamma'(t)=\gamma(t)X$，要求

$$
\frac{d}{dt}W_w(\gamma(t))
=\sum_{a,b}X_{ab} W_{(a,b)w}(\gamma(t)).
$$

并且对 $|w|\le2n^2$，对 $W_w$ 使用上一条 Schur 界时可取常数 $B^{2|w|}D$。 [Lean 源码 · 空字、沿曲线导数和有限阶 Schur 界](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=62#L57)

### L67 normCorrelation

对非零复数坐标族 $p=(p_0,p_1,\ldots)$，采用对应 Weyl 元 $w_o(p)$。定义归一化相关向量为 $\mathcal J_W(w_o(p)y)$ 乘

$$
\frac{\sqrt{c_G}\bigl(\sqrt{|p_o|^2-1}\bigr)^{k-1}}{|I|}
\prod_{a<o}|p_a|^{k+1+2(o-a-1)} .
$$

Haar 测度用于相关张量。权重把胞腔归一化与各坐标的幂收进向量。 [Lean 源码 · 相关张量沿 Weyl 元平移后乘权](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=69#L64)

### L74 HasBandLimits

对截断向量 $W$，带宽条件要求一族 $J_i(p,q)$ 组成复数上的筛系统，零层有 $\|J_0\|\le(1+b^{-10})/\deg$。用 $\ell_m(t)=t^m\min(1,t)^6$ 记阻尼幂。头部权是 $\ell_{n^6}$ 作用于若干坐标部分积的模之倒数后相乘，频率界使用 $\Theta b^{2000n^9}\ell_{k-n^7}(|\xi|^{-1})$，其中下标中的减法按自然数计算。当 $p,q$ 的末坐标相同，并由同一个 $\sigma\in U(X_0\oplus\mathbb C z)$ 的框架 Gram 末项实现时，最高层 $J_n(p,q)$ 必须等于两个归一化相关向量的内积。 [数学说明 · 筛系统的递推、正性和离对角界](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l81-sievesystem) · [Lean 源码 · 具体频率权和最高层 Gram 内积](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=77#L71)

### L80 Side

两种取值分别表示完整 Bessel 函数与经过截断的函数。 [Lean 源码 · 完整与截断两个取值](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=80#L79)

### L85 IsCutPair

设 $F,V$ 分别为完整、截断的连续 Bessel 函数。要求 $F$ 在 $\nu$ 下可积，且

$$
\|F\|_{L^2(\nu)}^2=|I|,\qquad
\|V\|_{L^2(\nu)}^2\le |I|,\qquad
\|V-F\|_{L^2(\nu)}^2\le b^{-10r^2}|I|.
$$

$V$ 的非零点必须落在截断区。还要求一个左 $\mathcal U$ 不变的可测上界 $A(y)$ 与有限测度 $m$。两函数的范数都由 $A(y)$ 控制，若 $V(y)\ne F(y)$，乘上 $b^{3r^3 f}$ 后仍由它控制。令 $O_y=\{g:yg\text{ 在截断区}\}$，最后要求

$$
A(y)\le m(O_y),\qquad
m(G_1)\int^- A\,d\nu\le b^{2r^3}|I|.
$$

这些条件把点态衰减变成积分中可统一使用的误差控制。 [Lean 源码 · 截断对的平方范数、支撑和共同上界](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=96#L82)

### L102 BesselSystem

系统给出非空有限坐标集 $I$、完整和截断函数、正形式次数 $\deg$ 以及紧酉子群的酉表示。要求该表示的交换子只有标量矩阵，截断满足 L85 的全部条件。完整函数的导数 Schur 常数在每个 $P\ge b^5$ 可取 $D=|I|/\deg$，逐字长的增长用 L59 的 $P^{2|w|}$。再要求 $8r\le b$，并为截断函数给出一个满足 L74 的带宽筛系统。 [Lean 源码 · 实位 Bessel 系统的全部字段](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=109#L100)
