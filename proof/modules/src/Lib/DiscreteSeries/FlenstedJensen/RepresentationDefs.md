# 酉群离散系列的参数、系数与导出作用

记 $J$ 为 Hermitian 形式矩阵，$\varepsilon_i\in\{1,-1\}$ 为坐标符号，$J_\varepsilon=\operatorname{diag}(\varepsilon_i)$。用 $N$ 表示坐标个数，$l=2\lambda$ 表示加倍的 Harish-Chandra 参数。

## 群、根和最低 K 型

### L22 unitaryLie

酉群的实 Lie 代数由满足 $X^*J+JX=0$ 的复矩阵组成。该等式对加法和实标量数乘保持，因共轭转置对实标量线性，所以确实定义一个实子空间。 [Lean 源码 · 以线性方程定义实子空间](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=23#L21)

### L27 expU

若 $X^*J=-JX$，则由幂级数 $\exp(X^*)J=J\exp(-X)$。因 $\exp(X)^*=\exp(X^*)$，得 $\exp(X)^*J\exp(X)=J$。矩阵指数还可逆，逆为 $\exp(-X)$，故它给酉群中的元素。 [Lean 源码 · 用指数的半共轭关系证明等距性](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=29#L26)

### L33 weightMinors

对整数权 $l$，在每个整数阈值 $t$ 上取 $g$ 在指标集 $\{i:l_i\ge t\}$ 的主子式。若 $t\le0$，这一因子除以 $\det g$。在可逆矩阵上，充分低的阈值给全主子式与分母相消，充分高的阈值给空主子式 $1$，故有效因子只有有限个。记所得权主子式乘积为 $m_l(g)$。 [Lean 源码 · 按权阈值乘主子式](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=33#L31)

### L36 gapThreshold

对附加的非负整数 $A$，定义所需的参数间隙为 $500N^3+A$。 [Lean 源码 · 数值阈值](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=36#L35)

### L40 twoRho

给指标关系 $r$，第 $i$ 个坐标取满足 $r(i,j)$ 且 $l_j<l_i$ 的 $j$ 个数，减去满足 $r(i,j)$ 且 $l_i<l_j$ 的个数。当 $r$ 是全关系或同号关系时，分别得到正根和 $2\rho$ 与紧正根和 $2\rho_c$。 [Lean 源码 · 按参数顺序计正负贡献](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=40#L38)

### L44 paramAddRho

取各坐标 $\lfloor(l_i+2\rho_i)/2\rfloor$。在离散系列参数的奇偶条件下，分子为偶数，这就是 $\mu=\lambda+\rho$。 [Lean 源码 · 参数加根半和](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=44#L42)

### L48 weylDimensionPoly

对每个严格满足 $l_j<l_i$ 的有序对取差 $(l_i-l_j)/2$，把所有这些差相乘，再除以 $\prod_{j=0}^{N-1}j!$。这给采用当前参数归一化的 Weyl 多项式。 [Lean 源码 · 根差乘积和阶乘分母](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=49#L46)

### L53 maxCompactU

取 $U(J_\varepsilon)\cap U(I)$，即既保持给定符号形式又保持标准正定内积的矩阵。对这样的矩阵 $k$，由 $k^*k=I$，$k^*J_\varepsilon k=J_\varepsilon$ 等价于与 $J_\varepsilon$ 交换，所以可视为两个符号块上的紧酉群。 [Lean 源码 · 在符号酉群中取标准酉矩阵](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=53#L51)

### L55 紧酉子群的紧性实例

标准酉群紧。符号形式的酉条件在矩阵空间中闭，因此两者的交为标准酉群的闭子空间，仍紧。 [Lean 源码 · 闭嵌入下的紧子空间](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=56#L55)

### L59 haarK

在上述紧群 $K$ 上选 Haar 测度，以整个群的测度为 $1$ 归一化。 [Lean 源码 · 对全群归一化 Haar 测度](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=59#L58)

### L63 entryMask

以给定关系 $r$ 逐项筛选矩阵，若 $r(i,j)$ 则保留 $g_{ij}$，否则取零。逐项保加法和复数乘法，因此是线性映射，在有限维矩阵空间中也连续。 [Lean 源码 · 保留指定的矩阵条目](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=64#L61)

### L68 blockDiagPart

对筛选关系取 $\varepsilon_i=\varepsilon_j$，矩阵中两个同号块保持，异号交叉块置零。 [Lean 源码 · 同号指标的矩阵投影](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=68#L66)

### L72 HCParam

以符号族 $\varepsilon$ 为背景，参数的底层数据是整数坐标向量。它既可用作加倍的参数 $2\lambda$，也可用作整数权。 [Lean 源码 · 参数的底层类型](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=72#L70)

### L75 toHCParam

把给定的整数向量视为附带指定符号族的参数，坐标取值保持原样。 [Lean 源码 · 给整数向量指定符号背景](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=75#L74)

### L79 HCParam.compactForm

保留同一个整数向量，把符号族取为全正，对应紧群 $U(N)$。 [Lean 源码 · 将同一权用于紧群](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=79#L77)

### L83 HCParam.kTypeNormSq

定义 $c_l=\int_K|m_l(k)|^2\,dk$，即权主子式乘积在紧群 Haar 概率下的平方范数。 [Lean 源码 · 紧群上的平方范数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=83#L81)

### L87 HCParam.HasGap

间隙条件要求 $l$ 各坐标互异，且 $l_i+N-1$ 为偶数，因此 $\lambda_i$ 都在 $(N-1)/2+\mathbb Z$。对于异号坐标，要求 $|l_i-l_j|\ge2h$，即 $|\lambda_i-\lambda_j|\ge h$。 [Lean 源码 · 正则性、奇偶性和非紧根间隙](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=90#L85)

### L93 HCParam.HasLargeGap

将上一条件的 $h$ 专取为 $500N^3+A$。 [Lean 源码 · 代入大间隙阈值](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=93#L92)

### L97 HCParam.lowestKType

从 $\mu=\lambda+\rho$ 逐坐标减去紧正根之和 $2\rho_c$。这给最低 $K$ 型的权 $\Lambda=\lambda+\rho-2\rho_c$。 [Lean 源码 · 按同号关系取紧正根和](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=98#L95)

### L102 HCParam.casimirValue

加倍参数及根和归一化下，取 $\frac14\sum_i(l_i^2-(2\rho_i)^2)=\|\lambda\|^2-\|\rho\|^2$，作为 Casimir 特征值。 [Lean 源码 · 参数平方与根半和平方的差](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=102#L100)

## 系数积分

### L106 HCParam.flenstedJensen

对矩阵 $g,z$ 定义归一化的积分

$$
\mathcal J_\lambda(g,z)=
\frac{1}{c_\Lambda}\int_K
\frac{m_\Lambda(gk)\overline{m_\Lambda(k)}}{m_{-\mu}(k^*zk)}\,dk ,
$$

其中 $\Lambda$ 为最低 $K$ 型权，$\mu=\lambda+\rho$，$c_\Lambda$ 为权主子式的平方范数。 [Lean 源码 · Flensted–Jensen 积分的被积函数及归一化](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=108#L104)

### L112 HCParam.dsCoeff

设 $a_g$ 为 $g$ 的同号分块部分。离散系列系数函数取 $\psi_\lambda(g)=\mathcal J_\lambda(a_g,a_g^{-1}g)$。 [Lean 源码 · 以分块部分与其余因子作积分参数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=113#L110)

### L118 HCParam.formalDegree

在符号酉群的既定 Haar 测度下，形式维数定义为系数平方积分的倒数 $(\int |\psi_\lambda(g)|^2\,dg)^{-1}$。 [Lean 源码 · 系数平方积分的倒数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=118#L117)

### L122 HCParam.dsKernel

把系数取共轭，乘上形式维数，定义核 $e_\lambda(g)=\deg_\lambda\,\overline{\psi_\lambda(g)}$。 [Lean 源码 · 共轭系数与形式维数的乘积](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=122#L120)

## 符号、三角权与全纯延拓

### L127 negCount

计算符号等于 $-1$ 的坐标的基数。 [Lean 源码 · 负号纤维的基数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=127#L126)

### L129 negCount_neg_add

每个整数单位为 $1$ 或 $-1$。取负后，原先正号的坐标恰是新的负号坐标，所以两次负号数之和等于总坐标数。 [Lean 源码 · 将两个符号纤维视为互补](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=130#L129)

### L132 negCount_sumElim

拼接两组符号时，负号纤维也是两个原负号纤维的不交并，基数相加。 [Lean 源码 · 将负号指标双射到两个纤维的不交并](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=133#L132)

### L135 negCount_one_and_neg_one

全正符号的负号纤维为空，全负符号的负号纤维为全指标集，基数分别是零和总坐标数。 [Lean 源码 · 两个常值符号的纤维](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=136#L135)

### L138 exists_equiv_of_card_neg

两套符号的总坐标数相同且负号数相同，因此正号数也相同。在两个正号纤维之间、两个负号纤维之间分别取双射，再拼成全空间的指标双射。它逐点保持符号。 [Lean 源码 · 按符号纤维拼接双射](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=140#L138)

### L144 diagChar

在矩阵 $b$ 的对角线上取 $\prod_i b_{ii}^{w_i}$，其中指数 $w_i$ 为整数。这是用于三角变换律的对角字符。 [Lean 源码 · 对角值的幂乘积](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=144#L142)

### L148 IsBorelMatrix

条件要求 $b$ 按顺序函数 $o$ 上块三角，且 $\det b\ne0$。若 $o_j<o_i$，矩阵条目 $b_{ij}$ 必为零。 [Lean 源码 · 块三角与非零行列式](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=148#L146)

### L151 IsKDominant

对同号的两个指标，若 $o_i<o_j$，要求 $w_i\ge w_j$。因此优势条件只比较每个紧符号块内部。 [Lean 源码 · 按同号顺序比较权](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=151#L150)

### L155 IsPosFirstOrder

要求 $o$ 的取值互异，且每个正号坐标在每个负号坐标之前。 [Lean 源码 · 互异顺序与符号前缀](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=155#L153)

### L159 HasHolGap

对每对正号指标 $i$ 和负号指标 $j$，要求 $w_j-w_i\ge\gamma$，即从正块权到负块权有统一的有向间隙。 [Lean 源码 · 权的跨符号差值条件](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=159#L157)

### L163 blockDiagAlg

取与 $J_\varepsilon$ 交换的复矩阵。逐项看，异号项的交换等式要求它为零，而同号块任意，所以构成符号块对角子代数。 [Lean 源码 · 以中心化子定义分块代数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=163#L161)

### L171 IsHolOfWeight

设 $F$ 定义在一族符号酉群的积上。要求存在复矩阵变量中的延拓 $F'$，当 $h_\tau$ 为相应酉元、$b_\tau$ 为可逆 $o$ 三角矩阵，且二者都与指定的另一符号矩阵 $J_{\varepsilon'}$ 交换时，$F'$ 在 $(h_\tau b_\tau)_\tau$ 解析，并满足

$$
F'((h_\tau b_\tau)_\tau)=F(h)\prod_\tau
\operatorname{diagChar}_{u_\tau}(b_\tau).
$$

默认 $\varepsilon'$ 全正。 [Lean 源码 · 延拓的解析性和右三角变换律](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=174#L169)

### L178 holMinors

设 $c_i=2\sum_j|o_j|$ 当 $\varepsilon_i=1$，否则 $c_i=0$。以权 $o+c$ 的主子式乘积除以权 $c$ 的乘积，定义 $\operatorname{holMinors}$。 [Lean 源码 · 将同一个正块偏移放在分子与分母](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=179#L176)

### L183 holMinorsPi

每个坐标 $\tau$ 使用对应的权 $u_\tau$ 和酉元 $h_\tau$，将其 $\operatorname{holMinors}$ 值相乘。 [Lean 源码 · 对有限坐标取乘积](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=183#L181)

### L187 diagTorus

把单位圆坐标 $t_i$ 放在矩阵对角线上。每个 $t_i$ 可逆且 $t_i\bar t_i=1$，所以这个矩阵可逆，并保持 $J_\varepsilon$，从而给相应酉群中的环面元。 [Lean 源码 · 逐坐标验证可逆及酉性](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=188#L185)

## Lie 代数作用与 Casimir

### L192 GlModule

$\mathfrak{gl}_N(\mathbb C)$ 的模由一份从矩阵到线性自同态的复线性映射 $\rho$ 给出，并要求 $\rho([X,Y])=[\rho(X),\rho(Y)]$。 [Lean 源码 · 线性作用保持交换子](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=194#L190)

### L201 IsUnitaryRep

对给定的群作用 $\pi$ 与连续半双线性形式 $B$，要求每个向量的轨道连续，$B$ 在 $\pi$ 下不变、共轭对称且正定。另要求存在 $C$ 使算子范数满足 $\|\pi(g)\|\le C\|g\|^A$。 [Lean 源码 · 强连续性、酉形式与增长条件](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=206#L199)

### L208 Lie 模的函数取值实例

以模结构中的作用映射 $\rho$ 作为取值函数，因此可以直接用矩阵作为模结构的参数，取得相应线性自同态。 [Lean 源码 · 从模结构读取作用映射](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source#L208)

### L212 GlModule.E

记 $\rho(E_{ab})$ 为只有第 $(a,b)$ 项是 $1$ 的矩阵单位在线性模上的作用。 [Lean 源码 · 将矩阵单位代入作用](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=212#L210)

### L216 GlModule.restrictTo

若子空间 $P$ 对每个 $\rho(X)$ 都保持，则定义 $\rho_P(X)$ 为该作用在 $P$ 上的限制。加法、数乘和复合在限制下与原空间一致，因此原来的线性性与交换子等式在 $P$ 上继续成立。 [Lean 源码 · 限制不变子空间上的作用](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=217#L214)

### L221 IsDerivedAction

给定模向量的线性映射 $\iota$，要求每个实 Lie 代数元素 $Y$ 与每个向量 $v$ 满足，在 $t=0$ 对 $\pi(\exp(tY))\iota(v)$ 求导得到 $\iota(\rho(Y)v)$。 [Lean 源码 · 用一参数群的导数定义导出作用](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=221#L219)

### L225 GlModule.IsCompactPrimitive

若 $a,b$ 同号且 $l_b<l_a$，对应的紧提升算子为 $\rho(E_{ab})$。向量满足原始条件，意指它被所有这些算子消去。 [Lean 源码 · 同号正根的提升算子取零](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=225#L223)

### L229 HCParam.IsKHighest

在上述紧原始条件之外，要求每个对角算子 $\rho(E_{aa})$ 在该向量上等于乘权 $\nu_a$。这两组条件给权 $\nu$ 的 $K$ 最高向量。 [Lean 源码 · 对角作用和紧提升算子条件](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=229#L227)

### L233 HCParam.rootCone

根锥收集所有整数向量 $\beta$，使每个符合 $l_j<l_i\Rightarrow o_i<o_j$ 的整数顺序向量 $o$ 都满足 $\sum_i o_i\beta_i\le0$。 [Lean 源码 · 由所有相容顺序向量给出半空间条件](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=233#L231)

### L237 GlModule.IsCoeffMap

一族线性映射 $c(g)$ 满足系数映射条件，是指对任意 $g,Y,v,t$，曲线 $t\mapsto c(g\exp(tY))v$ 的导数为 $c(g\exp(tY))\rho(Y)v$。这把群方向上的微分转成模中的代数作用。 [Lean 源码 · 右乘一参数群时的导数条件](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=238#L235)

### L242 GlModule.casimir

对关系 $r$ 选出的有序对 $(a,b)$，将 $\rho(E_{ab})\rho(E_{ba})$ 相加，得到相应的 Casimir 算子。 [Lean 源码 · 求和矩阵单位的复合](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=242#L240)

### L244 GlModule.casimirK

在 Casimir 的求和关系中只保留 $\varepsilon_a=\varepsilon_b$ 的矩阵单位对，得到紧块的 Casimir 算子。 [Lean 源码 · 将求和限制在同号块](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source#L244)
