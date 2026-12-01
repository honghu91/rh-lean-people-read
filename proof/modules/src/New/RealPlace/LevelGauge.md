# 分层酉群的测度、权重与核配对

记 $\varrho$ 为双曲平面数，$n=\varrho+1$。写 $H_l$ 为固定较早基方向的层子群，$Q_l$ 为相应三角子群，$\mathcal N_{<l}$ 为低层幺幂子群。用 $\eta_l$ 表示第 $l$ 层的 Heisenberg 测度。

## 层与各层测度

### L25 Level

一组层数据在最后一个双曲层给出基，并给两个可写成可数个有限测度之和的测度 $\theta,\mu_H$。$\theta$ 几乎处处在 $H_\varrho$，其轨道点的推前是顶层二次曲面测度。$\mu_H$ 非零，几乎处处在 Bessel 紧侧群中且右不变。对每个右移点 $x$，能再由幺幂元左移到指定盒子的 $hx$ 所对应的 $h$ 的 $\mu_H$ 测度至多 $1$。另指定自共轭单位 $g$、含 $0$ 且闭包紧的开球、一个紧盒子和可测的位置集合。 [Lean 源码 · 层数据的测度、模数和支撑条件](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=35#L23)

### L46 Level.floorMeasure

当 $l<\varrho$，层测度 $\theta_l$ 是单层 Weyl 元分布与 $\eta_l$ 的卷积，对应先乘 $w_l(t)^{-1}$ 再乘该层幺幂元。$l=\varrho$ 时取 $\theta$，$l=\varrho+1$ 时取 $\mu_H$。更高层取单位元的 Dirac 测度。 [Lean 源码 · 层测度的四种情形](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=47#L44)

### L49 各层测度是可数个有限测度之和

按层测度的定义分情况。Weyl 测度及 Heisenberg 测度都有所需的可数有限分解，卷积保持这个性质。$\theta,\mu_H$ 的性质来自层数据，Dirac 测度本身有限。 [Lean 源码 · 逐个分支取得测度实例](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source#L49)

### L53 Level.stackMeasure

把每层的两个因子合成 $\eta_a*\theta_a$，从 $a=l+i-1$ 到 $a=l$ 依次卷积。得到从 $l$ 开始的 $i$ 层的堆叠测度。空卷积是单位元的 Dirac 测度。 [Lean 源码 · 含幺幂因子的降序卷积](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=53#L51)

### L57 Level.groupMeasure

取从 $0$ 到 $\varrho+1$ 的完整堆叠测度，作为全群测度 $\mathcal M$。 [Lean 源码 · 用全层卷积定义群测度](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=57#L55)

### L61 Level.upperMeasure

从顶层向下卷积到第 $l$ 层，只用层测度 $\theta_a$，得到 $\theta_{[\;l,\varrho+1\;]}=\theta_{\varrho+1}*\cdots *\theta_l$。当 $l$ 超过顶层时为空卷积。 [Lean 源码 · 只含层测度的上段卷积](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=61#L59)

### L64 Level.IsNear

点 $x$ 在第 $j$ 层近，指有 $\xi\in Q_j$ 使 $\xi x$ 位于指定盒子。也就是左陪集 $Q_j x$ 碰到盒子。 [Lean 源码 · 近点条件](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=64#L63)

### L68 Level.orthonormalPart

从最后一个双曲层的给定基中取正交归一部分的列，补零后视为全空间的向量。这个列矩阵将归一坐标嵌入全空间。 [Lean 源码 · 提取基的正交归一块](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=69#L66)

### L72 Level.closePairs

一对向量 $(u,u')$ 要求 $u$ 在开球 $\mathcal B$ 内，并且缩放差 $g^{-1}(u-u')$ 也在 $\mathcal B$ 内。 [Lean 源码 · 成对接近条件](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=72#L71)

### L76 Level.floorValues

对 $b<a$，要求 $w$ 与所有早于第 $a$ 层的 $e_b$ 正交。再要求两份局部坐标 $x^{-1}w,(xy)^{-1}w$ 满足成对接近条件。收集这样的 $w$ 在 $e_a^*$ 方向的坐标，亦即它与 $e_a$ 的配对，得到第 $a$ 层可取值集合。 [Lean 源码 · 第 $a$ 层可取值的集合](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=77#L74)

### L81 Level.volumeExponent

体积的指数取 $s=\max(0,|\iota|-(3n+1+m))$，其中 $\iota$ 是层基归一部分的指标。 [Lean 源码 · 体积的自然数指数](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=81#L79)

### L85 Level.floorWeight

对前 $j$ 个双曲平面逐一取第 $a$ 层可取值集合的体积，再将其 $s$ 次幂相乘。所得 $\mathcal P_j(x,xy)$ 是核配对使用的权。 [Lean 源码 · 各层可取值体积之积](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=85#L83)

### L89 Level.floorModulus

在第 $l$ 层，取 $d=k+1+2\max(0,\varrho-l-1)$，再用模函数值 $\mathrm{md}(g)^{d+1/2}$。整数指数来自剩余块维数，半次幂对应斜共轭坐标。 [Lean 源码 · 整数与半整数模因子](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=89#L87)

## 轨道测度与卷积换元

### L95 Level.measurePreserving_orbitPoint

在顶层 $b=\varrho$，轨道映射 $x\mapsto x^{-1}f_{b+1}$ 的推前等式就是 $\theta$ 的假设。对 $b=a<\varrho$，用一对双曲向量及其正交补分解该层。平坦坐标的二次曲面测度和层基坐标下的测度都是沿同一 Hermitian 型的体积分解。先由分解的唯一性识别这两种坐标的曲面测度。 [Lean 源码 · 比较两套二次曲面分解](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=101#L93) · [平坦坐标的体积分解](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l210-placeisdisintegration_quadricmeasure)

将 $\theta_a$ 写为 Weyl 参数 $t$ 与 Heisenberg 坐标的积积分。几乎处处 $t$ 为单位。对 $x=w_a(t)^{-1}\nu$，轨道点是 $\nu^{-1}$ 作用于 $te_a^*$。使用 Heisenberg 逆元坐标，把余空间的向量变量乘 $t$，换元的模因子恰与 Weyl 分布里的 $\mathrm{md}(t)$ 幂抵消。对斜共轭坐标作由向量变量决定的平移，测度不变。代入幺幂作用，所得轨道点恰是二次曲面的平坦坐标，因此任意非负可测测试函数的两份积分相同。 [Heisenberg 元取逆的坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l211-heisenbergelem_inv) · [Lean 源码 · Weyl 与 Heisenberg 坐标的换元](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=112#L102)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=112#L95)

### L116 Level.measurePreserving_mulVec_orbitPoint

若 $s\in H_b$，则它在第 $b$ 层保 Hermitian 型，且该层线性作用保体积。把沿 Hermitian 型的曲面分解整体用 $s$ 推前，仍是同一体积分解。由唯一性，每个曲面测度也保持。将这一作用与上一轨道映射复合，得到所求保持测度关系。 [Lean 源码 · 将层线性作用传到二次曲面](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=120#L114)

### L122 Level.ae_floorMeasure_mem

对低层，Weyl 与 Heisenberg 两个因子都几乎处处属于 $H_l$，所以其乘积也如此。对最后两个非平凡层使用层数据中的支撑条件。再往上是单位元。 [Lean 源码 · 按定义核对每层的几乎处处支撑](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=125#L122)

### L127 Level.lintegral_floorMeasure_congr

只要两个被积函数在 $H_l$ 上相等，上一条便给它们关于 $\theta_l$ 几乎处处相等。非负积分因此相同，测度也可沿题设等式替换。 [Lean 源码 · 几乎处处相等推出积分相等](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=129#L127)

### L131 Level.floorMeasure_top

将 $l=\varrho+1=n$ 代入层测度的分支定义，得 $\theta_n=\mu_H$。 [Lean 源码 · 代入最高层](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source#L131)

### L133 Level.upperMeasure_eq_succ_mconv

将上段的降序卷积从最下面的第 $l$ 层拆开，得 $\theta_{[l,\varrho+1]}=\theta_{[l+1,\varrho+1]}*\theta_l$。在顶层以上，各因子为单位元的 Dirac 测度，公式继续成立。 [Lean 源码 · 拆出降序卷积的末因子](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=134#L133)

### L136 Level.descConv_floorMeasure_succ

对 $l<\varrho$，最低层是 $\operatorname{weylLaw}_l*\eta_l$。较高层的卷积几乎处处在 $H_{l+1}$，其中的元素与第 $l$ 层 Weyl 元交换。因此可将这个 Weyl 分布移到较高层卷积的左边，$\eta_l$ 留在最右侧。 [Lean 源码 · Weyl 元与较高层几乎处处交换](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=140#L136)

### L144 Level.lintegral_weylRatio_mul

设 $j\le\varrho$，被积函数 $\Phi\ge0$ 可测。对 Weyl 比的长度 $j$ 归纳，长度零时为恒等。增加第 $a=j$ 个双曲对时，将其 Weyl 分布从其余卷积中拆开。令 $\lambda=p_a/q_a$，新因子在该对上的矩阵为 $\operatorname{diag}(\lambda,\bar\lambda^{-1})$。左乘 $w_a(t)^{-1}$ 时，将这个逆 Weyl 元的参数由 $t$ 换成 $t/\lambda$。 [Lean 源码 · 拆开最后一个双曲对并计算比的作用](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=155#L142) · [Weyl 比的对角形式](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l31-coe_weylratio)

作 $t=\lambda t'$ 的换元。Weyl 分布的密度贡献 $\mathrm{md}(\lambda)^{k+1+2(\varrho-a-1)}$，参数的测度另贡献 $\mathrm{md}(\lambda)$。所以每一对的倍率为 $\mathrm{md}(\lambda)^{k+2(\varrho-a)}$，由归纳相乘即得所求公式。 [Lean 源码 · 换 Weyl 参数并乘模因子](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=155#L149)

### L159 Level.lintegral_floorMeasure_mul_right

设 $S$ 包含 $H_l$，$f$ 左不变于 $Q_{l+1}\cap S$。取 $s\in Q_l\cap S$，将它分解为 $\gamma u$，其中 $\gamma\in H_l$、$u\in\mathcal N_{<l}$。对 $x\in H_l$，把 $u$ 共轭到 $x\gamma$ 左边。这个共轭元仍在 $Q_{l+1}\cap S$，故 $f(xs)=f(x\gamma)$。 [Lean 源码 · 将三角元的幺幂部分移到左边](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=165#L157)

对 $l<\varrho+1$，函数在 $H_l$ 上经轨道点分解成一个可测函数。右乘 $\gamma$ 只将轨道点左乘 $\gamma^{-1}$。轨道点及其 $\gamma^{-1}$ 平移的推前测度相同，因此积分不变。若 $l=\varrho+1$，直接用 $\mu_H$ 的右不变性。更高层上 $H_l$ 平凡。 [Lean 源码 · 轨道分解、顶层和更高层情形](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=171#L166) · [函数经轨道点分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l434-exists_factor_orbitpoint)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=171#L159)

### L173 Level.ae_stackMeasure_mem

堆叠测度的每个因子由同层的 Heisenberg 测度和层测度组成，两者都集中在该层子群。对 $a\ge l$，$H_a\subseteq H_l$，所以各因子的乘积几乎处处在 $H_l$。 [Lean 源码 · 将逐层支撑传给卷积](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=174#L173)

### L178 Level.stackMeasure_mconv_dirac

对堆叠长度 $i$ 归纳，假设 $l+i=\varrho+2$。$i=0$ 时 $H_l$ 平凡。归纳时写 $\mathcal M_l=\mathcal M_{l+1}*\eta_l*\theta_l$。固定非负测试函数，将前两个测度先积分，得到层 $\theta_l$ 上的函数。要用层的右移引理，须检验该函数左不变于 $Q_{l+1}\cap H_l$。 [Lean 源码 · 拆最低层并化到层的右移引理](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=183#L176)

$Q_{l+1}\cap H_l$ 中的元素可写成 $h u$，其中 $h\in H_{l+1}$、$u$ 属于第 $l$ 层幺幂群。$h$ 的 Dirac 测度可与 $\eta_l$ 交换，再由较高堆叠的归纳右不变性吸收。$u$ 直接由 $\eta_l$ 的右不变性吸收。因此测试函数满足左不变前提。应用右移引理，得到 $\mathcal M_l*\delta_s=\mathcal M_l$ 对每个 $s\in H_l$ 成立。 [Lean 源码 · 拆三角元并分别使用不变性](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=186#L184) · [三角元的分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l169-exists_floorgroup_mul_floorunipotent)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=186#L178)

### L188 Level.isMulRightInvariant_groupMeasure

对完整堆叠取 $l=0$。因为 $H_0$ 是全群，右乘任意群元的 Dirac 卷积都保持测度，正是右不变性。 [Lean 源码 · 将完整堆叠识别为右不变测度](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=189#L188)

### L193 Level.stackMeasure_zero_eq

从 $j=0$ 的单位点测度起归纳。加入第 $j$ 层时，先将 $\theta_j$ 移过所有较低的 Heisenberg 因子。因为 $\theta_j$ 集中在 $H_j$，其几乎处处的点质量与较低 Heisenberg 卷积交换。再用 Heisenberg 测度的逐层卷积公式，把新因子合并到这一组。最后得到 $\mathcal M_j=\eta_{<j}*(\theta_{j-1}*\cdots*\theta_0)$。 [Lean 源码 · 按不同支撑交换卷积因子](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=196#L191)

### L200 Level.stackMeasure_ne_zero

每个 Heisenberg 测度为非零 Haar 推前或 Dirac 测度。各层测度也非零，其中顶层曲面测度的非零性通过轨道点推前传回 $\theta$，最后一个非平凡层使用 $\mu_H\ne0$。非零非负测度卷积的总质量是正质量之积。对堆叠长度归纳，即得所有堆叠测度非零。 [Lean 源码 · 总质量的正性](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=204#L198)

### L211 Level.lintegral_mul_left_eq_of_factor

设 Haar 测度分解为 $\mathcal M=\rho*\nu$，两因子都可写成可数个有限测度之和，且 $\rho$ 集中在 $S$ 并右 $S$ 不变。取逐点为正、在 $\mathcal M$ 下积分有限的可测 $f$，令 $F_f(x)=\int f(yx)\,d\rho(y)$。右 $S$ 不变性使 $F_f$ 左 $S$ 不变。由卷积公式，$F_f$ 在 $\nu$ 下几乎处处有限。因 Haar 测度非零，$\rho$ 非零，故 $F_f$ 处处为正。对可测且左 $S$ 不变的 $\Phi\ge0$，展开积分，提出 $\Phi$ 与 $F_f$ 并消去后者，得到

$$
\int \Phi\,d\nu=\int\frac{\Phi(x)f(x)}{F_f(x)}\,d\mathcal M(x).
$$

[Lean 源码 · 用正的积分因子恢复较右侧测度的积分](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=222#L208)

若 $\rho$ 与 $\delta_s$ 交换，令 $\nu'=\delta_s*\nu$，则 $\rho*\nu'=\delta_s*\mathcal M=\mathcal M$，最后一步是 Haar 左不变性。用同一 $f$ 和上式处理 $\nu'$，得到两侧对 $\Phi$ 的积分相同，这就是 $\nu$ 下左移 $s$ 的结论。 [Lean 源码 · Haar 左移与因子交换](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=224#L223)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=224#L211)

### L228 Level.lintegral_stackMeasure_mul_left

将完整堆叠拆成从 $j$ 到顶层的堆叠乘下面的 $\mathcal M_j$。上段集中在 $H_j$，且右 $H_j$ 不变。长为 $j$ 的 Weyl 元固定剩余层块，与 $H_j$ 交换，故其逆的 Dirac 测度与上段交换。对左 $H_j$ 不变的可测函数应用上一个 Haar 因子结论，就可以在 $\mathcal M_j$ 的积分中移去左侧 Weyl 元。 [Lean 源码 · 拆完整测度并使用 Weyl 交换性](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=232#L226)

## 核配对和体积控制

### L238 Level.FloorMassLe

对每个基点 $g$，在 $\theta_j$ 下只积分使 $\sigma g$ 在第 $j+1$ 层近的 $\sigma$。质量上界 $K$ 要求该积分 $\int c(\sigma g)\,d\theta_j(\sigma)$ 一致至多 $K$。 [Lean 源码 · 带近点限制的质量界](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=239#L236)

### L243 Level.upperPairing

给定核 $k$，同时左移两个变量，再对第 $j$ 层及以上的卷积测度积分。写作 $k_j(g,y)=\int k(\sigma g,\sigma y)\,d\theta_{[j,\varrho+1]}(\sigma)$。 [Lean 源码 · 核的上段平均](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=243#L241)

### L248 Level.IsPairingKernel

要求核联合可测。对每个层数 $l$，要求原核的模对上段测度的积分有一个对两输入一致的有限上界。扭转元 $w$ 与 $H_j$ 交换。若 $n,n'\in\mathcal N_{<l}$，将两个输入分别左移后，第 $l+1$ 层平均乘上相位

$$
\psi\left(g_{\rm lev}^{-1}
\bigl(\operatorname{simpleRootSum}(wn'w^{-1})
-\operatorname{simpleRootSum}(n)\bigr)\right),
$$

其中 $g_{\rm lev}$ 是层单位。最后要求 $k_l(g,y)\ne0$ 时 $g$ 必须在第 $l$ 层近。 [Lean 源码 · 可测、幺幂相位、绝对积分和支撑条件](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=255#L245)

### L259 Level.invWeight

固定位置 $x$。对第 $j$ 层近的点 $z$，取成对权 $\mathcal P_j(z,zx)$ 的逆。在其余点取零。 [Lean 源码 · 近点上的倒数权](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=259#L257)

### L263 Level.pivotModulus

对第 $j+1$ 层平均核取范数，对两变量同时左移后用 $\theta_j$ 积分，即 $\int |k_{j+1}(\sigma g,\sigma y)|\,d\theta_j(\sigma)$。 [Lean 源码 · 下一层核的绝对值积分](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=263#L261)

### L267 Level.weightedSquare

对点 $g$ 和固定相对位置 $x$，取 $\mathcal A_j(g)=\mathcal P_j(g,gx)|k_{j+1}(g,gx)|^2$。 [Lean 源码 · 权乘核的平方](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=267#L265)

### L271 Level.weightedSquareSum

从高于最后双曲层的零值开始向下递推。在第 $j$ 层，将当前平方 $\mathcal A_j$ 加上后续总和 $\mathcal B_{j+1}$，再按 $\theta_j$ 同时左移取平均，得到 $\mathcal B_j(g)$。 [Lean 源码 · 向下累积带权平方](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=272#L269)

### L276 Level.selfNorm

在固定相对位置 $x$ 上，对 $\mathcal B_j$ 再用第 $0$ 至 $j-1$ 层的降序卷积测度取非负积分，所得标量是自配对范数 $\mathcal Z_j(x)$。 [Lean 源码 · 用下段测度对累计平方积分](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=276#L274)

### L283 Gauge

尺度的各层 $B_j$ 都紧。定一个有限常数 $\Lambda\ge2$，要求层基参数 $m\le9n$，Plancherel 常数至少为 $1$。层单位、基矩阵、斜共轭坐标使用的归一化常数、盒内的群元和球内向量都须落在大小 $1$ 的相应集合。大小为 $j$ 的单位的模函数至多 $\Lambda^j$，$B_j$ 的体积至多 $\Lambda^{j+1}$。对双曲平面数在 $[m,m+\varrho]$ 内的纯双曲空间，零二次曲面截到大小 $j$ 的测度至多 $\Lambda^{99n(j+1)}$。 [Lean 源码 · 紧性、模函数、体积和曲面质量条件](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=295#L280)

固定盒内点 $x$、位置 $y$、有 $\varrho$ 行的约束矩阵 $v$。令 $W$ 为满足 $vw=0$，且经正交归一块嵌入后在 $x,xy$ 的两份局部坐标中构成接近对的向量集。要求有一个可测非负函数 $\phi(u)$ 同时控制两种量。第一种是 $\{\langle u,w\rangle:w\in W\}$ 的体积倒数。第二种是满足下述条件的全体标量 $c$ 的体积。对每个 $w\in W$，存在两对接近向量 $z,z'$，使

$$
\langle cu,w\rangle
=g_{\rm lev}^{-1}\bigl(\langle z_1,z'_1\rangle_J-\langle z_2,z'_2\rangle_J\bigr).
$$

最后对大小为 $j$ 的 $u$ 积分，$\int\phi(u)^s\,du\le\Lambda^{99n(j+1)}$，其中 $s$ 是体积指数。这把可能很大的体积倒数纳入同一个可积界。 [Lean 源码 · 共同控制两种体积和可积幂](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=301#L296)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=301#L283)

### L303 Gauge.one_le_Lambda

由定义 $\Lambda\ge2$，再用 $2\ge1$ 得 $\Lambda\ge1$。 [Lean 源码 · 放宽常数下界](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=304#L303)

### L307 Gauge.positionsOfSize

在原来的可测位置集合内，要求矩阵 $(x-I)/g_{\rm lev}$ 的每个项大小至多 $1$。得到尺度论证所用的位置子集。 [Lean 源码 · 位移矩阵的逐项尺度条件](/?file=src%2FNew%2FRealPlace%2FLevelGauge.lean&view=source&end=308#L306)
