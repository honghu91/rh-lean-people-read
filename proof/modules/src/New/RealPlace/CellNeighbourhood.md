# 开胞腔坐标的 Jacobian、单射性与邻域界

写 $n=o+1$、$k=\dim X_0$、$r=k+2o+1$。令 $F=(e_0,\ldots,e_{o-1},z)$，$F'=(e_0^*,\ldots,e_{o-1}^*,x_{k_0})$，$W'$ 为 $X_0$ 中与指定向量 $x_{k_0}$ 正交的部分。框架截面记作 $\gamma_Z$。当 $Z$ 可逆时，判别量写成 $\mathfrak g(Z)=|\det Z|^2\delta(Z)$，其中 $\delta(Z)=1-|(Z^{-1})_{oo}|^2$。 [数学证明 · 截面的显式矩阵和胞腔条件](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean)

### L15 openCellChart

令 $h_\theta$ 为正定酉群中只使用第 $k_0$ 行列的 Cayley 坐标所得的元，$h_\eta$ 为使用全部 Cayley 坐标所得的元。设 $u(q)$、$u(q')$ 是框架固定幺幂元。开胞腔坐标图为

$$
\Phi(Z,\theta,q,\eta,q')=u(q)h_\theta\,\gamma_Z\,(u(q')h_\eta)^{-1}.
$$

左侧只需要 Cayley 的一列坐标，右侧使用全体坐标。 [Lean 源码 · 组合两个稳定子与开胞腔截面](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=17#L13)

### L30 chartCoords

用 $F,F',W'$ 分组。对反 Hermitian 矩阵，先取混合块 $(F')^*SF$，作为复 $n$ 阶矩阵坐标。取过该块后，$F\oplus W'$ 一侧读取 $z$ 的一列以及与 $e_a$ 相关的幺幂坐标，$F'\oplus W'$ 一侧读取完整的正定酉坐标和幺幂坐标。$W'$ 内部的块只在后一侧读取。源码将这些条目重排并在右侧取负，得到与坐标图参数同型的实线性坐标。 [Lean 源码 · 逐块读取混合、Cayley 与幺幂坐标](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=34#L27)

### L38 besselTangent

以 $W$ 和 $D_0$ 分别记 $X_0$ 标准列和 $e_a^*$ 列，$S(c)$ 表示由实坐标 $c$ 组成的反 Hermitian 矩阵。定义

$$
\mathcal T(\eta,b,c)
=(W\eta+D_0 b)W^*+(D_0 S(c)-Wb^*)D_0^*.
$$

这里 $\eta$ 占 $X_0$ 内部块，$b$ 占 $X_0$ 与对偶各向同性空间的混合块，$c$ 占对偶空间自身的块。作为实线性映射，它把正定酉和幺幂的切向参数写成一个矩阵。当 $\eta$ 反 Hermitian 时，所得矩阵反 Hermitian，并消灭 $F$ 的各列。 [Lean 源码 · 在切向矩阵中放入三个块](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=41#L36)

### L43 logDerivU_unipotentOf_mul_embedH

记 $\ell(g)=g^*J_1\,dg$ 为以反 Hermitian 矩阵表示的对数导数。令 $q=(b,c)$，取 $N=J_1\mathcal T(0,b,c)$。对照分块公式，$u(q)=I+N+\frac12N^2$，$N^3=0$。沿参数方向微分，三个这种严格分块上三角的矩阵连乘为零，因此

$$
u(q)^{-1}du(q)=dN+\tfrac12(dN\,N-N\,dN).
$$

交换子的非零块只在中心。乘 $J_1$ 后，该块为 $\frac12(b\,db^*-db\,b^*)$。故 $\ell(u(q))$ 的幺幂参数为 $db$ 与 $dc$ 加上该反 Hermitian 块的实坐标。对 $u(q)h$ 用乘积法则，$\ell(u(q)h)=h^*\ell(u(q))h+\ell(h)$。因为 $h$ 只作用于 $X_0$，混合块变成 $db\,h$，中心块保持，正定酉块由 $h$ 的 Cayley 对数导数给出。合起来便是 $\mathcal T$ 在这三个切向参数上的值。 [引用引理 · 对数导数的乘积法则](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l32-logderivu_mul) · [Lean 源码 · 展开有限幂级数和 Cayley 因子的导数](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=53#L43)

### L55 exists_symm_eq_chartCoords_skewOfReal

反 Hermitian 矩阵的每个对角项只有一个实自由度。对一对交换的非对角指标，$\mathrm{skewOfReal}$ 将两个实坐标 $(a,b)$ 变成复坐标 $((a-b)+i(a+b))/\sqrt2$，这是保持面积的二维正交变换。$\mathrm{chartCoords}$ 把每个这样的独立坐标恰好分配一次。混合块 $F'{}^*SF$ 用复坐标，其余反 Hermitian 块用同样的实坐标，指定的 Cayley 列再按相同规则拆成实对角项和复的非对角项。排列与取负都保持 Lebesgue 测度。因此该坐标变换是保测的实线性等价，取其逆为 $e$。 [反 Hermitian 坐标的二维变换](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l27-skewofreal "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 比较坐标范数平方并核对实维数](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=61#L55)

### L67 openCellChart_jacobian

在 $Z\in\Omega$ 时，各因子都可微。写 $\Phi=L\gamma_Z R^{-1}$，其中 $L=u(q)h_\theta$、$R=u(q')h_\eta$。在固定的参数点，乘积与取逆的法则给出

$$
R^*\ell(\Phi)R=\gamma_Z^*\ell(L)\gamma_Z
+\gamma_Z^*J_1\,d\gamma_Z-\ell(R).
$$

两侧稳定子都固定 $F$，故 $\ell(L)$ 和 $\ell(R)$ 消灭 $F$。下面用一个额外的可逆换基把这两个稳定子的切向方向分开。令 $\Delta=D(\delta(Z)^{-1/2})$、$Y=Y(Z,Z^*)$、$Y'=Y(Z^*,Z)$，在 $(F,F',W')$ 坐标里取

$$
K=
\begin{pmatrix} Z^{-1}\Delta&Y'\Delta&0\\0&I&0\\0&0&I\end{pmatrix}.
$$

截面的显式公式给出

$$
\gamma_Z K=
\begin{pmatrix}
Y\Delta&(Z^*)^{-1}\Delta&0\\
I&0&0\\
0&0&I
\end{pmatrix}.
$$

由于 $K-I$ 的像在 $F$，有 $K^*\ell(R)K=\ell(R)$。而 $\ell(L)$ 消灭 $F$，所以 $(\gamma_Z K)^*\ell(L)(\gamma_Z K)$ 只保留原先在 $F'\oplus W'$ 上的块，并将它搬到 $F\oplus W'$ 上。 [数学证明 · 截面在原框架和补框架上的作用](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l48-sectionmatrix) · [Lean 源码 · 选换基 $K$ 并移开两侧稳定子的切向块](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=95#L71)

用 $\mathrm{chartCoords}$ 读取变换后的切向矩阵，先取混合块 $(F')^*(\,\cdot\,)F$。两个稳定子都不贡献此块。对截面部分，块公式给出 $KF=FZ^{-1}\Delta$ 及 $\gamma_Z KF'=F(Z^*)^{-1}\Delta$。因此只需在两侧乘相应系数，并对 $F^*J_1\gamma_Z F=Z$ 求导，得到

$$
(F')^*K^*\gamma_Z^*J_1(d\gamma_Z)K F
=\Delta Z^{-1}(dZ)Z^{-1}\Delta .
$$

接着读 $F\oplus W'$ 一侧的坐标，但将 $W'$ 自身的块留给另一侧。这里只出现左稳定子的 $\theta,q$ 项，以及已读出的 $dZ$ 可能产生的项。最后读 $F'\oplus W'$ 的全部剩余坐标，此处右稳定子的切向量以负号出现。因此以这三个坐标组排列，导数为块下三角。 [Lean 源码 · 对 $F^*J_1\gamma_Z F=Z$ 求导，识别第一个混合块](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=114#L105) · [Lean 源码 · 按三个块计算行列式](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=104#L96)

设 $a=|\det(Z^{-1}\Delta)|=\mathfrak g(Z)^{-1/2}$。混合块上，左、右分别乘以 $\Delta Z^{-1}$、$Z^{-1}\Delta$。在复 $n$ 阶矩阵空间上，这个复线性变换的实行列式绝对值为 $a^{4n}$。在两个稳定子块上，幺幂混合参量只右乘酉矩阵，中心参数只加上依赖混合参量的线性项，故这两部分的行列式模为一。剩下的左侧 Cayley 列和右侧完整 Cayley 导数分别给出 $\mathrm{cayleyDensity}(1,(\theta,0))$ 和 $\mathrm{cayleyDensity}(1,\eta)$，前者用指定列坐标的等价来理解。 [引用引理 · Cayley 列切向 Jacobian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean#l45-abs_det_logderivu_col_eq_cayleydensity) · [引用引理 · 完整 Cayley 切向 Jacobian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l128-abs_det_logderivu_cayleychart) · [Lean 源码 · 分离两个 Cayley 密度和混合块行列式](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=104#L96)

末了，合同变换 $S\mapsto(RK)^*S(RK)$ 在反 Hermitian 矩阵空间上的实 Jacobian 为 $|\det(RK)|^{2r}=a^{2r}$。这里 $R$ 保持非退化 Hermitian 形式，故 $|\det R|=1$，而 $K$ 的行列式模由首个对角块给出。除去合同变换的 Jacobian，混合块剩下 $a^{4n-2r}=a^{-2(k-1)}=\mathfrak g(Z)^{k-1}$。因此原坐标图的 Jacobian 是判别量的 $k-1$ 次幂乘两个 Cayley 密度。 [引用引理 · 反 Hermitian 空间的合同变换 Jacobian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence) · [Lean 源码 · 消去换基行列式并化简判别量的幂](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=104#L89)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=114#L67)

### L117 openCellChart_injOn

设 $g=u(q)h_\theta\gamma_Z(u(q')h_\eta)^{-1}$ 是开胞腔坐标图的像。由于两个稳定子固定 $F$，$g$ 的框架 Gram 矩阵恢复 $Z$。令 $\Delta=D(\delta(Z)^{-1/2})$，截面公式给出

$$
gFZ^{-1}\Delta-FY\Delta=u(q)h_\theta F',
$$

其中 $Y=Y(Z,Z^*)$。右侧的前 $o$ 列为 $u(q)e_a^*$，因为 $h_\theta$ 固定这些列。从它们的 $X_0$ 部分读出幺幂的混合参数，再从各向同性行块的反 Hermitian 部分读出中心参数，于是 $q$ 确定。消去 $u(q)$，最后一列就是 $h_\theta x_{k_0}$。由 Cayley 列的单射性恢复 $\theta$，再从 $g$ 解出右稳定子 $u(q')h_\eta$。它的 $X_0$ 到 $X_0$ 的块为 $h_\eta$，从完整 Cayley 图的单射性恢复 $\eta$。消去 $h_\eta$ 后，用幺幂元作用在对偶列上的值恢复 $q'$。全部坐标都由 $g$ 唯一确定。 [完整 Cayley 图的单射性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l86-cayleychart_injon) · [引用引理 · 指定 Cayley 列确定其参数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean#l34-cayleychart_col_injective) · [Lean 源码 · 从框架恢复左参数，再消去左因子恢复右参数](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=131#L116)

### L138 mem_openCell_and_bounds_of_near

设 $M\ge8n$，$\mathfrak g(Z)\ge M^{-1}$，且各项满足 $|Z_{ab}|\le M^2$。令 $P\ge M^{9n}$，且 $\|Z'-Z\|<P^{-6}$。在 $Z$ 的开单位球内，逐项变化小于一，故各矩阵元素的模至多为 $M^3$。任意 $\ell$ 阶子块的算子范数至多 $\ell^2 M^3\le M^5$，其行列式的模至多 $M^{5\ell}\le M^{5n}$。将全纯函数的局部 Lipschitz 估计用于前导子式的平方 $D_\ell^2$，再用反三角不等式，得到

$$
\left||D_\ell(Z')|^2-|D_\ell(Z)|^2\right|
\le 2M^{10n}P^{-6}\le M^{-1}/4 .
$$

分别取完整子式与倒数第二个子式，二者之差就是框架判别量，因此

$$
\mathfrak g(Z')\ge\mathfrak g(Z)-M^{-1}/2\ge\mathfrak g(Z)/2>0.
$$

[引用引理 · 全纯有界函数的局部 Lipschitz 界](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l87-norm_sub_le_of_holomorphic_bdd) · [Lean 源码 · 估计两个行列式模平方的变化](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=153#L135)

于是 $Z'$ 在开胞腔。由 $\delta(Z')\le1$ 及 $\mathfrak g(Z')=|\det Z'|^2\delta(Z')$，有 $|\det Z'|\ge(2M)^{-1/2}\ge M^{-1}$。又 $|\det Z'|\le M^{5n}$，所以 $\delta(Z')^{-1/2}\le M^{5n+1}\le P$。伴随矩阵的各项是至多 $n-1$ 阶的子式，故 $\|(Z')^{-1}\|\le n^2M^{5(n-1)}M\le P$。由逐项界也有 $\|Z'\|\le M^5\le P$。这给出邻域内所需的三个范数界。 [数学证明 · 判别量分解为行列式和末坐标余量](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l57-gramdiscreal_eq) · [Lean 源码 · 从行列式下界控制逆矩阵与末坐标余量](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=163#L154)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=163#L138)

### L165 euclidean_enorm_sq_eq_sum

有限维复 Euclidean 空间的范数定义为坐标模平方和的平方根。将非负扩展实范数平方，即得 $\|u\|_{\rm e}^2=\sum_i |u_i|_{\rm e}^2$。 [Lean 源码 · 展开 Euclidean 范数的定义](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=166#L165)
