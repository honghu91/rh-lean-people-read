# 从算术数据构造实位 Bessel 系统

这一步将全局尺度、分裂素数和正定列型转成填充问题使用的数据。实位需要一个完整 Bessel 函数和一个截断版本，且二者要有指定的列型、形式度、Schur 界和带宽控制。 [数学说明 · Bessel 系统的各项条件](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l102-besselsystem) · [填充数据的字段](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l22-filling)

第零列层的同余条件可以直接从格基的指定列读出。 [数学证明 · 指定行同余与全格稳定性的等价](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l57-inclhfin_mem_latstabilizer)

实位完整函数由峰值归一化得到。截断函数保留 Bessel 变换律，且平方误差由矩阵系数的额外衰减控制。 [数学证明 · 完整函数、截断与误差](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l72-haspeakatexists_cut_iscutpair)

## 行列式展开与实位框架

### L26 Data.stdClassSum_carrierXi_eq_lineMultiplier

设 $D_{\rm row}$ 是由所给堆叠行构造的行列式乘积。坐标恒等式给出 $\mathrm{inFirstCols}(D_{\rm row})=\mathrm{toPoly}(Q)$，其中 $Q_l$ 为 $\mathrm{linePolyCoords}$ 的第 $l$ 项。按 $\mathrm{toPoly}$ 的定义，右边把各系数 $Q_l$ 乘上第 $l$ 个 Weyl 基向量对应的字母多项式，再求和。现在把第一组列变量按 $f$ 送入目标多项式环，系数中的第二组列变量按 $g$ 送入同一环。该代换是代数同态，保持有限和与系数乘积，所以得到

$$
D_{\rm row}(f,g)=\sum_l \mathrm{letterPoly}_l(f)\,Q_l(g).
$$

即使 $f,g$ 的像有重叠，代换仍保持这条等式。 [引用引理 · 行列式乘积的 Weyl 坐标恒等式](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l240-datatopoly_linepolycoords) · [Lean 源码 · 将两组列变量重命名](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=36#L26)

### L42 Data.card_X₀

第 $j$ 层 $X_j$ 的维数为 $k+j(t+1)$。取 $j=0$ 得 $\dim X_0=k$，即第零层基指标数为 $k$。 [Lean 源码 · 将维数公式用于第零层](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source#L42)

### L45 Data.unitarySignFrameY

在无穷处的标准形式上，每个双曲块的正负谱分别为 $1,-1$，可取 $(e_a+e_a^*)/\sqrt2$ 和 $(e_a-e_a^*)/\sqrt2$ 为正交单位向量。中间块在 $X_0$ 上为 $1$，在 $z$ 上为 $-1$。数据的符号计数恰好与所得正负方向数相等，所以可以按 $\mathrm{signsY}$ 重排这组向量。其换基矩阵普通酉，且把实位 Hermitian Gram 矩阵化为所需符号对角矩阵。 [Lean 源码 · 核对负号数并构造符号框架](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=49#L44)

## 构造并截断实位函数

### L56 Data.exists_besselSystem

固定无穷位 $v$。取 $l=\mathrm{paramW}(v)$、列权 $w=\kappa(v)$，记 $r$ 为整个秩、$k$ 为中间正定列秩，$A=3a$ 为参数绝对值的上界。格点权估计给出所有 $|l_i|\le A$，且 $l$ 满足间距 $r^7$。对列型使用单行 Schur 模，在紧群 $U(k)$ 中取对应的 Harish–Chandra 参数 $u$。其最低型的唯一非零坐标为 $w$，在 $i$ 处，其各参数也由 $A$ 控制。形式度 $d=\deg(l)>0$，由 Harish–Chandra 公式等于 Weyl 差值乘积除以阶乘积。 [Lean 源码 · 两种参数、最低型和形式度](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=74#L58) · [引用引理 · Harish–Chandra 形式度公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean#l265-orbitalharish_chandra_degree_and_orbital)

Weyl Gram 矩阵正定，写成 $C^*C$。Schur 矩阵保持这个 Gram 矩阵，所以按 $C$ 换到正交单位坐标后给出连续酉表示。把相应最高权向量也作此换基，其矩阵系数等于紧群参数 $u$ 的离散级数系数。这个等式两边都等于最低型指定的权主子式乘积。Schur 表示不可约的结论也随换基传递，因为与所有酉表示矩阵交换的算子，换回后与所有 Schur 矩阵交换，因而为标量。 [Lean 源码 · 正交化、矩阵系数的主子式公式与不可约性](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=100#L78)

由第零层的陡峭参数，应用二因子引理得到点 $x_0$，使 $\mathrm{besselSize}(x_0)\le b^{5(\varrho+1)}$。在 Bessel 图群上用 $\beta=b^3$ 作 Laplace 估计，得到所需测度与相位积分的比较，因子为 $\beta^{20(r+k)^2}=b^{60(r+k)^2}$。其条件来自两种参数的间距及共同上界。特别地 $10^{30}((r+k)^2\log(b^3))^3\le r^7$，因为 $k\le r$、$r\ge x^5$、$\log b\le x^{1/100}$，且 $\log x\ge100$。第二分量是酉矩阵，算子范数为 $1$，第一分量的映射固有。于是利用前面的矩阵系数等式，可构造有峰值的 Bessel 函数，峰值估计的指数为 $8r^2+1+60(r+k)^2$。 [引用引理 · 陡峭参数给出二因子点](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l108-issteepexists_istwofactor_besselpairhom) · [引用引理 · Laplace 主项控制](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l134-istwofactorlaplace_method) · [引用引理 · 从峰值估计构造 Bessel 函数](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l185-exists_isbesselfunction) · [Lean 源码 · 代入所选框架和尺度](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=93#L69)

应用截断引理，得到完整函数 $F$ 与截断函数 $F_{\rm cut}$，满足 $\mathrm{IsCutPair}$，且 $F$ 被离散级数核卷积固定。这里峰值指数加上 $99r^2$ 至多 $347r^2+1\le r^3$，而 $3r^3 f\le r^7$ 由 $r\ge x^5$、$f\le x^{12}$ 得到。剩余的尺度条件 $b\ge2000$ 与 $r+A+1\le b^4$ 来自 $B=\log b\ge10^{12}\log x$ 和 $a\le2xb$。完整函数的平方积分归一为坐标数 $|I|$。对卷积固定的 $F$，Schur 引理给出常数 $d^{-1}|I|$，可用于每个尺度参数至少 $b^5$ 的情形，因为 $(r+1)^4(A+r+1+2(\varrho+1)^2)\le b^5$。例如 $A\le b^2$，$r+1$ 和 $2(\varrho+1)^2$ 都至多 $b^{1/8}$，由这些界直接相乘即可。 [引用引理 · 归一化与截断](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l72-haspeakatexists_cut_iscutpair) · [引用引理 · 卷积固定给出的 Schur 界](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l27-isbesselfunctionhasschurbound_of_convolve_eq) · [Lean 源码 · 构造截断对并计算 Schur 常数](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=101#L94)

核对带宽引理的数值条件。记 $h=r-k=2\varrho+1$，令 $P_l=\prod_{l_i>l_j}\bigl((l_i-l_j)/2\bigr)$。由紧酉群体积公式，

$$
d\,\mathrm{bandConst}
=\frac{P_l}{2^h\pi^{h(h+1)/2}\prod_{i=0}^{k-1}i!}.
$$

每个差值因子至多 $A\le b^3$，个数至多 $r^2$，而分母至少为 $1$，故 $d\,\mathrm{bandConst}\le b^{4r^2}$。取实位尺度 $\rho=b^{6(\varrho+1)+2}$ 与 $s=k-3(\varrho+1)-2$，所需秩下界由 $k\ge1000(2\varrho+2)^9$ 及 $\varrho\ge10^8$ 给出。于是带宽引理适用。最后，正交换基与其逆提供局部的 Weyl 坐标同构，卷积固定等式逐个坐标就是所需的核积分固定性。连同形式度、截断对和不可约性，这些数据构成所需 Bessel 系统。 [引用引理 · 带宽条件](/proof/notes?file=src%2FNew%2FRealPlace%2FBandLimits.lean#l43-hasbandlimits_of_iscutbessel) · [实位数值假设](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l18-realplacesizes) · [Lean 源码 · 构造带宽、等变坐标与核固定性](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=118#L100)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=118#L56)

## 将局部对象装配为填充数据

### L122 Data.instLbHPowRealNatOfNatϱHMulLb

由 $m=2(\varrho+1)\ge x^{1/2}$ 和 $\log x\ge100$，有 $\varrho\ge x^{1/2}/3$。因此

$$
\log(2^\varrho)=\varrho\log2\ge x^{1/2}/6\ge10\log b,
$$

其中最后一步用 $\log b\le x^{1/100}$。取指数得到 $b^{10}\le2^\varrho$。 [Lean 源码 · 在对数尺度上比较 $2^\varrho$ 与 $b^{10}$](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=123#L122)

### L127 Data.filling

取已经选定的 $N$ 和 $\pi$，有 $\pi\bar\pi=N$。$\pi$ 非单位的位点在 $N$ 上方，其共轭位点处为单位，且 $\pi$ 在每处都整。两颗辅助素数 $g_0,g_1$ 取自原数据，处于 $[b^{10},b^{11}]$，和 $N$ 不同。每颗的选定位点有 $f$ 个，与各自的共轭不交，二者合起来覆盖该素数上的所有位点。另取 $\varpi$ 为纯虚的不同理想生成元，取稳定子平凡的原列层，并对每个无穷位选上一节构造的 Bessel 系统。 [数学证明 · 分裂层素数与位点](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l157-datalog_n_mem_window) · [Lean 源码 · 把素数、不同理想生成元和 Bessel 系统装入数据](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=140#L125)

需检查 $g=g_0g_1$ 的整除判据。每颗 $g_i$ 在 $E$ 完全分裂且不分歧，于是 $g_i$ 整除整阿代尔 $a$ 当且仅当 $a$ 在每个 $w\mid g_i$ 的剩余域中为零。只在选定位点检查 $a$ 和 $\bar a$ 即覆盖全部位点。两素数互素，故分别整除等价于乘积整除。 [数学证明 · 选定位点与共轭恰分割两组素数上方位点](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l46-dataischosen_star_iff) · [Lean 源码 · 两次约化等价于乘积整除](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=138#L131)

最后校验秩和尺度。置 $n=\varrho+1=m/2$。由 $x^{1/2}\le m\le2x^{1/2}$、$x^5/e^2\le k\le r\le3x^5$ 和 $x^{11}\le f\le x^{12}$ 得 $k\le f$、$\varrho\ge10^5$、$1000m^9\le k$。后两界还给出 $10^{10}n^4\le n^6$、$3n^6+12\le n^7\le k$。由 $2^\varrho\ge b^{10}$，有 $2^{-\varrho}\le b^{-6}$，并且 $n[E:\mathbb Q]=2nf\le2^{2\varrho}$。由 $d_E\le x^{12}$，$(200fk d_E)^{1000}\le (600 x^{29})^{1000}\le b$，得到 $f\le b/1000$ 及 $k,d_E,n\le b$。此外 $b\ge1000$，$b^{19}\le g\le b^{23}$，$N\ge5$。这就是记录所需的其余大小条件。 [数学证明 · 秩及无穷位数的尺度](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l143-k-的界) · [数据的其余数值条件](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l22-filling) · [Lean 源码 · 填充记录的数值核对](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=140#L139)

### L144 Data.columnLevel_zero_eq_comap

嵌入 $\mathrm{inclHFin}$ 将 $X_0$ 的酉矩阵送入全空间的格坐标。它的像保持全空间格当且仅当该矩阵保持原标准格并且指定末行模 $\pi$ 与单位矩阵一致。像落在全空间主同余层，还要求每个辅助位点的约化为单位。在这些位点 $\pi$ 为单位，逐项换基把后一个条件等同于 $X_0$ 上相同的约化条件。这两组条件恰是原第零列层的定义。因此列层是全空间主同余层的原像。 [引用引理 · 格稳定子及约化在嵌入下的条件](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l57-inclhfin_mem_latstabilizer "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 逐项比较两个列层定义](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=149#L142)
