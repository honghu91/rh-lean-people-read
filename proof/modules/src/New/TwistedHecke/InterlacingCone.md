# 循环交错锥的体积

### L14 permStep

给定每个字母上的坐标置换 $\sigma_j$ 和符号 $\epsilon_j\in\{1,-1\}$，线性映射 $L_\sigma$ 定义为
$(L_\sigma\nu)_{b,j}=\epsilon_j(P_0\nu_{b,j+1}-\nu_{\sigma_j(b),j})$。字母的后继按该字母集的加一运算读取。 [Lean 源码 · 逐坐标定义线性变换](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=15#L12)

### L18 slab

给定各字母的实数 $D_j$，薄层 $\Sigma$ 由非负数组 $\beta$ 组成，且对每个 $j$ 有 $D_j-1\le\sum_b\beta_{b,j}\le D_j$。 [Lean 源码 · 按各字母约束坐标和](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=18#L17)

### L22 pieriCone

在相邻坐标 $b,b+1$ 上，若 $\epsilon_j=1$，要求 $P_0\nu_{b+1,j+1}\le\nu_{b,j}$；若 $\epsilon_j=-1$，要求 $\nu_{b+1,j}\le P_0\nu_{b,j+1}$。这些是每对相邻字母的交错不等式的一半；在 $L_1\nu$ 非负的区域，另一半由 $L_1$ 的符号条件给出。 [Lean 源码 · 用相邻坐标差写交错条件](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=23#L20)

### L27 det_interlacing_indicator

设 $x,y$ 均单调不增，取矩阵 $M_{bc}=\mathbf1_{y_c<x_b}$。若有某个 $b>0$ 满足 $x_b>y_0$，则第 $0$ 行和第 $b$ 行每项都为 $1$，故行列式为零。且 $x_1\ge x_b>y_0$，交错条件失败。若无这样的 $b$，首列至多有首项非零。若 $x_0\le y_0$，首列为零且首个严格比较失败。若 $x_0>y_0$，按首列展开，行列式等于删除首行首列后的行列式，且已有 $x_0>y_0\ge x_1$。于是对长度归纳，得到

$$
\det M=\mathbf 1_{x_0>y_0\ge x_1>y_1\ge\cdots\ge x_{k-1}>y_{k-1}} .
$$

空矩阵的行列式为 $1$，对应空的比较条件。 [Lean 源码 · 比较两行相等或按首列归纳](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=36#L25)

### L40 isBounded_inter_slab

在薄层中所有坐标非负，所以每个 $\beta_{b,j}\le\sum_c\beta_{c,j}\le D_j$。有限坐标上的这些区间的直积有界，与任意集合相交仍有界。 [Lean 源码 · 用各字母的总和限制单坐标](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=42#L38)

### L47 volume_inter_slab_eq_signed_sum

设字母数为 $L$，$P_0>1$，$q=P_0^L$，且 $L_1^{-1}(\Omega)$ 是交错锥。将各字母上的排列沿循环复合，记为 $\tau$，令 $\Delta(\tau)=|\det(I-q^{-1}A_\tau)|$，其中 $A_\tau$ 是对应坐标置换矩阵。目标是计算 $\Omega\cap\Sigma$ 的体积。 [Lean 源码 · 体积恒等式的条件与结论](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=50#L44)

**Jacobian。** $L_\sigma\nu=0$ 会给出一组循环等式 $P_0\nu_{j+1}=A_{\sigma_j}\nu_j$。取全体坐标最大绝对值，由 $P_0>1$ 得 $\nu=0$，故 $L_\sigma$ 可逆。沿循环消去前 $L-1$ 个字母后，末方程的系数为 $P_0(I-q^{-1}A_\tau)$。所以行列式绝对值等于 $P_0^{kL}\Delta(\tau)$，符号 $\epsilon_j$ 的对角因子不影响绝对值。换元时可以要求所有 $\beta_{b,j}>0$，因为等号所在的有限个坐标超平面体积为零。 [Lean 源码 · 可逆、去除超平面及因式分解行列式](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=77#L51)

**逐点的带符号和。** 固定 $\nu$。各字母分别重排坐标，使序列不增。若某种重排使对应的 $L_1\nu$ 严格为正并落在 $\Omega$，交错不等式会使每组被重排的坐标严格递减，因此该重排唯一。另一方面，将相邻两组坐标按允许的严格不等式组成 $0$、$1$ 矩阵。对这些矩阵的行列式按排列展开，其积正是 $\sum_\sigma\operatorname{sgn}(\tau)\mathbf1_{L_\sigma\nu>0}$。各字母重排产生的行列式符号在相邻两个矩阵中成对抵销。按排序后的矩阵使用交错行列式公式，乘积恰为上述唯一重排的指标。如果出现相等坐标，相关的严格交错条件失败，乘积也为零。各字母的总坐标和不随重排变化，所以两侧可施加同一薄层的总和条件。 [Lean 源码 · 排序、展开置换和应用交错行列式](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=106#L78)

**积分。** 对上述逐点等式积分并逐项线性换元。左侧从每个字母的 $k!$ 个重排得到 $(k!)^L$ 份 $\operatorname{vol}(\Omega\cap\Sigma)/(P_0^{kL}\Delta(1))$。右侧固定循环乘积 $\tau$ 后，前 $L-1$ 个排列任取，最后一个唯一，因此每个 $\tau$ 出现 $(k!)^{L-1}$ 次。消去共同因子，得到

$$
\operatorname{vol}(\Omega\cap\Sigma)
=\frac{\Delta(1)}{k!}\left(\sum_{\tau\in S_k}\frac{\operatorname{sgn}(\tau)}{\Delta(\tau)}\right)
\operatorname{vol}(\Sigma).
$$

[Lean 源码 · 逐项积分并按循环乘积重排](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=87#L78)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=106#L47)

### L111 prod_mul_volume_inter_slab

上条的比例只依赖 $q=P_0^L$ 和 $k$，所以可用只有一个字母、参数为 $q$ 的情况计算。令其符号为正，取总和在 $[0,1]$ 的薄层。此时 $L_1$ 是乘 $q-1$，所以薄层内所求区域由 $\beta_b\ge q\beta_{b+1}$ 定义。置 $\beta_k=0$ 和 $d_b=(q^{b+1}-1)/(q-1)$，定义

$$
(F\beta)_b=d_b(\beta_b-q\beta_{b+1}).
$$

$F$ 是上三角矩阵，对角元为 $d_b$。系数恒等式 $d_b-q d_{b-1}=1$ 说明 $F$ 保持总和。它把上述区域送到非负薄层。反过来，对薄层中的任意向量从末坐标往前求逆，得到非负且满足交错条件的唯一 $\beta$，所以该映射满射到整个薄层。由换元，区域体积乘 $\det F=\prod_bd_b$ 即为薄层体积。此薄层体积正，因而可消去它，确定一般情形的比例为 $1/\prod_b d_b$。 [Lean 源码 · 单字母的三角变换、总和不变与逆像](/?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean&view=source&end=138#L108)
