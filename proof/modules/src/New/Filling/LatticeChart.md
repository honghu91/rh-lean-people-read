# 由格坐标读出第零列层

记 $p=\mathrm{piBar}$ 及 $o=k_0$，其中 $o$ 是 $X_0$ 的指定坐标。格基在该坐标把原标准向量换成 $e_o/\bar p+z/(p\bar p)$。这条换基公式决定了标准酉矩阵何时保持全空间格，以及它在辅助位点的约化。 [格基的特殊列](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l29-middlebasechange "从这组定义或引理的第一条中文小节开始")

## Bessel 积分用到的连续性与范数

### L14 continuous_besselFn

对固定坐标 $i$，整体 Bessel 函数是各无穷位的连续函数 $W_v(y_v)_{i_v}$ 的有限乘积。各坐标投影连续，所以其乘积连续。 [Lean 源码 · 将整体坐标写为有限乘积](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source#L14)

### L16 continuous_besselKernel

核的每个坐标由 $W(y)$ 的一项与 $W(\gamma_\infty^{-1}y)$ 的一项的共轭相乘。左平移与共轭连续，故每个坐标连续。指标集有限，因此整个欧氏向量值核连续。 [Lean 源码 · 从两个函数得到核的连续性](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=17#L16)

### L19 enorm_besselKernel

两个有限欧氏向量的张量范数等于各自范数的乘积，因为平方范数的双和 $\sum_{i,j}|a_i|^2|b_j|^2$ 分解为两个和的乘积。整体 Bessel 函数又是各位点向量的张量，所以

$$
\|K_\gamma(y)\|
=\prod_v\|W_v(y_v)\|\prod_v\|W_v((\gamma_\infty^{-1}y)_v)\|.
$$

共轭保持范数，因此同一公式也适用于核的第二个因子。 [Lean 源码 · 分解欧氏平方范数的有限和](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=22#L19)

### L24 enorm_amplitude_le

对振幅的向量积分取范数，至多为被积向量范数的积分。把标量截断权提出后，实数化的权至多原来的非负扩展实权，因此该积分又至多 $\mathrm{amplitudeAbs}$。 [Lean 源码 · 先取积分范数界再还原非负权](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=25#L24)

## 格基上的整性与约化

### L34 isIntMatrix_middleBaseChange_mul

记 $C$ 为将原 $X_0$ 坐标写入中间格基的矩阵。对矩阵 $L$，$CL$ 在普通行等于 $L$，指定行是 $\bar p L_o$，附加的 $z$ 行是 $-p^{-1}L_o$。因此若 $L$ 的指定行除以 $p$ 后整，且其余行整，则 $CL$ 整。反过来，$CL$ 整给出普通行整和 $p^{-1}L_o$ 整，由 $p$ 整得到 $L_o$ 整，且它被 $p$ 整除。这就得到充要条件。 [Lean 源码 · 读取换基后矩阵的普通行和两条特殊行](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=38#L34)

### L40 forall_inclHFin_sub_one_iff

嵌入的差矩阵在原基中只含 $X_0$ 上的 $k-I$。在格基中，先把其指定列除以 $\bar p$，因为特殊格基列在 $X_0$ 上等于 $e_o/\bar p$，而差矩阵消去该列的 $z$ 分量。再以 $C$ 将结果写入中间格基。所有其余矩阵项为零。于是任何满足 $P(0)$ 的逐项性质，可在这个剩余矩阵上等价检查。 [Lean 源码 · 展开 $\mathrm{inclHFin}(k)-I$ 的格基换算](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=43#L40)

### L49 isIntMatrix_scaleAt_sub_one

设整酉矩阵 $k$ 的第 $o$ 行模 $(p)$ 与单位矩阵同余。由于这项条件定义子群，$k^{-1}$ 也满足该行同余。又 $k^{-1}=k^*$，故 $k-I$ 的第 $o$ 列被 $\bar p$ 整除。对每个有限位点，$p,\bar p$ 至少一个是单位。将指定行除以 $p$ 并将指定列除以 $\bar p$ 时，普通项保持整。指定行或列上的项分别由对应整除条件控制，交点处只需用非单位因子的那个条件。故调整后的整个矩阵整。 [Lean 源码 · 用逆的行同余取得列同余并逐位点检查](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=55#L46)

### L57 inclHFin_mem_latStabilizer

若嵌入保持全格，则其差矩阵在格基中整。由逐项公式，$C(k-I)D_{\bar p}^{-1}$ 整，其中 $D_{\bar p}$ 只在指定坐标将单位项换为 $\bar p$。右乘整矩阵 $D_{\bar p}$，得到 $C(k-I)$ 整。由 $C$ 的整性判据，$k-I$ 整且指定行被 $p$ 整除。$k$ 为标准酉矩阵，故 $k$ 整时 $k^{-1}=k^*$ 同样整。于是 $k$ 在所述行同余子群。 [Lean 源码 · 从全格稳定性推出标准格整性及行同余](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=64#L57)

反过来，若标准矩阵满足行同余，由 $p,\bar p$ 在每个位点至少一个为单位，上一条给出 $(k-I)D_{\bar p}^{-1}$ 的指定行除以 $p$ 后整，且其余行整。故左乘 $C$ 后整，从而嵌入的差矩阵整。全格 Gram 矩阵幺模，嵌入酉，所以其逆也整。于是嵌入保持全格。 [Lean 源码 · 从行同余推出嵌入矩阵及其逆整](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=65#L60)

[Lean 源码](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=65#L57)

### L67 reduction_inclHFin_eq_one_iff

在辅助位点 $w$，$w$ 不在 $N$ 上方，故 $p,\bar p$ 都是单位。右侧的列缩放在剩余域可逆，左侧 $C$ 的前 $k$ 行构成可逆对角矩阵。因此 $C(k-I)D_{\bar p}^{-1}$ 约化为零，当且仅当 $k-I$ 约化为零。用全格与标准格的约化定义，得到两个单位条件的等价。 [Lean 源码 · 在辅助位点用单位缩放消去换基](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=72#L67)

### L74 classSum_eq_sum

每个列类的稳定子平凡，故其倒数权等于 $1$。将类和按有限类集求和，便得到仅在类代表上取值的普通有限和。 [Lean 源码 · 用平凡稳定子化简类和权重](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=75#L74)

### L77 card_resField_eq_levelPrime

剩余域的阶是局部参数 $q_w$。按选定位点的条件，在第 $i$ 组的每个 $w$ 上有 $q_w=\mathrm{levelPrime}(i)$。两式相接即得结论。 [Lean 源码 · 以选定位点条件读取剩余域阶](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=78#L77)
