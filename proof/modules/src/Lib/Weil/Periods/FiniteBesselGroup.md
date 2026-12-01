# 串基的标准映射、伴随与 Bessel 子群分解

设 $V,V'$ 为分次厄米空间，串基长度为 $s,s'$，正定块分别为 $X,X'$。记 $\lambda,\lambda'$ 为级数。标准映射 $T$ 和移位矩阵给出周期展开中的基点与特征标，伴随矩阵公式则把 Bessel 子群的列条件扩展到整张矩阵。 [分次厄米空间与 Bessel 子群的定义](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l32-grading)

## 标准映射和特征标

### L19 Grading.stringReversal

记 $a^\vee$ 为基指标的反转。它固定 $X$ 的每个指标，把串基指标 $a$ 送到 $s-1-a$。因此它是对合，且给出 Gram 矩阵中与各基向量配对的指标。 [Lean 源码 · 在分块指标中定义对合并换回原指标](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=19#L17)

### L23 Grading.stringMap

$T$ 在 $X$ 上为零。对源串基 $e_a$，若目标存在同编号 $e'_a$，则 $Te_a=t_ae'_a$，否则为零。若 $s$ 为奇数，$\lambda(e_a)$ 为正、零、负时 $t_a$ 依次为 $1,-Nc,c$。若 $s$ 为偶数，则正级取 $c$，负级取 $1$。这些系数取自 $E$，再嵌入阿代尔。 [Lean 源码 · 定义同编号串基之间的有理映射](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=24#L21)

### L28 Grading.AgreesWithT

条件要求 $W_{ba}=T_{ba}$，只需检查 $\lambda(a)>0$ 且 $\lambda'(b)<\lambda(a)$ 的条目。它规定了正级列在较低级输出上的部分。 [Lean 源码 · 定义在正级列的负次数部分与标准映射一致](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=29#L26)

### L33 Grading.mapDegree

对从源指标 $a$ 到目标指标 $b$ 的矩阵坐标，若目标用权重 $d$，该坐标的次数定义为 $d(b)-\lambda(a)$。 [Lean 源码 · 定义一个矩阵坐标的次数](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=33#L31)

### L37 Grading.nonnegMaps

取所有有理矩阵 $W$，使次数为负的条目均为零。加法和取负都保持这些零条目，故得到有理矩阵的加法子群。 [Lean 源码 · 以次数至少为零定义加法子群](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=38#L35)

### L42 Grading.shift

移位矩阵 $S_Y$ 在 $X$ 和最后一个串基向量上为零。其余 $e_b$ 送到 $e_{b+1}$ 的倍数，系数通常为 $c$，源级数为 $0$ 时是 $-Nc$，源级数为 $1$ 时是 $-Nc^2$。 [Lean 源码 · 定义按源级数调整系数的串基移位](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=43#L40)

### L48 Grading.IsGeneric

要求 $P$ 连续、在有理 Bessel 点左乘下不变。还要求当 $u$ 为幺幂元且 $M_u-I$ 至少升两级时，

$$
P(ug)=\psi_E\!\left(\frac{j}{2}\operatorname{tr}(S_Y M_u)\right)P(g),
$$

其中 $M_u$ 是 $u$ 的有理坐标矩阵，$\psi_E$ 是标准阿代尔加法特征标。 [Lean 源码 · 记录连续性、有理不变性和幺幂协变式](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=52#L45)

## 分次矩阵的厄米伴随

### L63 Space.formAdjoint

对 $W:V\to V'$，有理坐标中的厄米伴随为 $W^\sharp=J^{-1}W^*J'$。这里 $W^*$ 是共轭转置，$J,J'$ 都按阿代尔矩阵解释。 [Lean 源码 · 用两侧 Gram 矩阵构造伴随](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=64#L61)

### L69 Space.formAdjoint_formAdjoint

对 $J^{-1}W^*J'$ 再取另一方向的伴随，使用 $J^*=J$、$(J')^*=J'$。所得为 $(J')^{-1}J' W J^{-1}J=W$。 [Lean 源码 · 展开两次伴随并消去 Gram 矩阵及其逆](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=70#L69)

### L72 Space.formAdjoint_ratCoordMatrix_mul

若 $A$ 是 $V$ 上的酉元的有理矩阵，则 $A^*J=JA^{-1}$。对 $W:V'\to V$，应用反序转置及此等式，得到 $(AW)^\sharp=W^\sharp A^{-1}$。 [Lean 源码 · 用酉条件把酉矩阵移到伴随的另一侧](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=73#L72)

### L76 Grading.gradeOf_stringReversal

$X$ 上级数为零且反转固定其指标。串基上代入 $a^\vee=s-1-a$，得到 $s-1-2a^\vee=-(s-1-2a)$。故反转将每个级数取负。 [Lean 源码 · 在两个指标分支分别计算级数](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=77#L76)

### L79 Grading.map_gradedGram_mul_apply

对 Gram 矩阵作环映射后，仍只有第 $i$ 行的第 $i^\vee$ 列可能非零。因此左乘矩阵时，$(i,p)$ 处的求和只保留 $i^\vee$ 一项，系数是对应 Gram 条目的像。 [Lean 源码 · 在左乘中保留唯一的反转列](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=82#L79)

### L84 Grading.vecMul_J_apply

行向量右乘 $J$ 时，第 $a$ 项只从第 $a^\vee$ 项得到贡献。因此 $(yJ)_a=y_{a^\vee}J_{a^\vee,a}$。 [Lean 源码 · 用 Gram 矩阵每列的单一配对位置](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=86#L84)

### L88 Grading.J_inv_eq_gradedGram

$J$ 是由反转置换和非零配对系数给出的矩阵。反转本身是对合，反转对上的系数相同，故对每个配对系数取逆即可得到逆矩阵。$1$ 保持不变，$-N$ 变为 $-N^{-1}$，即把 Gram 矩阵的参数改为 $N^{-1}$。 [Lean 源码 · 逐项验证反转矩阵的逆](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=89#L88)

### L91 Grading.formAdjoint_apply

在 $J^{-1}W^*J'$ 中，左右两因子各只选取一个反转指标。故

$$
W^\sharp_{ab}
=(J^{-1})_{a,a^\vee}\,\overline{W_{b^\vee,a^\vee}}\,J'_{b^\vee,b}.
$$

两个配对系数均是单位。 [Lean 源码 · 将前后两个乘积缩减为反转指标上的一项](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=94#L91)

## Bessel 子群与正定块

### L96 Grading.mem_besselGroup_iff

记 $M$ 为 $g$ 在有理坐标中的矩阵。Bessel 条件直接规定 $M-I$ 在非负级串基列中，凡行级数不超过列级数的条目均为零。现取满足 $\lambda(i)\le\lambda(k)$ 且至少有一个端点是串基的条目 $(i,k)$。若 $k$ 是非负级串基，原条件直接适用。否则 $i$ 必是非正级串基。 [Bessel 子群的列条件](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l117-gradingmem_besselgroup_iff_sub_one)

在后一情形，对 $g^{-1}$ 考察反转条目 $(k^\vee,i^\vee)$。列 $i^\vee$ 是非负级串基，行级数 $-\lambda(k)$ 至多为该列的级数 $-\lambda(i)$。由于 $g^{-1}$ 仍在 Bessel 子群，$M^{-1}-I$ 的该条目为零。结合 $(M^{-1}-I)^\sharp=M-I$ 和 L91，即得到原条目为零。反向限制到定义要求的列即可。 [Lean 源码 · 用逆元的反转条目补足原列条件](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=102#L96)

### L104 Grading.hasDegreeGe_zero_of_mem_besselGroup

若一个目标级数严格低于源级数，两个端点不可能都在级数为零的 $X$ 块内。由 L96，该条目取恒等矩阵的值，因不同指标而为零。故 Bessel 群元的矩阵次数至少为零。 [Lean 源码 · 对严格降低级数的条目应用 Bessel 判据](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=106#L104)

### L108 Grading.exists_besselGroup_proj

对 $g\in B_Y$，定义 $p(g)$ 为有理矩阵的 $X\to X$ 块。由 L96、L104，矩阵不降低级数，并且在每个同级的串基相关条目上与 $I$ 一致。因此在乘积的正定块中，中间指标必须为零级。同级的串基指标与 $X$ 的交叉条目为零，故只有 $X$ 的中间指标能贡献，因而 $p$ 保持乘法。

对两个 $X$ 基向量，像只含其 $X$ 块与正级分量。正级分量只与负级配对，因此不贡献这些像的内积。$g$ 保持配对遂给出 $p(g)^*p(g)=I$，所以 $p(g)\in U(X)$。取矩阵块连续，并且标准群坐标由矩阵给出，所以 $p$ 连续。

如果在 $g$ 右侧乘嵌入的 $p(g)^{-1}$，$X$ 块化为单位，其余同级块也已为单位，因此该乘积与 $I$ 的差严格升次数。又 $p$ 复合 $U(X)$ 的嵌入是恒等，故 $p$ 的核正是幺幂子群。若 $g$ 有理，所取矩阵块逐项有理，因此投影也有理。 [Lean 源码 · 提取正定块并验证投影、核和有理性](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=118#L108)

### L122 Grading.exists_unipotent_mul_inclX

用 L108 的投影，取 $a=p(g)$，$u=g\,\operatorname{incl}_X(a)^{-1}$。投影的性质给 $u$ 在幺幂子群中，且按定义有 $g=u\operatorname{incl}_X(a)$。 [Lean 源码 · 从正定块投影取得分解的两个因子](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=123#L120)

## 有限阿代尔分量

### L128 Space.ratCoordMatrixFin

对有限群元 $g_f$，有限有理坐标矩阵为 $x_f g_f x_f^{-1}$。 [Lean 源码 · 定义有限部分的标架共轭](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=128#L127)

### L130 Space.ratCoordMatrix_eq

展开有理坐标同构，底层矩阵就是 $xgx^{-1}$，其中 $g$ 用其标准阿代尔矩阵表示。 [Lean 源码 · 给出有理坐标共轭的矩阵公式](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source#L130)

### L132 Space.ratCoordMatrixFin_snd

取有限分量是环同态，保持矩阵乘法及可逆矩阵的逆。将它应用于 $xgx^{-1}$，便得到 $x_f g_f x_f^{-1}$。 [Lean 源码 · 用环同态将矩阵共轭投影到有限部分](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=133#L132)

### L135 Space.ratCoordMatrix_inr

对只含有限分量的群元 $(1,g_f)$，阿基米德共轭 $x_\infty I x_\infty^{-1}$ 为 $I$。有限部分用 L132，因此有理矩阵由 $I$ 与 $x_f g_f x_f^{-1}$ 逐项配对。 [Lean 源码 · 分别计算阿基米德与有限坐标](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=137#L135)

### L141 Space.gram_xFin

将标架等式 $x^*Jx=J_{\mathrm{std}}$ 逐项投影到有限阿代尔。投影与乘法、共轭转置交换，且 $J_{\mathrm{std}}$ 的有限部分是 $I$，故 $x_f^*Jx_f=I$。 [Lean 源码 · 把 Gram 等式投影到有限部分](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=142#L139)

### L151 Grading.besselFin

沿 $g_f\mapsto(1,g_f)$ 拉回 Bessel 子群，得到只以有限分量表示的 Bessel 子群。 [Lean 源码 · 取有限分量嵌入下的原像](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=151#L149)

### L156 Grading.inclXFin

将 $U(X)$ 的有限群元补以阿基米德单位，沿 $\operatorname{incl}_X$ 嵌入，再取有限分量。由这三步的乘法相容性得到有限群的嵌入同态。 [Lean 源码 · 合成有限嵌入、正定块嵌入和有限投影](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=156#L154)

### L161 Grading.ratCoordMatrixFin_inclXFin

正定块的整体嵌入在有理坐标中是块对角矩阵。取它的有限分量，得到由 $h$ 与串基恒等块拼成的同样的块对角矩阵。 [Lean 源码 · 将块嵌入公式投影到有限部分](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=162#L161)

### L164 Grading.inclX_inr

将 $(1,h)$ 作正定块嵌入，阿基米德部分保持为 $I$，有限部分按定义为 $\operatorname{incl}_{X,f}(h)$。两边有理矩阵逐项相同，故群元相同。 [Lean 源码 · 用有理矩阵映射的单射比较两种嵌入](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=165#L164)

### L169 Grading.snd_mem_besselFin

Bessel 条件是指定条目等于恒等矩阵条目。若整个 $g$ 满足，投影到有限分量仍满足。将阿基米德分量换成 $I$，这些条件继续成立，故 $g_f\in B_{Y,f}$。 [Lean 源码 · 逐项将 Bessel 条件限制到有限分量](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source#L169)

### L171 有限 Bessel 子群的闭性

整个 Bessel 子群是闭的。群映射 $g_f\mapsto(1,g_f)$ 连续，所以它的原像 $B_{Y,f}$ 闭。 [Lean 源码 · 沿有限群连续嵌入取闭原像](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=172#L171)
